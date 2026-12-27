import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s36785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 9002749776382260445198) (lf 57349)) (node (lf 990895282651873428) (lf 14362001475) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 98966650126366) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 972862741059141644) (lf 1925351) (lf 1925351))) (node (node (lf 13355835527) (lf 3408225) (lf 129753513033766) (lf 13355835527)) (node (lf 3825541159) (lf 1080959577745129518) (lf 3825541159) (lf 3825541159)) (node (lf 12175328511995280900106) (lf 9372026945722454507560) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175145189) (lf 1130533258909286422) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671497359) (lf 1179715) (lf 7305793448880598712356) (lf 10671497359)) (node (lf 3154436111) (lf 774702703892070424) (lf 3154436111) (lf 3154436111)) (node (lf 9003002018649834406036) (lf 131953073193006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1056881) (lf 882806692436803640) (lf 1056881) (lf 1056881))) (node (node (lf 47830836371463) (lf 94568939257900) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772796951) (lf 9371702679952213475356) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056415) (lf 16107044940) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 9002686722688942260232) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335431) (lf 3391803) (lf 127553281785876) (lf 1335431)) (node (lf 999903581552459918) (lf 783709907710230552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664705601592) (lf 10603823134) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 738675560569667598) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342520455) (lf 3244397) (lf 127556503011396) (lf 11342520455)) (node (lf 101716168335525) (lf 116557896908864) (lf 101716168335525) (lf 101716168335525)) (node (lf 14966907023) (lf 963864884029161516) (lf 14966907023) (lf 14966907023)) (node (lf 62129722466349) (lf 13288128539) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731932296) (lf 13087473688) (lf 9002839861568947552294) (lf 9731932296)) (node (lf 4362461225) (lf 8264952076524132401176) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038389123694614) (lf 9371954894725486215220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880243) (lf 1130522266879852612) (lf 16577880243) (lf 16577880243))) (node (node (lf 963857191877664902) (lf 1080959579020197934) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772715033) (lf 9371756723147742019612) (lf 31339772715033) (lf 31339772715033)) (node (lf 761933) (lf 139654083887216) (lf 761933) (lf 761933)) (node (lf 141304291786976) (lf 9002758780282980319240) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 90170020102166) (lf 2483200005)) (node (lf 99517413531813) (lf 10470162460) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369543813) (lf 8264916056523206393896) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 1130538755930636302) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3391869) (lf 134154915053656) (lf 11476770955)) (node (lf 3154485291) (lf 1144046256412147824) (lf 3154485291) (lf 3154485291)) (node (lf 7718232147) (lf 8855446056262632734764) (lf 7718232147) (lf 7718232147)) (node (lf 13503584177088541573166) (lf 747687708499165220) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 46732801187861) (lf 10469531676) (lf 9002902921859335503928) (lf 46732801187861)) (node (lf 1089970077883973778) (lf 1080947480969347096) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53332287348821) (lf 1080987063388209206) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975162455) (lf 1130533262130511942) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 84122774184073) (lf 1597494) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 116558702215196) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 1130511267736879112) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 118756651761676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 91270471270436) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 92368640933928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15637995717) (lf 92364077531176) (lf 15637995717) (lf 15637995717)) (node (lf 16040911047) (lf 1071941933398343700) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 94568939913260) (lf 140753863966836) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 711652309108768792) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400632852) (lf 11677466670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017710) (lf 1130511269750145062) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626117) (lf 1080971123556745246) (lf 9003083094431732973676) (lf 99516339626117)) (node (lf 134702322573477) (lf 9371954879332323426328) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368537) (lf 1008923970718318656) (lf 14564368537) (lf 14564368537)) (node (lf 1711438234930348092) (lf 1130534363923857512) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 1269787) (lf 131954482479180) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 774706002426953758) (lf 1548349) (lf 1548349)) (node (lf 123709958095064) (lf 698136016963354636) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391773) (lf 107761669537806) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 9445480641351349747726) (lf 90119)) (node (lf 34636696838159) (lf 15033983072) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 1080950779504148510) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1062934733606715404) (lf 1990891) (lf 1990891))) (node (node (lf 7305658333200028598407) (lf 3539297) (lf 140748629475366) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 98965710700596) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167996997) (lf 8264925065921484406828) (lf 5167996997) (lf 5167996997)) (node (lf 1080992019110461608) (lf 1130537656955863062) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222795) (lf 878287699444989976) (lf 8560262117887677497380) (lf 11745222795)) (node (lf 96218744414351) (lf 9371720692151699734552) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 12080037940) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 1130522266074546232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84023517546408279848181766) (lf 1008900885470511148) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424633258007) (lf 7895981168451274506268) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728667) (lf 9371909876321398472788) (lf 1728667) (lf 1728667)) (node (lf 8658083905) (lf 107761266884616) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1597579) (lf 3408193) (lf 135249863294996) (lf 1597579)) (node (lf 352291) (lf 954846693550620696) (lf 352291) (lf 352291)) (node (lf 680003) (lf 8855401012569777553438) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1130504671069667342) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325701) (lf 3244399) (lf 135253084520516) (lf 92919001325701)) (node (lf 128105521160359) (lf 139647641436224) (lf 128105521160359) (lf 128105521160359)) (node (lf 130855441318030) (lf 963864884029259820) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057873069) (lf 14496784472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 8781541983078813581350) (lf 12013707411)) (node (lf 7583670313) (lf 83567179120664) (lf 7583670313) (lf 7583670313)) (node (lf 135804250415303) (lf 116553870213174) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 1130533261996294212) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 98966985687092) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953443865) (lf 1144000075715231772) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 698139315229851656) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 9002839845076273135624) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 108861718052886) (lf 10000343173)) (node (lf 125906229469349) (lf 783713206245113886) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468229559387742274) (lf 783718698434543656) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7047274535) (lf 16845537300) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 130857453863016) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 702645108377616408) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 8855247898978539700270) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735783) (lf 1130512369127571492) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86321931657363) (lf 756694358199435294) (lf 9003074065242245660740) (lf 86321931657363)) (node (lf 64325255864371) (lf 1008889885857775640) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549291054346977364) (lf 1144046255204073526) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 140204310323415) (lf 1130537660177088582) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119307280507017) (lf 131952334995520) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056381) (lf 9371909845535072895004) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1130522262853320712) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 134149814779916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 118758262374436) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 1080956279210246184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637995657) (lf 11274813480) (lf 15637995657) (lf 15637995657)) (node (lf 15503777959) (lf 10403102742) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 10939924544) (lf 7969741127546529169444) (lf 774704907278172292)) (node (lf 130304812884133) (lf 9371657641756916432920) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704470319301) (lf 1008901980485681198) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211053) (lf 1130522264866586662) (lf 7584211053) (lf 7584211053))) (node (node (lf 6641530511650192507012) (lf 1144003926154002462) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 6198817663272125448220) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 1080987063388209216) (lf 761931) (lf 761931)) (node (lf 70927023792239) (lf 1071986464089030764) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1302683) (lf 139648916504652) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 9371720695450234617886) (lf 532541) (lf 532541)) (node (lf 140752589652184) (lf 698140415009931276) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522845) (lf 129751902421006) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 9003074035555431710734) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 1144046259834699888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 954849988058808350) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1098963530625744908) (lf 1990819) (lf 1990819))) (node (node (lf 1188972292462395396) (lf 3309923) (lf 127555697705016) (lf 1188972292462395396)) (node (lf 7046766629) (lf 12080775220) (lf 7046766629) (lf 7046766629)) (node (lf 7315497029) (lf 94562295398444) (lf 7315497029) (lf 7315497029)) (node (lf 16040943819) (lf 16845668388) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745353871) (lf 89620398653464) (lf 9076843009546522525732) (lf 11745353871)) (node (lf 855780147877691534) (lf 783709903146827800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 12080119860) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663541484) (lf 1071957876786708536) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118208171548823) (lf 11543273516) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 783712101364776988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 139652204838996) (lf 1810525) (lf 1810525)) (node (lf 8657969249) (lf 130851011411976) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3547567) (lf 7305658332095684329492) (lf 1089541)) (node (lf 1400995) (lf 10201727000) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 9371954882630858309662) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1130512367651176462) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268844169) (lf 3178869) (lf 129755660517446) (lf 10268844169)) (node (lf 128104447385737) (lf 139647641436236) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096333) (lf 1144008871808434220) (lf 7584096333) (lf 7584096333)) (node (lf 1080994218402152620) (lf 16846258284) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 107212853313564) (lf 9003074048749571244070) (lf 7748434236364146507923)) (node (lf 1369155863667130408) (lf 1008889885857595416) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 135804116066455) (lf 139646432968758) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416615636) (lf 1130537660042870852) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 48932092846103) (lf 12080930868) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416614568) (lf 10469507100) (lf 12416614568) (lf 12416614568)) (node (lf 6510338135) (lf 10402988040) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 9445840926023005159432) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 134150485868566) (lf 11074117765)) (node (lf 125906229436549) (lf 86871082893342) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 95668786282536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 1130504671472320532) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 3408255) (lf 130857722298476) (lf 42334217805837)) (node (lf 1417261) (lf 85772107743256) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 963865983540707374) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 1130533259848810532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670547) (lf 107212987432990) (lf 9445705852119044259910) (lf 117108525670547)) (node (lf 31339638464533) (lf 8855392002071987912728) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509781) (lf 123151745384512) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805928259798) (lf 1130533263338471512) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007061) (lf 139646432993344) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056383) (lf 139648446742556) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1130533257969762312) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 8707691942095406694412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3293529) (lf 134151425392676) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 94567664189484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143113) (lf 116559507521576) (lf 15638143113) (lf 15638143113)) (node (lf 13282160193960349040680) (lf 1130504671606538262) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1215997190170861574) (lf 117657408553027) (lf 9076545771971115532324) (lf 1215997190170861574)) (node (lf 1062944631225090188) (lf 756688304577249304) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307415701) (lf 7896161322331974303790) (lf 119311307415701) (lf 119311307415701)) (node (lf 8657969263) (lf 1130533259983028262) (lf 8657969263) (lf 8657969263))) (node (node (lf 7822230220957683957892) (lf 810740302842593320) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 86871887822876) (lf 134702859460757) (lf 134702859460757)) (node (lf 12765570287955020955674) (lf 17046683712) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 14093884494345342271550) (lf 1130537662861443182) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10478020865789331144716) (lf 14228414548) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 7895990176750040891422) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 747682759690207244) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 140747018862606) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 101165002326036) (lf 1335429)) (node (lf 122606218043535) (lf 702645114417414168) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 10603724830) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 1153006726154289164) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432583) (lf 3260777) (lf 135252279214136) (lf 84122371432583)) (node (lf 3825541129) (lf 131951059927094) (lf 3825541129) (lf 3825541129)) (node (lf 100344827939107644646129676) (lf 11543167020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742797) (lf 16845832248) (lf 7315742797) (lf 7315742797))) (node (node (lf 79724123619464) (lf 963853888912908312) (lf 7231952430489609371686) (lf 79724123619464)) (node (lf 1071961176664227982) (lf 95667712540696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 8855401024664405458996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 1153022670079524920) (lf 16577896691) (lf 16577896691))) (node (node (lf 711652314142883974) (lf 95668450983982) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772813353) (lf 95667980976156) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321693) (lf 139652339056726) (lf 6510321693) (lf 6510321693)) (node (lf 141304358904033) (lf 7969732104954111623176) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 9002902902068126203924) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 85771571167260) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940561512599404548) (lf 6641602578033813061672) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676901) (lf 1130533258372415502) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3449251) (lf 140750776959046) (lf 1138699)) (node (lf 1044928033423917192) (lf 1080981567977685078) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 22549495904) (lf 9371900847131911159852) (lf 22549495904) (lf 22549495904)) (node (lf 1957999) (lf 16510050422) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 8707746009480191049784) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 83567984508952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076770979996205891734) (lf 1008923970718318646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 1130522267014070342) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846089) (lf 123156241842230) (lf 48932092846089) (lf 48932092846089)) (node (lf 101716906541208) (lf 10469605404) (lf 101716906541208) (lf 101716906541208)) (node (lf 6376054815) (lf 1130494775062216712) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 91268860657676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 8560027923010472411158) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 774711504548495400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 98967321215016) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 1130512368053829652) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 89620399390744) (lf 134156391448686) (lf 95118293049483)) (node (lf 3020201997) (lf 6420178589958019465240) (lf 3020201997) (lf 3020201997)) (node (lf 48933972254741) (lf 1144009971319881774) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718439) (lf 1153011674963247140) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108525703317) (lf 963859941058854942) (lf 9003083083436616695896) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 117657945423896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509721) (lf 1008922871206674496) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056435) (lf 1153059507812696152) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667668) (lf 117653516156995) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1400987) (lf 756691603112132638) (lf 1400987) (lf 1400987)) (node (lf 12987084341976450695256) (lf 1130537656016338952) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3211543) (lf 6051207674188580175886) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 107763280150566) (lf 11208302727)) (node (lf 2751782949) (lf 95667175735342) (lf 2751782949) (lf 2751782949)) (node (lf 1044953874094915720) (lf 9371909852132142661672) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1621357445551783976) (lf 1130512368188047382) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 87420906365063) (lf 131952335257712) (lf 7969822192339821985828) (lf 87420906365063)) (node (lf 1433647) (lf 9371702677753190219800) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 9371909855430677545006) (lf 134705007206549) (lf 134705007206549)) (node (lf 8657969261) (lf 1130537658029604902) (lf 8657969261) (lf 8657969261))) (node (node (lf 47830836387863) (lf 13087604776) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 756690502929416220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 14362001484) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 8559928836122088685576) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85837127663780156267462668) (lf 1144030862041055299) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 9371729702649489375262) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 882790748511567884) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 7305649321597894688782) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 9076536752677232869390) (lf 90117)) (node (lf 990895282651873420) (lf 14362894422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 86865714003998) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1130522263121756172) (lf 1990887) (lf 1990887))) (node (node (lf 11208417415) (lf 3440993) (lf 130853024677926) (lf 11208417415)) (node (lf 2751782921) (lf 11678122030) (lf 2751782921) (lf 2751782921)) (node (lf 1925323) (lf 139649252048936) (lf 1925323) (lf 1925323)) (node (lf 132506789388457) (lf 1071941933532561430) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745239183) (lf 1597584) (lf 8560172045895129923620) (lf 11745239183)) (node (lf 7449468967) (lf 8264916047727113371672) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 139649654702126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 1130511270958104632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 94568939356204) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 6420241642551826022428) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 17046683724) (lf 1826971) (lf 1826971)) (node (lf 2105473) (lf 90169080578056) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597575) (lf 3506491) (lf 129752305074196) (lf 1597575)) (node (lf 8191210140077751713934) (lf 810731505474502680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 1144001175227039774) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 747682759824424974) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 3309933) (lf 129755526299716) (lf 84122371432581)) (node (lf 92919941079177) (lf 117657408553024) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040648847) (lf 1008900880973955116) (lf 16040648847) (lf 16040648847)) (node (lf 7315693645) (lf 13288824902) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 1144003925751349272) (lf 9445561719338782097446) (lf 1543675923)) (node (lf 7583686697) (lf 8855247886883911794712) (lf 7583686697) (lf 7583686697)) (node (lf 119311441748167) (lf 131953475846196) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 1044942876092203076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963857191810515078) (lf 1080959575597277230) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953542185) (lf 85766202376220) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241755165) (lf 698134917183275016) (lf 6241755165) (lf 6241755165)) (node (lf 17248944352) (lf 9445480638052814864392) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 91269531746326) (lf 4630683653)) (node (lf 95119098552453) (lf 1144000076923781148) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276495052932) (lf 8855211866882985787432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 698140415546802196) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3416479) (lf 135254426697816) (lf 13624254603)) (node (lf 11745468587) (lf 17046831230) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 123156845821996) (lf 14430150867) (lf 14430150867)) (node (lf 13503584177088541540398) (lf 828752501791981604) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 83417800140907063963435012) (lf 13087506460) (lf 9003056044246666379320) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 10201071640) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 15033172022) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975031351) (lf 1071965573368102982) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462613) (lf 139648916504630) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 9371900838335818137628) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 891797947497889800) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 127552744914956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 101166076067876) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 92368641032232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13356277897) (lf 954855485616947240) (lf 13356277897) (lf 13356277897)) (node (lf 16040911015) (lf 1130534358286712852) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 107213927612460) (lf 140753998184566) (lf 702640716170477700)) (node (lf 95119232770189) (lf 8264852997332330070040) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726246480931749908) (lf 1144009971319963694) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 891803996086911014) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 10940039198) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 131951596797976) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272217) (lf 1080981565829988416) (lf 15101272217) (lf 15101272217)) (node (lf 1711438234393477180) (lf 1130537662458789992) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 237595) (lf 1335372) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 7895981169550786134046) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 1130481581190922252) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440925) (lf 108861181181966) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 8707691943194918322190) (lf 155655)) (node (lf 52228882882575) (lf 16107462768) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 10603642910) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1130533258238197772) (lf 1925315) (lf 1925315))) (node (node (lf 1122313) (lf 3162467) (lf 107764488110136) (lf 1122313)) (node (lf 57727112241161) (lf 98965710798900) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315497035) (lf 95669054717996) (lf 7315497035) (lf 7315497035)) (node (lf 7449976939) (lf 1130538756467507222) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 734173610880778264) (lf 9002983975657512042532) (lf 96217938911367)) (node (lf 131403384971407) (lf 6641611576436974796824) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587159) (lf 1144013269854765108) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153054011731837160) (lf 1044936279022436408) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87421443301523) (lf 1080958479508570156) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 8855211860285916020764) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 8855446078252865290324) (lf 2056395) (lf 2056395)) (node (lf 70927023743073) (lf 118756383326216) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1335443) (lf 3440961) (lf 140747421515796) (lf 1335443)) (node (lf 417827) (lf 963853892805378072) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 117658348077086) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 882790748645785614) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778629) (lf 3285391) (lf 140750642741316) (lf 10268778629)) (node (lf 128104447402121) (lf 116557896908876) (lf 128104447402121) (lf 128104447402121)) (node (lf 130856783528078) (lf 1008900880974053420) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057823917) (lf 15570526312) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 8781623047872106397734) (lf 14161191059)) (node (lf 7583834157) (lf 83567984427032) (lf 7583834157) (lf 7583834157)) (node (lf 119311441649815) (lf 117653516058678) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724904574675183108148) (lf 1071964473856475204) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346069) (lf 98966985769012) (lf 48929945346069) (lf 48929945346069)) (node (lf 11511056563710483300376) (lf 954848888547180572) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14832803997) (lf 1130484879457419272) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 9445561702846107680776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 118757322850326) (lf 11074084997)) (node (lf 125905424130181) (lf 810734804009386014) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468220762288046086) (lf 783718699239850024) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7986864231) (lf 738675560972320788) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 3539325) (lf 134155988795496) (lf 1155085)) (node (lf 15772016811) (lf 702645109048705048) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 98967723868206) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 972867689868099620) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 774706001822973982) (lf 9003083072441500418116) (lf 99516071190675)) (node (lf 29140480991253) (lf 1080947480969445400) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549287205854937112) (lf 17046683702) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1144050111280365782) (lf 1107994370387132486) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 119309428007063) (lf 1335360) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564851) (lf 8855446047466539712540) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 1044920334828765192) (lf 2089183) (lf 2089183)) (node (lf 3195149) (lf 135249326424076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3178841) (lf 127554355527716) (lf 4764852231)) (node (lf 127005338443943) (lf 11275468840) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638143173) (lf 954855485617045544) (lf 15638143173) (lf 15638143173)) (node (lf 9076870068535266164902) (lf 738675561106538518) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907479523460) (lf 9664299043) (lf 8560036937906308562980) (lf 774704907479523460)) (node (lf 130303739076749) (lf 6420223625954293252120) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 1080959575597350958) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211049) (lf 1044926383417786406) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822122132367603810436) (lf 774711505823563816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 6346391615862070296604) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 15033172032) (lf 778323) (lf 778323)) (node (lf 14093889002893308969054) (lf 1130534364192292972) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 1269907) (lf 139651063988300) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 783713200205316126) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 1130485979237498892) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 130851414065166) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 9445804900524521013262) (lf 1106053)) (node (lf 10551960982613777399822) (lf 17046986878) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 963857187447767070) (lf 8523341855) (lf 8523341855)) (node (lf 1597603) (lf 1130537656284774412) (lf 1597603) (lf 1597603))) (node (node (lf 9740061028098481635332) (lf 3178857) (lf 129754720993336) (lf 9740061028098481635332)) (node (lf 31338833158153) (lf 1144013271063314484) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167947789) (lf 954857684640120876) (lf 5167947789) (lf 5167947789)) (node (lf 16040943787) (lf 11141341222) (lf 16040943787) (lf 16040943787))) (node (node (lf 6420178585566483398790) (lf 83567178965016) (lf 9445777891021384646692) (lf 6420178585566483398790)) (node (lf 1071961176664260774) (lf 7895990173451506008088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 1008905279020564532) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663541480) (lf 1130534360702631992) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118207768879239) (lf 13087637548) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730988573316399126) (lf 7895990175650529263644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321749) (lf 123159664394326) (lf 6510321749) (lf 6510321749)) (node (lf 8657969217) (lf 134149546344456) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 872488965) (lf 3178821) (lf 9002839851673342902292) (lf 872488965)) (node (lf 1466531) (lf 1143997877900525592) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 131951999451166) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 972862741193359374) (lf 15638241445) (lf 15638241445))) (node (node (lf 11342585993) (lf 3195253) (lf 130855172161606) (lf 11342585993)) (node (lf 128105521160329) (lf 1080980468466057300) (lf 128105521160329) (lf 128105521160329)) (node (lf 184725470445644) (lf 7896161321232462676012) (lf 184725470445644) (lf 184725470445644)) (node (lf 131957302050988) (lf 15973179502) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1220629) (lf 954852741669879836) (lf 9445804913718660546598) (lf 1220629)) (node (lf 1369155863667114024) (lf 1080947480969265176) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 9076798002144061571270) (lf 622646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134706416615604) (lf 1107993270875504708) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759285257) (lf 12080144436) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416614552) (lf 1144000075715313692) (lf 12416614552) (lf 12416614552)) (node (lf 8523620447) (lf 16845438984) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 81373255860236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 135249997512726) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 954849992085504030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1761479) (lf 810740295527727144) (lf 1761479) (lf 1761479)) (node (lf 7986798631) (lf 882790749048438804) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 134156257230956) (lf 9887797121270128132100)) (node (lf 3020251173) (lf 9371648634557661675544) (lf 3020251173) (lf 3020251173)) (node (lf 48933972369477) (lf 1008901980485500974) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194287) (lf 1071946881670430756) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136283283) (lf 89620801486878) (lf 8707908146763358076998) (lf 117110136283283)) (node (lf 64325255864357) (lf 116558433779736) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384981) (lf 131948912148544) (lf 14564384981) (lf 14564384981)) (node (lf 139654554501334) (lf 1071975468972752984) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 119309428007049) (lf 116559171977292) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466539) (lf 6346436652957855711262) (lf 1466539) (lf 1466539)) (node (lf 6510338137) (lf 1071941932593037320) (lf 6510338137) (lf 6510338137)) (node (lf 3178773) (lf 9002839847275296391180) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79187223900077411688054791) (lf 3359067) (lf 135250937036836) (lf 79187223900077411688054791)) (node (lf 1035920284480454790) (lf 94567664287788) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127557845958852) (lf 9371900844932887904296) (lf 127557845958852) (lf 127557845958852)) (node (lf 13282160193960349040680) (lf 882790749182656534) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 87420906365067) (lf 117660831580246) (lf 9445480653445977653284) (lf 87420906365067)) (node (lf 1062952877763674252) (lf 7895963151853741735960) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704738771093) (lf 8855392014166615818286) (lf 134704738771093) (lf 134704738771093)) (node (lf 925807) (lf 1071947981182058534) (lf 925807) (lf 925807))) (node (node (lf 7822230220957885309060) (lf 107213658619944) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 9371657643955939688476) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 1080980466318344268) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 1108016360619688046) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10478164980977407000588) (lf 14227767363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499757) (lf 8264925058224903012382) (lf 499757) (lf 499757)) (node (lf 942147) (lf 1130494775330652172) (lf 942147) (lf 942147)) (node (lf 3522847) (lf 6125057700878335901710) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 107762072190996) (lf 1597573)) (node (lf 855771350710796430) (lf 711652313672171544) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139650795946142) (lf 1144001175226941470) (lf 139650795946142) (lf 139650795946142)) (node (lf 7852597349) (lf 698140415144149006) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454791) (lf 3309929) (lf 140749837434936) (lf 92918464454791)) (node (lf 7046897705) (lf 1179702) (lf 7046897705) (lf 7046897705)) (node (lf 13624729743) (lf 1144008871808253996) (lf 13624729743) (lf 13624729743)) (node (lf 7315742765) (lf 13153894427) (lf 7315742765) (lf 7315742765))) (node (node (lf 79724123619464) (lf 1080971123154092056) (lf 7969822193439333613606) (lf 79724123619464)) (node (lf 3154485289) (lf 9371729699350954491928) (lf 3154485289) (lf 3154485289)) (node (lf 103366625961301253300994070) (lf 117659824472116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 891820488761327684) (lf 16443662547) (lf 16443662547))) (node (node (lf 7895918115861830975622) (lf 107214061273134) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 9371729701549977747484) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820749) (lf 131956428636256) (lf 6241820749) (lf 6241820749)) (node (lf 17249059056) (lf 9002749773083725561864) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 9002983966861419020308) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 85771571265564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565910645915652) (lf 774711499179786280) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 1071941932995690510) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3187075) (lf 127557845188696) (lf 1006739467)) (node (lf 1044936279962468488) (lf 14362476630) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184725470445644) (lf 8855401020266358947884) (lf 184725470445644) (lf 184725470445644)) (node (lf 69826572574767) (lf 16846340214) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190542357) (lf 1008913529384468508) (lf 9002893914660080746552) (lf 46731190542357)) (node (lf 12148170899) (lf 954846689523925016) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 1080981565829988406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134705476960436) (lf 1044943975603830854) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10330428896601853558792) (lf 131952334995510) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499763) (lf 1144000075715411996) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 828747552714588168) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 101164465455116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 9002749780780306956310) (lf 7231862348606289805445)) (node (lf 1368103) (lf 783718703803252776) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 92363272142888) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 1044920335634071572) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 107212853870620) (lf 135255903092846) (lf 86321394720901)) (node (lf 7315234853) (lf 6641539518842936737816) (lf 7315234853) (lf 7315234853)) (node (lf 64327403610133) (lf 954858784151830574) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773452463) (lf 828753601303609382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190661) (lf 963877533244899358) (lf 9445840970003470270552) (lf 99516071190661)) (node (lf 101716973740197) (lf 9371909843336049639448) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384921) (lf 1080980466318344256) (lf 14564384921) (lf 14564384921)) (node (lf 2056427) (lf 1062977065811017832) (lf 2056427) (lf 2056427))) (node (node (lf 7969822186296669536392) (lf 123156241842252) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056363) (lf 92369580261406) (lf 2056363) (lf 2056363)) (node (lf 141302345490649) (lf 1107970729612066824) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277079) (lf 90169483231246) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 108862791794726) (lf 13355786375)) (node (lf 31338833174565) (lf 95667175817262) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557845958792) (lf 8855446054063609479208) (lf 127557845958792) (lf 127557845958792)) (node (lf 16175145191) (lf 1130522263792844822) (lf 16175145191) (lf 16175145191))) (node (node (lf 96216999387271) (lf 131954482741360) (lf 8560118002699601379364) (lf 96216999387271)) (node (lf 3154468903) (lf 6420241640352802766872) (lf 3154468903) (lf 3154468903)) (node (lf 134704470204565) (lf 8855446057362144362542) (lf 134704470204565) (lf 134704470204565)) (node (lf 925805) (lf 1107976778201088038) (lf 925805) (lf 925805))) (node (node (lf 47832447000599) (lf 1144006675268616232) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 756690503600504860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810587) (lf 1144031961552699468) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 81372987424776) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 121506572181645) (lf 1080981565829988419) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 810734798640676894) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 1130511268005314572) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 7969732108252646506510) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 9445471634152094990350) (lf 286725)) (node (lf 8117414155484147122316) (lf 15033720928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 954849988058726430) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1044920335097200652) (lf 1892547) (lf 1892547))) (node (node (lf 13355901063) (lf 3490145) (lf 134151559610406) (lf 13355901063)) (node (lf 7046766631) (lf 1144009972528431150) (lf 7046766631) (lf 7046766631)) (node (lf 1663115) (lf 783720897457799212) (lf 1663115) (lf 1663115)) (node (lf 15638241449) (lf 1130534358420930582) (lf 15638241449) (lf 15638241449))) (node (node (lf 96217938911371) (lf 139648916652158) (lf 7969885242734605287460) (lf 96217938911371)) (node (lf 7449468943) (lf 8855211858086892765208) (lf 7449468943) (lf 7449468943)) (node (lf 9003002017000365523092) (lf 98960341909556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 1130512370469748792) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84023517546408279848181778) (lf 107213927055404) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 65424767508519) (lf 774704901438930972) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 8855401042256591503444) (lf 1728715) (lf 1728715)) (node (lf 8658083953) (lf 91268592222216) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 1204363) (lf 3350935) (lf 130851816718356) (lf 1204363)) (node (lf 303139) (lf 83572547829784) (lf 303139) (lf 303139)) (node (lf 581699) (lf 116558836432926) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1130494775464869902) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454789) (lf 3162479) (lf 130855037943876) (lf 92918464454789)) (node (lf 128104447402149) (lf 131951059927104) (lf 128104447402149) (lf 128104447402149)) (node (lf 130856783528134) (lf 1080958476085624876) (lf 130856783528134) (lf 130856783528134)) (node (lf 7315497005) (lf 16845946950) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422740499) (lf 734173611149213724) (lf 7305793449980110340134) (lf 3422740499)) (node (lf 7583834159) (lf 98966247473176) (lf 7583834159) (lf 7583834159)) (node (lf 119311441748119) (lf 139650057355316) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 1130531062973005892) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1080971124630487086) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 954848888547098652) (lf 35737953542169) (lf 35737953542169)) (node (lf 761885) (lf 1130480481410842632) (lf 761885) (lf 761885)) (node (lf 3162371) (lf 7231952413996934955016) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 101165136543766) (lf 4630814725)) (node (lf 125905692598437) (lf 756691608480841758) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 94569274638376) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 9932333076) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3441021) (lf 140751984918616) (lf 11476787339)) (node (lf 11611234443) (lf 5829873772398985314328) (lf 11611234443) (lf 11611234443)) (node (lf 16309199059) (lf 131952938975276) (lf 16309199059) (lf 16309199059)) (node (lf 16175194347) (lf 882795697320525860) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980732527781374738436) (lf 1144003926019784732) (lf 9445777902016500924472) (lf 83418980732527781374738436)) (node (lf 31339638579237) (lf 1143997876692058136) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348761) (lf 1144037459110920246) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386390102) (lf 1130534361642156102) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 119307280507029) (lf 139646432993334) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548459) (lf 8855401011470265925660) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 1130512367248523272) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 129751768203276) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 107763145932836) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 954855489643642920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143175) (lf 963862685005905960) (lf 15638143175) (lf 15638143175)) (node (lf 16577781959) (lf 1130538756333289492) (lf 16577781959) (lf 16577781959))) (node (node (lf 774698310208405636) (lf 95668451541038) (lf 6789149506826970382372) (lf 774698310208405636)) (node (lf 130303739125925) (lf 8855148807692109463576) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771155) (lf 954858784151928878) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856946281) (lf 1130512369261789222) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136348821) (lf 10603749406) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 9372026936926361485336) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905638552) (lf 14362001472) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1711431637323710524) (lf 1130538761970434152) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 253979) (lf 622659) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8855211861385427648542) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668572) (lf 698139315498287116) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473693) (lf 118756785979406) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548871) (lf 3162419) (lf 9002839848374808018958) (lf 548871)) (node (lf 10551816850382935736334) (lf 16107044931) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341879) (lf 1144001175226859550) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1071941932861472780) (lf 1925283) (lf 1925283))) (node (node (lf 9740061028098481635332) (lf 3195235) (lf 108863999754296) (lf 9740061028098481635332)) (node (lf 3825541157) (lf 954862086713409588) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 8264952087519248678956) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 11006148635) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 810737553325326360) (lf 9445705833427346587684) (lf 10671480967)) (node (lf 105015105872015) (lf 783709901670432792) (lf 105015105872015) (lf 105015105872015)) (node (lf 65427317923927) (lf 963869282075672628) (lf 65427317923927) (lf 65427317923927)) (node (lf 1153054011731837160) (lf 1130531062167699512) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118207768879251) (lf 11543085091) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 94568469331996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1663131) (lf 123159530176596) (lf 1663131) (lf 1663131)) (node (lf 70927023743041) (lf 127552476479496) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597587) (lf 3506497) (lf 7305649324896429572116) (lf 1597587)) (node (lf 1351843) (lf 1008889889079164952) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 9371909846634584522782) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1130511268139532302) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520453) (lf 3309935) (lf 118760544075846) (lf 11342520453)) (node (lf 101716168319113) (lf 131951059927116) (lf 101716168319113) (lf 101716168319113)) (node (lf 130856783495310) (lf 1080958476085723180) (lf 130856783495310) (lf 130856783495310)) (node (lf 131957302051044) (lf 16846225512) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12013723795) (lf 810733698323603484) (lf 8707908129171172032550) (lf 12013723795)) (node (lf 7583834153) (lf 954846689523843096) (lf 7583834153) (lf 7583834153)) (node (lf 135804250415255) (lf 131948912050230) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706483601589) (lf 1130534361507938372) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759301641) (lf 107214463926324) (lf 31337759301641) (lf 31337759301641)) (node (lf 101716973658265) (lf 963856087936139292) (lf 101716973658265) (lf 101716973658265)) (node (lf 123160135106716) (lf 698140414741495816) (lf 123160135106716) (lf 123160135106716)) (node (lf 3227907) (lf 9445777875628221857800) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 129752439291926) (lf 13221568645)) (node (lf 99517413499013) (lf 86871082713118) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558381068294) (lf 8264925063722461151272) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7449927751) (lf 747682760227078164) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932939) (lf 3359103) (lf 135255500439656) (lf 42333143932939)) (node (lf 15771984011) (lf 8264843990133075312664) (lf 15771984011) (lf 15771984011)) (node (lf 16309182611) (lf 95661807026222) (lf 16309182611) (lf 16309182611)) (node (lf 132507192058031) (lf 1044925283906158628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235091) (lf 89620801306654) (lf 8560262136579375169606) (lf 117108257235091)) (node (lf 64324987412517) (lf 10201169944) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549291054346977304) (lf 116553870311488) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 139654554599654) (lf 1130538759688732742) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 101715094446217) (lf 548928) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 123155772080156) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 1130531058946473992) (lf 1826975) (lf 1826975)) (node (lf 3244301) (lf 140746884644876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 129753378816036) (lf 2617434119)) (node (lf 783718705347707014) (lf 1144006673993547816) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564237449) (lf 1080956277062467624) (lf 14564237449) (lf 14564237449)) (node (lf 1908841) (lf 747682760361295894) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 9664299075) (lf 8781397866791225835556) (lf 1171471)) (node (lf 846771849111306380) (lf 6641584554839210524696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510599237781) (lf 11677564974) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584211049) (lf 1130531060959739942) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822230220957885309074) (lf 878296496611885096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 711654507326717980) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 1144037459110920256) (lf 680011) (lf 680011)) (node (lf 14093889002893308837950) (lf 1130537662727225452) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1269899) (lf 1080980469741125716) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 783713200876404766) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 10403020812) (lf 827459) (lf 827459)) (node (lf 3408159) (lf 134149948997646) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 82473304375316) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 17046683715) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 1008893184392560670) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 1107970729880502284) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1188972293469052934) (lf 3211625) (lf 130854232637496) (lf 1188972293469052934)) (node (lf 57728185999397) (lf 9664200758) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315496973) (lf 963864884029079596) (lf 7315496973) (lf 7315496973)) (node (lf 9224444023324234301610) (lf 16845684774) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 89620398735384) (lf 9003074047650059616292) (lf 79724190736521)) (node (lf 1071952929991475342) (lf 8264925054926368129048) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426781003799) (lf 12080218164) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753663525096) (lf 1130537659237564472) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118208171532435) (lf 95668450803758) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 131955757547606) (lf 6510321741) (lf 6510321741)) (node (lf 8657838145) (lf 135249057988616) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 9002893894868871446548) (lf 1409359877)) (node (lf 1351717) (lf 756690508969213980) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115702338) (lf 139648580960286) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443613413) (lf 1044920335231418382) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342651529) (lf 3162487) (lf 134153707094086) (lf 11342651529)) (node (lf 828755251310133384) (lf 14228258900) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 22549364812) (lf 8855392013067104190508) (lf 22549364812) (lf 22549364812)) (node (lf 130307833233580) (lf 16846274670) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 15944596496403) (lf 954870333855924252) (lf 7305793459875714990136) (lf 15944596496403)) (node (lf 1466419) (lf 10200989720) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 14227767350) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706416484532) (lf 1130538759554515012) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 48929945329673) (lf 10939269174) (lf 48929945329673) (lf 48929945329673)) (node (lf 101716906541208) (lf 1008892084881031196) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510338079) (lf 738675560167014408) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 82472767504396) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 140747555733526) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 10604380190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1892551) (lf 810740296198815784) (lf 1892551) (lf 1892551)) (node (lf 6912794663) (lf 1130511268542185492) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3506559) (lf 135255768875116) (lf 86321394720907)) (node (lf 7315234859) (lf 6198817661073102192664) (lf 7315234859) (lf 7315234859)) (node (lf 64327135158293) (lf 1080959575597170734) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114718443) (lf 1098968479434702884) (lf 17114718443) (lf 17114718443))) (node (node (lf 86321931657349) (lf 86866519416862) (lf 9003074066341757288518) (lf 86321931657349)) (node (lf 64325255864341) (lf 8265105198911463276568) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441764505) (lf 622656) (lf 119311441764505) (lf 119311441764505)) (node (lf 1144050111280365782) (lf 1130534362850115672) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 828746454143238280) (lf 116553870311491) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 6420223629252828135454) (lf 1466523) (lf 1466523)) (node (lf 8657838175) (lf 1130534357481406472) (lf 8657838175) (lf 8657838175)) (node (lf 3195157) (lf 9003074034455920082956) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 140748495257636) (lf 9597689991)) (node (lf 1035923583015338118) (lf 1080958478233501740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760544960648) (lf 8855401018067335692328) (lf 118760544960648) (lf 118760544960648)) (node (lf 1621353597059760168) (lf 1130511268676403222) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 96216999387275) (lf 123156242235488) (lf 7231952429390097743908) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 8855193843688383250456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007206597) (lf 116559910174766) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584194665) (lf 1130534359494672422) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237015) (lf 954870334661230632) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 6346436651858344083484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 14227767372) (lf 1810643) (lf 1810643)) (node (lf 141304358953151) (lf 1130538762373087342) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10478164998020038606868) (lf 14228676692) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499741) (lf 8855220868584682405918) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 828747552983023628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 6789140487533087719438) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 108861583835156) (lf 1138823)) (node (lf 999886538786652302) (lf 756688309945958424) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592313) (lf 954849988058906654) (lf 4362592313) (lf 4362592313)) (node (lf 7047258181) (lf 1130485979371716622) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907719) (lf 3342697) (lf 108864805060676) (lf 9731907719)) (node (lf 7046766601) (lf 139647641436214) (lf 7046766601) (lf 7046766601)) (node (lf 16040681615) (lf 94563100786732) (lf 16040681615) (lf 16040681615)) (node (lf 7584194637) (lf 13154607172) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731948684) (lf 10939990040) (lf 8560118003799113007142) (lf 9731948684)) (node (lf 4362461229) (lf 810731499434704920) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038939215151126) (lf 9371909858729212428340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 1130512371275055172) (lf 16443662515) (lf 16443662515))) (node (node (lf 963857191877664914) (lf 1008901984982138926) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 35737953558569) (lf 8264952078723155656732) (lf 35737953558569) (lf 35737953558569)) (node (lf 761941) (lf 9372026976508780085344) (lf 761941) (lf 761941)) (node (lf 17249059040) (lf 9445471630853560107016) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 9003074038853966594068) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 954848892573876252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369674949) (lf 774711499985092648) (lf 15369674949) (lf 15369674949)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 3219847) (lf 129756868477016) (lf 5033287691)) (node (lf 1044936279962452104) (lf 15033565280) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1728595) (lf 117659287601196) (lf 1728595) (lf 1728595)) (node (lf 13503584177088541573222) (lf 17181139072) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801155093) (lf 1080971123422527516) (lf 7969885253729721565240) (lf 46732801155093)) (node (lf 16308936883) (lf 963853888912883736) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 14362001462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1130531063107223622) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 1335350) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516147) (lf 7896161312436369653788) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 1130504670667014152) (lf 15101321431) (lf 15101321431)) (node (lf 3358983) (lf 107761535320076) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1105927) (lf 3490133) (lf 9076626829067826954262) (lf 1105927)) (node (lf 30239724216359) (lf 810740301567524904) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 11274731560) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 1130531059751780372) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 89620802043934) (lf 140753461313646) (lf 95117487743109)) (node (lf 7315234829) (lf 711652307632373784) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 963865983540789294) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911023) (lf 1130504672680280102) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235077) (lf 1008895937332641822) (lf 8781713156148537688168) (lf 117108257235077)) (node (lf 134702591025331) (lf 8855446045267516456984) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272277) (lf 14227767360) (lf 15101272277) (lf 15101272277)) (node (lf 8658002029) (lf 1130533264412213352) (lf 8658002029) (lf 8658002029))) (node (node (lf 972878684850667656) (lf 123158389325900) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056347) (lf 6420241643651337650206) (lf 2056347) (lf 2056347)) (node (lf 141302345474265) (lf 1130538755527983112) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424537) (lf 91268994875406) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 118758396592166) (lf 10134610055)) (node (lf 22542605918217) (lf 95667175915566) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557845942408) (lf 123156577386536) (lf 127557845942408) (lf 127557845942408)) (node (lf 132506789404841) (lf 1044920335768289302) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956871) (lf 1179683) (lf 9002839860469435924516) (lf 9731956871)) (node (lf 3154468879) (lf 774702702415675416) (lf 3154468879) (lf 3154468879)) (node (lf 9003002018649834406084) (lf 123156980039726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8657969257) (lf 1130538757541249062) (lf 8657969257) (lf 8657969257))) (node (node (lf 30238650327059) (lf 783720904101576748) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 7822176177757792567324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 1080987063388209228) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 8559955857719852957704) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846763051944411276) (lf 1080981571400237142) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103915929829532) (lf 810734799445983262) (lf 103915929829532) (lf 103915929829532)) (node (lf 1876163) (lf 891797947766325260) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 8560027918612425900046) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 8560036925811680657422) (lf 548869)) (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1008893184392478750) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 1130531059214909452) (lf 1892515) (lf 1892515))) (node (node (lf 13356032135) (lf 3514795) (lf 135251071254566) (lf 13356032135)) (node (lf 31338833174537) (lf 98965710618676) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 7895990184446622285868) (lf 15772246155) (lf 15772246155)) (node (lf 16175145129) (lf 1098963531296833558) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671480971) (lf 734172511369134104) (lf 8560181053094384680996) (lf 10671480971)) (node (lf 61026049810447) (lf 94568200896536) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834291348) (lf 1008905279020384308) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419363561) (lf 972878684984377400) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84023517546404981246148614) (lf 954857689941966892) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 774704902915325980) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 117661971955796) (lf 2056403) (lf 2056403)) (node (lf 8658083937) (lf 101164197019656) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1335435) (lf 3375425) (lf 134150351650836) (lf 1335435)) (node (lf 319523) (lf 83572547911704) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8265105202209998159902) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 828747553117241358) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907717) (lf 3211631) (lf 134153572876356) (lf 9731907717)) (node (lf 101716168335497) (lf 1179712) (lf 101716168335497) (lf 101716168335497)) (node (lf 122059348295822) (lf 11543248940) (lf 122059348295822) (lf 122059348295822)) (node (lf 110016382146554406048989228) (lf 14496235547) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 878288799225069596) (lf 8560181054193896308774) (lf 10134659219)) (node (lf 4362444841) (lf 9371756720948718764056) (lf 4362444841) (lf 4362444841)) (node (lf 122610110881991) (lf 5100798006) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852679253) (lf 1062957274601717828) (lf 7852679253) (lf 7852679253))) (node (node (lf 13745439023113) (lf 11678277678) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638497305) (lf 10469425180) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305045) (lf 1130481580922486792) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 7969822176946659196936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 107762206408726) (lf 9463472261)) (node (lf 99517145063557) (lf 774706006990356510) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687883271) (lf 783718697763455016) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274567) (lf 10403086356) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3473789) (lf 129757942218856) (lf 13624270987)) (node (lf 15772000427) (lf 6420169582758764707864) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 139649520484396) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 891802896575283236) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83418980840614172431630340) (lf 1144000075715338268) (lf 9002902928456405270596) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 963853888912982040) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287332377) (lf 16107044918) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310421719) (lf 1098987171132375110) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101715094462601) (lf 123156241842240) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548443) (lf 117658213859356) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 972862740790706184) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 130851279847436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 108862657576996) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 963862688898400296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564253833) (lf 1008898681950699560) (lf 14564253833) (lf 14564253833)) (node (lf 16577781927) (lf 1153006726691160084) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523466) (lf 10939924534) (lf 7305658340891777351716) (lf 774704907479523466)) (node (lf 130303739125901) (lf 86871619387416) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530389) (lf 963865983540887598) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584211053) (lf 972868789379727398) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136283269) (lf 13087522846) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859493557) (lf 139648178307096) (lf 134702859493557) (lf 134702859493557)) (node (lf 778333) (lf 1144031961552699456) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 1153059508886437992) (lf 2089087) (lf 2089087))) (node (node (lf 1286299) (lf 1597516) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 94568603549726) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668568) (lf 1130484879725854732) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490077) (lf 127552879132686) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3195187) (lf 8707908115977032499214) (lf 548883)) (node (lf 10551960965571011592206) (lf 16107724912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 86866519392286) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1130534357749841932) (lf 1990851) (lf 1990851))) (node (node (lf 1188963496369373188) (lf 3228003) (lf 118759604551736) (lf 1188963496369373188)) (node (lf 2751766537) (lf 1080962876280012852) (lf 2751766537) (lf 2751766537)) (node (lf 59928551710733) (lf 98967589650476) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 11007123492) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 83566507876376) (lf 8781695104366632828964) (lf 11745222791)) (node (lf 131403384938639) (lf 783709902341521432) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 1008905279020466228) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124990184) (lf 1130533261190987832) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87421443301511) (lf 11544059948) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855654) (lf 783712100693688348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956932425629850) (lf 131955623329876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023611969) (lf 129751499767816) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 8560027921910960783380) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1080947483117223960) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 123155906297886) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 891797947900542990) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001391241) (lf 3482023) (lf 127556637229126) (lf 92919001391241)) (node (lf 128105521160357) (lf 1179724) (lf 128105521160357) (lf 128105521160357)) (node (lf 1071978770662473870) (lf 11543347244) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1080994218402152620) (lf 15838961772) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 9445777892120896274470) (lf 14161207443)) (node (lf 1369155862459154472) (lf 963853888912801816) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 135804116164807) (lf 524342) (lf 135804116164807) (lf 135804116164807)) (node (lf 134705544077493) (lf 1098986071620747332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48929945346057) (lf 954862087988478004) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716906541208) (lf 1008892084880932892) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 1130485978969063432) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 9003074032256896827400) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 130851950936086) (lf 10000375941)) (node (lf 125906229502117) (lf 86871082795038) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 8855220874082240544808) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 1130494775867523092) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932933) (lf 3383707) (lf 140753058660456) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 8855139800492854706200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929188018558074372242) (lf 954858784151748654) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114734831) (lf 1062939682415673380) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516339626131) (lf 86865915412510) (lf 8707836089169320017990) (lf 99516339626131)) (node (lf 64324987412501) (lf 7896161310237346398232) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054346960920) (lf 117653516156992) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 139654554599638) (lf 1130531064315183192) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 119307280490633) (lf 1597504) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564827) (lf 131951865233436) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 1062934733338279944) (lf 17114587295) (lf 17114587295)) (node (lf 3162383) (lf 7231952416195958210572) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 130852890460196) (lf 4764917767)) (node (lf 1035923583082487970) (lf 783720902826508332) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15637979273) (lf 11274911784) (lf 15637979273) (lf 15637979273)) (node (lf 1621357445551800420) (lf 1130494776001740822) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1215997189164187654) (lf 13087408204) (lf 9002758795676143108132) (lf 1215997189164187654)) (node (lf 1062952877763674276) (lf 756688303906160664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771141) (lf 1144009971320061998) (lf 134704738771141) (lf 134704738771141)) (node (lf 8657969263) (lf 1062940781927301158) (lf 8657969263) (lf 8657969263))) (node (node (lf 7822230218758660702340) (lf 783718705078321192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 8855148809891132719132) (lf 103915996881045) (lf 103915996881045)) (node (lf 679963) (lf 16107044928) (lf 679963) (lf 679963)) (node (lf 14093889002892771967038) (lf 1099009161364930670) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1286173) (lf 1080980471888609364) (lf 1286173) (lf 1286173)) (node (lf 499765) (lf 783713201681711134) (lf 499765) (lf 499765)) (node (lf 876647) (lf 738675560435449868) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 135249460641806) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 90169885884436) (lf 1204357)) (node (lf 105014031999119) (lf 17047249022) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325167) (lf 1080950779504230430) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1130538755796418572) (lf 1876069) (lf 1876069))) (node (node (lf 1188972293469052932) (lf 3228009) (lf 134152767569976) (lf 1188972293469052932)) (node (lf 57727112224777) (lf 9664299062) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 1080958476085542956) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 12349300792) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 954852741401444376) (lf 9003083054849314373668) (lf 79724123619464)) (node (lf 1071961176664260750) (lf 8855220865286147522584) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 116560312827956) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 1107986671322202139) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 95668450885678) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 8855220867485170778140) (lf 35737953558581) (lf 35737953558581)) (node (lf 794717) (lf 9372026971011221946454) (lf 794717) (lf 794717)) (node (lf 70926084087873) (lf 140746616209416) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 7969885233938512265236) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 810733704497758236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868503918561476612) (lf 6420241649148895789096) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676933) (lf 1130531059349127182) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 135253218738246) (lf 6198790635083801870468)) (node (lf 1044936279962468516) (lf 1144030863249358932) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 22549495884) (lf 116559775957036) (lf 22549495884) (lf 22549495884)) (node (lf 131957302001836) (lf 16375513115) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 29139004465171) (lf 963856087936163868) (lf 7969876246530466807864) (lf 29139004465171)) (node (lf 3691421747) (lf 1143997876691976216) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1144030862041055286) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 1153029267149291588) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846101) (lf 13086752822) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416516248) (lf 1080949679992700956) (lf 12416516248) (lf 12416516248)) (node (lf 8523604055) (lf 747682759421771784) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 90169349013516) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 7305649325995941199894) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 1144001176435408926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630343) (lf 7822230227550390878248) (lf 1630343) (lf 1630343)) (node (lf 16040927463) (lf 891797948303196180) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3539327) (lf 140753327095916) (lf 95117487743115)) (node (lf 4094009381) (lf 6346391613663047041048) (lf 4094009381) (lf 4094009381)) (node (lf 64327403610181) (lf 11677384750) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773485231) (lf 1107975678689460260) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339658901) (lf 954852741804097566) (lf 9003074076237361938520) (lf 99516339658901)) (node (lf 64324987297813) (lf 8855401009271242670104) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272279) (lf 963886874261880896) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 1153040262265569368) (lf 2089211) (lf 2089211))) (node (node (lf 972861642219094152) (lf 116561319460940) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056371) (lf 756691602441043998) (lf 2056371) (lf 2056371)) (node (lf 8657838169) (lf 1098963530357309448) (lf 8657838169) (lf 8657838169)) (node (lf 3277077) (lf 6051198666989325418510) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 101166210285606) (lf 10134560903)) (node (lf 1384489) (lf 11543904300) (lf 1384489) (lf 1384489)) (node (lf 127556637982856) (lf 117659019165736) (lf 127556637982856) (lf 127556637982856)) (node (lf 1621357445551800360) (lf 891797948437413910) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 9731956875) (lf 123158389719136) (lf 7305739405685070168100) (lf 9731956875)) (node (lf 1062952877763625100) (lf 92369177608216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510330671253) (lf 117659421818926) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584194665) (lf 1098969578946330662) (lf 7584194665) (lf 7584194665))) (node (node (lf 30238650343447) (lf 11275624488) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 6641584557038233780252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 1144030862041055308) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 6124958618387998687240) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10478164998020038606860) (lf 1144030864524427348) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 95668115193886) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1130504670935449612) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 7231862345302922264590) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 118757188632596) (lf 1204359)) (node (lf 999903581552459926) (lf 774702708455473176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575993) (lf 1080950779504328734) (lf 8657575993) (lf 8657575993)) (node (lf 7047258149) (lf 10403037198) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778631) (lf 3195245) (lf 118760409858116) (lf 10268778631)) (node (lf 57728185999369) (lf 9664299072) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040845511) (lf 954857684640202796) (lf 16040845511) (lf 16040845511)) (node (lf 7584194605) (lf 16845930564) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731948680) (lf 10201096216) (lf 8707691956389057855526) (lf 9731948680)) (node (lf 7583686701) (lf 810731500105793560) (lf 7583686701) (lf 7583686701)) (node (lf 103367511432038939215052822) (lf 123157382692916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880275) (lf 972885282054144068) (lf 16577880275) (lf 16577880275))) (node (node (lf 963853893275631750) (lf 1080959575597105187) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953558553) (lf 98966515908636) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 139653010145376) (lf 6241820701) (lf 6241820701)) (node (lf 141304291786976) (lf 7231871349203642138632) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 9003083046053221351444) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1080949682140479516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14295801989) (lf 7895981175048344272936) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 1107970730014720014) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3375485) (lf 130856380121176) (lf 9597722763)) (node (lf 1400875) (lf 16107307120) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 9371909854331165917228) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143666995246) (lf 17181925504) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46731190509573) (lf 10940022812) (lf 8707755016679445807160) (lf 46731190509573)) (node (lf 16308920467) (lf 1008889885857677336) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 1144031961552699446) (lf 1777753) (lf 1777753)) (node (lf 69826975260759) (lf 1062958374113345606) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10330573028832560988168) (lf 548918) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11584834534455200006170) (lf 8855392004271011168284) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843423) (lf 882790748243132424) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 108861046964236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 9002983967960930648086) (lf 1006706695)) (node (lf 56628003266567) (lf 92368640852008) (lf 56628003266567) (lf 56628003266567)) (node (lf 14564253893) (lf 1144006672784998440) (lf 14564253893) (lf 14564253893)) (node (lf 16577847527) (lf 1130533258775068692) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 92369916657704) (lf 135256305746036) (lf 95118293082253)) (node (lf 59926403915789) (lf 711652308303462424) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762089264516544363790356) (lf 1008901980485582894) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718383) (lf 882796796832153638) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136316053) (lf 1080953531370700830) (lf 9003074085033454960744) (lf 117110136316053)) (node (lf 99517816152213) (lf 123155503644696) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493337) (lf 1144030862041055296) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711438234930479196) (lf 1071984265065775208) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 972878684850651272) (lf 131952334995532) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227824150015983770) (lf 774706001621647390) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 1153006725885853704) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 101164599672846) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 127554489745446) (lf 11208351879)) (node (lf 57727112241189) (lf 954858788178526254) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 131952670539816) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1130531059885998102) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938927759) (lf 1335440) (lf 9445561718239270469668) (lf 96217938927759)) (node (lf 7449468971) (lf 774702703086764056) (lf 7449468971) (lf 7449468971)) (node (lf 8117540287063797563540) (lf 9371954891426951331886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 925801) (lf 1153059504457252902) (lf 925801) (lf 925801))) (node (node (lf 47830836371475) (lf 878297596391964716) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 92369446043676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 15033172044) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 82472499068936) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990878240020267148) (lf 14362632278) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 8855247890182446678046) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1130512367516958732) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 8781388847497343172622) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p36785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113a96ec4190b9e087a96dc89b0ce914ee29d8802a5b321f440052d78cbe1dcc93592d58c121b82969c67525a3489444952cf86060992966c6af2597182439852c98846189c26b843a8a772094424844c8a7314e42be853aa58f1c6431d8614a58b136421d52c388a6159295ac38b25694b063288517089d1f1e43e87c6a57f011c08a9276a433089490c52bd8e620cf435b52b5844e4ad295dc227070a0a2413392370ced1ffe3ff87d1916e1f4295cc0170026066295bc01303354ad6324806d04cd0dfe45587da86f70dfc1e1837aa56707942d984130eda45e410852b18b8a114c29952af8b4e16f42f051cb810e472a956c1910b9214da955c1590b561402954c5bf0bc94a9e2e586cf0ef1474e20b91d28343068480c81b5211d06860d981b9203d06760d0801f03394a961d1929ca5474a8c952906b05264242952c297053e418a951cf8d1f0e0a547c152a1a1c241d41ab902aa53f08b4028825287330e9c1cc83a316514a7659283a91a214a6e94d901f211e06a4825529ba53640640d89014a53706dc0d59044a533049c0b4473b8e522f0239ac5a70aba178235bc73b0bf61cd2359c6b70bf21aca94bc8c7100b22bc4025295895a12940638112a527191c33a52918c7e0962947c4eb0b1d4a3638c8732a5171c6431d873284430f1c1e085c304414a26083802ea50f04b41be83b284eb105413a4adb95be2b6c1cb8adca50b18440175283824e066a940c5f90dc149fe2c084a6913b209444e47a78f4e224a93ec12702dd49ee34686b4a4f302fc0895277817e03923a9c7570f391d3e3a786030ea546860f491a10b1d49a60a89268a4eb08bc3338274a4e715cc93752718b7e1784937c577094917a621585a70885179e2f485730bcd49b61c888d3103722e440d526b8cbe1dcc3a652698b5645aa933c6cf0f39499617782f7058a038a8eac41523a9080e0f38202a4c7170c2f05261817e038a92fc1ed03ce038a92ec4c50e4522ce45e88b2a4b708c4162802ea46701949195259870a099a92bc7bf0f4f1e9c41f844ca4ab008430a52538caa1136212844ca4a3160c253524f884a01c4227524d878e0f64176524b845e198c30a524984ce491e41787be8a4b04bc29284cea48b16fc253524380ea4852920c0910fef1fdc91fc8bd0f8148f644b880b916e202a91dc6732473099491bc82f1125215643e8854900f22ec4035235a44a213a919c425089a48c6048922f907e22ec3df522d918a216e45c885aa45718543ac871f0b1d48a62e887a29183195c34447b591821ed444085d8a44f0f9c2104439884610e2224c4250891489645d883ea447488c83f827920d5488e148828520c108ee112823aa44301d403d84a6945728ac51281831435486e3ac921aa43f108c30e8438a43b16fc2f0521b8e36163a90cc3510c3e010411e52178c3a19d290ac2c3018a044a909c12702d503ae2e784190efd039e073801501d548460f2840b02ee0842907c3f30d4a1d8a906c885110e20b210fc1e9043d36766ce8d6d0f0a35a26cec7930f1236720b9c1e30bb2136c0fa416d82da005c0b947ab845a012c31e836b055a095a3d4c0110f561ea2905c76f2413233443f47dd91721f72903c4170f01481611782a904e5480e37686430ced480630f823aa3ff19741394309818a0c2408951fd8c5e1a228e2c66523e100360068001238947ee45d8892a3f3049c0cf47818eae1e0240ec8ab103947de215822d00b200ba8fac63708851f5645e87d4914b22ec4524e3b9c7a38ec2c7483b90fa20ea436c86d23e722f43fb51f18e321d428f7c343076547b609387fb80aa0dcc0b747b38f661fea064c1ed0191471630e8675237610ea437c8ab10dd1fae8e287eaa3d700940d151dda3ba1faa8f4c75704ea198c3338780a3cf199c13951e5845e09d28f1c127033145c62d49170a3c3044418b51df87f608028eec8cf10fd476e0b18151005d05760a6815d005d476608891d785860c5a100c5ab040147562e681e9022208828e9c7570b961b7c3bf51d1845e19a413a47cd906e22dc3e647d791561f5a450c8b71141473e38c8730a39b22f441a51cb8cd209ca430c8cf10c147263f08880a38f45fc44051c5919e22fa433c88710cd1ede3db8864a38720ec43e87f8a38320d445e886c9027204c45c87e2a37f0b0c8d1477b8eae1dea8dec00d0002187421c8675237720d445e8894a373204c45c88c4a36f0b0c18951b58bee1d328d9c7b9119146c60658697235146be32f874ca3330fc48cc51ad919a22fa8d5c23104660f7a8d4c2c305e546262009188a34f464421051a590521f8646187e0a34709041fb82eca34304bc10f519f885e10c42c7519d897e14728cdc1330e4a14028ccc5a50d3e1d8a8cbc2c307ee0f7a8cac1e30b4a07d28c9c133037946468bf8828a31f0fe48c6c15722d5462e10181ff07f205ba8c4c3370721461e2d28760905f22ec3fe47bb8f7620ba445c7a7111617d28c2c127005d460e0f48220a303130c280517f918623028bec82722f7233c3f5517991aa1fc644387f0919b233c466517781960bca8bac3f705dd45ce46688cf104d45c61fd82028f731ee43f3516f94ee0344557420183ce0564100516d8c1218040f4821f03221d428b5c1e7040145a60f1859907ce07d28b3c1e50b6a10141085165816a077a8b1c4830949) (ReplayFast.packedGroup 6 0x441c14290e6a71746ec9c25237a46e4e129c4d3850c3a010c44a91cd08754e1e03483010c9209929c2c61d0ce54e0e32386ff089a48d425c47ff80d20c0413287ff01e14dde37f86f3221d4d5e249921ea05b44140db902ca6a73f6c833906125cb01ac97252c1a5824dea99ec57d0b0a129a98ec485005d4c2614d9106a603035401752e5a6f6195418092c0a5b3170c8c152c78b5207fa960c8491006099295dc29b050243aa943d21d0b7e4dc2924c66304e148ee2d392a8a473081c0ce52018b9a10648c140118fae00428fdd21d0b7e47ea8f4c127250d05ce2cc8172a317199c3a6518981064dda467c6492575230e1439248917b079c8c548bb8c9248ea41fc619107d22de3249238915f19249ab489183d24d4a447c07125b1221e11791e8910b017c99e487d8dd24c2243dc06325c921e621592c690eb01c49804873884a4b02438c07126390896112920083eb078c0fa420d83ca0832109c1e5042508e61128238847f089411f4237844a08da11ec225047907de0f181f683f3078c0fc41f183c607c20f9c1e303e510d62118434886f108c21b4831872e462210ac1e5042908460f28210841f07941074269844e09a2130c22704c10996113826484c7089c1314451884a11423f9c8310fe51fa641887e8901f221c407485d910e2212412c88710b91f2641287c8890321f424047b190fa1ec2429c87d10e1211e43e8846909b22bc426480d918620323dec8c30f792086467882080e7233c0394817919e205a425c8b710a50ce645e83388f9722f43e547af91761eba3d2c8bb0f4917d644885f49047223c2fa457190f615c2410c8730ae1203e43c8570901b21d42b84481909612021dfc823077d1ef641083be8673203c19c47af901a0ce2039c7bd00e500463d780108f5b1eb400847a58f4a00423d8c7b100214b3631a92cca7031824357531183ce4c4297fc06b25fd4dfe2d49262a6fb154495752e780e24b9a13ac22f04e94a461169290a4bb1d6492e452588621492953c757254d4dee0389252a4330a5490c51f5885647d2184c07f061145c60f39170826307ac09847238eb21c8a167c231059d1de63ab87788efb1d5c3be477f8eae1dfa138c22f04e109be117826e83fb079c0fe41ff83ce07fa102c1e704090966116825884af08b412b4255845a0952136c22f04d9110e21584428d2b1d6c34a434184660d02267c431099d094e1168252843b07a410e422383d2088a10dc1e90435461e1fa9186a6f3020c8f353338b964cca902c083240903ae3ab80eaa3a3021c8e85377845e067407f826ca6eb062c017537381e600ba8e2c2a723950bde29891c484cf1924113935504cd0bc617883c505ed4dc62bb84aaa6df1b4c387536d8dca19ba9b2c571077e4d9443c536b817603ba962c043258948ee142923aa6d319149aa92b4a6cf15cc8fdc577094d113e323844f23f64a4a3f3c7e7077e4d964438822a6c70a9c03c8273845e198c1395361868605ba9afc079054e479a401c82510054cc63b9874e907f0a6c998444f884a20fc2278509033d4c6e2ba931aa4730a141139203060648e29a2c65f268948ee11383030dda48ea9aed2370ce54d6e34691628f4f191c3d353598086485c8dd92c4a6af0a2404b9355a46e19d29a9c22f04ea086a9a8c5850a794d3e117866704dd479e11791e690b3230c42c52c5884618749624877884a21da9a6c66723e14d2e095858ea51f13dc947443b884610ea9a4c61b0ce94d1e1138266a4af191c92b53458ee61d2a9a1c08324e94d0631a91cea67f191c22652cf806a06d404948b9821200ba43bc511089d219611392ce8a3314642b88865117221da99ec64925c9030e061858ea677187432186ed0ce54be638c863b25f14ce68dd9292a66f1a34356489d8f9222743395335913a1f22999c6df240d4cc637b8672a65f048c0d58186913f491c04644e789ce163a250c4a10b1d12b645e889e895312a42bf84ac8f9f22ec3e748a9916e22a2984c2dd0c46125c98447fd8ffa0cba996c0b901dd22ae3cc85c10bc9207e467881f077d1f6e3ed88ab0f894cae09181ab09b2010c0a3532987ee0df2972c22705064b92993c5bf0bbd4c9638c874aa5b3144496c53238c5a1a3438186b0a64317ac226531f8f922094424844b884a112a96cc425050e195496c931d87064b9a435c83f117621ac2a552e180e24b8497351cb845e472a8ffc22f23fd141e02480b68a07140c2ba8506a61701c4985531b8ae614ca970d2e110054c66317870711814c5e32c91f0a5b34b642275315889a4c4e07787d110854c462d581fea5ef196434448358b0a15fc2994807906a22f403892f68ffb201c3fe453b8caa01c429d530f94d602c457b530d8b0a14ca985d2df25b2025a971d2e30125025e1138096a6131a2c353530786da05b2982c5090e9d4c0e3028607005d4c06212838b25824b9c96cd2d9108d4bfe326844ca5fb17ac919488d917a22342fa52fb845e09ca45ac8bb11694be627d836d0e6d4bde4209252a4b3089c03180978ca6496204ac0950002025a97ac423007210ea979c1c323f14bc632a9232a5df040c08f52ed8fc21fb2975c4a3023d48fe91f8834a5d300e496452e7844e195413352058cba4812924c227035a0e0c9248094a5cb0c0413252e38f924b86412884924a54b7e21286510a1e)) (q (ReplayFast.packedGroup 6 0x4f2637f8672a78f10e48dd8672a78b00f416c823aa787010c9e0c35104794efe2848450a77b01b41c19346a76718f412b5239a47222529d4c32f247b48f433b53a78ae614da8d4c3f723514e960c68130a7370ac49c8c07923fd4e363198254a71747cc44a8672a6e7226c33b53698afa17829b0c0710caa21929afc4d908754d4e9dd8672a67318ac11d9331a38610ea997c63f04ad4cae1e682f2a64318fc12a531790ee1444435531380ee071c05b53098b8a14ca91cd1f3047948de022861f0ce622548f9823b22230b4495f510f808a10ec11e84d126c144263249236a20f41048e851058c920a2c132481990320e42881c65500e20c0c9604e8d80863a3287bc669020609c2878cabb157a150455a50eb8c3a4ce49ab50e9861e198c8f25059824e4dcc9415057861e4922820c11103393f6e9c5935689db1334390813089cf13b4273487780de21da05ec0bd1fb540be01f8493200940b62ec880d1101401625b8851109e47349129320a00701ac97f83052625400614d86769ff3151455d4ff5859618521bfc57d0b0a12aa05ec37f00d602f47fa8ff926be41a4839847108da19448359065089a187491288931fff1bfc3374ffd8b0616342534ff99fea0dfc035906320d211c4236906b20ca0a6c9694ff789f6110a7fac37f088a02f403c853f1fea3fdc7fc843323fe11ca7fccff520ca11bc8354ff7855641aa7fac37f00d6191c2268843244a212c4498ff5017a4d7c323850b088a1bfc25c85d720da41cc83a850f1b2a1c142544ff580d6191c226922511261bfc33b829b20c528ae30086ac913309dc422c6ff0ced0dfe1bf889920cd030606082ce86ff0dfc422906686ff419c05e837f08c619a48e58079054e02cc13b86ff20ca418c33b8895239a4b1480b91f9112241040d88a2a86ff02f403c8669016a0dfc13847cd891220321bfc0b10dfe0dfc3698abe86ff02d43e6806706fd2266233906890df4d5c2498fd6908b11a483547cda0ce118c83790652082190c30e81c1202e4b148dd866e86ff02ac0588079045e419c21684630cd241bc83282710c86187417c866f112a224c8e687cf26ae4b140778fb7202e02e4017814901c509a6140887081e34eec9c240bd9fb641841bf80bd0f9a11c4237906520d201ac9bd884910061954180826910861f4407880ef000621048e692c920820e2c7fa47cd86fe4b94142906a81e348e407846798c4602ec01f82dd01a61f3421c454b96c615146ca437fa0c222641bf454989fa05ba1bfd2230cf241aa103c6570c5a1c0c34440bda0c202f49bd884510de081c0e981c7039a0dfc237906920ca4104288854b202d0dfe0e9844506fe3ff2103c0bd088a4ea49a940bda0c202f4238846703a64c247fb40bd840e3fe444c8ffd017a4e347fb40bd817a15227fed1091ff70a1433c4ff9834a3fe42349391261d3fe687281a5261d3fde33c91069feb41cc98b90709fe7124490f4fd9a43e3f5e9d084b68a9713640d5854a9d1b136421b4ab38c5a1a2253fc4b1157d2266234906690734d9c99347d78fc245a21bfc1c7039a0dfa2a7c61b0cdd0dfe0d280690a7e419c80b939b20824dec422837f10de4cbc2a6838b0bae41cc83a93310951142e30c86f50cdd05161b684fc817b071c0e6906b00d2089c0d284230a16032c8208e8d202e010c96284d9024620cc41c87a50fae21bc05e81448a1741047db850b202d152623190648a17010c05d84930a91051699581450a9e152c1f6859903ee174c28588210fbd1526211812309b21e944198436840f09dc05980b50142081c23884690d0e11bc33f82b30a92439c8748abf14622aec38085430a1e12a49b3933d21e62ad487893b309f9152644c8ff51ff63fe42a48fd9036214445ac45499ff64c2c8018ff71ff6067c3a881270e3215247eb4899a5ca28c487b9105205a06c48fc90568a93140c26c81b716a5081e2a482068fff169c27f420784ee3ff487592e5220e119c884830100d202d4059889920b21ffc3278653221e444499891130e02175c25c884f0f9e20bc0788261040e05dc51547ff84ee1ffc5188179157522668758ffd06020adc05080b50166119c231910922062264320864f0ca6443c88892f3266247c481791130a0613643808ab30da629fa44ccffd21d609dc91c87fe8a934e9413b85492782019c33c93a721cd152613b846708c64ef47f98ffb1fee01b432488b70c3a485c7ff936904ce2264330900310de47c49989001200a135c2eb854f02f6152291bd3870dfe48da9d2c2b704ee4efc9d293c19fe63fe437f93bb0ced4e9633c90e70dfe01ac32393a4a77f028413b846708c64efc7ec8ff31ff63fdc324935925e63f5a9dfc277277b418433cd3870dfe20bc33c53bb91264ee6912937aa5a7191c226861d25a54ede2e79182a76b054c0985357807e4d5a9d9c71926894ec6313843aa75f0c0413247ad8f5a03ba9d6c6d309514eae2bf85e4a7530a0483153a78c8e1bfc9d2c44d25a219da95dc33b026143ee32c9324a1cb4aec87d828521c91eb63e887aca74715fc2f053a1909620da9cfc7f30ae119e644986778cf217ac33b539d8b8608729cdd06720d2144482053998b9e088a764cec71d92163a9cbc5cd04394e562498438a6434c8421c539380ee067a9c8d0e7050243da9c7c017033d4c2698490f6a71b) (q (ReplayFast.packedGroup 6 0x5424215802f0c22181c306896b13161b4ca7b80b30225278625181eb03da07a411691f7005e54244b989e10da61a1c08980b308ed5466059868708ed545e12a822d0bfa00ba4c2c4050841260e0f581ed130626140175515aa1a11bca89d51304f20a3c6db55139d820a0c6da550daa1a0a441428ec0aa1b3b3413c8eeaa5b70f1c1ec82f32a1607ac0f68e091dde4b6c017822d1d9e0b6413c896b2a1a3c9ca878f3f0caa38241168ecf05b225ac01e88e1246602cc6e7550f88c6118415c550d878e0f64179822d1d9e382416c849313054b6e1e383d905e6542c704842b1e4e4b6ca868ecea5b73bbc2168f3f0caa10ac793803f0bfa095413b92db1eb60ac49198dcea5b709dc777842d1e7e01c432a842b1e4e187496d884708994b6e32a92daaa1707ac0f6822f005e10ac21685fd2a1638247938f3f007e543c767825504ee0a8c1528dcf1eb654463239232aa1f10ac793950d85b2124c4c2550788563c9c31582d9007e10b479f896d0556541c6e748e391c610b479f8291044a25b43fc80b30f8e373c0328090aa17541421582db130a542624a84911bf1541e032941aaa0b17f4216842b2a0a0b7424a8984aa0b07ac0f38df91bfa37bc311825504ee0a8415182a51bea368c702803900ca1bdc3238673112a226c8e687c70876024c26881a5036605ac6f255039c1a382430c83c707b20bcc0f583cf03da37c4189830312fe0b6c6f7822d005e10b46fe950180e222ea4bfc1eb03da25fc4be802ea9ff0b6c6f754fd82f2083aa7dc0d103ed53e60af83ad03b553de34382b9045a00bc1258614a9eb18dc31a84fca9e71e542cb91a70ec553c640d882a8d231d6c348858ea9df08c41178310a9db16ac06380bf0b1e0f2410154eb8b32512aa74c195032e00baa73c4c30aa613faa72c2c9062d538e2d885b31acd53862e481910439537e2e48191043d15fe2c2857f0a6d537610991dda3ba1762a6dc55529714d462e29351095d536626185c508a6154c95885350e7a05d495954d78b6616d460d54d581fa117425454d38bee1804a68c6b50e1d533e06580ed0239026e04d811ea99b148c25354cba57a0dd2a64c5cb0ef9531e0ab837aa98b15cc2bb9496a98702bc090456d8ada122426f43198dbe0c5618c83cd062953060ac9310a9430fe4a5054bf82061b4c18b479f8dbe1e7aa5ec79929771b44a5954b982b213faa5bc783255152d63198258a967105c3bf54b18b52463aa57d417023d52b63948358a957132c09854a980fe09b2a53d1cb0951524ea4988c4a94b104c2dd876ea947121406454a182ae07f2a4fc63904a95176099945ca5ab180c96a549d8b421d8aa4dc5a9243950de04191e287770eec1c6434b869607e2412c5a9255120562d39436902314fc2f3456f86b2204440a881f104a15bc270520f8b42483aa4cc7292371525e3698103095552562e08780a927216c2705481890a5202a48c6ab0d521852a47c4070ed952361f787290ec11476a19851ca917090419d8374a8d30fec06f81fd0292055404c80af24b651a2a44c6cf0e21520e06e9482a90f0b0c08186df082e0c5aa42c7830bcd1aee35d876ea907035c017548181ee0322a3fc241056951f62f385e10b821e6aa3dc7990bcd46e61f791b90ec151e640d87ee84df09bc8e886d9095151de331826ea8eb1b4420b831328e701fc18b546b87f651aaa38c8cd0edd51be3698312a8db131c098485f8fd2217aa35c5a9286151a606f81fd05e60bb40aa94678c72095aa32c3f50b4a1a5c3b1546382ae0de2a30c24106ed517e2618534a8bb1c941bc545b81be07f2a2cc5592439515e2d3855f2439515622e81930a7150ae2fd942aa8a70bec1c7543b882a50eaa28c4130eda513e8bc8212a89b1d0c6ca544b827207d28dcd1b906b151261be944787a60bbaa22c16522d5510ea198770a883203c46a543f8e861db21a6c34d05c150de2de9436a87b0fac2cd80d1028207e2a1dc0ff25b150e62d385e2a86f15442f154358cba09baa19c86711a950c606f8202a85f0bb416386aca85b18d4399942b8c121ab2279c4f30d6d094e02a8252a85316a4101522f80c61954049922f08a14f1631593c4a84f18cca12c04b04a9508e02f808ca84306cc9e187f70129461603e9184a83f049c8fb541d8caa0992a0dd241278950663e38094a82f01fc8745415806e49049fb54138c92187c9e45411913619caa07c05102414ec626e93b0a0af01fc82b540d8c9219d2a05c08508a6067aa04c17d0f51501e01a935ea80b014412a540386a208daa00c8010f8e02429ffc28f0c520d5c04693fd8fee08f29edc05527b5443e315910e8757107c1d553fb81064bea1b7c05506de094c1fd9298a7f3015431e837304ad14662d884bf0a314fde30f93c4a7eb18fc02c8442a7e702449b9c7c726e54fc632380370c3e149a9f7c693059d4fb630f86430dda4e2c9e253eb80664fa602f8090913b0a848e54527913a0242291c5270a46163a9f3c7c725b54f96315935ea7c718ac11d82d124ed4f8616c832ea3ff0a948ff44a189361282432c64f10c94f7e25b93dd90961f0a9edc2af0c664f5e1b482568d870d4c9eb46c18d8217bc36153d98c5610e29ebc62904794e563159394a7ab19340199232a7a7491c13253d1810647fa9e7c66904e14f363268065006611349e5d22f011d) (ReplayFast.packedGroup 6 0x37e425c84b7023610ec2c984890a322ae211ace332a6a38cc471863924064cdc0f681eb1c6647dc336847d1b6238cc37f81ed03d608b4216802f00aa47dc11a9203053a238c0f3886f1ca63caca9886430ce6186c7978f270f8247348748b4b27ee048453453f78c72091c12186b10c12158439b4b4b95ea2d2c567824301a22c12874c1a5034e4fda793c033012a3bbc0d28e83aa4639ca719cdb102e23c9c8748e8f1d0638ca901cdb1053a05c4471952d0066480ca9a951121d30a742c685830af61624764941527da018c02f8f431dc643a471755379e364d3476255358cda07ac0f693eba3ee11da901cdb111c605c4a96866d03d607b49018e331d9647dc23e4e33853a50549f6805f1ea6128c719520391c605c46d8952d1d063a3c4718db102e254b49f586e31d0610b414e81eb03da08b48fb802f00aa21bc7958e532a62480aa99c6090d6954c60198895113647343e380951dde06949fbd52327ed54be44a91cd26ad4fae371829d26e64faa9fbc1eb03da39ac8fb93571ce54fae019809527d602440d280612a4654ba741c29d27ee50549f687f900be01843e38095034a548c741952f8946386aa96c6e3053a38044c993f11bde00dca9587c711361b8c14e8676aa57025404881a500c254aa9f8c29d132610b40f581ed045a18e48fb802f1bf200c402a8de527e2025477781a52a57548c6f453f18f821f1c8e6889b27624cec9c28e111c1a1914324868d1c2a37c438c924a932707ac0f68dfd27e2191c03291f71bf200e44c993849e4f00cc79353f19bde37f49a6c06527e14c1e04880651d454a662c685830949400e05d90029fff128c08d4e8780d64c5271fc29127ed2696294934c82e307ac0f68171134a368c6df91f71b6a0a449fb91f3112a07b40f591f71b6a0a4442249a59d3a0a740f581e703da47dc4d28def0c3e00dc4228895113647cc3e3823d012a0d0c0d281af036a37a46f280572531269671f81ed03d647dc14e8dd703d607a404a81a5035e269271fc29d27ee47cca964dc3853a385476b941527da019402f8f731e96128c71f417182e20a746e18dd78f8e226c4224dc382e20a746e18dd7239a54b26ebc29d0072187421992c508764b242688e97012a02440d28dd700c6079c77b93071c99375e0488065012a06bc0d281eb03da08bc6eb82a11d0e395c02d952a9d0f079c0f48e869baf079c0f48095012206940d780651bae3a1ea1b816d06da3a1a6ebd1cb1cad19d60f581e700aa05aa0b8cdc30c3a368c6dd803f02e209dc14882851b6a36dc33a92c5259236a49fc8dd68ceb479c6ed8645239a22547ff417182e2190432286491bb636dc8f391e505420be46da82d90dfe4ea20b8c03f0c3a07ac0f3867526b222546d491cd23e610ec96493c509a2375c6da836d00aa05c26e1c61d03d6079c14d8dc30cea4d6444a889b239a47cc3e395291b4636a401f93c508764b246da84d11bae01541b981709b870a6c6e1952d912a21126e1c6490c8e0a6c0f581ed239a47cc96286ff0cee226c3e395291b46370c6db8da9278a08bc6da80552a5710b4017552983720252a93c68d249505160f581e70af616240b5814502d14f2e9e58872aa4707ac0f4852b033554863228674aa370f641e392cd0d6e542612682eca50b07ac0f6860f2509541603282932a09541e14395058372024aa81c5df0bae2812981c1eb03da4c0aa7fc5d71afd53de2c685830cae196c25252db8c021ad27ebc4d918d53da63c48d249e7f124c5394f27853a5442471c8e31d5d3bbe03081a70119238e1e383d905e6238c79f8db11dde013474e82dd1e4d3bbe6d1804d00964b6c7774f5b9fae10e279fcded05ba022c1e383d905e612540908a729e4f125c6574eefaa1232ba767c4391c1348fc0484679892e19e2451c8a3107610e2404d1f31011373e95c8e7293c307ac0f481a5034e26960cc8e6a933716d4a6e4993a66a02424c1c305065d24ae32e827091c70f1c1ec82f303d60f3c0f689e111c608b411a91f72a2e00bc4c1892b05ba54147068df12a060c4c37483031c0a1a1c4d2492b885a0f640f383cf1c123da47938f3f13260c4c77783031336034449549938c9a00fc13b82a3054a373c7ad806501221bb499a938493073abc1e383d905e607b40f588e3130608b4017823513c20f3ca82831329ee53fa471c9e1078e0f6417981eb079e07b496d88e3062608bc4c9802e91c74b6c4c181eb03da25fca7f94f71ed23b3c181803d1dde08bc017860511c609c47ad82772a0d542e21684aea9ff25fc0f581ed1c1238341818df1045e00bc2159508a5b74b6ca7f8e08a5b70b6416e8ece9c7738ec18283011de538ee2c685830af6162471183031c7527861e383d905e607ac1e781ed2a164b6c4f083112a36548411691f7005e10b4a918df11bc24b946fe552385ba549c4bf5521879e0f1c1ec82f32a16278418892db03d607b4a9182dd2a4225fc017842b2a4f260c24b95259dbe0c0471555239be237846f7830105b625faa90d2db05ba0f1c1ec82f325b62784a85951b12d616342c184a71306543ca84551baa16546aa8fc42d094d545e0f581ed2a2d547613b951c93c34b6c1e383d905e6542c4f0951b84ee546ca8ecdf104f20a146f7938d1c0927864f0951b85ba53de24a898293c307ac0f681e90df627846f782db1306)))) (q (q (ReplayFast.packedGroup 6 0x545a4b6c22f1e3225b40f581ed0a3225cc216802f0062012461b82d909263b349bb8fd8986f37bc7028e0d1bca0a4437f8643271213642338e0092ff1634046858308d212924b6cea91bf10026249800892531c24344483b9d1e0a3474b40f1811a0f641e383cf1b960bb44b680f106264a6441d84692a1920ee41d8edb1bd920ee61b897e81e320ec078892892e716342c1857b0b1237f416c8ec892db20ec07889291d260c0c759492989463a8a41dc3c707b2372c176808d11c625cc4948e3b264654344cc82d91b7e38fc3fc883b12da4d5ca92496d809a25b478c4dbf9c6a0c0477549999d820c04710492992e60f3c1ec8311078e372c17681e71b7e25f449480d1133130de53780a5186d3c660f581ed085601340174dbf92e60f6407883c71b960bb404688e30b1a07ac0f3858303da36fc0178f272a1a399e99184aa92e70f6407883c71b960bb404688e30b1a07ac2c181ed1bfa37c46f08def085a09e42558973005e01346fc9323221238124b9c3cf07b20c446f88de10602047447240f192e611141e383d91b960bb404688e301e24a64733950d03ce3c64793c0ad014e28d453180d114b13c66a8681eb03da00bc74782d912db25b405988e09db70b647474e6791c60f1c1ec8dcb05da4c8a078cdf11bde09e40784e19a776504a078c1eb0b0615ec0f680f11bf218dc026802f08da18348818e010d62383438295031c3103c632a91031c1a4c8c70286ff01e125ce1e383d91b960bb4471842b003617f430586b10dc625cc6fc8df12a3a19548818e0d264603c470249739cce182c1e383d91b960bb447185fd0d6202341e7946f12e53aa616c8ec492e710ac222858d0b0607b40f48113094a4c8ca868e9d092602cc4b94e678b1a11149284dcb811a37b40f681eb045a012c01791f71d3a15ec2c4849311de02cc4b98e93050a0a047558e9708e24f6c27f8ea91c8e13644eb4dbf885a3a8a6dbc3d9079e07b40f4811309460c4a4b6c1eb03da25ac4b6802e8a33111494c417185064bc2046c8e302e2023428c8da98c5a4a643e5c68d01a71c0c3564009807e12dc817885100121f2c0694da38206046a630c27718c1268e79589a31c5531862c68583040e12924d1d0571dbd264e32e86888a3338146e58f3b03d607b428c93eb1d9914660328033051e4bf4a0d408d82e202347554243a1d2264a046c24311c60f641e3862d011a1a343818207054a3ffa046c2430f5211840f681eb085a090c117802f11c6160c2bd84651b46023437187090d0e177c9e782f90a3237d47008e190532107c2eb8c668a33146414c89a31e3e3d5c249841f18c1268e14c81b9012a1f043e189a3239a202c198841f1e6e3b6424980551d1a399a28cc57b0b06177c7808f191e0e124ca7f408d9b4611942bd846103da07ac2168243045e00bc01888e30b1202346fa8df91c020a64a9487c1239a4b24708951b285a059c27f408d9b46119423081ed03d610b4121822f005e19a447185191e563c0437982991b520a9404690f714d136a61ec83c71b6d1466471862d07b20f1c2498da91ea614643798c6d054a0bb476582d9195936a624980311b021bcc78882992a521f048e693951d1a3b4c02a8e609b4711844718da31ba636fc37984931b5236026dbc2ed0d6536a66dd87091bbe107c6aa47a98552472a121cf271db6368c3d488e30c5a10b40f5857b0b1207b46db868d0e06480c11691f7005e36fc02a86b1092636a423282431b8e13fc7eb520391c61ea46db87030d1a18b41ec83c71fff0bb43584db79e4e3b6c6db87a907b20f3c1898dd306061bcc2308da31b7e124c625868719d53c9e76d8db71b461ea447183d903d60f3c2bd858903da09dc14095131b7647dc9ed84651b7e36a427f8dc70926136410383131ba60c0c6724edb8f5207ac2bd858903da3c9c14182992a2637c476d91f727b6119476f84ff1c9a3b9c24984d902422aaa793c7a911c618b421683d903d60f1c0f68fff1be2018c7938b4b01221efc41788652406383298acec50de64f8244fc063113e21927ffc7a911c618b421683d903d60f1c0f68f271ffe480e34687030d620bb4116802f0486081a7ffc033085a07ac0f68fff045a00bc02a920300c602443e087bf239a20bc4328f2b1cc2124c74684651ea5480e7ff81ed03d610b4116802f00aa3bcc76f8e4d0de6124c9ef8095036a11947734fff80663ffc76f8ec1278a43a68e193949fff00cc03180910f821efc8f9882f10ca3b4c9e28f2a9e4f11843d4c17107b207ac1e381ed1c0a372c77582831e4e3d7c3d48f2323ee0bb476682b905b23ffc52c47a99e4e3d7c03182830066124c04887c10f7e473441784390bd621ec3d44f2780c60a0c785c0331c6750044324dc385323c2a5a5c033007237e2540ca81169629c418f8aa496970c741928a74950329bc540832b14f52ae6326923293471f0c40587c123e60b644c9832f1e561bc479b499f851e0a647614993851e4f123d4c4a31c69146613b8688846b02ec98a4137854a1a22046c0551ca600cc79583d903ce0f3c18b8e2b0176017c18289a3189e2e5c4cf8247199204dc09c87a90f8202320f0cf5326763c7a0b8d2031b620a740b888e303c208d470086ff13264fc42228def0c3e00dca9587c10f861f1c8e6884b113619cc32186451c1a370c294845f0946) (ReplayFast.packedGroup 6 0x79c0f680e905a21cdc11287f90f8e024443ac0631d251cde75781ed03ce03a417582d1085a480c05e8ec10dfe018c0a380911da61efc41788850e6d1f46187842d095e02f475781e703da0004018803724061bfc07482d105d63b040a387d11ff61cde2518874861f12bc0458eaf25320c3c0188039006e00d40f381ed01d20bac7628e4b0c6e110c278847a861f0c3c05e87370f824c1a39bc0bd1d5e16340f385830af616240f691f301d20b441758225133e3b22187ceaf0d1a1cdc0288013017a0b4406e830f23e60894747430f861e210499f8ea2861f07b40f4806500c6017c7718e2f061e044a39bc051009e014c05e81e90e6e1f04048809500ca01840d292b91ced1cde05e8eaf23e61cdc72995371d8a1b8c30f823d0d620d5c31a8f2e8e6f47cc8e680bd1d5e187421d84d1133e395c76393b1047a3d1c1a1813d0c6a025439b86b10f8e1c64371889b1e9619149c24b4f85a203a23e8c1e703da1f44769487583ce07b471087d185d603a2257c0bd011a12bc3e8807f169e21d46f88ee327aa3bca43ac0bd011a1f4403f8b4f095e36b403e805d0c9236d45a58033006a37f46f488751c1a3794a8088c30c3637d497c8e109b6b023402e80bd01221efc4179105060602f432492331e8536b6046805d1c0a3bac7858f5e969f02343e8807f095e2d3c79d8e051dd631860198170969f02f46308eaf0d1a2d3c3239233169618dc3564b4f817a12bc046805d0dfe2d3a43acde91be221d470a4c6198c200cc6f64c61817a023402e84af0fa201fc3718b4f133e05c47754b4f9e7637f401993f2933f191c05e923292db195443d47d1895e3ff23b4ceeb1de64cec76f44af88ae023205eceaf04ee02f4630896d169e20ec046808704ee02f46308b4f107602344b6807f18c216342c184af0d1a02f413b83d50b1225b4331876927f60a741478f3b1c6a39f476680650c7220ec0468e050046004c01980bb2496095c1b4836b1cb61c8c0d3934f05f203bc3e887c3011d1da614e8dc2817b267c32c8dad04ee18b43b4883b011a017405e8db10b060f3c2c4820725ee24a474b86e30efe1d3c22d853508d60a0c6f88ee3205e3b7a6d6c2770ed220ec103808d010a16342c1807d095d267ea7b899f07aa16243b4827710760234009938d0c5a095c01180bd045a1a2435486150e461cb49fa845708e9267e13b858d0b06081c6d6483b80a220ea3b4c0bd04ee16342c183cf2a2619744cf8db5051a36ec90289291bbe081c6e98e970efe1da46d6c46509491da66ed8dad0b06162429b87691b8d267e05e951304ee0a3c4cf865d12523b649028e6b0b060f3c2c482071d2e3b4c3bf8ed72532119429b87691d9524a631689289d2f0f641e7934f1b9751cc8f347698a261da46cc4c61817a36c25a7ce8f052e3aaa4b9c1c1016d20ee31c82eb04a902f65a78e9300f202f413b808d12e620ea5a7c0bd05023a5a05ec277017a2d3c63080ab26064bea630cc6108d2372a630cc611b953c6608a808c969f09dc03a807900f6372c2c1858d169d02f613b858d0b0602f4910807500f201ec03b8e6d050a3c62910c0bd03d607a40cc8e6892e70bac4b94f199cfa2d3e10384ae817b02f40a2c013008e0232078c1eb03da03c205ed2211e3249440ba82770b06162405b808d022a4bf4a86846908e214d40a28b4f04f202f297ec58d03d6160c0f6822f12fd3c6692892211e3208bca8a52218b1a160c910525184ee16342c1863904aa0bac92852f18b1a160c928d22101192d3e2c4857b09fe160c0ba85351dce3b8c76f8e4d0a2213640d58b4e841748fc96742098412082c9b2524185060c040d683832846491c130520383d607b41178087005d470e15491e6a1d318ac022924104753ffe07684a69fb30a7c0d680949faf196c3444f5784fa024279fc30114f93c9e2dd82129e474e8421c4f1b8c320a2c3394edbaa5e19ba754c5a507ea1d8a71dd17d084137e604393ce9bdf45bc5204dcb9d560a14749496d85060a7477548e38b1a160c25547fda66a20fa0a3c3030ffa2192008c011028d12362468820846b06bc288922e81e317f42ff802e811b0234078822f1e3207ac0f68ded046a09dc15582a312da238c7918ecd186f124c01f82d90c56268e11d91c30871238e2c685830af6162437f88e326ae3f6c41e86470f6638fc76448e39e363b1432388099c7e187c9c542359bde30dc07888090cc609c417c8ded0d7202341178f1904b6238c78d89a30c8e01ac11a48e383da07ac078822f11c600bc40490571bda124c08e88ee91c730dc37f88e301e202341178f191012081c6f683d9078e012c176886f1b9537be61b88e301e202341178f191012081c6f683d903d60f1c0f6842d005e012c1768dcb26ae20f43d98e3f1d1d372e02581e71c763c9a61bc8e301e202341178f191012081c82b8ded07b207ac1e381ed1e46124c7fe842d005e012c1768ecd05b232ba4bfd51f005d202604680f1101216342c184a5045e07ac0f6896d885a02b40174809811a03c4117858d03d6160c0f688090096372a404c08d01e225fc4b6822f1e320f641e383cf05da37bc0249299279e0be418b8c371012040c79f48099e463b147958e3b262a202471f4c37986e37e271dcf2305223b126f7c58d03d6160c0f68dcb805e36fe21684a492db0b444b689738096)) (q (ReplayFast.packedGroup 6 0x109c2404e1b87e2386a6fec5bb1bf937b62068dec93470fd44d14e61808a4f6272dc0712839395e2ce948c9ca7010c9d84e4d838650da725c3fb2861390e2d594449c6b0a149c3487380de21ca717c6e90c9a0c1434586be9bd317346f442598c72096241ec63b107938ae21692029c4f01649904e238562509a710c0592521387e209917b119a16ec6fe82110e7a05d429b4e1b8b4653ea2f1c5c30abe178a70ac5a308424694a7d4e11a2d6080c05f91da9c1b058c1024e058b7622fc8bd88cd0426380618294a49bfb104c3b64df587ea16943f0917f03ea51748c34df18b3a04ec1fa81f49bdb16dca1f43878b7645ec4668211070e1db26f4c4150222088a6f2c78f0b6617626f0cddb0c2a1d6419e91969bbf037ca504ddb84d61b348db4dd38f46474a6e7c17722cd371e2d885990bb1370e7018e010b1d36ee1fc8200802302ec01d80109b6f16e40bc82109b6b03b41094dad8b9a04048c14da98bb248243b64b4f8a8246725a5c5cf08321df2533c6cf01d527861e983c304820bba4d2c3f7288e0dda4d1c5a503ed267e03f9274933312ac93c8081094925fe34b87108ef7105c368877a92df090415e48eb88324e6212cc05105d60962471c063220921d68e691f3221d20f602b8ff6903b18649b647c5808a18ac21d45df80ee049c0e0819e8b07160c14e8283200d160e7bb82851ef10d5e0f581ed06ad099e294874e84cb473490f41e1a6ba09920a2c38304cd02f603e81a28143187445d408d83c236c404680a100ea3c62050c08d017a02740a2858d03d6160c0f680b312fe0f3c11794ef12de3a4c1808e1e811b0514050925f011902862ef80bd0b06162403d80790142027c03a80770a6a0f3c1ec831103d2296c50e8a4514ce05e473683011c351ea631587c48bbf177c23385df028a4bc43d4925e87ab01c41ea47c5808a268a3d4c58d0b06045425345df83c236c228cc0450c5608ea1d5c0811b6d07862ef85190756078405e842d2406118422b87a910ea3a74216920303da07ac017822d0f8a00e404887bf105e2194251881c8f8b1f1476f47a9885a0eac90187a900c6017c71147a9879e10b41d5920307b20c440f681eb08ae00bc11692850a3207847578461017a1ea4381883d1c563b7c7628301006e268404884530e021efc79b882f268a4ebc3298f32907b02f41d5842d2406078411687c5007202443df882f0cb6079c0f680e905a243a4229899904ca194c3a88ed68f8b079c0f687c51d811ea63d4881d83ce07b47698f2b0f8b2d3c87447a983ce07b43798b4f028e3b048748ede8a333abc0f0858d0b06023428c80810f5249347334519817a1464046805d1d5e07843168dfd006602443df882f1ffa01fc77188650f963d0a3d4c0bd0756023402e802303c2022c1ec83cf2406021404084610622046c5a580910f8220f43d48df11bd237849208df48f5307a43d48edf1cda388c2118493017623ac5289409152d1ea640e87a91ce61f1470d483d9d5e0abc10388e2903b3c0471387c589263cfa3d4c383248238ac2498a968a331ea428c47b3854a20ea3d4ceaf095e078239bc02324a90eae1d585df9d5e36a40f043d58caa4b021d5c013011a07841d5846500c6196c028804f00a600c400c801300363abc31680bd07aa177c725809121d21efc168882f10ca4c8c73045df80c6014401880bd1d5e02443e087bf239a20bc43285df280e3b2c7a990e905a24c8a2efc0511d5e18ac76984af8c5a1f2a1eac063017a3abc7298ec51e3e12bc967889f27fe1efc7958f2f105e1a3430a87191e66194c43d84a31c550eae0f08013011a0144749846500a600c405e87370f5220f40da80950f821f148e691f3103a0eac78093e51d850eae009808d00a6013c02883c707aa0dd42c4857b09fe00c475783ab1d8a13649d88ed50bbe1c24a1645df8b0615ec2ef8ed9083e175c6ac43ab817a3abc1a887b328061b0c1688f2f110a0eac79b48858e124b3241ecf1f1d963c1c3e8c62b28411ece31593c28ed31da4511813b146d1da60a0813d14311cde009808d009e391a257c1b51e3e06940d38e8286af08b4028802e83c30784755430f80c622ea0f0c30f095e02f43e8873700a6013c02887690dfe0d5c25188850c3a267c99d93851da6398432294211ee63c440f0883d0f921ecc04a823d034a47ba0f0d33b27624b147b789a503c1267e00981e9112a226c8e691f30f8e10ec048809500c206944cf92b91c85267e6d689e0910b07a47628e530c3e3cac321867311361f1c04a8eef034a373a1abc6ff00a60144027842d017a3abc4cf8ec51ca638ac30f805f01221f043e391f3113608f433983570c8a190c7978f33110a3caa4cfc6ff00a2013c216808b017a3abc0f38db5023e039c1688dbb0f821f1c8f9889b044a4cec9c28e4b0c8a4ec44cf4dbb8122017c70f4db583d220f43e48091012a017c03081a52572386a6d6c13d0479267e7698ed71daa221634687190c6a492a3b4c4af0e6e013c00987d1061e02f43b48091012a018c03081a51c9a39b4a9181b51dcd1da6257873700a2013c02980190fa20c3c05e87c7113622144cf87c711361f048e6842d017a3abc76f87691c9a1bfc346866127624e1477b86450c6a3bec38c8614933f02f43e3889b282522167628ec10c3a503239bc30f085a480c3e884af017a) (q (ReplayFast.packedGroup 6 0x564e38c91b50e615626ac484a8a9b717348cf94daab23114c94a558f8fde27763ee81bc93b7276c4ee802ea80b5634a028374ab1b0dd431e8378ab171cf429e54ed8b9a53b2ac4c085033d561e8bd8e9683771fbc3ee81baab0b0adc15e807923c9560e3c18a66ab0301f40cc557f82a60de2abec075016d55ee8c891869cc3124473055798cca1d32aa8c7e92aa155de7a583de8e1718d4317870aaac3161c2bc84feaa5354a4ab08f86aaeb05d40de553b8cae54eaab9d1a5084155ae2cf956aaae349e40099260aa37550c023951aaadf063c9cb48a19142225aab6c59f07ce55ae09d81f4aa9f1b7497d8310a9df53bc6b5435b87ee0d6caa7556988864fd402982ecaa430fdc1269520aacf006c016816aaacb036406455638532558614e828322393e7e1408f9eaabf4a249cb555d87ea4652aadc45509515566a489557a64218528bcc4130b7645e4a524db58b7236d2aaac6df1b964ccaaa9cfa3050a3eb2aa8c8cb0ec9553e17283deaa9b038c176554b843e01f48c1554987ee058407081fcaa8f02dcaa1804903f9551645f88cd1bd9550e02380b6aa834a2410d553f9b7a0a6c6e6553d8e620ddaa9dc6590f0154e690a927905e554de22985c509494bf62e292fcaa6b199c03f8270aa6323446f6552f80ea02dc00a8112aa5b16e42098ded030645e2a95d52b05260a1c830552b9f0a09ec7c15529aa520a241438f8caa5341fc14f8f8489f31cc430a84f9233d549609981daa63b173494482230956063c98e5523a2463e8c14990f2a91b173410f948d23054b5632f92d50e99548602382ec8ee31cf43b8551f849e2692a8ec07925f50e4ea3c8392aa37007407155178b6e1aeaa8ac2c323c13b4e3558ed2a3c310548f0519d8a864672a89c1770721540e36787129e7716ac79d5477a8ee540aa88c5bb242154362d084950ec5542e99e8534aa0f4d3c8e8826d010614e2a81d1d1295212a2a80c401073e1082981c133260553fe2e78419272953f619d812706e953ee1e9837ca9ef0fa43b054f38d9e1e02a77cb5f075231f28f0c6d323c153b61e5833b29b74a248c154b982be0deaa4ec24105e152360c5928885970b2c99052fda5fa14d2a39c4830daa1a52a37c45308e91b6e20b86db0626199c79f5469819607daa31c73d254d1dfe367877ea8c301d403e81d6a8bb072c10f54519e5e235aa25c79d0e25511e22984a8a2f345e4108544582be0ceca10543f84664c52a13c407284d50de0c88de8a86346cc4d151d98dbe4762a16c591231d509e45f88cb070e3cba9bac18f26e9508e02880e4a843062ca365289821a4a22a0ec2410d2e1c944d2477f8b961dfaa0dc46309fd4aae2aa84c3255550562d28762a827103c10948b9821e22e2a04c1eb0676465a9fdc5a507ea4fec0fa410b8ab60772082c10b0209500e126815b06f513b61fc833b029e04c41bc84ed098e1cc29ffc783241d09bea54826ea7f746cc8c353f798fa0e746a153f1849a49829f6d279002649da9f5d491274218529f2c7250ec10bd61fb86ab049e0bd29f0c08304e14f7e0f6858d094a12ac22b8112a7b3150c6c653cf8e620de29e1c14f02c200ba9dbc73106f54ec63438ed6a75f350c1cf8b5ea7431a04387539986f6389c281538989ba4e225f9c403080a2fca9cac88700fe4eda9c5c467094d4e1e06589a2a6ef0f4c1e283d91fe94db65aa818315c54d961e983c506ed0416082802ea6bf052c017535d885e542a8d0c21f2342067a69cd2f907a60f149a24c07966234e40bc8c06a69b0cf4391534586ee0de402a825499571a7c65553378b4216945da51d9882e4762990c4830d294c5619d802ea60f0fdc8cb91ab067a1852981c72506f94bf62c284a4a5f30c4c92f8316a5ef19943a852f18eae481c2c786650e3e14bc3a852cd80a611f2960d16b24aa080a7fad1ab1fea0f7a95cc4050802301a94cc05127194a4603f91e6a4bf01fc97d5255809e0392928c20322d6013c93b524da5e60df2920c2410571488690a92792345482620b91d6a4070cf41ef51ef83060832882c15f06f943de2fd85f70ea13b9e773837ca00f0f7c8d582c70c2936fe2178dbe9ff7093c1784ff79c7648427bcc05308853dde012819e9ee71c7c30a4f6f8b961de27afc69d21ad3d4e03c826c9e9703141674f4786b60f7a7a1c7931b353cfe2e784190f013cee0b282049e6f1b6c30a4e118b563842799c401234d3cbe3dd84209e57461c09987250a053c7e3688f189e371584a5c4f198d0e1c3a788c5b904253c2e20282129e0f09044f083749e0305d40ec4efb87f2390a77bc1830b720842779c3f7048227841be4eef8d3a5272775ce2704aa012c23e4ee787a60bd2771c72711193b7e3528fc48d8b1b1436586149db30fe48b54ed7816a25ba76ac5c509553b4e1fb824f1d9b0b0c17746c78d8e1b3430a4ecb9bbe51a244fc283113d3b2603192409d8f192478d456d83ce53b22b4c5690ad93b161f494f29d87018ca834ec185225052755c2a527a1230e03188c28d77104435d4b4f8b622d3a40ec64310393a8e30d9520848700dc1214e9d8986536a04dc0fb01353a5e2dc94fc9d2716eca284e8f87f2518a741c3ed289539f61fb94609cef0a449f64e73852e4d32736c08721ed00f601e93949cd7010c9af4e6780d24eba3d7c22b0f5d0ce611583388903) (ReplayFast.packedGroup 6 0x209c1f48421072a4f941bc56498a7e54dcb22962b17ba2c1ab23cbe7063a2b645f78beb0d4a0e7c76256458d0e0ae4b21d3f508f959068bf920eac5b2a54b168becac7f291c18e8a48ac73209c414917b22fe58e4a11c5b504253d2e1fc81e70d9e172c3ab91ab0f023d2ca11563d82ae528495f81d69e97040c07e80f71b7e3d2c9e18ed90aee5892acdc3950d2e3b12a11c5cb0d9e0fe43ab81e723561e04acd810f0212508ab1dca47064e291272dc2851cb5508e1fc92c10aee58946df833d0e324f0c1be942303f9566e36785cb0f0213b41fc8f4b0d9e172cb12959b0aee080a7a5c3f903ce18247a59202ac733084b1bd20f17cd58d61ce8c0aac67293c4cd840b152958c65a185471ab958be71d8212ac5b10244cd8a4eac4f10045f55625aa6e4bdc25255ad86362982a7ec3e50842571c2028a4c95472a8ca7dc5411ab9537662d8c6517b216e420594dca8db41f47c5909f217a41a414184910f51502e2ba8130a72b15dc76c4bdd864e0c745754bd5a71e2f4e5ee8bd5063a2f4a5eec321064e2f729c7c5b5080a5372276c4ed24014d061d4839f14bd29be1bc8719279d13b69c7962d14de172c20c86cf1e7e0fe43ab81e7235613b49a08dbf25114d061fc81e70676053ca7e83df05c607f2276c4ed1b7e56b2276d0f709da58949444a6f8b9610643678f3f07f21d5c0f391ab2c4e390c53751e9867651b2537c5cb083247649ca86cf1e7e0fe41db824114de1a1ca0593410e1d29be12083f90eae079c20c91ab0d9e3cfc2e58a6f057254ec38494fb1b7e278438f9289029e1c648f4813094df0fe43ab81e7083246ac3678f3f0b960acc6df870f25124d0419d8a6ea79f56349e7562daa924e3ab15c5450a8e361a537c14f06f9296652c8a6f064e296ab13d627043d58a6518839f153556b6944833b2b5953ee1fc875703ce10648d586cf0b9636fc944814f0d9e1a0c38486150e62120ca7d8694ac4715146b24f77803a3dda9c7d62308321b3c79f94ad0b96480410f954b020e0fe4960938f0a6249cab11d4ad07f2106490081072582172c10f86cf1e7e47540f3819122da0b3c90196230ea1296618e832114b1589e0c8948d2c4b183c3028750ac4719949395621863629c29c7c3f9033e4e3c0a781fcac3f16ac725561d82025382b0dc0af023d30c62038405186152b60809200a503230432b9280a82b0fd43f0917f1346505406594acac3305e4ac78db68d771aec8d68eeeac2f46b43b14c27866e544a603cc27180d53c620594f0ac2b18f43994e9d8b563a72b09c0930fee08eab08c5ab0405580eaf796030c2904b609683de817b581405e5581a0ee0e2c822536dac0a5602613cc2726d9583e070960d82aa07f2b05c3b321354936a7494ed23e24932b04d5c32725581e02580b6ac0b009400f81129ee7467c7b9858eac071cdc0148112ac03128c23955ff816a0ad2afec5c7296504b609683418e420d021c8c33708160e42936c18324d915fe2bf8ed49c1b16ac1fd80e11c1957ee3948d8c837705dc0dd8210abf33eec94f906286b30cdc1ac55f78b8a387aafac3e90ec556160299276871b0bec1c6556fa51255bc017522b8cca48aaa78c7ef103653c26a2c40b08263512a89c2c107d61ef2a78c3370736544a6bec5f70c725612660c0ed095132ae660869d195533066be8cc0871f0cdc20095c729e20e3aaf9c56122c957c631c86ac86b30fb41ac95ccabdf009c0108112a95b1a5c178471d8e3a1cca409c3ed2b9a204ca56551188265442af6c57326e1569620395a4abd7133439155e99e5e1dba79bcf371a8546e63ac833f07bd062601280e2830b1ca42ce813d2371002e0c4800b0309579e229847aabcb0fbc77755e3ab9a46cc72b4f2f87ea3cbaaf0c3a52ae63a0a797c8d111ae0d5479755df845a08bc15b435982820d62aeec04701c5576e20084071a8957663438714abaf1c643a653ef8cb618524eec9dd0fc50d561fa835486170c2c9f7526d881a1d0c9368dec8ed71ae439e876aaba318e4ae855d580a2574e3198256aba3012c12b51958422144c3b643558fc245fc8ca8355230d52b60a094acab9f197492f55cd87da167c0a081f4ab9716940a09498ab9320a4ae3c401084146c61fa85a50fc245fc8d855558586555277bc40b1ded5556aaa86df236d46c64d191b10ec551e602c932e8723060c2dc839128f20842ae2c62f0e650d664098358ab87005c00f80b6aaa316941fa955113454ece02893b2ab7f350c6cf8f378e86364a36bc6d71e6d4e3eadf938f01c9570634382bcab7f007400980e4870f10341c387deab7b16ec2098210ab77104c1c34f2788263c9aadcc67b08aa11daadbc157280a52829d7d3af1ad556d63018688aa2310848be9510ab670a247d14d7d8d4a35f2ad8c6330c5e0deaad7c4532a171714a8555ad829e52aa613c17b02ee309aad5c6b901da0c52a53d4a7062956a630486010ea1569e3338750ab4b51443b7544f846208bc1895297a94a104c2dd944e85c34a5c170426b84d60c52ad1c6010d5d568635c94a49bd337a4acfcf832b3b020c1884389881a16ec6fe83890421480e3ac9202aa9f013c028837a9f07553c18b4f439e8635aa13fcf8d1f0a09fc7c1559b8b962664accc577090a4b029f7c0c527dd502e47584a923d2502aacbc6870e2556566cf87891ad5))))) (q (q (q (ReplayFast.packedGroup 6 0xbd42e584ab090619e41208249257919e636782f5294e172c36782f527ea06ec2e89201095612142cb84a90ece1b8c6fc89b7049a038c632867924f24b0c36781bb0b9612a44db84ab090a093407186790e1e0b941168dbf0b0a1e0c22b8e77005e0f2c1ff814b026205d49f68f478b6a477410846798e1211947f290bd1f8219e484f436386c63d1a97bc1d706d207728d0c15b02964a22773c3f700a6015c7734b53ac562d642a08b529bc3190c3394999a176427c7ed8fc0875753ec6b242f587560fdc8d085cb0d9e36fc0dd8757133212948b1858d090a0bd43ba8de123561d243a39491274234e217ac3f7240e1e04ab88113079a0bd403a956905e61c2423b4de18d9e172c4cc84a50b1a458c1d583f7234236fc3ab877521ee46ac97b8de12aa94bde87b86cf0b961294242859701da1e0c089801300ea110c23b84750d0e4f7a4ccc3ab07ee06ec8d085d10b5a165c07686cf0ece1e0c371808108a6485473b83cf082e266491091d12a721c2497b93df8a7e53f49f652f7987649e685f907d0606229a73bc45307ee1b3c2e5820d011a4f7c34b8f1f2aa90eae0dd91a10ba216b41d586cf0b96481c73b84a5252a161403e853d25ee17ec2fb9278a5ef172c367920722c64bda73bc6cf08a6115493c85fb0c124bda1d5c775037646842e885ad0b2e03b42e586cf1b7e1d5c3c183ab08a61d243a391631a721a04721853f2c66165c9c78a549a731854a2796028757165c07695a921ee1ad438786870cf6497c3a88611067a1c7c38c83ab136e34e497c83b7078a500c1be93eb0a7e39dcb1954038296056c45c53eba7ea388c23a43ab87561282978c33b25e14e569ca84031d894e5653c84011d894c5630a8731045a0dea297c52f09414bc60a58130a3431b3c79f841903d2172c6df81bb0eae174497883f72356468422987490e8e458c9f551a188321d5c0f483f723561b3c79f85ad0b9636fcad490f723424c549ca945d291a473ca01539588321d5c0f483f72356172c3678dbf291a0934055847b08ea1c2402982f0a62b126c91551a1a1ee04342d68565043e46840cf849b002e0cec093844314de11cc23a82b3076d4bc608886cf1e7e10642e5931508a6458c97853718322156c29a52f1843e14b49788e42a62b04443678f3f2b5243dc97bc6b50e1e4bc634389b69cef4e3cb1d48a79f8242fc85d86c11cee229c83491cd27ea4d5c84f52798d9e172c3ab960527be133c2c784a109064a54b0180750d021c3c31b84769c871c3c23986370d69296653e831d14e506ee1fc8e43037526de52c89b6a25729542cb94fc9333172c24d92f1133143c683e908f2176233c861420d8f02480c97b41bb841a172c367935d037612a42558577090a43c493c83f901be08148d18231225549e6367820d037643c425485cb09561214241935d24f244ac2ff92bd8d6a3c6293cc6cf0b9608349ca84aaa4df0fe40f39197a356463698a83dea1e3172c2558577231e0edc2e584ab090a15dc254935d07f22924895820501be43c2895d3c300f6047a878c3f90b960814a0280db07960cec19e8781005e1994a6a87508377172c367820d07f206ec9b8918c9da70c14180908298cb114c61dc5d121e12a8e202964c936f29ecb1095ad187513b61828301225506ee367820d09da06ecb188aa3136d180e30185f70e612a8eaa49627080a172c9ae83f9095612a42bb84851db2053c22b93c324b608b4524959b05dd2926116823318c926de2e586cf136d06ee27685cb0d9e08343718aa305a248242e884ab095215dc96191d11db242fc7f2907d02660c140348147144229e45248a7b05060a0420085b503752a8e2e586cf041a26de1fc959909550836769820d232e0fe436785cb136e58c4551918d08a649ba4dbced3041a465caa4859701da1d5c3c194c71336102ca7e83ff136a26dca0488b89da708348cb84ed03ce1d5c95e853f2c52055ca5094611da649e2b14d2bd041a552436785cb0eae36fcb1484172812513c45c56298a7e0834aa4962900ea020423d84750d02110ab14c4ed041a465c29f954907f24854a9c927924420bb438480b72c854af610691970b2e03b43c1938f298d465eaa483f90d9e172c06f80fd01ee36fc0fe814f2786496c11682ec9da7105caaa91971da6090495e54c789da295295ed2bd075a531ab13cae70a8e3092443c887057153f6a7e899aab6f30ac2a08c24aa7b10142019626a9fb4e3c207840b19994fb65248a4f064229127a5d5ef0cca020490a953924065242106c4ed0d9e172c3c18f4b07960ffc20b820d27d9319630885ff2a7908362cb80ed07f253f40ab94a1231a4afc2bb84a523a258a4adb8bed072a14fcb1e8175041a53eca9b8cdd18ca0c6c650420d97a658e41064bed93362f565ea8bd997b22fb418d8bdeac530eb40ef8465057553f66df80f701fa03b41fc94fd2c6258a49e1822d0c2217fc4b187310b6a0ddc10983952c7345ecb2756298b2e0fe4b2554fd8b2e36fc2e8899b12c64f0c76c8577094a474496190bf20fa591c1818beca7db3d2c3ba841707fe03b427683f90d9e172c3c185d10b2e56649f694a104064db42ba84a523a24b0c29b94fd2186412c4cd907d0716302aa7ed6312c5658e4583962929f958b64cd963f2c59593e413964d87d21082b25d6470b6a084c3f6917b22fe) (ReplayFast.packedGroup 6 0x479c20b91b706260f4c1e2868f05ee4c7435a4d3982be059c05b42cb8d9e105c08785cb0e1e54ec97d84170b961b3c387953b059636fc8db83131c460f4c1e28681079e441469c531d8e5e0df297bc50302a600ba6e5c33d017a4ccc20b86cf25ee0c246e552f7841a02f408780c50d9e1c3c20b91b706261a3c95ec47d087b10f435a42f78c723baa062c4170b961c24a9d92fb0d9e0b2c20b944f0b9654ec6df91b706260f4c1e280c505ee12947a58615079e441639691049e9715dc2c2872f0c6213f217bc5cb0d9e36fc20b953b289e0b2c8db80c506260f141e99333079e057c0eb82f706f90f3e367841706260f141e991b70596513c2e5953b1b7e1a0430a83b70e5a4d12062c633271a389c30a81670e5a140a05ec33d288a57bc2e586cf1b7e083405e8075016e4a54089845502be118c06285030e5e1cb4aac89b6817b1b3c2e58f4b0f020f3c1e683c107960cf40dd9571257a08343ab80bd05da26da05ec70f288a57bc31c8255263a057c97b94612b2202f298ec3b708f6126c6df847d08aa4a3caac872d06f13d2e36792bd0e1e1a5c0468775067a172c6df89b707ee3d2c23d52bd867a1b3c2e592bd00ea11a494a52bd867a06ecab88709288a1b3c2e5931d0f020f041e682f3271a4af2a22c0150026044a98ec709067a08340dd95350cb255c436785cb257a4c7497b815f00fa512494a531daae21b3c2e583b726da4c74a2f94451ff33fe45185445a11e3f0483e90bf1f1642b414093d4a63b02044db83f72a714af617889b6867b10642e5833d230547c631b870e867b1b3c08685cb1b7e3cfc20c820d067a4af493991f1288a537c055931d0c22181c3a851f1816e059c21f94e723e14af66df849b08a647c4a2280ab263a1844b1251f1ac12087a19ec4190b96083410f810d23e20cf423b847b09de10f421f85610aa613c41db819f06f60cec95e433da3e208342e586cf1b7e3cfc20c849b067a158423e9625087e1844a46433d88a6126c20c85cb041a087c08686cf1e7e589487b83b7033e0cf4396801702a60dec95ec37907ee09528f8c4190b96083436781111b7e3cfc33d94cb094a458c9398585257a537c0af856123e2140295ec5cb0d9e06ec33d8681083207a41068757076e26dc1fb92bd2356093430a94ed29b61cb4abf54cb8832172c10f810d0d9e3cfc24d845308c21194b12872d0a06057c0a9819ea00f0fdc803546d8e5a1402a24c45308c247c428152078e4a53da4ccd0bb1332190c85f4fe5aa563e1c147906286af41f485d8fe52212427a17ac7e11aaa329c70d8bb0841b0bd41ab820d0cf302cc08f420d85ea08340588357023d08362e886cf05ea0d5c25492c308a6172c0dd86e3023e11a4106920704de0edc5a98678841b1b3c25485cb095616342428453023e11a438780a70eea047407483f705ce08329afc04f26bd3b5e11782b486af0bd41ab80f7020606ec36785d101661a1c387944928da0eb415e8ed7048e531e0748120a8db4b0c0908f7908ed5126343964527d7474423d5315845a18e45ec86b4a61b0fdca245279a61a12928dcc61100a203a401783f705c646e28c6c12b094143c61ca84051d8931968bf95f497b30fdc172824d23190d5e17a86cf06ae1c3c081810101da165c3b387830dc62f640588115014e43c48fa86e308e614fc13783b729fa4f7c83b8fbb211a319484550f19bf2114c2338b5324f12f662e881bb05ea0d5c367870f0d2e023408185ad0b2e1d5c090883b1ef211dc23e8df90942488c5ec4f798c6e3de25ecc45305ea126c08080ed0d9e172c3c1853f21e21e041ff899b29ba4f7c7624bd587ee532a453c33b06f90d5e38482f501fa040c08080ed0b2e172c3678dbf03761e0c37185d10cf61a041388357094a458c2c2858d27d62f645ea83f705de0f3411887810c2a1d1c8e78565114e26925eac53f17a92f662e584a50b0a458c08080ed1b7e5014a3680b1014e11bcb13963117b216d420283e90c2a084c015917b02d6209c98a8395084151b60908f7908e9501685f907d20d242b413c9102a7d7040c07e827101ee04040768783045a4fd430a833d17b214fc238812100a24e3401783f705c646e43ba94fd2bd60dac9ef90771f0e423484590990ca600e41419232a7bf3064b1a8bda913f41dc7c39095211600e444f4bd988ea2f64058811516a642f684f907d215a3f04632c071205d2f56a7e8bd497b31d1c9584bd397a62f621abc2f5020603f433d82710d021c2407b81010ba206ec2d685cb0d9e36fc24d846108a61194234812106ae42f41d593df07ee0bbc1e683d9046231929efc0e92c92005c02781a303ad42f6a3690bd05b641a21abc6810cf61b3c3ab822d06ae014401784a1271a13341719558a1e31b3c2e5871f2c4939de0ad805a98cb0b1c9158780914f0f141e981d123e20df233ccfe520fa01a487842f58d9e172c17a84ab090606ec25487670dc639dc33c82f9266648240738c650d0e1c3c35a90f70a52229a33cce770cf206ec36782f50b9612ac24284a927be4facaee9403a3a20ae29f5c6cf09521d9c37185d118ca474415b9279075a4b0a9efc6871cef1b3c0dd82f50b9612a433c8e77136e37e425584831b7e556c95e922314d54af61fb87090d02499417882ef0032013c1e983cd0c2a0df438c87809cef1b3ca5346798d9e)) (q (ReplayFast.packedGroup 6 0x54ca062c05b0ba21e7205ec4910c463d6a056c3f9287e0de41bb822d2785016e05e80c50cf2172c36780bd018a016c0dd82770dc61a1c05a80ad095612a4242846308ce114c071858c80b706ec10680bd018a1b3c25484570d0e172c2558485090615dc2c2935d0e1e016c904843c80b7039c95e805b08be0b9a0b3c3ad02be57ca02dc43f00b5031606280bd041a06ec0b385cb0d9e36fc07b80fd02061d5c05986870e1e048434b808d048e11dc13784ef09e210fc1fb824109e9091e12380e9087b0904a014247848e500a0b3c0c501ee040c05e820d037602cc343847d08f610fca63824123a2543a0a9c2c305d904361168ed6818b054c05e820d03761b3c2e587570f061a1c6df870f018a043403a80ad08da119c2529163252a16142bb8485082e513c45c940905cd043636786870e1e1a5c04685cb1b7e1d5c08682410d521aac15c807f2442105c6ed9306821b1a5c04685cb1b7e154c2b0853f01da1d5c07384e9021a09bc820816684df458c21e847682cf126c22f84e700b647a445c410d8b2e09bc0b340c58d9e02f4343870f0d2e02340a985cb1b7e1d5c20c8f3f0222041c086821f268603142339163262a0adc1ca9395154d031634b808d0eae221c15d80c52629059eb1f8a4e80b7059c123805a89db23a4184c8e5063a23820a9c0bd041a054c1d6815f22c9054e0dd820d017a1b3c343870f0b06054c18480ad248613b2184c24108fa0ae421f830909db49848d141538d9e06ec10680bd0d0e1c3c2c185cb1b7e09dc37180e709d213b403a80ad0d1e22e419d84c702a604c444f91631c85227e229819c8d1f4a5422984630b1b3fe44cc44ed8d9e083405e86870e1e160c2cb85cb257a11ec304848308a613b4b12933289db11ec04080ed23a21e0c27683ff1ff258b22c1c697011a172c6df875708323cfc0888107021a087c9a1858307ee09048d582b9056e02b4a74924d0cca3fe4a024583a686106427484ed015a53a427cd5a921ee1ad2276c697011a1d5c95e8887057603163478362817b1b3c05e80c5095213b4233811e89db083405e80c50d9e172c2558485090616342bb8585095236fc3ab955b08ae160c38794f50d6a4bec276811f08c6506c27e92230e5a25dc27c458388d2047a137c5b513364e3c20785d919ba2c3cac3887e818b031405e80f701fa04042e586cf1b7e08342b0855304de0454053846d08ce11c425291630e1e16142bb82e70b060674303802f10f30cec9da42e789d21ad4017872f02a61412137c0bd0202083406285530a7e1b3c081826f01ee03f40768783024221e438786971076023491185970d2e172c3678dbf0eae227c1fb80dd05ce53f4a6e919727be0ffc762489f97da2f4c9c7840f189121e605e8101041a03142b0853f0d9e040c13780ed0f0611942cb83b729fa4f7c7c3908d212a41dc141910289d317fc30686b4879f18e4a12437186764e9217bc5f725b5031636780bd020609bc07b80fd0202172c6df820d018a12948b1858505ee11ec0588115014e1c3c72185830c0e19ac017874906760f3a17bc6cf017a172c06284a50b2e16342bb8585020609bc07b80fd020203b46df820d0eae1e0c371870909d202c408a80a708de13fc27e90bd02a61c941b98371005e0bc48d58bd307fe1dd42da82130a661fb48bf94f705ed13a633d820d0d9e02f42e580c5094a3d2c38485770b0a458c07b80fd1b7e06ec23a843f024203a41fb84e905de0f34118925b0f02054c43c850089d315dc2c2822d23ee0b8caac815328d9031636780bd01ee03f408085cb1b7e08342298455018a02c408a80a708d2118c387858309d217fc39792f68b070fdc1db84ed05da0f4c92d815306e913b611684ed0e5a5242274c6b50c1a00bc19d84c7079f054c0ce8130818b126c05e80f701fa172c3678dbf041a06ec3ab80c508fa10fc2748697011a4a3c1e78121107603a41fb84f585ce0df41e5919689db1a5c0468757045a2f64a4883cb0eea4972274c6cf0e1d0f3e27a84e909410bdeb118914818b083405e870908c21a0422a845301fa04042e586cf1b7e0bdc0af81d70a061cb406242f78d9e02f4081826f0e1211840dd820d02421a0422a8453093603dc07e81010b9636fc1db819d079e0fdc06e84ed07960f343ba82ef045a0bdcaac44ed8d9e172c3c096250e5a4a148dc89a4879f03a40b3805125362c1c44f8bdd2a562bc219ec5b523ba083a062c5cb0ea2068c3c0802b079a555a05ec0bd041a1b3c2e584ab095216142bb80c500f634e4233941a818b02f4062833d0d9e12a4106955b0ac2115c97d83b72a5229aa19ec6cf0597119425440c5817a06ec19e820d018a1b3c2e584ab090615dc2c2935d0e1e53d435a9209095237e4387955b08a6115c16583cf076e3fe4a9484ed14b50f3e2bb858502be075c28081a30e5a00aca4842cb8b0629aa062c6cf0b9612ac2bb858509521c2423084ff09fa059c1b9837108ae499406289b6817b172c36780bd067a08343ab82cb082e4ccc08783cf0e1e479c8785105948e0c9c52750f18d2e0234084810f1b7e46dc189868f262a1ad4911872f26ca29148788a60879f105c08785cb0e1254ec97d83ce9b97057c1db43cf8ac20f3a165c0bd01da0cf43c182ca85ef1cb492e42cb8a7e44aa05ec20d017a043c6e58d3926660cf436782cb0e12) (q (ReplayFast.packedGroup 6 0x3a268818f609ce355643308f6105a221c603194ec8eab06cc72e43d5834a49f21c1ce711d5a19fc11686331cf60e0c74c875b0eb2556430a83d51e3a00e413b87590eae1d3477280631e9a500492c43d5a37a0f5443886870eae285c50787850eaa3bfa1eac2771dfa1a1c1ea91031ee90e0e7388e99012e08b46e686331d1236e41ed83d10cb2195c6ee831307063752744c75b0eb218547448ddd237b1d643ab874c9d1321c46dc4e7b8eb61d6421693ee9ce3025c33682ba9ccf128c6ea4e2980ca1e9a70ec42d245533ce01980351bcd22beaac863f08561d6c2c583dd0b0215e4116922b0cc222bc7ba86e521a922beaac86610dd63dac77a861900c622ba53cc03301210f563ad87570dc20be41ea4497892e10e2438c38513811d563ab879a8a93186c3384451873e35ba1c1c3850606335a130c63d0e61025e158845104c23cf4233809684c31144158956905464ee4776409788a20ac413b9569105e0ab478682a31dda098473f87590eae0e0c71b80691cce025c32093591ec90e0e15882a3055a1144231842d04ee55a44178f0d1dda1d6c1ed858b07ba16041e88579045a128c1898f610c9e0c0c1318383070a48ac7b243839ec23c947a785790b0e18e431e8f5d1ec613f426b86e90e1e33ca130c06d10e20e0c4328f3d04c255547b04451aad2489441782ad04ee211444a91cd08a246f43248e350a921d5403693bd10ca38a47898f0910ee128c78247558eb216043ab85871ce2387473d8a791d163a2473c853500e21d54432865f1d093a263ad858b07ba16042bc822d085a199491595590c7218f473a8e812aae3a2253cce7b070a4c2ca9f45498a9229e2a9fc2631cf20c0c2518e8494f3119c9bd8e788a9319249de846726f63c12228c2770546211444a91cd08a2190432485492a7d1146ab4882f0eb21d5c53c91bd1c6a55fcab8922504ee20bc43287590eae11443aa865f26f63d12228c50908a23a92abfc2772ad220bc43282ad2afe38a478984a327723c12abfc2772ad220bc4329225012e39047ba84a326f63d328dec2a31d291526151842d00961d6c3ac85790b0e08b4aac86151dc218f41248ef91ca6393c2ef81c1024e14ac2a44a798eb21d5c53c91bd2ae319949acc5310ea946f615191bc94f30a8c53c91bd9d4a01c474a4a7985460ab453c8e951d320e1475d4a79885a0f4415182772ad220bc3ad83db0eb208b49ac831114f255c471a83031c7a1984aac86151c5a18e48de84911c7155c6216875b0eb208b471283051dea1984aac86151dc218e48de84911de129e60598a78a6b30a8c13b9569105e4d641318e94a6b30a8c74a82770606119c2c384632562128c2ef8f551e5a4d64731556991260ac413b88451d5955663ad8759045a10ac31f8614aaaf188426b84910869555618084a31c6d553e41f93491ed954fe32386491dc93cc630e861b1e613c8e24886231e4612eaa9ac2db04750786034828506020782a99c78f291d54ae30e9292aa47195c33182b8aa3f1244311844d000210e20f0c64903c10a5e13f8297051641824eec13b13ba55aaa82c829105a53f63f0917f10ba53ee0b99186a9eb0b6c1479612a7670dac9d954ed8de6051a7ced523050e09ec7ce54dd806653727abc0371ead53ae03194dd85060242927c655249d228e158883a90fb125c01f88a310f95336022823ea9970e741cf8af4a21b169c27e4cb5996a1a946b9510b80f209c23aed10b0eba4432a63c17708163d1a8c0c5a70aa24602a49d55d25da084251bc3e3146d51b636c85cb0949518672b87292925513e03f892aa893104c10a54218822091a78dc5ab1e354e0e0359382a83700dca825109850a44228f7c40b23dd05360a69420a66f165c99b45e38b4e178a1ecc3ed29d50cfe19f95ea878f0f640468697078e0bca227c071089d08260f28208a7c701149f154058b8a533282cc07d20b1500e9618476a7e310fc263802ea76b1034666525d87ce49729d2c5b318694e566d9829d1d594d76080811ea63b14fc23e53158c5e547a702c4031c09482e2d9920b0bb14c1e29f847aa4f3171493c52cba59603a297bc4070806100466c52db960e151465e52cb804a05aa95ed427241d306e6018ded183539de1268e76a50b007400980e8a4cb2f9c70d8b70a4bb55cc0fb437182960dc27d2c5970bb13e7e7cf911905063e927cfc2991f3d49362d985b50b6230b2921c63b0885489e2d985b514ad48862028db6a3d31f844d180cb07ee0bcc1e98df4a2ef37d44d183d322ed47762029226a3733d1c52a512b860a3c9a882d20f14e143c638384a8a17b171429a5041907a4d927a5c6690c291a569bc8532859b0b3434a4f3b8c2a0b1caac4ee7890a129a76bc063119d390e012801701c93856095816a97a708b45e94ddb87ee0bbc9f882f29b53158423d4d398b02162c252487987f23cea263c4c710f128ee2cc8595147531261f88e1497db54fc14c829d1e192f769e1916a97b30f9c0fb4bd384620bba587d10514892bc631c86b49557553c93b437189960dc252cce1b0fd2232c9074999a41e2ee244fc5950b262aaa443c63525961ad2347c62f0c660dda2c6ca59153d160e3a18d6489eb13d459d85451aad13d62a38541167910f602c8ee685cf36642a08d9084df016c3ce42478b6636a2106c3f902c2014c0fe41bb8bf6) (ReplayFast.packedGroup 6 0x20ec7038647001a39526d5cdab1eb9398e04b8f6d1076384a6e4c61d0c4e3d8a0e7c4d1012e4fe46e48471039e382441d86271ed9382604b81cf1076374403280391c124bd26e4c09712f3124463748578cf6215a24bc03f092d02b604b8db327f211143ad8dc90922124c056863312f237ac728c6ad0e0634e26f5c633012e1d6c3ac822d1eda37ac30a865d0cae3bc4705d1031ed537ae4ba847109ae3d424bcc0970c661d6c3ac822d039e20ec6e8803915723dac32b885792f218520e7c6330eb6369470580390d5a1c0c55c8e0e815b1244249885700aa11142398477039e394405692131cc637ac0378e549cc7025c73140ad8926124404b8055015a02dc02e8e551cc720ec7584e55a5a6381a056c09727f201542bc80ad0bfa392c12a4e5180aa025c2bc825302da05bc72595c290af025c222875506d218e41298e0b08e611dc0e8885701be05b2056c3c90af2027405680d5040538a644a8893239a4894a8f4de7888a34e26d9cdb31b93025c6374db3812e12442498daf9cbe20ec6f34dab8c8e00349694da79d2a0a2474c4c4f83624c5a623c41f18d122ce03280350366024a42bc04b06d20734ae1816e907f225440e46e58c7a1b923aac05527ad1b9604b875927f2558439846718606313a294c3d5045a18fc4468eed012e389c1418e7089df1a2c37286a6870737546dc83db07a20c4c142838287ab08b43198e7a87070c0c623424ba376394a0e5d3730129025e294838303960a841528277045a092c31e888d1e0a3cf437f80971e3a0f5433b4097845a072c125863d111a0a9404b843308ed0f5644d87c71fb2025473c81a5037206cc79c8e5909de47b2125c52903960a84152809704ee08b433883d5116619a444695590c2e092c3aa883f0dea19cc44a889b239a1f1c3d38f031fb239d241fcf251cfe00e424880611d9d1d564468617010e09dc6d387551e1a3c0c78a8e510dea4e223aac6fb0eaa12dc6d584910f8e5044792475590ae21543e4889b012a20fc3aa4dab896e025424881b31ca9369e2168127005e11f42c083d10a5607149418107230522ce1c18ea48f4f00e47f943d58706072c11683d50c7e223475243d58f4e19c429481cb054209dc4598639049609247878f291eda553c44a889b239a1f1c7328e531fb202542688e5f07aa3a02459c7a70ce20e0c0e582770eb608b44468f1d0dfe3f6c6ff8e631e8122363ad8759085a3d2a3d3c38303960a943ad8759045a3cf47ae842d0cd22232338c5290706072c15082a50eb61d6411686412ab219c43d38f3d1eba10b4446c6390c291e9e13b81cb054a0a841c185290c82556404b822d0ce222343d3875b0eb219141b986390c2a10b423b43739e1e43547b68677112a226c8e687c725d23f647a883731d01223637f838303960a943ac8f3d1eba1bcc21686392a4e3d82338c6fb04ee19c43d3cf031e4a3c743228f350cee226c3e38fd91cea14c413146718bd600e42488f5a8ccf212c25b45298706072c152809704ee1d6c3ac822d1b9a371421686692ab218546e086170c7218f41248dd11bb21bdc33b8895239a124421a87291a290e0e04b8db30706072c1528eac870709dc714884486e714b4131426786e60962131c7590eae199c3a542278eb21d5c29441cb9d2a09dc04b8efd0c921e9c1c18671112620bc71a8da704c6489444a8e3d1bb2186c0e58dc904ce37146ec88b31bba1c5c2168dc9239a089c3ad8759045a36acaac86151b8218e421184d71ba2223434c84349b5722cc6ee866108b2399a459c7590eae55e2133c75700e24b7c92793051bb9072e77e80970f4e0e0c13b86490ce2224c4178e351b4e098c91288951166099c6ee92b51b5e3a146e28071277e371403e81cb1c7a376438b861b079215e43ab92f31b5645ac927874316ce2f4409c813b0e553a1629584a31ccf0f6c1e88757062637541818d030e8633da131c26325ce0c0c7338dc484cf1d643ab8267235e37149b08dd48ce31e9c04b83831dfa192413b86ff0ce2186c71e8dd88a531994294874a9133211c99f47a78f4e20bc44988991df9399630e92f49cc70bac35a47a787061d6477f8efd0f4e398c732806304ee3bf43d3889310ca38d47968e2d09464ee478e4e659dfa1e9c731889b0f8e00e4a754e639e6209dca064e3d8eb23bfa3d3c0631dfa19241c182af04ee21943d386ff1c7a0dac1b48f711cc6186c01a8e418ce64cd4a754e3d80c6219471a8e3d0c7e10ac32493470eb6162c1ee85810af21d5c1168e651eea48ac7a28e8b29ba025470782591ed63b1c4499225249e05ec742807d1c813a2e3df9225260a493a732c06310ca38d471e95590eb21cf495a866b1d0a02047208e0f29ba1f1c44d8ea324b139060318259017e3dac8fb8ec7024e226c73187c7006a02423d3cefd1c6a556413b864900c64d1c1c187590cbe4c2c92b94dd1c821e9c8de8ea31cca3a2c12c96151c253a2e3ac96151ed9399631f875b06d6090435a8f6c8f4f3bf413b838300c61e9c9854e4180c653747208e170dfe024404a8035034a39941b4825921aa3b1c4499225249e14240bd8e8b00fa47e2985d5590cbe198471a87591c623d3495a8e7926161f1c44d8ea31dfe3d22985c07d00c653740488dff006a02fca0f8e58a4b358547b851bd8dee3b1a77fc36b2c293bf61c182af1d59)))) (q (q (ReplayFast.packedGroup 6 0x89e0068039011612ec1ea847d0c3a487c8e688950142089c6d986670dc63782113c61d0142089ca068ef0844f028425d822d111a18f47b68ea3044d028625d83d5085a00343ac822d053a0a0c7ae8eed1b66034c3349490801b003411680a10c660f5478e84ad1e82124469c875b0eb2195c4f38614895b00341ea8f1d0c66025c3ad8759045a20ec6d98dff0926279c33d8614814300347528097045a12b427e80a11ba2370441d86391b66199c6d2888d0dc6190c2858db8814302841258eb10ccf10b404b875b0eb208b441d86391b66223430a86e30c8219847078ef50a170a147ed424b885a1d6c3ac822d1e523cb431c86610c29028611686eb01423ca431c80d3111a0b44770828506064ea2050c6430dd6025c30e84670cde22548e6935704964b140508e6327f236ba125c0970b1616042bc85870495028632186eb0c3a19bc44a91cd26ae025c11692c900023ac441d8639111a02846f944fd895a10b404b875b07b61d641e885790b0e08b47ae8f251b9a20ec31c8e07111a18542498eed0cc23d84189830314fa312c233845901620a047a78ce716223c342a18e3d09fa3392256c4ad0a163ab474f80972396199a39bc29b1e11199e24886f50d2e10b404b875b0eb215e42c3822d0e6e198430a863d0cce3be423388371dd1199e142866689df13bcaab46678c92124437a86190cce19ca39bcef50e1e0a14636450b812e37346e086f509221cdc28586678cce225a39bcdcd0c9219146dc8ddd010e479a256c4ad1b82124437386b90d2e025c1ed83d10bde1c3c6758c6d062622745f644ad8dce1ae434b842d012e0f242bc822d009601ec41986190e1e2074248887d08ce21cc41f84ad1c0618f439b8e1290e731b435c83db07a20c5c6fc8ceb060a370a40ec61900f61b9c35c842d07b60f241e88579103a20fc18b8e2d1bf20784770483f822a02fc93080b7005e05248b5481d8d2e0f6c1e482f31bf6125416e8cac8e6f1cdcaab44efa39a20fa256c04b012e09541688619095a37ec24a881d114213ba256c04b012e095416886430c32124427784ad107f225428548338dce1a5c7928491106520de27e84d71ae920ce79286b90af2161c38784671e9e20cc31e8f6309fa135c6b948338d72025c1e8822d111a3bac77691b7060633aa403c07712e51cde8e6883e8d4f0c0c47145ef85f20c0c6fc8db88977003475244b7a47e53aa24bc28300c64f4ca754227844e4352131d2c92376485a069c75b15e10036439800d012e1d6c3ac822d1bce098c31986570e6e185400d938d04ae034c1ed83c905e6125c24889e6892f006c2bc8c6b20ae3bc41418dd1022a550c8c7926081a71d6c069426390e6025c13184910926125c7ae883b1c0d125e6f3887304c6124c4ba42639bce21cc0068445012e098c6d984971eba25e482b86fb1dda0a0423984771e1a01d40e99607022a3724703449784c636cc6f38873088a025c4bc905709764d5c4198837244a212c9bd84b70dea3bc2131cde7012e098c2f7883b1c0e125c25d8de28bdf098c3718de710e6003422280971bd63d7470385ef1c6e415c7768283050237344038f0c8bdf188c03584b7200a21444278003095a473491287cf2a3e03bc2f7831b0d4d37ae6f3826312eb11142c58581094e12ee0068445012e415c25d8975053a0a6c6dc88071db925d6142800c900f01d408a89752c0d12ee1428df2892f11142c585811ffd098e3718de710e6111404b858b0b0212ec1318deb1eba3bb43118807092d37ae70488729b93032c1ed83c905e638247ae82dd195d12ee43986e31bd600fc6f380970c721c147048f67097638dc82b8eec897721cc00680970af21d5c2c382830502373478687ab0eaa37247b185051cba10e426e88371aee212c3c384ba9c13191c30e8eda9bd701ac8174dc39c6e0a147124db38eb657c2439c4450eb621cc79286331b6639447944db39bce31ac34b88731e4a18cc04b875b07b61d641e4822d0cae185400d825505e6025c4398f250c6608b43ac875b0cae185400d825704aa415c7708737001a0f6c2bc82831b820454b03918f1bb531ae22289798b1649fa439c00d0c8e21cc7168857108e226c14d829d0dfe3c0c6e087ab1e6219ba439c647001a025c14d829d050a1bfc7818dc11dc2012c03a87ab23ce3cc479a866f1126489422488730a12143c73a8f2103924624989497583a611ca42bc06b267d00360068e9e8dcb1e2491e833284c7415c25342618cae34e20e7c85718fd003604b8979001902b67f991bb039d003605686e50019092e7a8883b1b8500360568445001a19b4239400d801a04cc0569561088a025c1318e6309ba25d423a847318d637aa056c00d012e02b4130824b04c6398c31384dd12ea31ac7ae8deb1c1131ae04b875b0eb208b441d86391c0e185433d86ac84c7025c2498c6b09ba3db46f382071ec5092e00680ad04c243aca95824b1cc509863ac8260815b003409985790b0e14140568553012e1d5c1318c7719061d0c62e4daba49634e2131c63d012e1d6c6d5883b0d5a1ad437182d104c6002470b42638eb21d5c87d82630e963bb432f8e889b571d5c7ae90fb21a902b626880430c3a10ec8e688952a55003604b800d092631ba006c0971b664fe42c38579015a13f44bc800c839f191c37a9384801b025c0e784d11b56) (q (ReplayFast.packedGroup 6 0x467a294c69701961446a188ea88a1f1c9434b80cb2aa113f602392cc89771894a7a44b7827a04e45be44ad98ae2ddc09d8aec88b3018422c44978c3e19ca22cc037035a0a4c04943dd838e4e4a1eac06127950e161f9869f0b2e1d8a1c1c63525190dce1b990490a2642da1b9c5110a1e414a199c3332036135c813433389b6136485340a18c4a0282187c5a70bc109861488eac849721742ec41478c3e0a4494940d3808a10ea050c2db051a08ea04bc00d028e11b40069559012e199425d4097801a556404b85810b0e02840698c7708b214ca069c00d04c2092caac830f01a6369a197c3f5234e3aa2187c24b04c20034aac86631b4d0286187800d028e028431f842b0eb208b41b98463065e0ccc3628db2861f025c00682610496028471382d10eae3d4439b86ff06e631fc6418f550dca1c147ac424b861e051c006863f012e15e42c387ab04950dce1b984fd028d0dce35c8d3886673d0428790d4865f3d147ba850f1ea90c3e9fa800c84c3051c006846f1d59051e006863f012e09840a38755061e0cbc294800d2ab2190479e8e590cae197401a8f45095a3b92197c30f012e003431f81470eaa51e41b582612ab2190471382d108561d6c3ac83331e92396430d8035053a1bfc11393c91dca225c925880b1e8a0cbc4c182f9295238c2199c22d001a18fc4468e95001a1bfc187822d0c7e223414e8581085615e43ad858b07ba48ac05080630c7a375c048430f812e00341308e2705a2556431f822d1b8a0f5444686611b9a36e437f8dd5050a17bc9d4414784c20034aac863f0856025c3ad858b07ba16042bc822d028e37146de83d5111a48ac3308dcd1b7237741c28382828f09840069559028e19a4752414784c2025c0068e2705a255640a385291e7a3c1477286570532018ca768f44828f0984050800d2ab2190404b866d17da0c3c41d81471bfe3c1477280330dfe125c03188cf06063d3432f8f44828f19b400695590c82025c71382d10c7e0164215875b0b160f742c08579045a48ac33086ff096e051c78984ad1db9051e21581471dea21149d4889711360c1440587c71c4a0ccc04a8fd9034a06cc9a081b91cde393c774852b20b1051e03188cf028e3dd2187c097001a389c16895591e823c3c7788661115e018c0a38f6a84c311143ad800d08561d6431f8dab001a5564130830f0dfe1bcc6e686571ba90c3e13080a1012e1bfc37983731ed63bd4187883b18c219c21b9c00d2ab2025c32b8f5d1dda20ec6308e0684c30034aac837304c2028432080970cce195c32f8f5d1dda20ec14184b72465199e050800d012e19ac7768ef11dea199c41d82991be63b749e693db1c9e06d42358ee88cd7003431f80970eb61d6411682832206073c7b04261888a09846e6437386e619ac6dc8dd5050a440a335c66d088a0034aac866b0142025c3ab8065053a199c7458091006619c441d8e0a8ce3440c70746678142025c7788ef510764f546f943738cda02840069559012e197c1b98065053a199c778883b096e4fca333c00d00ca556432f80a10c7a019492b94ea8c7b19b4006863f012e00d425b883b21aa397c46787551e1d12de006863f012e00cc6798755096d0dce00695590cbe025ca3c8db91bba0a1403888cf1b7a0dac6ec93bb1d45028600695590c8218fc04b858b0b0208b434b80a106e618f46e686f50c32199c6e284a50cc636e414293528ccf37341ed83d1111a19846dc870f1baa0c4c14286708c7b025c0068e270d2e0f6c1e482f30c7a13f40069559012e51e402c842b0b1616041eb8587045a129c36e8075022a02fc08980b723ee46849ba81308c7b34e427ec46300190dce00683732ab112ee32f8d38896f381c6f98e171dae37da187c2831de90286050808b001a5564187852904c211ea1b9c3d504c10c3e33680a101160034aac845508f5092e3aa8500814312dc37a800d2ab2190404b947908d60c3c331829d0c3219cc44d87c706e6389c34b83db07920bcc22f8979017e0284215822d14d2025408080fd034a4fd49f89283049512de04b800d06e65564187865f0cc6117c23580a10eae3cf47768f650df60a0c6408c750e864b821b9c00d061e18fc2158759045a1b12187c00d08be34e2125cead1d2a392430c8035044d0286050800c81a719a469c40a18aa64fd2006c4bb001a025c8e5400d814212ec1ea800d01a61bd430c824b1dc207840318e2d1176128c796424b8142003425d83d501a61bd43d391cd112a3b1c74a40d39e4a3bb401c8623092212dc21c40a189760f5400680d31e523d7401c861d01423bc4113c28b0c921bfc72040a181a608b43ac875b097610b41138f6b0cc2185431e8f6d001a3ca401c83d51eba025c82b80a11c721bfc02f80910f821f1c8e6889b25d2394c7518f511cbe0dcc0e883b6844f034c25d83d51eba025c1ed83d10d721bac1138ef11bf202843878317020629a2113c0d31e5212ec1ea8f5d0c3a0c3c00640d3844e12ec1ea842d001a025c3ac822d107618e46d980d329222234330824b0926381c7078df30c3a0c3a125c22d097618e444683d5001a3c941258ee100c622da113c4bb012e0f6c1e8822d044e3ca412586390d72223405083131dc20c0c625422789760f54216800d0eb208b401c82271eba18e46d980d32922223432086611dda3d84256c303092d) (ReplayFast.packedGroup 6 0x20c10b91e283971bfc0e545498c8a1522105c20b280d142e2cb85b30a15283e2ce9460941300dc03080929407049c0e0804910e927f61cb95c693eb320c5ed952d18b927be31686ac93c30e7ca8849cf809201dc093819f26fa05ba4e0c65d055654724b3c03d247e29e24b0c0631ead2546b2088289273169492e4935851e2ae2298c8eb0a6212a2498c3a51359249e09d81f292430f4c1e283749237016471391a9265d1cde00680db260119c68228f87034e406225bcaf718b20e9463444ad896e12b2056c4f50159000e7438003246510be00b92b6885b360c3c78d54815b35646b08543167d006e00d8f8d050641fa00dc29d050a3e12006c0ad141219c44e78a17015a28243c7800d085a10bca9b84a901da1cdc00d8e928a2f145c85647378e6e259a484c5991bca483415947d78fae2202481c0ff082a475a477c3e311dd22368bd88cd22ce2234a9948ef874a1082450d38f060a482a218c5c90861217e2d494b68f9b1e6c95442b387ce0aca2c0c5790b0217923d3c0df05d91cde006842d085e173425246139982266a307c787241d18162098db68bfb4394146829104f24472285c7b50ec513fe05881208857019487440ad801a02b200dc9c1142e1d0c501400d89fe282400d85a9085600343c185e4801b13fc0068a08885713fc2df8a0884c3167425f813d28c1073e30e86470cdd006e4e785fd120613fc50487370f4e073c302860f0aba155cab3874b04c2006c30984ff0dc610b421590ab2172438c815865100863c8c86b8703219e11dc9c18ff1022a415c7e6850b21111cde27f8a090ac6073a2fec6cf003517be0f183be89ff240c27f8967120617f42f785b30d7210b421794a5082623543f8821301da129c2e287370b2e482a39bc53f0e6e217a3d4d113050a43ca335c2db0f51182e0769296886303fc21845fd8f0e17be00d85ef142d162eb0b94a4805b032c08e4023892612447e2401b8c16006c3388a088037182c2fe842d005a008c217842b0b161704477801b1262249c0f284a70ac615742ab80ed121224d4450819b12723a5c2cd90470b7212fc3e687ec803723bc30585fd0cd61c0400d466b92c2162c01680230ac615742ab9567123627bc0cd89fd027619aa477c60b083236b4481484581da032c08d47a78f062482305c60b141e2114006460b9412181430586e113c217f429f86b9085a10bc4778103094e16bc3d348fb8162047a3d3ca090b2e1e9c2ec887f119a23ec90594a5080e25424f5c3f105ba07da4f3c09707b60f2417749e1885a10bc2e68111094d23ee50884b113d517f60e78a090bfa23be47788fa93af03fc90048ef896223ba4d6d22122fa26124c1c3e713b925e63ca94f692b7105c4ad4975a41a10824a1c05b0efd248600d89428bdf10b421785cb0bdd217e490854514051386ae6885f09c125ce199901e92b71b4418b493d8832537a49dd0ef05063e6a47bc5c926e123ce05881de91c7278473e48dba34a07d2467c3e92a0122de120837a915f104490548a1921224e40bc8926911b05d443ec73d0a7121ce0ba9166907f16cca994737885a10ac39b42618f12285a0e7c1cf107e09842f341cfa43a16a42f38783039d162e0f385a90b1521163c28a16907f10b42158472906f0dcc82548338b7a14d2312c6252a691e9e3c38791142119ae0bc90148bfb17f4302842d085619aa0e7c01b001a24ec0e7893c886310548c141cf896224c2006c01b0c1617f4216842b001a073c21885dd0b521ab44988475127a1a7485184931f8a236c08a93668863006c3d3800d039e162c3cd41cf9d7e1e9c2178431128616a4419400d803600342d48942801b4aa400d87a7001a073c216842b08e6098638380ad8b7e36fa006c42d085e10ac2c0800d1d3e3afc7528e91094a011438387051d5a09840568eb0906716fc2c747a783ce250a330c6612ab91dae114822b0f791cde05884748cd711d43d3847289ab13544104613885a10aca8c40298266557200dc0290035073e2ee85db233d006e00d81cf0c2619aa27fc42d085e173427f466b941215744fa46138036073c309853f07ea16945048a030ac612fc490956b02761f8c42d84de8c27155c50441cf803614fc2d289e70dd622042ec85b3039d13fe08084a6839f19c450b40298cce279a00dc0290bce10b4215847508e6006c014890301621a1c371876b10520fd43cc81ce8567101c21041cf8c26182c2fe860f142e073c49089cf080e0ea421040298cd6282200dc66b085610b423984750c0a17f434480b5056602cc15888f703de182c2fe802d0036183c01484ff02d61cc41bd86ad01c61cdc4eb95e313591cde333842b0e6e207624a90a28e6f10ac7de466b8e6e19ac440876b8dd6279a39bc5af0e6e174c3b547a781661a223b5c431085a14cc217860f2a6e49ac86247378b6216d42d7842d085e256c253810111e519ae33585a50bb210b421584751406151448180b1124119c6216842f13ce12c42e585ef141d19ae33586708dd70fd4372c7e122fe1b76a8689a28ce3279c258842f2a6e285c3678a0e8cd710ac33889f50cd61f848bf8f2b2ab919c633583f50fc245fca7d466b91a210bc21892b10ed654da333c49309221442330d1b31d5117be36784a489ff10ac21885a70bde13fc31ec72502664fea2f7c42b086244322c5c7570b82))) (q (ReplayFast.packedGroup 6 0x1d7449f8e7f05be52141ca83e71c9e108441487e106ca27dc73389072ab90d9649f8e7f290a0e543ae89571d020d941b3918092af24fc1f38da705be17fc00c802b0c2205ac39889571d2226823aec93f1cfe0b7ca428395123a23fca5684311cfa4bdc6d389f080530b7c73f893f0bfe00640158611290a398c49f8e7f05be52143ae83ff005216f44c387570efa1e644f68eb92355261e200840713851d761ca83e70842399c41487250fc2557409991811d323a443ae8df11239241e39289a88ebb274c52c898680533acca4282df1cfe24fc2ff801900561844731839507ce08cc116875d13da241c4da84211cce20a439287e100520df24f6c3f714160cac4c7475d872a1e6c50984071d020fdc1b283670eba46044f6832b130d3ace303861128f61d32731c73302d2460474c43598f12284a16fce7f1d6627c42ff86110e6224fc73f8e6306b20f9c2cf8395075a3ad4763842110521f840fa81331d2249742ac822d1cce0cbc26d898f05be41a2763c3ff29be26d23aec59f07ce08b4733842124ba0cbc41487e12aba04cc26d8e910eba0b7c4c74eb58f12245450989771cf20c844d343599d6624cc4f889b106b226f2759c559255d398e75986070bfe08bc11695ff0d12398a759c5ff0c223acc3998e7f127e3ad476393fb026646044f895e313613b1e73f8eb30b7a1cd44994eb58f12284c73c89a7064225dc72a88fe9d6739c41fb84e989d224fa751c23104663acc75a83de9cff39fc49f8ea30f323a92758d4150fd93a9630386110ea24a9a274c98f0032009c4f184e901d2034476f4ea39d4624545058ea5080226f2752c32f0d3a278a751c915072a282c195898f1d0a25c64d88397137925ae4b8896b1d0b0fdc7424e9f873e26f274cc933052e4fea74bc29720653a46119822d26513a2e25f84e09d1304049434e85846608b41bb863d06e93a0620383e7046608b42d287891cce4c0c46d4e71846608b47384e7f927e284c3c48e810566209c4668e7e9d0326f41cf8395123a26f447f839d1caa25da73fc9ff1bda26f273ec5a70aa2498a73dc79914cd39e62e094bc9ceb209c8bd88cd140939c61ba815f14910ef62ab85e6821b02cc08642dd9c6e3f1416e83bc9c83100420189b5131626521dec2db1f6d061672083bd030939be19b818492f3165c4bc4e67aaf61082483c1e9120d369e1f395732ad927de491956d13ed281679395ab294926764c4831d133927262da85990842497441380cb22f6084c076811a936b1014200894c935f1b4418949a9826646024d0c98510521f84ab68987080a3124ab689d2931708bc11884151ccd24be2d9876e922f151c6d349158f26282a483c757083246aa474c79514090a5e14b8907122d0a5e4978297135d238647488e1065623e2488c915135226d41d2891092fb262c4be8997065626824c5c9c913020c944c549c9863a0c7c4e449df860a0c0c80447e78fce50f249dc6a50d3e277a499c93313612436486893a9ccf03fc18847a9845e08b43d44e638bfa25da499c72913e1243614782791f41241e4868141120d0a5e09c893284ff0a5c13f907f04fa41aa72fc3971ca1397630685ff07f639663568bd29cab02bc0864e51a82a5722727c405080e25a2409c3371025392620387891c83395c8c888ee925f04ec09e892e9b8316e40bc8dc09c7b05d4ade49ab87da578248ac9ab07360e5c48a49ab921a0e7c4d5430986120c044cb4e3b8032009c0724e39845e08c4aef8703062538de16e82d920d913ae27584a09c631e544e54391872e0e42716c7490ef10d661cb83589c4b1b443c040e3803a004c0714e179c7608426fdc01d002637ea709c59d1019384620a92d89a93101c2018d4913ae3352707c1790a8a3d1a705c101272d382620a80ff0435381e20a8dc29c07542c2548dff82ea1ae48bc4dfb8b8631ac07c821c8c5f18bc8e74df78a8a17626f9d1832a962c426f5c5b11b4d379e26581950a6d378e3a487470c29371e2a28dc69bc345cc15947b58b66164c3c387b51cad37763c788ee8dab1e3c36a4dd988a642f246dc3e711b60aca6ebc1032c3537568bd91669b93130c95847798b8e1de26e2c40707c616943c495e09b87170c96c800d043d3706202958f042136fe3f0917f2aba466c3b046d5880e091a270c59f02821382174c6d90daa1852172c2e505d20f7a04fc0ab013e00ba6ded33d256136e614188649b6f00fc21d4db3896648d499f4daf8072018c7674dab817e013c00647d9a3060ce61e0820281a718ac26c80d2830f101c2db94430a410496092838106721f640c34da78b261762008d55d0022268a6d2c3d70792025c1ba87388907172c24186d509550036006918497bb00345ee4d73801a401a69cc00d1e7533ce006943e99d700348d04ce5801a465a660c00d24dd3206006935e98eb00349e14c6d801a55ba635c00d26e93186006955e8daf003436b46c5801a1b1262bc00d2a81312e006948c9173003445c4bed801a4a22082c00d02092df60068ff496ef00349bb4b11801a3842578c00d29211b1e00686c695db0034a74415d801a057253ec00d23b529e6006948294d300347654a17801a4162508c00d24b518560068614805f003401746458c92018c30f8293006e19149a38a1101260e6c91c940c9423187c9f346458c92187c1499354842f) (q (ReplayFast.packedGroup 6 0x2ae425d90db0f964352432c46b21851fd623190b68c9f21947ca87f5216e193c23190a88c9f25ac7f787f5216e25d44b58fef10ca3e543fa90b704f2193c3798c371f9648dc4b449758946436a4b5c8651f2a1fd485b910912d311a4866486592d6433443290a90c56018c13c89691b5e43a486d849105a24c8c86a496b90ca42a43158037044d219603187f5216e09e44ba90cd12d6219471a90db12f7128c7f7496b905e25aa4bac7f512e3118485b47f592e21fd47ca4971806e05c24b5c0370f7e02423fac2790fea386486647f584f24b947f789711f96011c9dc81150fea4f8c4b5497184f230dc4b5c46f2151202637f880883f70a3c01b81fb1fde02fc75c8ebb045e01fc017812b1572128485b496992c22576923890a8a4f1bb4321822f1572149c33990b700c2226c82987c71b56025481481a5036a441c29590c2839f38a40e74957836a06bc8148dab20a50ce6235847121523e54248862300720194767421b843a086c2b9833892a713c47bc494d802e004c0cf4809852220221e3c1eb14f20f1a4a4c4070b6657a24a2c7ed22fe1becafa438f87ce209c414917b0fc2459c0d581f4828b0f8c1c7406d80da0512498c7591b490b9604b82e4924f0f8c49849258b3e249a491c06329b9242e0318db8900f012440348f98b92379a472c4171c49237e31594cc91bb16eca244349879a0d2246cc0971da10e163c883848fa307a4a6d438f872e0e3a0a2c28902891e7e1fc8bdc8c171b1469c45678c5a35f21adc09706b510763c48e0487b70a4c3e843638c5a4c521a8c09706c50d261ed8b76868f171c6f1877c85ff130c2a98dd885f725d42ec42df878236b2119c9df20260c04899416582ca263c118822d04662f4c178917507c20fec4e589b1019624fc01489a70806237c0f180cb045e08b44d187df0fd2232c8c3834906a6207c17d9060846705944c789cb04660f04118822d05da032c34b88ff046208b43d38511127d08ce17f8233134e08c411687a705bd08ce17f88e504660fec16f42ff85fe239419288f885ff08b411887a713da24fc1fb89b105fe0c9449289ba85ff08b411887a7127e24944ca42df880624fc1f381e30d2e08bc1168ea9065e22fc46483950f723a14aae89b1068e0d4440f82fb05fe43cc38290ec84671a5c04691ab045e3a5475f83030e0a3a8a0b2c9cb131e18342ff822f05be159c20e893f07f62f4c34b86ad06ca237445f917b119a05944918a05128a242a0b2c395074a08cc11689b1149205941ba441d8ace107400c8231045a009c0f7860b07ee5532305c9b1074a24722b3c56703de107400c8231045a009c30583c12a99182e2b3841d045e08c411683130da6169430586971d5223243dc89a301960bb41fb89b11d062362305c231045e0c4c0f78029003200ac11682f122ea032c0b489b113461fa446591870e4a1e7c95045678c1a181c2ff822f04621844119893f03ce0fec5e986ad0ace0c4c5be87051d7d159e30685ff127e0fec5e986ad06ca1a5c20a860b07d2159a305c90b12a6253446785a112b11076118822d0f4e24fc11683e712ae36f41f3822d131639444a642df931e08bc116860b083a262c4ae82df06ca393c4b483951caa25244b5897b1d623cbc502496987ce08b4505842092bb08b411887a7127d239e20b83de91bf0064010802b004e49744d7859913b50b7e1168231083a1e9c4c5822f282a27b416f87ed07820fdc18889b101da249472089b8883b182c116841d127e0f9c46f83951ca2239a46fc22f045a57fc46f492587ce397a20ec3e9083924161d68e70883b0fec5e9860d0bfe1ab41fd8bd30d2e182c1b2841d0ace0e5473889708acf08bc4c289f7105227a48bf8904883b0d9434b841d1426101c49284210ace25666328828924b08bc11884070842209c41488cd22fe1dbc35c8313082a254c482c5a12be910761b28697072a10744928959120a23448bf88dc92b30d9449285b30b6e25144ae895912bf16a4a2c494584624782492c97b12d2105471c4905845e08c43b786b913420c4a46ed5f50b42278a305c231065a249447c8365120a0fa430591e111b92496118822d0f4e24941f3893e924b08b411887a713160cb44a2892512be0d9416f8e4f282a257441482971299251611682310f4e521c305822d138625146dec9851417505441447a787f61e9a4e1c39d1385182e196822f045a182c4fb83c1072a0e74140828d17a617f44dd870921e527de73a89848c1708bc118831306221ae430549f19c023c9a48ac915139527b630685ff1cb126e64a694231371274e19b926c936b3b4c7f583031fb926be2d1925c9353158c2f347a9845e1ea413c8291225d268620a896286cb08bc1188364930f114c6de475d8aae48722a8c029139513a61f385a303e90d9620b89ae852f0fd43ca839d084100a600c802b1cfe0b7c014855102d60d9414b8551126617fc3088731204d0d962ff8e7f005218442a8873105be00ac00c816b1d2213a2014c2df1cfe00a41b2937d0eb9255e74f891c8ebb17fc00c802b0c2208b40b593b686cb00a416f8e7f122217fc00c802b0c221ccc0b4918112663a5a014c2df1cfe24fc2ff801900561844a428e6305be247473f80290e7a16f41b2830f05be39fc2de85ff003200ac3088233045a05ac398837d07821df43cc89ec86cb) (ReplayFast.packedGroup 6 0xdac35b4093a7223e5403690290366069c84c920520a501b632e806d2a3a3e52036c003215200e4049905300c201b483993db27f2426486f81ad0c4e023c3e091cd0872124424990d50f663f2a036c28f0126414c030865d00da000c85480390cba024487487c10f7e1f0c16891cd244a212c73090d512524c8c87190db0dde4bfc25c90b70bae11948614147800642a401c862b04760b4473090d52646436c0278fef017e07ec07440938cba08bc00190a9024e481404193e1213247fc17c829920e6051c85b8465218606e40498fef1b56090c7e54093800642a401c805f12ce024c7e587bf009e1f3c996802e828f020c8ff9073240a426414c8127000642a401c808b088a01944b38fcb009e024423a87c1038a21d2036d25f1fdd000e00190cd00da11bc7ca4087856208d2001c087216e05c48398003108e226c0a34003839605c4839806d1f2a11b48618087216e191c001887710ae414c7f78807022a085a0e5c17120e601b47ca846d2186021c85b86470006072c449922510ee215c8298fef0c9e421c1178dab042f20247e541cb84ee05c4839861f010e4a4c85b4171800605c441e90de82e3021c85b864700da3e5423690c302e2414c43b884711361bfc2a741718c7e01b47ca8087216e191c00180571d723aec0938077038247dc05c8171210e0a8c12a825706de28441af83df042e3d4c7f782f91d0d05c60368f950006049c0e081cb21be186c03b8087216e113c13b828902e242620e5c4fb0ff5021e03684631f2901b603690cd12e2000c03690cd010e41cc9ed90991d72015c0e590531d56421c143812708d6430c0dc822d1d7609d47f7807d1b5600347e580c7006648bc28481a304324a3c9fa4275810e41cc03690cd0006072c8298eab210e11ac86193db21320a1c0dc896d283220020e5c00300da433423590c3010e41cc9ed90990372022c0ba81dd039642dc29c8373111e421c152829915e5072e03684612199021e112800300da433423590c308c242dc41e90df010e4264902905306e60a3c0d78065263e2822043c629006e506c1a9829327f901b60369087010e19b4045800308f6072c27893f520e5072e0369087010e42dc37f8e7280db01b43e3889b0516000c41e90df0c365032036c23512463f2c116800300da0da412c90d50c321bdc0f08fef05164fd427890c312ae072a036d099053e19b4045800300da3f2c13a908705761924322892320e61f1c9fc828c84eb021c85b80651d8241cc24f808320a606b425d406d800601b41568087810e09d2036c66d0116426484382bb0c8a41cc11693f91076437c86a861b0dee01b40f090531b563fba156d0b721321a9c24f808320a606b4156866321851a9e85b90990c8e0a7c83980372465127e13a849e8cc70a74323800312a643543fe8094893f000c15690c309e24fd2156c08b0cda4c1a146c89b2692437a13ac28d08be430c334829d039608bc0018057037206bc84c9053024e3934017827523ca0414a72428d88be430c3348003053a072c0dc81af2132414c726849f04ea505c8c142358c9e41ca112c64f210d05c631f87548083215c7f74003846a4334020907302e2089485b86470006142437f8449108e226c2a790df0f56400484c400382e211b411a90cd02e21bfc11290b72186191c0018fef008241cc31f805920520a3415687ab04aa437c168861b0cde224c912887720a64c4c0e39189210e0a1437f93a905f23d4c24bd37b210d0a3686686ff2186426414d81b70cee224c98782a32772421a112c46302e3000c7f7823520523e5401a822502e242dc7ca908700c6433414e80910f7e20bc353897482e33e541129087205200d40b84225808241cc0018fef046a4334814822521b6415c1509099036612ea112c235219a0a743769373046a4334020907320520a7401a8ab9012a42dc0d9889d213101060018fef046a433481480410c9e187c1489087051a3e5424b90d50c6e198c44a91f31c7e08947e582d124f6149e29390da8cc743343318147216d198e86682910946198a24bc64f210e433414880410dee18948f98895092e190ca0b90da851b433414691f3112a0a4430f92930fe90a361488e3f044a44447e54003846a433400190730c3e0a441468f9508c642dc42b92d125250a360019073046a4334148902900824fa414687c10f8e43548f9889b0c6e0894168927b0cc7436c32186ed092d0a3611a90cd000641cc1489029008218943e587f8800708d486690290006000401d80351f963e5414682a300f2472c41d92fb216e435433190db1c5e22644564003846a43340018f9510ca0a8c03c91cb25f642dc331806b21b64cfc80188431f9622a441d8e2f21a921960018f95046a4334146d0871c6a200442384630519000e11a90cd20520a7425d81b3034e42648298003210e38d440087cb8f8e4fa2001c2a1113a020c13692fb216e0be4320800289770a740e5428d90ae42da11ac971046a3fbc0359029088a11bc2358f95218600d40b881b5210e023c3e087bf23e64894226844b0bd60dcc041920523fe4264839828d278108d681484bb00fa01d4040807f20a63e5485b9087006a0a0c11a88648977219423090b7097641cc2378f9523fe421c1419029036a00d403192e2897740a4020863108d6430c23784611f2a42dc14781b500ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc0e7822f045a0784104806d2982477c10b8e3a80db17fc4bb81cf00820784104861100da1ccc1b28783045e24cc10c95ef210a3fb40b282d1061108664bb81cf00820784104822f045a085e0578687057108263d181fb8b52158ca3e41e18bfe1844036873303f64aac75281fb23be17fc30686af03c107ee03689330bfe1844399882500c243820f0c915033308b486b907505b60592020c977039e066403689630176272c48e89bd0082284a0ccc1cf137a181c308874d000617fc39980bb045e0084015819903f643840f0879d12be068a0fdc5ff0c221ccc49989632556284ca9689fe83c342141c59050833308bc010802b122206641d99580839f24fc0f089cb0aa207ec0e78165063a1e741b289a6839f08b40e741fb83c2154411687a3039d07864e5855111d1073e83a816505b20b6c28841cb85a205920e2c05b14cd05c60118fbc828f1a7419740ef80462072069cf9d224643fc13e8faa81770d644e540a18d7251c2043c563243901b61fc890480c338c447489c680bf09147664047836206b47c5404382ba478a020c3e913c100f68e58694800b019c05d87ac800701840028f95000642a401c804311361f1c9f48fef112a47340209087007a433430e847726ae128c2938fca808700f486686ff0086430c030803d219a000c854933b21b600147ca80390c3a19cc32390b7008e02443e087c3239a212c73284d109721744a0181a50975011e02f897a808700f400180052639010600190a9000a3e5401c803d219a00fe30e8226800b00fc86a8005210e193c839803d219a1924030800321521bfc7ed91091f963fbc17592be807f00f48668005210e192403080032152187437b867303c222544498fef239a4ee485b8ff3000222ec4ba400580c2000c8548079000a190401f90d5092219ac83982a325f500fe01e90cd000a191c85b86ff08ce430c32190db00c2000c854861d0d1a19dc44a91cd23e639ac9ab90291f96010483980450a324b2416890df0c6a4d8c35890990e0a00fc87180b5188d0106151883a800b00f486686ff000a018400190a9007a433430e8673278e224c91284911fb643547e5804108ce42dc42b8fef246e4afc17590728083000c8548061007a4334002861d0ce63f6c7e593c7091222548e6843b0b3647cc03c90c308e6098c2698e6b0cd2437c81480d320e6146411e8a03246e0b5c16990531fde224401f80b1016a07345229099068a082201fc51905a2011c8878e430166472a002c003215200fc0228fcb20e60a8c41d90d50922018400190a9007a433430e803f1f96011483982a31076435437b86731126489444a91cd008640a49fc90df000a108c21a84d71dc6430c345846721b642dc82b804080c3021c7ca803d219a01b403090d501de421c03c80a121b609dc01e90cd1d7220ec31c804b079e3f2c12b92fb053619a484c90b706b6400c7a9830d1fdd03be01e82852199028601e90cd053a0a1414d8f95210e4d8c84c4061807a433414e828505220a6c37b8f95210e41cc84c87ab21be00f4866800321524d8c86d8643014242dc2338060814300f486686430006073c8544087807a0a74866406d852241ca030c4ef218500f601e9087046a01847ca806d08e2430a036c0611f2a01b423490b71c4608b401e9087000642a429f80ef20524f6c9fc808721be142429c862709ae493c03b8127100e210453c91cd014103be0308f9508d242dc01e9087000642a49bd8841239a3a34248849321aa228c7e540a19b6e3f2a043d099007a421c0308f9500da11a485b8655000642a49fc90df09ae313c2ef905280db01847ca803d010e421a030c03d210e0a0c0369099000642a401e90870142051c814817120e60abc03080630416188c077417180c618ac13e820a828f01b484c803d210e4f6c11a40ef840e4352030c03d210e0a0c86d80a100da426401e908700c6018483993db2052257496740a180da4264861803d210e119485b80a100c241cc15782831216436c103833921a902868618465216e00f429d908680db00f48438003215200e405088010f8e211c76190c308ca01b2069c003215210e47358491092640a486a82671f95028601e9087000642a401c80d31fde02847649052814300f48438063050e000c854803901a6028485b80910f7e1f3c7f7806120e6119404290c301de40a410585eb10f503be116803d210e0154093802f01720c0407740d3814242dc01e90870946242c86d40a1807a421c1438063000642a401c9231007a125a036d37b216d0186112803d800642a401e82ab1f2a00e41549099054a41cc13b806d0f821f0c8e691f310161f1405085190d86134486a82d121be221499190e321b61bc420f803d054a41cc13b800321524f147e5806120520aac7ca8147060a0cc2036c0612052000c854803d05563e5401c82a921320a948398277045e4fa422c8fef20a636ac61b8fca80c3000c854803d05563e541549099054a0f6c839403da7223e5400190a900da40a401e909907b641cc030809380fe47fa030d391007a42647ca829900da40a400190a907b641cc049811f143a3aac0ea403da7223e54902905300c2000c854809300da40a4021808f0f82473472990df007a3f2c9d990731cc2034c86a90c3040e119486d8935216d00f600190a9092600f421b907309a2) (ReplayFast.packedGroup 6 0x30e2e484c30b56079c10e91830fb204341e880c289df181c277856a8c230feca2d44ef8b2e1e1c2d984230852109421384ef2059183e0b081c88c0f28542b5860f0c0e2732307c30d12c918363be87810d9e1e8a305c4cb032a053c95d46078b6a165c303449f8846109c24f95f4843703cc10d44998846109c3528499109a231c907860f0f2a274225dc423084e253c4a589550f2a12ea079c0f901e60082303c7950852109c0f2902c8bff165c3ca85d889df13bc753459b8f1e10822b5c187140d15468bf87e12aba241c8c3454f871614ee2898dfc89db1694276427587f645c406c916b01c209d2293c1751c1513c63b384f08a430524113451b8aae125e3cd85e6830f125c0c3830da95a24020c3c30d030e2592244c45323f5061e50a89011c1605d44e681870aae26fc50085b70912219c3c488d51bd9061e4808e0b02ea04044e68e8923f61ae42298429084a26fc5008743030d13ee086843f29cd13c63a78743000513be750845f1d35082622990bd25fa542c26484cb0e0e58041048441039113b63c4840707d2236c4838e6689a715d46ec44bba41e1a9424fc8c7109a126224bc30d12c9122621484250e8614821c5c1e50852109c2b887f304210c36186838a889f1fb43f0956c88770dac1edc0ed04263a4c3f8873d11aa56841b2c45324f10c3621d830d0b762852186c30d08760f6c1b281e50852109c2d28821101a1f7c3f6955d2422113a22cd5bd042210144e8444f889e56f44e2444f884610940d581a7213e42b42318f8a88771e0c18681e50852109c3cc843b0b4a0fd44e68405089e208440687df104e1fb4aae898503520842227c4050b7211644f9844f07ea399c210832f0e4a20a43f0955d026646044fd869d13b111666d3844f873e26fa21dc5c106ca250421cc5a90bc110d614485010c76539a186c9cd06ca0c342f3441f8162075a186c30d086a107c1b2921d0aee15d43cd8a0108a654dc95891fb0e0e1b2cb00847b009a17a42fd874c886b107c1b2921d0b5216442bb85750f060fa43cc84350ec223243dc8437123224dc4d188f1019613fa21bd5370ee64ac221ac5bf0e6a10dc46487b907b610d44f9443787d210e220fc365243a16a42c885bf0e6a1e0c1f481e50852109c2dc88210fbe22fca7b841f086e1e6421cca0d1dde279221bc9f9128e10d626d955c883f109c0f28365243a164421485b9101a1fb4468840523290c3618683db86ca48742d48940861b0c345008365290a114c2df85a506ca07942148425084e45443ae91fb0aea49cc07692b10a6a1dcc0ba8a150b764e7c46e43cf8162076a1e3c69d1d510e2e1b285e686df02cc4b7436b88a6380a186c9bf0b72079421484250306146c431830d0b4227921b2c563123e155c2ae8365140216e44f981e50852109c70943658aae0d942dc8a0086cb218c29f8a01085210940bc851a86bf1724a2f435b8b9653ca122c2450d060af21a9d5950f2a0d4caca435185c60d421acc72d005d0d4e3c38d70868f45147d68287225d0d162d5806d0a090ce695284b6866345ec46689f0861b109c214880c8613151c72b8a0f119215ac42e891685d30fa479994f682e305c41cd839f1a2105c65928397168503be077817085b7052412b42d9abf6347a0c4c04f031205aa16bc37b1c46077a13ec2d71f4e09f487c42d784f60a1c7cc4169804205a40b780d92c210b4e1fd8202856f0cdca4c42b1882e46da021c1152a85006600c8042855b00641e342ab80320d1a152c0191b550a4600c8dfa813f006404f428d80320ba2144c0191bc509d600c8e0684cf00646e14263803237ca12bc0190e6d003600c800c84ab00643cf42438032182a11dc0191ee508d600c8cea84630064640422f803231d2116c0191c39089e00c8c6c844b006463542198032318210bc0190dad082600c86c483c3006462b41d18032312a0e7c0190fa1072e00c88b8839300645f64105803204120ccc0191621059600c8af082bb0064363410d80322bb205dc01902b901b600c8a7c80c3006453c40418032285a017c0190c2900860178019939600843c18018805307f40ff83c1004f15cc10f401980320c9c0b240218042009c48a8061139600a4015c5a91155009e00c82770c0e17fc0b287a9064e0c6c3448365132d008600c80bb02ca0c9c4e54019839e008400c88ff0ba208c411687a71316009c02040198042073c00c88f5046208b43d3898b00d9006601081cf003208c411687a7131625f42d488ab017605944c5802793960c744d3401992ee073c01085c30b524dfc2f2878302ca0b444708019021a0f048b581d1033100660e780210b52170c2f2878302ca0b4400c802b004e1cd407288bc833308bc1168687056d04362e1822f045a087c931945d03920ad2036c99d138d01064c089890f2a0592010c06d12ee073c0208231045a072c3d3860d0bfe08bc08682b900421abc4be8915082e05941888e37022a24ec7e24021aa06577c118822d03961e9c3ab860d0bfe00640108027076633043bb94d0821b01b44bb81cf00820434118822d03961e9c343860d0bfe1abc48a8198821b08c411681cb0f4e1d5c00c8021004e16a4455897d082e33041d9810c8397072c2d481e1115639720f0c20911c1072e03081cb03c208261b284ec83c318342ff86af03331e8c0cc406d8082)) (q (ReplayFast.packedGroup 6 0x215c553410581da14fc2a9889f0c1e0cf407080d90ba21e741fd850906d245ac08285750ae6562a19ec17510ee0cf2082c8ad020a22721b4c2a5045e42e482a807500fe3e5c8448655249e230c424909b0f920da44b090748c1f0fec30781fc861328cc55b8a93027a0c22307c5530c1e156c29f813306122a443da8ab4861328cc55b83091525183e1fd81fd0aa6227c29f80ed05a615d42b9860f113a1cf429e8175067b0cf452a489da44e176443f889d1586104c36a8a4e8c1f053c30748ad95861b54a108a7a9153151c51848a3880e377244ed17b119a084c3b68a568d631ac41a34899880e224e20893b490ef036443b4891abae0df2447c885166e0e5c593488b8392132c25090bc910b0e7c1d28d0a90f704f4184487781c2043243ac5770191219e99e885690cb13243914857a17a14f429f873d0da9213629f82fa90870f8c4fe47f583261fd241ec2050f3f03643cf482396ce151c6c8407b832614d403d81d6903b091c9058f4713361cf435c817501da114c9a8480f8a721cf474980ed2a15202e1fd857509960b4c8b580e102dd202657388ef18011f1e1fd92691c1a07243e341058b9210548c1821f032a0412400c5930b2a30723fec72918391fee3948c008ff3395c548405f8586171c20b86d111ca1d1c3a492f902ca017c12147f5831a00823f8c78715851f5622d84748fa729fc55747d1a52a064c97e47cb873639ba3e3ce0d018515fe0e48197021a28442bf47c5872e297a3d9d4df079653840c88107044e1484a5547b1a9be0f2c0c8814d04311eb6251870e803f007c009816e8f57151c6c447a996a6364a3d2c6a716b11e7e07080208efb04f40de47779b2e513469d47558f321d1636795968e731b240b2435587d20d544c2473785861d5c20b86d107be46dc1ad87212b4d1cce0ab88b68de30fb40fb46ef8bf64e022afc55f061d1bb60038d648dbb0fecb0746dba35a395a36bc0d90aea089c11281308beb346c3948d86890312042fa46158c2a17d2363c41712851b168e3920e8d7f1f848bb46b1853e56ca357c69d0d3e32a2323c7170d7e22a432346a7874a346a34ac407080234fa337c24122e919ae09880208cc74ccc39095a7236d09d62d482748c9f1e246cc40078f263652002c0070009004600380108c93001c3d24647800e208a2fac0070be91916003888a8c2b001c3d8460d873e34f2303c40508062fc22f9c4650e2517c609d94928bdb0b0c20a81e90eae173c47286db07be1c843a8457f890a55922b8d409033d15b690187508ad70e7c7fb454f997a140e52c8d7889f7119c2544027aa92463ca5081570aea03641128027079604c4113438d8fda1fbc3de881b071913bea78921089c7159486244db9052233a182c2f90d9e4a9c86e830506063fc44cf90888713104c0f2917b119a0e2440f44c5872a507225dc5a50fbe22fc4f58ea8870f168c20989af070e2f62212c503098a5712186c2572c19001e212830d000d11663ef88bf0db9001e0038964885302bc08d44278c620a32003c00707ea001c2b585990b6a109c21481e308b2203c4648ea9000e15ac2cc85b5084e10a40f185710fd207dc24a89e4884b109450a43cf8ac20f3a24fc53f0afd10962b585b308b2001c2cc8429084e078c40788c9084a1fa41fa89a32a1a279224cc73d299111662b5879513991096003856b0b32078c21484270b6615c2211c4c32bed0f861f381830b72385a1e8c40524b9061e264934c800f061c0038a068717172c306422387f6037c102420d8b920434111415192b223ba003c0071281050e22e90bc801f08041e094de800f13bc1e880070286247c2d5853f0a8a28544e68a01001e130c2e3896525ba48040a8856d09f5050e303891e801f1e542cb8429084e07942da840510420e2c41381b11545001e00389e513e6477ca6080cb139a165c3ca849f0d4a2642003c9cd0b2e1e54003813302ae26cc21184290e52395c91684e2800f13bc1e889e509621e541f4854109a206942cb8423001e001c214842707c222fc462885b0932138c106814306861adc75b8458841b17cc21185f10bda1f4c3ea88b5112a1d143378003084a1c64106862f2141083631d8443041a1ce2212c423084a42d48538461219512662cb8429084e136c72284598ba620821f0c4d1000e17c42f68425241e1d8472b872509b60ccc80e93f5202e08fc8f988950cde118481043d18b2e13bc2d9878707a228042a0845907c212ec2cb8a0108b21d9c2a791df2982032c24c89908a9f28042a089f2897727544aa88ed05bf0b7c10044598a8a247a1f0c429084e0794a2084130a9d0f461e887870b66165c214842708b208048ef94c125560f041f080cb0e4a537c3b088bf1042079425d445987a213bc29f89f308b20644a6f83ff08a6185230dc72905d30e5c17446158f0e16cc2148425084e14e439e876d11a23a84709453783ae02fc04f44598a7e18548c785730aea25943c385b30ece165c214842703ca104c40688d10fda1db439e853702ea116230ac61b0f0e16cc2cb8429084e208430a462382ae0dc4a508257032602640eb461b83ca259230ac8bf1cae26ca1e8c4ef123e0f44303c54713e50d963b6876f0e7a1ae41b243d18f0e1d9c0c38efb137e1e744e683b3073e426a0a8c5c9098605440b180c30ada0434010845b06bd) (q (ReplayFast.packedGroup 6 0xe540c894e1046a0762089c93d022514b66e48449218a1f4c1bb8453254e14e40c8827c889311243e94377802a0ddc296857f0986114c6ec90b9268642249bd8841109247cc3e4852f0b0f0edc84d93410c3629aa2bfcdc906ed14b600a80c506ee130c00a85090ba21e8c22992b11bb242e426493431082212484491f30f9214bc1db852d213514be1a182d104ee090483a88df04722584855861f1f2e11bc8674377861243141bb8449818a00521bbc309218a005428485d10f42114c22490ad0ee642fc32683768893000c18480150a12114c856865106ef112442091f306ee541c1db907d211e14b61408a6a86ef0d0c1688277048241a446f8239046e427c30b803108850d7e1ce95a4867b0fdc78342d394822b0c6f0883e849f0fdc367805b128638b4386877907961d1c121824f0e5e0df46e583768413130c1fb815f06e20644a6f92ad04320d7c1e5824d0cca22420f0c5d11ba5017620384011819015629f8364804706440f04015801a0b4c02e8553002a044c0118a4f29b22aa2011c5d105a601742a9800d002a044c261879d0b8a114c299873d00461b4c25480ed067a2952011c73d1016015405a86871b5100562a984c308a623dc40583b302e208245578015087e51bc239908b2bba1c2401143db8d061c3a13ec5c50a7e0c2452a8ac304fa37fc407420f8a7e114cb1388230b6a10141ed8e0280bb1adc02e820e8883156c3e8405d85a617443ce844100ba14fc089c6cf2a6e12142c285c508a6458c25492b125fa1d1c3a4828900fa0594340936f0225110616985d10f3a1b3c3a9800d0b5a07a490084191e7e041c3a38749048614bc2e28681043e14b4086844108e5015697b80550afe16cca4788d70f76166c1598a368aff2a4c5428a9d14da09740a2453797f6304443d8ade8413114c2e28209021a041c77342d38a120b4c2689229101606942aa8453218a42e443584c988964dec224806b211219347f8941721b90b4e91482d288570f0499541e19bb21324229853903c246bc97e41e19bb213242c485870b0a15d4900888b01560782213c39710250e8e284844908961944037889c80bf1da451e8a2902722a32006c3fb001a017c26185ab1c1a15540ac820501b21fd46ec4369875a4ec20b4c47b08ea18c422140898eae0b0c473405f8112003449e85c707f61f4c02f86cf04fa01740ab885680bb227c02e85b502d2176213ec53f0fa10786229953728de109c23d4169910245fc1b4405d8a6e293a02ac0550f8a297202ac3a3073a2a1a006c08900aa079c3ab85c7098616ac2c78e0d07f614242428efb24d245ac0b4805d08ba15fc0b883b30a7e4234a2f844b001a01dc04188491fbe3e1c83b880312d90156184808900aa227c0f0823f0c2620f211fcab5152221ec518405580aa17440f088b725860c2444f80890b8e14243d18a5520aa202c85c806f089621048f9827d0e8e08fc144828d22c508fe1a182d10c2e093c83a823f11be00dc855846d1f2d09f62e880890b8e1d5c0f3838b0a7a0ffc2ba8585133603b4a0241e180aa4b74044405580aa14b418481750112078444f85d111720e2a0f0c08900aa14b42e884190715015645d81270612022422988b70d9e0154254807d23c50156168841923b20784a7f81610092015402b83b302e2446c87c9137227a3e9c13e842a91770c240ba80890ba222b444f8453116a1e8c45b852d07162d2c45cc3ff237122de2e883090f46431245ac6cf24e522b61fd916a8aff05c41d98553211d07862bf81e09017582c0b8c80b02e234ba3e8c4530fa1215e4a1805b10ad22a63fd8c248c271b3c2e8805b1286431438683ff2586184c9ef489d800614b482a488d8b6a3082386c6cf254e38b43a3816504861a0c386487d8ab61a1c05a95e690ef0ecc84b4857a54e38b41e587470486093c385837c907b016c3678943254e426c71683cd0e8e0edc0b2866e901705c459a83a51a111f1e66b839f16311ed668887291ab91cb61cb8a9c8e3b101c43f88892b761eec2cd463b919e0e5c511461b873a289229bca53149a186c525410581da0daa044c10507f614dc2d58e0d0aa61ed474e8159255618ec10280d90fea0224945871d28aa52ac3cf40899c1a0fec2d58159040a03643fa92ab0aa60dc4405872d013e116ca2a918b01111ed629b85531c1a16ac1fd87b5244e3bec934916b02d2116c5538a5514622a4420288ef104e223456147b58f8e14de08287b50ab6538452a8ac310ae14dc2298ac310fa20f229bcac302ea14dcade485788a604143da94e10ab620f439e94552636202a41eca55256605d4407480b87f6055c1b8883c8ff315d49d347b58b2e183e1848ac30b66176444487bb154e28c423cc8cf15350da65488e5715690b4e35b820fa1c2066655a87291521041622980ed07f604141b48199041e3a742d581591c1a4aac102928b01b21fd429c420f841e23dc0c882d30dba1324265853901b21d3404f8478841f489c52a833d0e7a14e40ba820f0a6f2ad43f6917f0ff10b4e47b857505a50cf67498ac2833304141fd833d0a6e01f40cc4537898642f21b4c1050ba21e74284860f01b203841b487b506e21fd429b44798bee196422184788f6b3bec19e460fa94221e419ec5d10f3a4314184c8a915690416076853f0aa6156c44f860f067a0414184880b0b8a) (ReplayFast.packedGroup 6 0x83e5a680c5846a1e540624205a88e110432f8986818b1db406287170b2a08d4a9e82050c161d241078d0307d20c7417f8cc7072a0ea41d28c8306de34923a4d53d040a165461a8bf70b660c745f387490a7e589c1b288d111ae1bac3dd8b7110d620223a4c3e90b660bec6f283a9098908163679537288e031c22985c522c622d42c2801901da165410285b51336084c2a3917b1a6a14f641388ce840b1b3ca9b9447018e114c2e29163116a161400c8bf714aa302c612831d29aa0e7c6d38be716e20fec06f820523c614f43a48747051205949d0481d8806101c2028bf88edb08d425880c509b61c5c61983e90b6a15ac6a344db880610145fa40c58e2e08d440e80c509b6182e00687e71505136e2e8879d0b2a1db43058d4b09b62f42411c403080e2a1240ec595096208d440e8abf0202511c97b86b925aa261c29f920b1b41207625894ad157d1e462008d488e2f08d425885950e2e2d8c40e879116cd207622985c50d9e511ca9b916301da2b9c9c7853f106a0a2434091f108e51e46573820f880e083a17fc4050b6a385c17d817505fe208a3b8c17505fd083e40e94d9041d1c5e2ca82350e2e03145b3876d001a287c18e8a208edb114c20385c50202511c25388670d721214086920b014e14fc23a805302351c5e2588b6289b71bac26d436f8d0e0dba30cc5970bab0fa417d45d38806101c67745378b320f9c17d449f873e1e4211fc5b511a21fb44408dfd294a56f479385d90e7a1ae40ba80ed093d08d62cb85d10ba608d41a9823f183253646b8423fa9ae17441a996310bb221fc60c860f1ae108d62e9823508a617145a188750d9e22d4a23953722c6031c2c280192c6208fc3c185d51a5e3064953873d06ee13bca6a82551a2108fe0768597047e293c30c85368ba708d42e8855306a61e743058aa68aa752b40628435801a2a0211acd551686165c2e8887b0ba610d41a9879d046a154c862888b1ae108d6a6b85d106a658c42ec887f11021f8411a8c190c1f104c3b8443588a6171436788b5288e54dc8b180ed018e161400c860f0f061c5c953401988a6171417f855300fa006421a85328c1f58c460c823fa98e08fc4cd45d390f6174406283530ba221ec062879d08a6171430784c30aa614cc39e90c50ba635c4449876d1762224637588d08c1f165c44881010c1d2246b188597288e1ae46b888af19c1031629880c514cd1b961fa86e511011dc622985c522f62334109821101da05d4a23933d0d721dc429e488bac62536460c487b896235ba43acd6f0962355238bc2890d02540a351c69d2be918568c3871713463aa406780cd0d321a8c30a44c5898a2f6a435c0df10f1215e18e8be6898b0fa4440888922fe1eecafa8761101213142104847872a238a420c325186520f69078c90901f0fdca0a880f0b0d204e9088d2e901f09041db453188320404367853106b5202e35290d68fcf0c7453b47d1863a2c123c5c2c10f151f161f295008f430e542c3479187ce571a305c567101501260808dad1c160f041e68195032e095ca5181fd021a012408c45c980c20472061c5ab0b92030c06d87d88acf1724305856701b60354079810d043915be394839b066e04f42b745678b92182c2b3821b021a03cc166478b87e2078c19b87e68c33535412a456787f205840fe444ba1e2044a166d183079a21d43ec427d890e0b3211fc40f199903160628783001a159c13e936d05fe08fa13ec9b704ee0ecc2298171211a142413e806b0896211c44d8a8121e212a484887052526186484945678766174400692290f3a114c2e286cf1e7e458c14486810e1e159c4db4769a3a2479436584a88ea722042c3d17f0b0d1cbe56194d914a90a06140912305063eaa140c29905011afe02684428b0f519435f444188a63ff422985c5288e161c99e84408e1b2b042588ab08dc30a74141912e8db31e1c5b3468d8fea0b4a32bc68d0cae1c0c37046b18c6a0df2348c79116c51a0e2a38d7488bb11749b346658506410a30dd3f52081185e2fd91b48c2724848d1458993462b1a1d1c2f307461ab22c3c45326cd15fe23a847b00a61a1422145398572548c8f24347a1760a1483e428b868e1ac47d5828b224514be5a88b232bc62b3a0d0c1a11ef63e1c0db8f8a8a5b17dc51545198fda45ec3f0917f10fe53ea26ec9732182137484f44c9a85e0bc2224c24126ca468a220c6910dc10a061408fa287470bcc31c82ec801b00341bbc795154d0b4e2ad8dd884fb05c41d98fde849b1e5412642398f2a08e2137c6d91c5909363c88d6e847335c43c58d6e846f1f74aba400d801a2a9a104c3f5041108d66af8bb31be22d12104c8d129fa2352062c0c52451044e239804d08f500562e394ba801b00343e9801508920b0c28486d308a642e438984a909921a1c420858723e60dc40e5834305a200c4126952120ea3e5c147823680f71b4ca53400d80f6156c104807b0226003451d82350aa6183a11ac70d0b0d08262e8801504de044e03d855b002a01ec2e892290aa64b0c85c83a3108247cc2c3834305a209dc12090750472146430f90ab08d6433a03dc01506ee044c0af87d30a5a08d426184491d7a0fdc2e2807b0412106c22984410d9646bcaeb92030a0248549b34235802a044c12787d2822714b439e8449218a1f4c1bb800d002a114c08982d304fa)))) (q (q (ReplayFast.packedGroup 6 0x176444487bb05fa0c46aa48e4b03fa15cc0a780f311390bf64678c0c846f037c43c83fb1a7e3624307839f0a8e55240fe88cf0266053c415823704350616151888503090a8e1ff840125ee017454e82c301fe037c449831110260a8c08b41858b2a061412fc5b10a8a17520c2cabb1a3a587c0c28d88835306dc5e881b706de006412f8d990b2a16c42a285d911021f840db8e1b198d01ce2d885450bb222048bf897911121eec42e887f080610840d981a900e5097e2ca825f1b3216c42a285d910fe22248bd88170f76488417e844714862dcc5cd8ba90586105407f839f080205ec18895c704b60eea223c3e70bb222041fb844723624bda223c5d911121eec440842107520e7c46a42fd8b6215141f485d911121eec2018421073e352a12fc88504be16c42a285d911021f8417e8401100a2ea217ec5d911121eec47782fb07ce2e8212fc69509c501ce39588b10c8a1ebc32483bf088e097c17e807289c734744d58bc8836f0dbc2ca81b70a8a3794440917f1146483c2ca85450daa1d0c64c41b7914606dc1b78019157618341fc84070b6616542e8859b104e20b48bd88cd10ba1dbc6f286b91a7a1ea490884e31855166e2cd8cbc8c1b183441487e10f55183646e859b87ca18342cd48dd992a127c5c448c799a2127c5c948a3836e0dbc20385b30b2a006445185451bca22048bf88c707d225e43b182fb0e4a1a5c1ca88e32681231e2a288c70b2a3794440917f080e16cc06f88790b2a0fa44bc876305f61c9434b8395134a4fd407748c78b2a15146f288890f7623741d488c691bb16542a28de511021b543a184070b6623568bf83e912f21d8c17d87250d2e0e5447191e916f1228e2ca8abb1146233c69e48c7880e5932451c829105a21746f288a30dd62f1a451c0df10f258aa271c101272e49a4ac441b786de165400c88c70a8a379444487bb11462a441b785950032231c2a28de511121eec451888122fe06dc1b78019118e15142e884e311a917be114822b0bde24b246ac5950a8a379444487bb114622043758b9e918f101c2ca8abb118e23542588d1902a239243528d852c3e32ea46ac5d10f3a1e9468d84070b6616541f195a50d7225fc0a848c79a3637145e344df94e2386c51c436f86de231c561448d891a137a463c36f118d14763a1851c918f006455d8545157616542d985d910fe23346f68a9a8ae356742b848c58962358a3d5c7ab178d227610e85df022d160e2c18d2e912703fcacf8e088faf03f404e811a86df35c42e8801906de588c2ca8d6529c61764440917f10fe23346f6883d09c7587c3ce84e2818b03f406247ab9c3632f2307c7ab0c1d1b966f68c0a86df2ec400c8d710b660dba307cd3f298e30b21b7c5952c461b942ec4055881e383a00cc055169a015400c836f0c1e1f5c02a83e9184234cc2da84050ad51f5e02a8d5483630f9c2cc85b5080a06c42ec82fb0fae3d1a1b7c783085a171ca5d836f1aa91df61cd877c81431f7c2d980a08fe312f4410460fa3aa006202ac01923aa0152184c0b302410156184805515cd031604e811e80ab0c2430780c500aa224c00c460f86122274518405580aa0c2436c453dabea2d0202ac055061203145b385b50a7a183c43f46cd960e386c568453d8b6a165400c85d90a7e040c1b54055913a0c24519800d08260154583430986121e0c00c91d30a7909ae366826a8a7b0c2429e87f08d071b4cacb45d38d4a2f92184c8c50d0614f400c84b1157e16d42e3800d0b2a239454d873d298e13bc1848a911df6174a462c53d14a91a0e29e8683118a22048bf853d001a58da462c87f22f614f42da921115351a0e91385950d061762461c3a916fd14f600c85d10a7a1e0c46180151011230e45c853c9177040c9d648b98ba20d4a29ec0190a7a21ec445481385861e9a29ec89d0962351c6b785b5242245ec29e438f8b6a21fc8bd8812836f483c64741b187ce06dc1c789850fbe06c46ea41b7a2d20f9c1c781b7130922de1db93df213522d644087e124c922be2028da6913f12dc1d3929c91271b7c449489d90f60062449c103288d01ee081807a911b3a0c70d8c8e911712c4619487b82061b4ca23445987ea1162402ce831a151f9652c84b119890d361f986a51c3603443ef87e52aa2207c402834c8823104461340558b660fcc90786a5117e142c46680548e5f49f40fe46838e5e0c222e9ca770aa72964520444199920f645cb42358d563fea107ca3f1c3629d2062c4b1145d006611a8795018a2d34062823507d200642e982ff0842165c416885d104e23346c185b300aa379200cc235018a154c220820f111600642cb868310f5222e2cb8235018a154c1078c211b0234cc4a28dce90f70bfc1f4888d05f51f5e0d487d68033130c36785c508a654dca2388b522c6006235dc7850d75166e203859a87c3102c1f0430d802e0c32290c1550a410e3e2cc838e830b0e940c246a38f261a8a1edc6ab07b521ae1fb948a8e670eb439948678a8237aa278c50909e109862a18260906b1e3c4844809849a3d0a11cc2391b390176202805c8f2f16a40434787801a2aea021c07500850d5e1538f52868f0d1c1ab476d87ce399a3a4c4051c2d1c5e0e089ce8c170fd4a82429788020a5a285c7870a1512b60d284ac8033121400c4441880610145f7436f8f2e360217fc39f1a65) (q (ReplayFast.packedGroup 6 0x2d9452c869d16121444192832d01962c6c8df8af8870f16ec1c3869d088e244c56583c707ea144445f86bb019e45ecade8f2702fa00121c3c5bb0b4207945a08b5d159e0fa452c8387284e1d8458280cb0a7a1a5c247949d29960acc46d84ed104e13545a8442d885a2b245988b1d2bc62054596442d891a10b440a844716762c7caf18aca891b2d7459f84478b420fa4a1386a2885b2d045678b230a5e0e5c27643bb8b421a8a0a3cb4515a62d9402e888f028d0bfe09a8031059f1e546aa4135806200640668abb1a66165c09a88890f76233c6aa40cd877609743ab803100320bfc6bc842d0832173c06692dd2402275caa58f77129a330422382ce85ff00c400c8d790982123417f8d54891b15142d8848c898300c469943bb80620eec00c8abb02e2355468a85450b6234cc1f184010b2e0bea246cd55080214dc5dc43bb877652b412e43bb803200c46bc8c210776355223cc5972be9110642e85fe885b165c09a887f22f635549108c208777249c68a43119bda05ec28e425d8b2e0972140c31d195d07160e287de84c713c4699425d84c600c4140825c85470b240104281826a21fc4668d831bda34ca131c0310859097600c80311af101ce02792ca806301cc3ca8031049a01ca0e2c86123390616217927c806301cc3c1818514ce00c41bb8072806301cc0c2878323a600640398185038a35942a28783183205e43678030838b0064039818504ba16c43c18d111a5e071460c425d8f06304c68685b51a560716a3184ee80634a9c39e819d209e412c2d885d10aca33846978c19098e3bdc3f787b70a3e111425480f701fa267c01090430062029c12e8ab91efd06de1fd80df0621061645c8072826b16c46fb40ad864a2afa039c0ad030a01cc2ca8019295a2aec2a285b10bb222243dd847880e701cc05681850b2a006409a85b10a8a176443f888122f645fc91096370b2a15142d885d910fe45ec91085d1036e1e8c8e9884117ed06de1fd85450b62176443f917b2442079c1dd873717ed04d605681850032174409a81b70f46474c07a8cbc836f00640c280ad026a32f461580f50d4a101420b8ec512861e9209acabb290e181c61583e90b6a15ac69e40f5863a33da066c3fb01be098a039c073015a06142ca801901ea04d45e385b10a8a1764440917f0352475406641a9863a2e3209ac0f50832153c6e388810fc216543f28943111903d62ca80f5178e16c42a285d910fe22048bd917f24420a0207ac1b101ea22d46e340f5836229645f140cda41e2e0a039c019030a02b40398595019a16c42a285d9110222243dd80f50b2a45fcafa869712f21c9446784b10ba21e8c8e98cd507d2100c1908421108e31fa07ac5950b6215142ec888111121eec43f917b24421f8425881b723b2110420188ef1a4503360c28019015a2aec039948701ea033446340f58b2a20a48bf86a30dd62f12066c3251b2901ce07a85950b6215142ec888122fe57d434b887f22f6488403981c51286016c1e6866f116d01ce2ca85b10a8a176443f917b244222043f0807323b206a2039c5950b6215142ec88890f7601cc5cc840311de2e7a039c5950b6215142ec888122fe57d434c88590fc221fc0f182a322d22f6474180cf019a04d4247880d0982332c2d885450bb222048bf95f512f2188444487bb119e21741f484030bde01ca07acabb290e12340e2805b060a03d2246c5950d4e33dc2018ec5092a49745e343bb8b6215142ec887f22f648842018321098903d65f881b1172502b6056818500320eec07a438fa2f63bdc69740f5815a006407a85450b2a16c42ec888122fe16541c740f5982632842da80f5241d111e185825e87b305ec0bc8a4c87770eec2ca85b10a8a1764440917f295a44121ddd4ad15750e3e41e920f298e2f7a17ec0191ac903d6464885d01e90a069078b6a81eb1654b1185d8815b02b41408aa707ee061400c80df01ea098e96e9201129a01040fe40f58032037c43c84f5030a03d446285950b6217641c78c1881eb165413180f507750a0605681850b2a00641408abb152a28e42a294c71b8e293c440841922fe250c1e38aa48503061417e84190eae006414082c301fe15c4475428185fa0614a7f80192c46111c2ca85d10f462d2c07595a921ee197c01786ad02021c6439088eb02ea35942d885d91102220c3ee82810482238c986839523250a061fb83b707b20de42ef8280888f06140e282fc87b3203c5bd42fd830a0064a4382fc81eb1d5c20b940905860fdc4ad947501ea0ab4030950919c90eee22394c718310bf62ca82630b6215141dd85d9101e2202131c5951a56304cb1194c684bf56a479f40ad830a165400c825f07f602b42d885450bb2220c3ee82fd152a2a240bd94c70efa293c55084190b9e098a17ec3d9290e0bf2223cccd00aa300a056c25f157602b41ecc0df07f64b74b0f894d0e5d02b669585950ba2304ca63961f0159097e12f8d6487772e4402a8b6c86df476452a42fd8b2a306402a8ce08547078c25f89250276123212fc5950b6215142ec88810fc234441ec8bb0836f2dbc7418bfe83532dc47418c00830b06a40db836f0b2a00640c28d990b6215142ec887f111245ec3dd922104be47545f487c51819097e97b8237073e097a11bcc9b063a33620c2c595030a0a8c56183fb01be08dc2d885451c1e) (ReplayFast.packedGroup 6 0xb84190961b16e90b86192865f1976325c1708cac8cbf16cc2018769136a1ae449795a511a20e546fa40cd804e0c740668b06804f009c541464993d611e2322c2ff1631009e0138a908b0f08b4a3640278b0e1f9c013863d86ee04d451845878b0e1f9c1928321157e18ee1b48a6a8b0f0ddc20187e70f0e00341fb85b11ff217fc30c8881072a161c52043eb8f1e04d4568434b8e8637b4a198b4e85c322446f6412d83d21d5c20c80eb1696480409692dc81a316941f580d105c2483c45f88c9103e1ee41a54613866e1024a89881886270d2418942e18d4a0344170920e8c1f028c0e6866a861737e4138807f80fe12a20d1c0170026068a096c30b0259183680f9015035e3dea042c0850335181e2ef8e0a89df069430342ab879a0b1c1554323864613bc67d832118f50c8e66f8d690646319a303d3d90f51168e2d189aa8bdf02642ad87d48bab14bc617459b83ba0db40eb42318d0e1eb423b421da9c20dc40794131844a15d42b9821f043a0f2c07c80f3046204c22c4c0cb298515c6193831d189915ae058856103bd0e4e6cf874f1e6e000a09fc18307263bda091c123027e001229ec54313b914be29e80a30a5d042e058810a8a1f0b0c287454f822e13b42a3c0fd0041151608188fa8a7b36b470583cd0316063c1128061290110a608184288a5f382c080818b031e14ae03081168a530b1ca39451d875a4592287ce09082a03fc0c5818f11260184214414b8296056c01044f582ea54920c3c289030d13be1968325189913b6162948089d3156cad7422b845208ac40f44e38e862cd2270c45324e61d7207dc799115651ec36780fa89ab16a42e18dad1c1604041e087d922d6036c06a8127021a4e4c9ae43dbaa8a483a1bfc3f50b6e1aea1a7c55708e5090e12187d11681090e192831f15fd0816160834c81f71c4c2329272819f2d7c06780fb040a090c5a14315869e14a4337424394621b4ca8a82c31cf251ac08194bf062a12a41bf83cb078219a48e583db04862b9c1618b670f1216ec56891b111a220a4a4782b30e7a0e540b88723060e143c3374205969a08145a144c98e521382224c3f51b7d08165188b5f019e03ec1028448898b0e7459a444996320c8457b4205a8d6131420382050b420fa43c48ad115ce10c406584470a2226bc3f48697072a05c446593e511c50d3ea4e83070d2e0e5419743078482468c224863d12410816203946b03ca16841f4878916322b4420e84c70ec21d8c4d184e90d2e032ca4e8b25040a3cbc1a78827294a207c8bd83071e4d131e19887de898b1d545b340fb96be033c07d84c685970f1416492c081f728c45a68b43160e50ec07d82cb0f12296456284c515910b2e73c8ad31c361fa446593ff0da6040caf686d302064c9c165871281f70f94a1d85a90992101c3c4920f117e232c193917b119a1eec21080fb040605c207dc0fb0136047c56a80791409132673c8b6684070fe476c814f04ae080a263cb1916860c7458344c587ca1e2495e41b78ace06da260d451291d12361cb83e0888f168c5ec443182020472216c0b325dd0ce619c8b42870f1bcca5240cf819e2d0c3c98b6282a70fdc12091a3293a051e26483d30d61033e0678b43028e2d741928dd31629051e0a38b4c8023048c0084147968628c45b185a107d23bbc46488cb0f721eec1928147163250ec56e95c706560e7456d8ad715aa0fdc120946b02a651a4562414791961eec19288c90f720fa4195832d15460e540a38b0d15f610b45758843158e162458581f5019609040998612828f2c1ca3582c307d2232c3dd8aa311921ee456881f7019605c48d18af68113079c1fd8088819f051c067838716c22d145b2832b146651ac584438796860e1c5b18147019e2d341958a25145a287c1928447144209d450d438796c6051c0678387167e2ce4a35869d0d6610c21c3cb63028e033c1c38b4928d62c04359869f08631e6c86b438787d23bbc19588bf064a2334216848d08620e1a246c32b091a51ac57e844715ad12365718447166110b658a946b15f508162038f2f294a0d543f6912a828f051c5a2879316c9051e3c287891681033e5a680cf028e2d845a28b65146650ec1928b1a828f051c5178a270d3a168420386a30656286451288cb143e0c941968511065e1eec5108a1d019646fc31d4147828e033c21683c7040a22fc46683872a2e0c9459e4387891a37b41c38b30891b2d54a1d8b12885b2b34565943b064a2b1a102c20516522cc41928387a8762c32102cb43078e232c3dd82050d3a14440658a5905660c941c38b0329de46fc58a4387a8761f1a102c205167e2c7caf1937d167508164218325164250ec5854147819e2d045ae8acf1666101ca1d8a59162e2c140a38b571bda23447978321164650541208af4828f040470581470a564d9c3e64147820250ec10240cf969a13040678387028e1e6c21640cf8982033c2d084c516662cdc5648b290d3a123435144c5898a2d6c5698b651dee1fac1e340cf8982051c2d084c5165e2ccc4878ac916521a743518511117e1074067917b2b7a3c9c0bf8004898b54b459e844716ad13065728adf15d22b1434e840714b214441978ad7064a0cb40658adb15b246fc56a4387870e2ccc59b8ac916521a741e3848d94b2144420e8afd065a032c58691bf15dd0e1e1c38b4515a6))) (q (ReplayFast.packedGroup 6 0xbfc348859704860cc40be888122fe21fc8bd83351dee2cac9078afc866b2b849078ad686630bfc00c8b4709620efa0bec5b1003205f218ac28b16b10c161f889dc853b0a6414e909085f710546f442d38dc2554a151c68f26890a2e284874f0006138c5b342818d9a2d32128c2a31f05034e145938d01a5093e33f8685005d0916089957c84870d0c8ea8054844f08bc0fe417d8bb2152c2588b4c80b722048bf8c33070a2f9a02ac2270f2a089c17f802d03ea009c573805500b62d9c2cb841d098e3becafa83eb169a12545ec405b880614245a9859711422d9a02ac1f500b600b42d8850903ea009c02a82ff0d222d0c2018243064a2b3c2a5817c84872d0c20186911df6090c192859716a215047a381831a8d090e1928ae480ab00b40fa8027048609342cb8055066908ce343847a82e70dc40ab94a101aa036c12b87f501320752082c2a503b900b60828abb005a07d4013817304660914615879504a2093c1408bc708b20cc46cc42818806250c1e68bc7062a0c8463b42519bbe093e18e8cbc848b00c45ac405b80b60c12119c1051ac905ce6bc810584a21e54322825103ea006401685d1020a09140b986950f3a08cc22c832106620da464142338b2a16d40f28bd1083a11e411f86970e221ae48bc81750916203425e82d282e700643f38233049e14fc0b9831d198e2e34211845882e7103c2da8173042613a48b342338b2a016c36792a729aa49d4119853f087e103c2da8173042603b4a234233881e08cc4cd424f8b2a103c4cd84e91e8d091600c86a300320dc422e87e6820b191412881f5081e0064016843507d204142aa82810f0e091412782fa848b057c413842106420e546378241067a02bc4b7824529721aa433e835885030a040fa42fb8846360a082c5b503ea103c358810505f614fc21d8d8285f70fdc2cb83e9081e16d42ec88a105f622043d08bba820b165c20785b5090614fc0b98d83020a084a358c6950b6a07d4557840f00b61b3c95394d524ea05cc109823381da08ca241c40f11420c7465844358032055c20785b506e20fa42cb8aaf0c46528429f825705f602640c9839503a90946322802d03ea1ac42e8843504a21a541a94251859e0ddc3c1840f0b6a00641b885d106a62ec46538e1b0fbe45ec10980ed0d9e250c953848329aa3b541e583c105121214385814b004209441be4435803210d41bb46b180321ac42aa8645005a1b546aa86e9049e2ec422c84231ae11ba65d88a59194d1b661fa85b513363d1c2ec91c900211b566dd80188d6307d4322840f0b6a00643588d5d176213d4109821109d303b40ba84e88d63006421a8aa68d47377c3c34645804e07d401686450032215c34cc36906422f6a0bec537072a05f234ac05b0a331b3c953826f0e221d1c0b2445da31e528412b80fd08b913d61fa851882e70fa42da87ed22f61f848bf887f063a25e45c68173196d0f3e3ca8c18877f04d45ab42979e02459a092c125103d033645f88c922f61ee410884f52ab900b6126802d1b2a07d401683251ac900b60fa83cf052e0efc43a8325005a14fc5e780cd087e00620d8c0af02ea53e2066c1b10a7e16d45b18d8f0c160c748ee8453016233141ca80cd0afe0c1a016c5b5179e16649c785d901da22043f0802d17b110fe26185c508a602c423a843f0d1a121407b84a6879f009c1e781f48c8b009c60c43bf8c8a0efc6ef813516b119162e886450f46359435990d70d5e0c7465d4645803210d62ad8622879f210460c43bf9bbe006219ac335064a0c745f24335982e0c7c5ef4297886a2aea0fac03b199505f61fb87530bfd048e2cc84050b6a21fc440917b0fc2459c109916902462f6201dc66b004e05f45fb8ce10c8a07d4645829719ea00ec5cc815f15060fa420280b119da272422c839522f621cc1e7429780762e642da860b06d2314414b8cd683eb191401d8b9914b233b201dc03b1b7633d201dc03b0a7e150467b8623150500ee1f484050b6a07942cb85d90c32220442e87e122fe25e423c872503ea2e6401d89eb191507d61ca8e8f066a335c1df839d05aa31443998c8a82fb34042588cec80770fdc20285b50b2e176429b87a111010046033801103e900162da917b2b76459c109925d11b605f401d80048cdf1ba4285466b8f2a3382324ccf70e9e000c681874319ad009e01384191b5a19aa113c2ff1685009e01382270cd635c4b0e86488cd7009c553465f8a822f02324c74f0b06000a2e4c83d1a4d0c3609a8b4285c31d0c54d4227804e09745a140a184ba1b62013c0a1004e332a096c3fd0259087608085cd1b5a382c1e0818b031e095c18682cd044d009e013821d01420404705961b0316063c2e4831d064230e210ec21d295a009a10ec0a104ba2c9210dc7e122fe1922050c0a1004e086c67b8cd709e252b4681421b8ace006410e893d0322197c051815b0a7e340c5cc81d5072a20d2050c027295a0282066c325064231fa050c5d106a60334013852f01420bfc5b340a1819a009c05083eb0ace184406f9549029e086c0799393023102860668027020236b41e683e70b32100c08e8315019651dc0fb80a1136903362e88353004e0334170918f2942036c06a813085c3009c17080cc8b1316245ec465f843a056c10e81910146075a170c1011b5a587470583cb0782063c18e8cc707d2) (q (ReplayFast.packedGroup 6 0x19e02a805b1b762e34008c01105260f9c2cc840501420d0c02a805b03ca13440d2806709760a1c11582510a7e1b62033c3e70b3210140f284d1068601540d284bb045645ec36c91670a7e06c2008c29307ce1664202834300aa016c2da84d105f206940918011072a019c551828b0a7e209c12881668247049414983e70b32101409185b500b613441a18055034a055c3b18697193232f4a968f1f198d049614983e701420d0c02a805b09a206942aa81db024a01542aa820902ea459c140d17b0975076e09180a100aa016c2aa829303b6459c0ba807b041302bca7c41dba2f611646574157917e23248bd87b90411049612882868023165c1f484050b6a0d0c02a815f09a2069400885d90a7e4e64392876104a20a0445f40118b2e0fa420285b510fe22048bd87e122ce004410941238526049416a82930686015402d8dbb07d210140ed81250b6a13440d2859702ae048c8b382130a7e09445c68011931a004216ac32b064e31fa091c5b51f4a21fc8bd812319310a4e02a805b1b76329c114cbb114b235520edc1250686015402d8dbb09a206942aa81db07d208a41958251179e0a1e2cb84050b6a12ec140c1671ba9094602a815f0fc21fa441488cb154625e41ca82808453055c3b8916683b7015402d8dbb09a2329c1f98229117e23243dc834300aa165c2da917b034a2ec40ed820982ce08420edc413081609446984167a2f60794109822b002104961a1805500b602846dd85b502be0be41d680af024a082414382930bfe0cac29f81db02ea459c8bd8166852722043f0917f0b2e57d44f580cc850f06942cb815722ce05d40ed853f00ce2e32104c5970b6a329c10485d90a7e076c0ba8229117e45ec108840b1a5d08a690783851aa5082643f888122f645fc1c28d2d1dee358a0b3c4bb179d055e2cb89451989049602a80a100b6155421f40a180aa02840b3805b80b60154114918f0ae615dca4b8157024a47541048be6845347540928a5484130cac619415786b2049602a805b02ae0494a62918e82af049405086c7024a17441f5412584a24754092815704120eac143874f00060cac3bb4209824a14fc02a805b0c461f4a0abc53f00aa016c0ab80d30c461474050412580aa016c0928293041250b411442938b6a165c2ec888122fe0e146b7422987ca16d42ec871d0656351a104c32b1b4104966538597198e10149058cc507d219ba091cef7197900162cc8405000a08a41c440cd86562f3a02dd1d500b62f9c02d8b8d00b632dc1a18055034a0be42cb805b04a2329c03384050b6a082429f85b5198e0d940694067880a0fd42da81e50bb24e3c7a388810fc21dac091801080b747540928b71024a019c2cb91d500b60b5452c80cd11020a4a066c3f101990b56092835880b71b1c8ea8067024a17443d191d3274a165c02d85d8824b019c2cb8125176216d42ec888122fe0fcc3b1887f22f60794202861922ce0b5440f8381174d0496033859707e216d42ec8881019b1f848bf89eb0ec5019e8ea806716e2475414f806784a2019c2da85970ba21e740668bb107e62f445d394270ec61a5c38a87110d0e1ae41af8b7e819b2f3c2588bb880cf108c1b585b500aa174452c80670f3a2ad46a68405097645ec466821301da02c408d80cb0a221a5c38895a11b21019e52c842307e216d40f2853f068601540d2854109ea182c20e8d55080a12ec8b384210426019c1ca81250162033220ecac31c7a1072211c6c706d5107629f805501420eb405a81dc824b0fc48c38ea90e4e0b54092436b84a210741b5842307550dae52c810306d60cac6c0436b8a7e0dac6b844238656363c2a08d94883b16d429f80551536028405a840b075a03348cc8abe87d71e74341433596e20a7e52c8c2083973bdc64c40d387d632f2050c0a11df6034a050c3350142329a069c29f0142034c02a83ab06e202ac04f84530b8a072c77343eb8a8232da1dfd1d517cd0da652c8c0e86b3475460c40a1814229aa19ac553155d0a06392939881a70cd414f828101a60e5455385b50a7e0fa42028aa3067b1d24413817522f6084c07695ae866b475452a429f850201542e882510f3a156c86242939bca308a145c3e90e910a0655d91d504a227d458780a11a5e54b46b8424783061d22069c5d104a21e745358055048e077c0ad81dd1f2e426c069829f05010a1e17395b70a8254b469a42518ba21b1c6e9424784a214fc8ea85d10f46474c12342518a7e4754363824780aa17443ce8f9721364f7c12381d502ea0944143829f21120a069e890ce84a3165c7a384130816317a123c5b500aa04cc0ad81570b2e176444087e1048e0a7c14990cf271a41d2123cc6922d22902121c40b0b91063e704818f031603fc20a80a3015e09420bec4df153d02861938a7680ab02841a180550486521c0be828b003205f45ac424381421e1c0be834300aa0a2c363817d01421e1c145834303c201520bec135068601542e883530d8e2022050c34300aa05f436380a102fa0d0c02a86c70032091c17f824325b62d3452c8efb15a1090e00c8243249a091c2cb85d911021f8477d82ff0501091e0be834300aa1b1c0be82ff0686015417c82430dc600645a9824686631e545a142478b2e2b9c92681e50bb22d9c440841322fe482c123864b160e0fcc28587610ed61a6c310864682fb) (ReplayFast.packedGroup 6 0x16c40ac8141880a483c0a088c90a7e1102091c00f14aa003c091814c828735e42d883e5001e00446108d15007634ca091c005024a048c20b8201078a52fc0f08122824b049455d831d0a8a33da092c59702fa050c2a281dd0a8204920a1cc3b0b6a176444487bb028506a636285d882fb003c6158011001e56dc40085b102f9048e0918abb03522b0c0d8d52d1535048e00783e5000a048c0ac820107820f140d8840503b635e40e786a5028214fc28541db801e001410083c1078a06c49268597080a05640ed920f0282232429f824a83b7098c6c141b1836217443ce86b321ae1a946104141a41e1a9445f8ec522f60e5414b412380221744091879d0d6e17d487041238022003c0ed859703ba0b9c2a081411aea22fc09141dda71e03b447d41dba49a2004adb817d82fa17620e7c31d19f20c9c081961b18f106c618e94bf17ed05f6440917f241e25e43fe8bfc82870044548802990862a6a002c029028605f400280ed005206c400781cf0b6a1f7c3f4917b1196090c10941cf86d22f7a0a1c029000a03b408181430b6a08a417a8c850fda504a0a1c0290285072e209840f19c506c65d88029805206c453b4029839600a42da800501da101414082128397003c0d88a47001e00a40d88a5914a106c60148005039616d4076840504261fb48bd882703620d5406841cb82ae003c0028103029906c62cc821a8053290400281030051001647d8aa711f629dc0ed88fb039610140d8801103ba00140e78a590b19073e2e581e311ca0c644ad873d04b60afc0a2834d152d001600881dd080a16641048005039e386c54b420995621cb462441dd94b22a2a0edc8fb03b629cc2588a7483b7072c0d888fb0022076c0ee8a8106561b7c99994470e7a2aec1c88a9883bb1664386832b039e083c55641db86562a3a0e7c5b50fbe1f848bd88cd110208fc8b3883f0bb2144c55d41cb801e23ec52a41b191f629020d4c00f14a9063e3f8844882cf05d43a44157801e2f9a0a6c31d17ed050e0078c18828345ec466853b2b79041eaf18cb681a3004464740a9abc629646ba4005863a0f9c4218005104d00ee1cb8246805306a45cc400f807610642e78757005207a400880d106b602a400785ab2402552ca6081d122da43dc0838053251a0d142c28587047502a601d841901a20d6c00883fd2402044420c94df08321d5c0f492dd031602a2068c0d10fa5046615c83b081ff127411d40a9ab520d04abb403b805200ec0688abb0aaa130c0c881430022538408380bb03ae07643d880a9076100ee01d8029298208041e1814d07920f040ac85ab0022073c02985611e36109427e403b8076034453b403b81a22b0c01d80d114822a6c0f180d11bda234420891d515050346a5680ff23aa04640a08d3102ae009c0688c9082af03fc6994141a3aa03fc0b38c9881a3078c44c80d1199904660a080ff8052587416f811923aa009c0c780ff03c632fc6bd815719f1063e5c48b93063a2eb2068c2c101a1059eb0e831d0c91050601482df174d03fe6b2961d0022346c07f8cbc823304640a0840d1bda23440b381e323aa009c19b83ed0f7a33841608ca682cf046401482df176105066b8811982321d0c6f688d31036475401385271061046620080110232360c6928141198d046601482df17a103fe2cc840d072e059c18e925d1892032c67380ff031e0462014c02903622ad2091d20f196d00a601492dd02ea106449e81b1157617441c5873d169e1edc4418866805306c455a81b1024600442e881cb23aa009c0ed8abb03221adc3ce87b302aa00a402892a083b7009c54d86db1bd9072e56181b1843a048e0918d5d23aa048c65b8125863a33d2091c12323aa578c0134123948252b40e591d5024a587409141678b66537c1ff83cb032253842cc88db0a6e04cc29f94ab0362075a091c027024632cc678831d1aad048e0f181670246357a0b3c16703b6324c18e8cce83b737b48b9884283974754013812517862e940e5961d1779072e6f688d70f76210c5d54167997234dc6bb840102830e5c62441258b26475401381252b9a0fb43ef87e1119a20a4440814110ce009c2c9816729be0ffc0c894e1004e210c2108237072a16cca478de50e7a14fc47c81dd0363028c07941679086334418e8c94824b4754b0e8125178d057e1cb8ba682af0b0420480d08247475466d8d29024654c20a0c0110282055c8ea8dad2c3a0ffc6a78ca119ba1e2c6954157804e50dc686414183c616c42a084bf1ae200ec0a08e0b02ea0d2c6938c91287a1f7c3f1882110b615a202dc05b17a10496705817517a20d2c5c28b8f063a2e8a091cc9f082234a2050c15f0ad5019e0d1928523d603a202dc743174d00ee8ea80268023019c050803b0686004401383350686016c01dc03b00ce02866dd805480770d0c008803b01420c7411440a1868600440168b8d195e11648bd81ca80cf0d0c00880270076019c42b8c1880cf0d0c008802d0a1200ec2cb806701a60c741d540678686004401d840f005a16c42ec8f471102060c8bf85c9063a326202dc011004e2f9a008c01100aa016c8ea8dbb16e2019c00891d5053d019e1df80118142019c008829300aa016c6dd832716fd028614980670022015402d80a11b7604945e38ba702463bda092c0551b761554104817522ce048e3f6917f1331))))) (q (q (q (ReplayFast.packedGroup 6 0xf0492841598f1236420a1c0052b7d04d665286a51aa5015634f869d193900ee3cb80188053001467e40278e36133a00ec0051b1900660028abc802b00146cf4011800a35aa006c3c1043d001600291d50031001600681a9002214240028014802305640084015801a1922008c005002a059c5104005801a06a40028011002a00ec31e401180220064013801d039200540a1800d0ba229043ce81db0d720c84acb8a6a803b00540a187d2800b00640ac80051461004600681a9005200540a180108033056452a801d003100a60068b66803b00540d880119586003609a8029002a0074008805507ee050c00681830bda009a0c1c015003a01540a18a5503160fa400a801d00aa050c09a801500221e1c2d880551536060c3a4839d0c75062e00a801d0336015200ec0150076007200cc019157504d60ac87d2803b00a45484005802a00740024089825605ba00cc015003200340024029802a04d400a803b1462062c00a8143001a00a40e880890ba2374c20b86d10cc507460148015028607240c582c3001a2aec2d88015155e290422c84b122f62afc4ad80ed1e160dba014c18b03a200740e48015028600545578a410dd620a401441d1839200540a1818b001a2aec52a8a8301fe2a6a0e4c0150337050c553418b802a00ec00a80051461059e3c3800482b300ec00ac01506ed00760b381490a42056400e879e82cf1b740e883cb07f607f436b916a82b317340aa81490a420724166405b80b62f1a09fc2e1158503ae03b819a80630cdc205813e805b4a7c12981fe802b17441a985d110121e54018802d0f0600c46b280150cd634bc204834305fa0b3c49e83cf03ca03ac0f086cf254e09bc3a38205194e059438840eb8062359417e87830efe0f0410087b50d6e175c2ad90c0805b1e0c0758d65002a00b2018c031049904b629f8e8a824707746b840318ba200c41a940ff9dee060c0f283e3072e0cdc0ac40eb8f2a3442018c03102ce0cc205dc4bf099100c63ca878323a600c416787832b060f3c09186cf254e05f469787130e221cf40c18ef70cb205943f787190e3e1edc2eb85b10a3e111493984a90ac2140407e80ba806300c42cb85090f0617442d680eb079e1e0c2e586cf254e062c69740eb8eae07a42e78419169603ac8c195a921ee1b2407f4123806207843c18ca702460f3c70d838f0fbd048e0138343025900c612685d106a60b3c09180310661048e3ca82cf0b2a1e0c091821d0b961b3c9538d2f079e062e39e81e5030616c46ae84bf169e218c434880d0fe611fc8f780ed0955048e8ef8dbb024500ee0a1830d0286006409a8b590286015409a8b25031616d41f1803b026a050c59a418b8286062c0a18135003252b418a418b826a2b9a0a1c5450285055e34395d4804b00940c541438286055c207824b016223ec076821282af33840fa824b028602c42028157072e335a0a1c0050a5e2fdc0a18287000a14bc34c8c18828700142978bf71832100c1408142850f222c610428184960f9c002852f0b32302c4218397105249748bf950d1841084e2da82130fda1f849c3812084c722fc464917b0f72084c42286f084bb06440eb414382863002128c6ff219d092e002822b000a02c447d812101da037406b852f0436031411b859716e22f1c5d885b5080a4e3c1f4865f2c5e02ec1ca856a83170eb40a5886a81f3480496e80f903160184a614247a4360cfa121c6d30206586ca53423f822e052411dc17d0a8d08de265868c8457037c1fd81fd02921b74534854e845345fc1dd421b89fe0314030420f8b6e0c42104c59d056d07863ca8bb083bb14242c141db8f1225220e7d62b09dd061e2fd8186839710140e5402d868600b20d4c1a504b904d60d2813482fb035c2764167834a0bfa0acc4090719055e1f389c8829b0fbc2b741438a1e009a082c10503bd0506058810511e5034e05888fb024202fc074804f00a6075ca3781a281a302c42ad88fb024202fc06d87f503ae0b6c2f7845b08861a0423d400f917e2334005cc350dca30aa002c00b194e002c553800b000a00442e8800f1aaa048c35987a31015003e007853f001600442e883ab01a602c435b87b521c21a943d190d30e12579a007c00501a2049400740d18016004435b87b52182156c007c00b01a6165c00780d10351048e0588159040215842b583c1078a0ec43438da908fa3884a8794bf23a1034e0058d5481a316c42da8c128017002c65780d10246002c0a18141157632641f18595080a16d41cb884d01a505061f185b500763262069c4050b6a0e5c19e884281a3048c0058005195e034406981250b2a32dc39482e91931034e2ca83e90b6a0534416885d0bb214fc0a080d2829b03444218c988287002c0684141816205642b581d7072a059a091c157001700440a1800b15222544014400b8286001400585b5080a483c0a088bf22f6084c076811f023a026416d400b800a050c0918509001e06940088c01241e0c7446587bb064e210c0be814d0d6e2f6c0578c050ff641447c980950fb6002a0bec18d03262f5c5f58257085105360ac85550986080498881d903ae0f0c06a80990c1d050e5578123000a049400885971a2a35d439482e91a6504960ac85551d3a4c4402980d50fea107a091c005001e04940ac8143024630ac2da81408247050c09280050246) (ReplayFast.packedGroup 6 0x36c40d38e6882170f5c04b8374820b424c7c781b32045028e0d2836a81431a1c15d408f8c6218dc38a4033859a0c9414f403180ae110a012c0a3045600c41fb822b0a5e02c4047817d11f6031410d84ff0142040c0a582ad002e009419d81050b5a07541bc83752b1a29bc097924312620b8c17584a103ba51dc1ef84771f3e106c08587670d9e1b8c1a5884f114a00cc001864b0d821af4181868b2101042e0a583f708d656c4085868919e6180c1bc410b81ba39da051c08f021605f40c987f5031a028a047c2370456023c12142bf867a0f840ed424380620eb411fc01103ba0c840144237848608dc04782bf015e00c436e80df07f608fc0fe42bf846e0ec2134c6fb0de61bfc8ae423d857e1a741674237875a23ec0818322825b1c3c933871481fb1a743c98405065d023e058817d0242047c06e80fd046e008203fc1c70c1d00ce13b8633011e420c9cd80331f22434401c807e811f0a0c2388f9080ff02f437189928067119423890b31f2200cc841828326f64b944248feb10061f244918fc7012a01fc84a8269116608f203fc9231f8e01fc82782a5204a00d4a75407f834e40949ed896120dd00ce032807f04ee0a3c14c906f212a20ec9ed92051f8e40948278033034e0f5404780030f7e4d3c94887cf05f24dac7f5407f888a01fc096423da04a0a94827412d847a48cc0968651212a470c001423d806e47fc837412d8cba019491980910bd619443e087c3000647cc425834b0dc604b4837823d0d860d0c1c190d8871f5874003438d8b7205e42f84005800a2fca191c00506450e260028570819f001406742d9800a0b621c3c0051b650e160028c06870300146184377800a35121b9c00519550dbe00295da86d700149d74369800a4ae21b2c00527ed0d7e002938286b700146444359800a12d21aac0051afd0d36002854c8697001425c4349800a334a1a2c0051a0d0d060028d58867f00146b0433d800a364a19bc00518290cd60028d50866300146464319800a344a188c0051a1d0c360028d2085ff00145af42fd800a328a17ac00518810ba60028c6685cf00145d742e1800a2ed216fc00517390b5600284b2859f001467442cd800a2e5215fc00519f50ade0028cde853f00145e54297800a362a149c0051a810a2e0028d9a850f00146b64281800a33fa13ec3b9096e12b480c419b83363442137c47b08ee098e2ae93f484973e5c0d3902a840b1e4c5e7415f880e1e2449c415d82ba0d2418b41598eb21d6c0174137a6820e8454a412d8c6604da083c005282a2e7207fc0051799033624d8522807f00e401f40bb8b523b62018c011000f0014003800f179a00c41958d9a806300146c98031017630bc4eb831d19f902ee0028d930062347c6bf8005080a078c70d834d063a1f7c15f8cfd12b645ec6da4031800a367c1a98d7f000a0f6c6a1400f801e001ca56803118562f1c68d81e5080a0cac6ca8e7919ee08146bc4031a95a170401880cd01760cac0af40bb8b821b8c73c947b0abe54f429f81e3025a081405d8d74819b033407dc32b1a45033673c80a9863a332a018c0f90199003e003800f178e193c281400f800e003c018945701521e0c2f3853f01760562018cf6914b23452007c007063a15145cc4007801e092c0188d99178e00146c985c101f6001caf1855f1b0d03ee0028d9301f31e644d44031800a092c00780fb179a330c6cf80311b360c946e98cfc806300140188c2f0a1e03e467e832118f900c6002840501fe33f43689209056203b412d8f110fda45ec41383550f061dec39e80311a8503fe00280ff1a8503ee00780fb020e50eca5683251a05041e007824b01f6098c13785c104fa17043c9855f290e041a13ec55f0f26578c1928cf484df1e4c61a848d1a95098e5c68bd1064a521c5cc40fb8496003c13180fb295a14bc66340fb84de03ec73c94871989057e2af8d8f0e52578c7458783102103eea9e815f01f630ca0afc5c10abe057c096cd0119ea51ec394812c82bf17042af815f0f06179c29f80bb01f6363a0afc5c10abe578c0af832118e109be61a840502be320c19085451a05098e5e780fb17a109361b985170005028e05182128497003c692824b1a46323c19294871995092e00280fb1a3d057ea61961b019603b44d192ed1e21003e3b3824d0dc61e6c131800f178e00146c9878d2bc648ec6c3400f849a098c0af80050ece1b8c3cd800f049614bc661424b8b6e0f8c3c6943b0bc6092c66b86bb1a65003e3c6876704de003caf28c2084df1e342038f2f070d057e5c6852f0f1a057a131cd1b09e23422126c0050ece09343ce835303062f346cd8cc30baa101c79794a50d7200146bf8d930b6e1d9c2d2871128961a5c3338ea9215611bc131424d8ece09347b48b9f191e09bc2978c0084df16942a28ccb0642131c2c48c58849b09345c687892bc6515c65b424d8ece09345e3864f2bc6515c6c3424da8ae14bc3c48545049a057e0af8b70849b092caf18d348497078c1f18407072e0cdc3a18ded2b9623444698cf50f7a206ca29415f974e057c4e9421380c20482100c77304fa0a220ffd1d100fe47920fac1f50f261e246d041f59ade1e146b841e1800a0e4a0eec00518f9076e0028d4283a3001466141c98a4a12820d4c005185d066e3c98d2283170304a504183800a347a0b3d39d043e)) (q (ReplayFast.packedGroup 6 0x118c27b82ec83430a940d042fb88ee128c38942ed83be068406742e783ae07da170c3cf1f2104ee09d8bb285bf19a432e8476819b0a5c6b24027894203342728026827704ec6af42d59a460e946b742cf83965862166c6ff218d0b0637d90d0854f12446c0429fa12242341af8fde84cb181c9ae400185aa0e1c428800104c90a5e2a18d5c852704fc55d428783b60bfc1cd818285032b0c3c48aa684e709cc1d184c5168509ce1d58af684d70e4c2488fce838b0714ab5425f8df21bdc8674239875e3e1a0fdc789154507de0d580ce826f04dc53041e1948a299452e82ad14c1066e1d08d048067066c019410d880e04320cdc1c7054e0eda07dc11f003100ce90295e7240a00cc8e591c523a211f407d933321ee10b40cd801881f707842f38033238a481423e81e101f61e6a0cdc5bf0e6a066a07dc5bf23a248149b7863701f6157c0cdd1d50346110a07dd1d1239606748839515037603ea0b8c697261900ce902803308f5057620b94948067481404181c7054e0f74a8e8357033a570c1398903287600cca69828a81f71054135815c8153009400c400f81f6003c3da8f690f06474c66586cf0642565c09c400f95220b643da80fb001e170c0fb825f02e213545cf400f8f6a03ec454800f173e2a4416c946b191e02a416c80fb005634940cd85451649066e1f489e11a1103ee69182d90f6a066c07d88a9080a08e459281991a2a1a740fd8b9f065e0e540a042398f6a348c16c81a504720cac647946b152103ee16c825f047216a407d8c8f1c962a4207dc0fb0f6908e65928239173d097e12f8b9f043a00ea12fc1ef0f6a0e3c0cc41719a2e05c43da41f7880e100c69294bd1995003e54887b5080a345c16c800f02e32c940b88da6801f07bc2ce83e9001e16f42ac83db28f6349468a85bb1c3e0b043ef950d03ed08e668b87b52ada1fa44658d2303360f1c68a42179a461ca46c7420d8102052c98641b78b761d22060c0190ace06dc77d80cf039e1594060879d02861d3c1a9915a81830fe42b3875725ba106410689d7129a3ddc660822701821a4c12f420f87d20fcc17e420da5ba01f490041258586376c17d40d1824a0342011c02303c1031e20b82170625026606384e680ff026403f40a5814a503a0cfc0ef05ba32ba0cbc16d09ce50e20a0c56309fe02c40a0811e832b483c0e84151a2fe483c1aa413998e21ca462c4107820e1a7c34e8c3c820f36043528c428193369c55a40c39a4604e4107405fa4e64aa2024c6b702da017c0cc90328047006402480c3020e00440648023063205443c188090f12299c00a4151819e0b3c17041078032004401987910a620dba061c01900220fa408080c90046168406780c30a620dbc024815105be0c341a28789073e5404086925d065e20a419880cb0d2e041c0be811b0856012c10641518032032408080110046033c061853106a6008c06780190022040406480c30a620dbc2d1804901fd030e0198d23052620243c887cb0b460a5c061829e828f16840a840c9803252b400c80c90046033c051801900220dbc2b38033028e202414f8373065d051e00c8101023a00640a380110ace032c43d828102be0b320a3c011022f0c740e8410d87ca1e244a884208047008c2ac961d003100ce01991d5052100ce8ea94ad07c600cc0868147000e0d24067410d80660f8c99b86e3295a08e48ea8025019e0d2419a831105ce0f1c1f7813911921ee40fc8dad1c16032c080817d07820f34086811705da10ac05295d0806700cc064c17d020236b470583cd032a065c08695210a5500ce8ea94ad07c6051c37182390192032c01983eb0a21051e15b8335050e0cfc1bf82e681931b8c8ea8e0b019203cc120832281e70fdc178814705d903261fb81270192004c0ad819e819303cc064811700ee00821f1c0491c9615cc06f8611020222721a4c6e307c60d241f5c32504790f8e19282cc869316943c983e90ec6232c3dd8325093e0d221f0c01128d62ec20d7d0bf1f2206bc82741b99efe412c0dc904487b715d49b443d78772227c338427d82da09f21eacc211aaa2ee44578d74834f41347c781a720450f3e82781a720490f161e290710c4e41921e2c62b0c52429a1bed3f506fa00c631b8030877f1e8c404909a875706d463443a387520e846974393a272124c7e841b587520e7c62e41ab8c1a06ac0d381b5209506ae7c581ab1efd0e465d8838d1ac90e0e6fc944f08f50dd63c98c32842b072c10a433b8aee4eaa17cc0070f690b162bb93a281af1fe4a2c40c9858a035c06484870745078e2279220831f16940f18827031e20a2160c8bf119245ec3dc8f0b299e2f620a6c28b029a2afc5e7946b1866331442f92210fda45fc9078d80841f348c09e8bbe829b2afc145814d1a8e2f3c0bd839f157e0694a56943b28d614243a78d011b1e36846628efb0e86348c1d98f170c250536145820f0a86351c3c885c3287636845e78d01083216a4a35954b198a080c160859d029a348a107c543097e2f3c1458d4710be083a171c40709810b3e2d289aa85230a4417e832506b50a4618f832b056d048e2c181231acd055614885c30b520b6c0aa80f30fb10ab62a183a5027a3702121c5f72b4508de619869d184108ae34f8b8684371a7434f8be083ab174c60f41b397161a945db419382f205ec604412f9c8e) (q (ReplayFast.packedGroup 6 0x13406a414f9bf2513c254414987660af209bc1cd089903867e48493214d036e31b86be81ab014c09040d186ee0e0419b40a388260e32017c563019d007600e802f0b961b3c06a92a711ca0e2c1e583c1079a028c06886090bf21804990873103fe0df438480b3014211f41d6856481a3028c36780d11e31028e05180d50022172c47282a081a3028c06a85cb11ca004415080d5254e1c24051801d0b96239436780b30d6a0bdc12480d081ab028c367802f01aa1a1c27c835c81ab03543bf8783002200bc04180db01fe06a41b282be81b71b3c06d870f0c5e03542e5953b0146007401781e707f215b41e982a32b5201ec0c583b681b7028c01784f881ab028c01787752b5243dc35a9488803b028c00e85450133045c008401d805e020c16c86b70aca026417f801d066e0d0419f831102f204f482f81852075007600e81a9067a0ab40c140d183fe0ae2060c12101b6047c0eb82db017302040b440a3804a00bc2b28083033a0e148258099839e0bfa017c0830132028c07f80b90022045c00283e90032030406f8235005e1a5c354828906aa168406895f50eca1e0c3928779030e1ce2068c00507d2232c3dd84210f061462017c0df046a0fa41fc85c7293a0bc4179842b07a60b1c15582890f061e0421086c9105200bc8bf88650e4a4fe4a7b8591044502e600885c729761e0c04c8019290e028c07f808306d2083c00c80b901830e540b9836a817310840e881511051028e2e38083003a02e4051801106d2369c06080a31b4e1e0c28c811681730bfc00c80250b8e00440e88355063a02e452c40c18f0652ea05cc783297600a204cc09905fe02e4068803a817303fc0c18011003a109c0ed409985b21adc05181a510ed020ea56801880eb1224b0084e0801b01d404185c30b5200ec0a492c722d6036c06a82250019020e03a821d003101d603a80c1013101d604c80bb0172026405d8161029e0fe4a1480cf076e03843cf821904ea01d41528083024e3f7c83b830114b60a0c7c34127a68204da070c099017605841fc8163285102e62b382648133026405c812701c229aa0b1c9b724ee3842070c0cb051e0a640b180e10635058e14c828f075e0a74ae99062824f02e4045935c81730264067812701be475415b80df253e47542d4821f075e3e1c05c82f50335049e067801900ea08e49a0819a8133088496391710862059c09385a9019e498c04c84f302c60ee4133c1550332425a110c4310031087e0218221273a1c5c8b541e99ce6450a0b3c5a90b86059a04cd42907920f042e185a90fb24b1c0f48267013222f203ac07500ee201caa192c680eb170c9ce821f00ea0f04aa343678506018c719435d8e1e09a4145435b806e0a3c04840fd957e290452a8aaf01fa2a9a0a3cd5d0f26363a056caa7015a2a0a086c6530c96194489440f5875a001a04bc0971c4252d42508476805700ac6b2409b822a4032015c1470b52392c65e802b0d4e0ea41358c77013603d2015c02b0b52392c65e8d99021a35e21acc4a308ed0d3e05995c0828f1e5c5ac402b80563594a56834f0b52392c357879306b2033c1958be3195210140a343598b52392c1958325065a321c6eb8c3e869f346c062826a805700ac6ca431b877257e2135c5a9040507ce46487b903e62ec2115c5bd239600f441941b387261254135413583662e34350822a80ab015409a431385ba29da17ecc830f1231a2174c3131aa9068608a81a0856f0a8415b82fd06360ba208bc11700510d264d6833c868b11ec02c847c82a7032c099815286670e7419742c98df602f213cc64d0de6074a11bc5570911066e19c819b18b60e6c62a419b8732066a10dc279027107ee1d6807e83a7074c22641ed816a01fa0e9d2350695073691a8358835b42547c881ad209d071e6398b81071a31e20c0c55708a620e20bfc453069d035e1b5909a81733f94a1a92a280ff0d240c080b900fe0d140e381d3039a0e540bf89a901f21e0c1ed8357013e07ec0f682c90ffe086c11b8579184a0794392959306ba0d9c00180d707be048c02d83ff0ed908de043834484371adc0f28c2483f7074c1a2818101f202c40e3846306b62aec3a7821a83db02c405c834927d9079619984dc830302e403f8345038e074c1ca85e70f06125c96e8b711832302c11b8401065d05fe0f681eb013d02e603f8345038e074c1ca80b106de2aec1bf89a901f21e0c1ed8357013e02e45538ac3080a16e40f283e903f61d2417195a51052290447e817f030214543a0873f0fc245fc2d2832f0eda203430a86210d1612021bfc0b100fe2afc1bf8a35065a28e21bfcaa706fe0cb4531437f880a0e5434e8793065d0dbe1a281c703a6134c90e435b8b7a118c1ed853486af4bc41d8407f868a00ec0e685a922d60f0c96381d301aa0f6c03f4349839a074c0e383450156170c10f83cb243a502c10c43458162006206bc55901ad0cc6202949285970b0c165422787f2089a05ec0390179028605980a082ab069444f4149829205520c3c609030d042e1e4810a86331694224415982b235ca189c7891b050bd61d2839f18a50a861c4835b06420bd2126cb810b162da210dc24d106d075610d81d480b30a8423180fb0c7e01642df85e908be1782186c5e90eb90a869fa809700b238ac18684eb23960a84231845f05d90c3622f91cb0542) (ReplayFast.packedGroup 6 0x1fe20f81f680eb050c049404b82ce037c11c84730306185c299403d816a012c01e866d00e9012e01e8191214201fc02580da80ff11a40ae8167047200f40c2807f0a6614d489a910126f218bc0e09125228e0dec13d8138832305740b3803d000a08e40c28509034a01d423485330c5e42b485881912169067e383822281b7027cae9403d809a00f431f8242807b118c833803d08c601fc846403d88de118c85781d708de059c0ae846300fe14240d2861f052a036c0ec834d0472214c01e889b281a067a06dc15d08c6036a0ebc15d08c6075c81b80db8382036a0ebc15d08c611bc8a68295243247cc44a8005229e1bd433b419fa24e40c4873921910da0d320c8c1912aad005626c8014832347041a6409f88a6027a0adc2f1033d027e0c2800502ba059c11c85330c5e027c9fa80fd01aa014c21e8312813f05740ad809f2b6207ec23a409f82ce057411c853301f60dc400281910402027c23a4191830a059c0ae82390a6618bc32c815b000a1d34390819108ea01fc1bd837907ee50920c8c3ad1de60b5a0adc15d02ce056c11c8535038211d407ec6310485036e11c90bc80b31e4c55f40318576016415e400582ba03ec06d8191030a0014018946e81b70614002803100eb057403a400581b618d400280fd03da06140eb8bd5110d075e06d815d01f6061400280fd039e02c42bd826306c21e0c34b888704820b941ff8a6b14822a9c1998a9a81b703f40ae818501b602c40c281e51569001607e815d01f600140c8c7090a5a02d45594005830a1adc07e81ed02ba036c11c80ab016a0014a3385fd03ca31c207ec15d2bce08ac0c291f501aa05740ef839503ae064407d82630e1203f2115c15d28dd02fe27f80bf023d07c634e83e90776093446487b903e100161158004805700ac002426b84d600120bfc17f000900be017800481f303e40024237846e0012137c489000906060c0800484cb49c4002426392be00120cbc1970009097e922800482830504002405f80be0012124c2630009091e21c800484870c34002423f877a001211ec33b000908e61ed8004845f0b14002422d892e001205dc0bb000908961378004844713840024087810e0012110c7970009087e28d8004843b154400242199cf60012107c75d000907fe73c800483fb48ec00241dd8b0200120edc30f00090746a588004839f516400241cda85200120dbd47b000906a6a3e8004833751ac0024195a50e00120c5d2c70009061e8fd8004830b4df400241838bd200120bed263000905ce39a800482cf16f400241638bb600120b0c55d000905762ac800482a7155c00241518b7e00120a1c5a7000904fe2b18004825b1e6400241178b82001207fc5c3000903ee2f3800481e7179400240df8bc2001206bc5dd000903462d48004818f057400240afa5d611da054c22d048d026606a8476812b1cec00740898b1e139c0444093a43a001203ac075000901ee954800480f320940024045a9360012011c89f0671006609f83d920b900560229338802345c4002c0050022069400a828707660efa002c079012a005400c800501be008c12080f30fae08ba011c01500460c8a002c0150f46005414580ff00460254002880904be0c8c28881530cc101e604a817d0031008e04a8019290e01ea008c02305fd00160028011055202bc011c07b0046035c8e9402381520262008c0051382573c07d40058022001403d8019290e08fa002c01901660012008c005003202cc00a828b03ba0ca40e84005818e005414582910126031c1ca80790d2e034407f8011002a20240118005065d0346316801907f6037c06893db03f901e606b8117002a202414590d7064a01e208bc01510120a2c7af833481af00543d140c7a5de0062049c0930c5a045c06b80150486031a06bc01901ae0ad404982eb0611031e00a86ef018e01ea08bc01901ae0ad4049809905d6048206bc0930032035c41d812081af024c31680150d661a5c00a88090032034407f85110196368c19140d1802a006435682c70f4d02be00a87a31012035a04ac0150129024e00a880905161e8c7af835480f3005411e406d8a5a2aca014c079249100962fe95d12a5100763c483e9036d00560088019002a009408b80190a8a00561b583e9005200540678349015d00561aa802901a200541b583e900460da4210882922fe006400e80930b56171c0f387570986163c24286cf29aa01b4111819481270dac01483e900460da421088290fc2006407f832f13461a5c0658121025a11bc07783548053024c014832103ba1e0c06887450029024e17f802303521e0c00c80d1002a007436894b32bfa1dec389857d0ae616bc19e865902f2024c07f83310ea204cc38c850508d61402049c0d1002a1e0c3bd80190da21c4c32c87112bfa050c15892090126204a0a1c1bb0ea103463b3807a81074fac15c407b8f3a01ec068828b00460d542d081a900f600441f4836b06a6020c2108827105223348bf87630d2e1c4435c94a5002903461aa801106d60d4c04183e9234e0eea03dc019004a01ec04ac28b00220cac0e8407b8032009404a807a815f008c0d4409590fa0d4c3ce8019004a050c3a780d10dc6025403dc01900f60ada04ac1a5003209dc0578fb106964f7404a40d1828600643a780250d660dcc86a408381a2008e041802281ab)))) (q (q (ReplayFast.packedGroup 6 0x2c13b83ad055e03f408b82470afe1adc17c80f508c2128c2a28ce11ade0c7c379903f2296456400a9116820b1bec379916081fb04fc005822c81f317ecada40d38a5a056435940c3978e369c06640bd9b3230ac5e38d650826369a05ac469030d0276103846b08e23f947cf863311821b8c05e8299212502363c180fa810304840a4805384b2003cb21402f819e00bc23e847b28f201140b691cb00a64082017c121001e3de423b84a3010205b401790a0810304840078f79214204840078f7908ee39b4251883b005e014c04e8f7c805f10cc23e8121005e11dc736800f0d2e023404080d10336095c05a813322d60ee401183c90376072433840b5813a37348c68f7c813b00e483f83672191025e00580ce81230bdc0dd874a81133eec848886f211500f617d811a807706dc09686cf0be6017a015c62b2662237a005c00b007a2aec055803d157613fc0658141072a04fc0db802b185601d46c38bc70322167c1e88d64801704fc049813f007602c404488fb028201d404881d101da03ec3c1823909fe02fc0db803d0a8a02ac06980dd02d20204010835702ea025c45f917b119a02d40054097813a00ec03a8091027e05040e880fb0a8a02ac06983f709fe03740db80b1017e025c2c888fb0f06070c11d9207114d027601d813f00ea02440e880fb0a8a02ac06988fb01da1e0c0db80b1013a1c942cd8175018622fc8c383e0818745ec4668c1b016b16e410a40ab81624d7204ec03b028201d4048803d027e06dc09180b1017e13fc07d8545012e164447d81d1019603b43c180d31762027446887ed183637f48f78d30813b0fd43f0917f03f23aa40998170812f15ec0e8805101d204c420d83508123022427f813f11f602c401e86b7010e034400382f90a8a31a41c1890d02ae590a03ac13f00e9022627f813f016223ec343808908fa128c3878f7902a205ca01dc0f9158600ec5208767050216dc0488aa707ea1d9c343813f016a11f4044803d00620e5414982e281232a9c04880970f1206c204dc48f031d025e0488aa7007a29ac3c485b70ece0fa455785a100760a4ca4788d122fe1d843b1920f0d2e29dc1908a5501fe05cc0cc81251505024607c8ac2811304fc05a8232807b04fc044803d03be114c23d847500ae03f201ec13f01f603e4055803d088a067c025408983da04fcaf38687013e0ec2035c1931a7605dc614402b80562aea016c23d005901960a884a480a709fc25640418c66056a01bd0f52276086c88c402d822a097a00fc0d101e5003e00f86fb005a11b423884670166054c0b0813f005e00dc38a8783025a1adc1dc80230082003c89d9143228221bc1af809b1fa5010602082611aba36446e2892717820034612404180562f1c6cc8dc51ac900de017802d0166348c01b83a718fd00de0b0813f005a02cc10b86b708da007c1da82a7227500b609f8053019e007c0a981610242047c01b806500d605b4027804101a200ac0cd802d0df604fc0b0816d001a13cc10b810703aa05e4147905a80d7019401b813f00a6033c00f815302c201ac04e8c7f019e0a3c35b8091042e51e4838406b8df6007a032c13f00a6033c00f815302c2019437d806a80cb00dc08f8121027e014c067801f02a605840b6804f008200ac0cd800d0df613cc10b81d502f23e0201bc053003e019400f8053006e1bec09f80cf02a60584035c09d01863dea01bc13f00a6033c00f8161006e0294035808908d652d40cd86fb0121022609f816102a600dc052806b023e014c067801f0112089409f80cf003e058422f84a304d2024606186b7042e0b2481a4089823e027411284a304d101ae08f816d02de04ac33a80d10336025a01bc06b04ee014c00f803700cb1bec09f816102da066c0a9802b03de033c048801e806f04fc02980cf003e058404486fb02c21adc83880bd006e40d4032845f207102760f7802b033602460a6805481131bec69180c3027a066c65a406b80a6007c0b086fb042d014e0b0813f0dc6014c08f806b08be11ac3878089044a0ecc1a74037806e18943fb835a81131adca3c90570772008cab18139228207a487e406b80a61b8c00f813f00d602f41da8023211501ae118811e80a7014c01781610d6e3e4c3da8f87074a003a029c13f076500d62328034803f058409f809102da034403d813f076604fc0b0809102da014c090811f1d5e058c00f825702560344035879b0eae163c24e802f02a6013c0209093035a1bcc16a406b827e05840b680530242013c08f807901121c3c34383b900d502260b186e3027e05840b680d11d5e128c383849d011237447a08f5d1ce62362048c02f00a604fc1d9810480d7008c8494053827e0584238846d0382119c04e80b30122454c807806b03a61b8c02941d383a6190432a92fb2259024635b809102720a6c1dc913f06be402a0e0c0b3022a1adc0e090c702720a6c14281d70dfe085a0ebc70f20ae0ee488f41c1a2be45247ea81838dfe21ba029c0530d6e02468aa915f06be4042029c2cd042d00d68588065006a04cc02980cf030602440d38105050648148404183819e019409987bf244a069c082920524a64202029c13f09fe11d431880530306024a0d4cd710c0a30620d2c3e70e9106463278d64830b2dec6f88c62803b00745b8416786ea30620aed35b13de11da06dc1430351) (q (ReplayFast.packedGroup 6 0x12a015c01f01aa05440b98443011e035c31886370e1e00ac05983090cf2128c2bf402b803e00ec06a815102e6110c046808f01ae012406886310c6e4dbc9fa8005019e031405f9223190631dc63880a316fd007e015802d0242047c01a801f02a205cc01c852d28563de403087511edd00e6046815102e600140678035012a00ac07d853f00720174035403980561bec38090d6805700d404a8005019e05440b9808d0082048403d802b00da015c0588273076e020c338807306c623040d686e7212500ae01a808d000a067403d867f00820484065811f02061e0c04a8005019e031404691e50056014402780dd056a1acc1ca81a700aa04d437d84db135e3602015c041023e040c062807b0cfe479434282770242032c07b80350f06025400280cf02a205cc046802101d2110c0f582d100c6119425180df00fe06bc2c8816d025251fc120839506da00aca1580d30ea20ffc0018099007230940528d5724ba2ef2052c50d052e144c0d28bc081330b4483e88711f1500ae002809502a205cc020807f02da0d0c06781af0132010408f8103006a1e0c04a8005019e05440b9808d005600e43738d8e8073150c066953d018500ae85190d320da3e3c01c802a80c70314020811f01ee00840f5807b0d0a05440b98443006a007c04a812101d2040c33f91e50eae05a4031853f01ae02c4294947f049e0e54266858f093a026601a8095000a033c0a88173011a01ac37982c080f7010408f810301ee048404a815102e6031403d80a523ca47442fb82df0132110a020c041016601ee02b8005076e00d4002807b019d010601a801f016a02cc08a847108d211bc03680f904ca010414640b580ae02cc01a8005019e0edc03d8471016901ee046800504e6020c37f909080af00d4002808d033900d60a9823f08a6088c13782392612040c96b401f800a033c0a881730f3600b400f811f024203dc0fa8035017a01ec03980e9129a015a03dc15102e600b400f8121023e03dc052810300f615ec0ee823d000a033c062808d0182065c0ce80568183090429c91d100c9029615c8051014a014a05ec79b005a07d407d846508d6018c033cf9721560b2486b4035818a1e6c01680fb00f608f408f8103011a048403381f5019616440a8801f18de31fc05f80bd04a23e5c8448c6905a21bec036803510e207c2033c277017e019c940846500c902fe6fc924924e502f6622832b18d102e60778014816305440b9800502da003c03f4095818a0544068819b048e080c359800e80d701ac04a40ab805a117c23282fa814b4904074408d811a15dc00291d501fe4d747058101046e52b4253802d016611a42318f530bbe0edc13984670f364064371834b10a247341a39091258a422a046c00502fa4d7408080b308ce11c41db8273053d01a60dd870e8063047c27d8194805b03ec233802d016603ec00283b7011a01a437e846d08e200c404440a1850a19ca046c08d01f611c42368069000e027e85084931f85023607d8467005901a607d8467005a11b423890cf1f9a060c855402b89ae00aa02ec4511a8d015e1259054807b1954034813680631e0c0fe8057072a1e0c13995d9069e02cc34386390e2600c401e82eb24f500c60598687006209241a7405780ae033c3c181f5028e045c00f805d0dda52b40b381e302f216e41c883f507fe12640e2405d840a2ec2018c47d006211ea02bc783047d01360268057085e06aa024c08d009201145b840499832002c573803b00ba01246d38c25028630d4159882904720c62024cc1900162b9c1ca83a917b602cc34380a1068a0d3a019cfe504ee472c95182771fca00ccae784a8804709dc011804880673f9495182770e0e415c3698df9006502566c78bcf130635ba043c1910179009613b83b90049020e035904480eb35745d889250fbe35948bd81a880cf1e6c0fa82d280c705440ae4061895e0d62019c23d04bd00565dc8d751b0630840518d78800f001c01d82e8800f36043c98d54800b04fc00580070162001423e807527ea03ec3cd84ff08f63de43c181410762543c041825b295e031c134873d1a4600540a28d46802b002c09f8007000a02c423e84ff00ea3de40a083b108f64fd4a8794af04d2348c00a841f026603ec3c183951ab608246964015827e001c058800508fa01d49fa814100660462003c13f09fe02c408f800508f611f427e8075008a02fc074924327ea3de41064005827e002c06d813f016202fc08f84ff000a107c02780070172052a003c13f09fe001420f8015026602c406080fb0f06032c00380610d2e021c2c882f903e61d7a030c015027e02c400280c1000e107c27f804f023e1adc17c81690946002c0828d6e802b04fc117823901f6002c21b821e800b04fc05880bf023e050427f800b054a00cc03e801504ba073c002818d04c6027c3fa859100c20ec406a80a50d6e09dc03387b500aa3ebc88a9157229244c481e80630c56082a033c6b7027e03ec3c18141072a13fc065806711520f4404a4067827e03ec3c18141072a13fc065800b00ce0f4409a90d280cf04fc0058c2503aa455c8a484d92079005609f80fb045e002c00a806723fa4c6432d806480cf04fc07a81d1002a13fc058811f054a002c055806d0346019c98681690c663f5a07ac0150762050200ac13f028213fc058811f054a) (ReplayFast.packedGroup 6 0x3e0a9842e801b000452083051569001e00880130002001c005800d08ae114caa1800e8027000400580cf000e0014008800d00260b0c22b8453001e570c28380b72a4203ac1dc929a80270114000800b019e0544008800d1bde076c7e08453157603342a18c71064e32da008c001000a1b4c0a8800b01f61c24009804501ce546c16181950022000400581db03120bb2009c00b04e60114005800702a203ec38480cf0f06001436981db04ca0f5423080ee8023376c1dc400f800a1b4c0a8800b0e1e11f406781db009a47d2006c001000a1b4c005847b048a12a2003d1d5000b001410c800105020004002800d012e00ec004800f02c2054c0038abb02f60044520800110460322008c0011529003e04b8009000a00ec0068001154e290456188231b4e0acc197815f156a20a40a1821d15762abc2db809a8013000409340078002058429f8005012e003453583a300022a9c520898315690016004800b000e033c00d81610022005400e83f7000a003c009401d8002008c13e40158022006c0b08005001e002c004800707720fdc009c01304e2005400086cf02a21c1c32b80f32a7211949b3401380021b3c009845701c608d4557844308ee195c07740118002006c29f80050d9e002c067800901a222b40998011072a054c55d82cf0039004600280790e0a1c1c004801101b2034445683fb0036058400580cf000e008412a845708ee092430d82ee8043000435b82668037001400380fb0e0e11ec6fc80158036007a002c0010016001c0a880150446024c0b98265032a0344a22960502d6001200cc001076e09cc3a7819d0031007e0008a6a802b00045358007002a003c185801a802b00040a98abb0a7e00ec00580cf02a2053c23284a9252a01f4535801d02f2199400a401d8002295200bc46500bd003e00086cb0bee001caad867b2b721154a22844302c211ea004c001136d001e000800b2a5e00240038abb001e033c01d808b002e05e49f64017800214fc9f680158016033c0e58001157616e410887ef0fba09cc0df400f8002002c007846308ae550c07d952f032a0004557870501dd003e000800b2a5e061a004c0010016570c03b80eb016e114c0c081530895001e0a995ae800b0214173400182a2007c01d802b000215dca4b80090f06001c01680fb023e0bec05592730cae00147c784911f110016004878301f6054400f80010aee525c016811f00560bec01d80ab24e61a1c17e80c5125600141db809c80130004015801f001200b407d811f05f6019c055870324e500260048151003e0004068802b007600140678173011a035c024800f08fa02cc00a80750196047407696010e1e1a5c00b8f270fda45fc7548bb0802f04ec3308bb2802b0014067801707ce00744d68014803b00140da80ce802f2f44461801502f2007200ac0871b0d003e00f803b02a200042bb9497011a035c02481cb001203442c88005019e05cc383803124e603b42348121019601d4007925d17a258e4793400f824200140678395008e06840dc40098056007c11f82230e0e05fa000c01f02a2037c0008465117600ec0468173000a033c10780f30f0611c409080cb018a1c24007826b00ea00240678015103a0ea44d78bc700aa2dc2004c0c502a2037c00f800101e61194384800f04d611c409080cb023e03b445d8687041e00ec00280cf02e602346378bdb0396071c79387ed0fc206142238b7e8003054406f8009003e083c0158005019e05cc0628001002e029c4a68213024202bc012806900a2013c38784cf025e221c2c793951d5a0f14020400982a203dc242938b023d000600f815101e6037c01080250166119c45d800900621c14014801f0dc600ac0008fe7218e428483f90af092200f2000c02f00023f8c884907a80030d7c00084911fd100be84e835f1fc1002600f86e302a2037c010802508ce0d2c427882f10a2473445d80b3041e00ac01d8173093a04543878035005e180c443932522160b44001810d006e002484e90a520f20c0c72d4009803e1b8c015834b10a2473401b88551136002430e80a11f7100de85080091f8500d600f8021093a1c3c0a88025022a1b8c06f84670696215444d88bb0166083c015803b006a0244a4f82f70006442c9118c6f0a92027a01ac01f117600ac06282d1006a4274852827900e209b483c4035803e1b8c1a58851239a0314046800500123f1c7df82791ca601bc7d992831f6900260049357215d00be00f86e302a2037c233802b005e0b4485390b500123f22017c01f02a2037c23388bb016600aca4f82f72216488c0708c6e804b00ac08f849b08ed00860628021003e054406f802b000a033c0b99497006a00c4032870f08ce1154090803901d2221c101805300ae09c40aa83b9005e009401b81391f5200fc890405782a2037c032846702e60014040405587d226b2020c01f0dc6001406782e10c8619cc44b884b069500e60f581650d561aa4054403582a2007c062802101e6037c107802b007600140678173011a1c14007826b19e602bc059803501d202e201ac70503d6054400289e707ee163c70a84cd076e4f3a015c01f02a205cc06280d527ea490c221863101e218dc387802b01be11b4007811f024209ac07b849d004203a44f3934b261900ae00f80d502a205cc221808f0c6200ec06b802b08a6))) (q (ReplayFast.packedGroup 4 0x160a9800508a6001a001c00102a2002c55d803b0e9e13c418a800307d20e7c0bd800900b614f40b98d90801300040a88abb001600ec18a817b073e13c406880f301be1e0c29f88cf10561f740de81730266364405d82611a49001e089804a800b1a1c00280092a2a002c067800702a6000455d800503fe002c00c400980160edc00080110016003c07380cf001a007c37192a31c4e0024044400d8002001c00580cf000a1b4c008800d001e004c08781612c0e141c1bd88870e1d004e00581610039003e0008005001a043c08481110022002c0038013001e089c0c5850704a6000400580cf02c2054c95181e11575003e000801301a2079c002800d02120444008800b019e001c02192772b0a495423b800f0002390c08580271555004e0688005001a043c084800b04aa0ee2006c0050da6001c25484670002001400391d500161b4c0a884ab090a033c006925501ce039405d800f801e0f5a006c001000a001c8ea86d32bda00340e682cb07820c5a006c0010016033c0b0853f14ee002452a8153157605e40064011800a1b4ca538001000e0014087810900161b4c53b8aaf00220ee400b8001000a035c384825501ce0b7448d80ee8023000400580cf155e00443848001000e0024238846b036629ac94c80328023001c00286d3002d) (q (ReplayFast.packedGroup 2 0x2b2002c005019e08840008a4100022954001800100b2000c0008aaf157e001c1148828800f000c0008abf065a47741ca8aaf0d3a14440658007072e45bc53583071521001e0008a9a800b000c00083e9157e1e4c55783bb11961eeca808a9a8007000454d8001000600ec6b884f1000a2aea001c03b0006) (ReplayFast.packedGroup 0 0x1154e000c000800523aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36785 : (runProg 6 (evenMask 217) (s36785,get4 s36785 0) p36785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h40 h60 h62 h80 h88 h91 h96 h100 h102 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z7092,(R u1 Z3 1)⟩,⟨(R Z720 u80 80),(R (R Z4683 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6074,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z127 65),Z3759,(R (R Z7418 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u24 Z994 24),(R Z4822 u8 8),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1894 u39 39),Z5414,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u100 Z2666 100),Z6276,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u103 Z335 103),(R (R (R Z4039 u8 8) u60 60) u124 124),Z7522,(R u103 Z335 103)⟩,⟨(R u24 Z1154 24),(R Z4957 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2185,(R (R Z5581 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u40 (R u24 Z2860 24) 40),Z6494,(R u40 (R u24 Z2860 24) 40),(R u40 (R u24 Z2860 24) 40)⟩⟩,⟨⟨Z530,(R Z4326 u96 96),Z530,Z530⟩,⟨Z1363,Z5087,Z1363,Z1363⟩,⟨(R u109 Z2320 109),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z6776,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R (R Z7196 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),(R Z4737 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1629 u16 16),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2527 49),Z6114,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3813,(R (R Z7447 u16 16) u80 80),(R u100 Z177 100)⟩,⟨Z1017,(R (R Z4852 u8 8) u96 96),Z1017,Z1017⟩,⟨(R u103 Z2021 103),(R Z5458 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2750,(R (R Z6313 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4112 u60 60) u124 124),Z7585,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1206 24),Z4986,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2215,Z5646,Z2215,Z2215⟩,⟨(R u113 Z2934 113),Z6544,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z563 u91 91),Z4406,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1421,Z5126,Z1421,Z1421⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5870 u60 60) u124 124),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R Z3315 u96 96) u124 124),Z6815,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R (R Z7293 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z920,(R (R (R Z4765 u8 8) u60 60) u124 124),Z920,Z920⟩,⟨(R u100 Z1754 100),Z5322,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2575,Z6164,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R (R Z7471 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u29 Z1044 29),(R Z4900 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2095 45),Z5499,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2811 u39 39),Z6350,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z478,(R (R Z4179 u60 60) u124 124),Z7702,Z478⟩,⟨(R Z1304 u91 91),(R Z5008 u96 96),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2243,(R Z5698 u91 91),Z2243,Z2243⟩,⟨Z3016,Z6584,Z3016,Z3016⟩⟩,⟨⟨Z593,(R (R (R Z4504 u60 60) u91 91) u124 124),Z593,Z593⟩,⟨(R u93 Z1484 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z5992,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3352,(R (R Z6939 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R (R Z7398 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z957,(R (R Z4788 u8 8) u96 96),Z957,Z957⟩,⟨(R u100 Z1847 100),(R (R Z5364 u96 96) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2613 113),Z6218,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,(R Z3990 u8 8),(R (R Z7487 u16 16) u80 80),Z290⟩,⟨Z1120,(R Z4928 u102 102),Z1120,Z1120⟩,⟨Z2159,(R (R (R Z5539 u60 60) u96 96) u124 124),Z2159,Z2159⟩,⟨Z2835,Z6412,Z2835,Z2835⟩⟩,⟨⟨Z502,Z4240,Z7843,Z502⟩,⟨Z1342,Z5050,Z1342,Z1342⟩,⟨(R u100 Z2283 100),(R Z5738 u96 96),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6660,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z618,(R Z4608 u102 102),Z618,Z618⟩,⟨Z1500,(R Z5213 u102 102),Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u104 104),Z6030,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3452,(R (R Z7072 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7106,(R u1 Z8 1)⟩,⟨Z741,(R (R Z4700 u60 60) u124 124),Z741,Z741⟩,⟨(R u29 Z1564 29),(R Z5254 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6082,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z139,Z3764,(R (R Z7422 u16 16) u80 80),Z139⟩,⟨Z998,(R (R Z4827 u8 8) u96 96),Z998,Z998⟩,⟨(R u40 Z1925 40),Z5426,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2676 u124 124),Z6284,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4052,Z7546,(R u103 Z342 103)⟩,⟨Z1186,Z4965,Z1186,Z1186⟩,⟨Z2189,(R (R (R Z5595 u60 60) u91 91) u124 124),Z2189,Z2189⟩,⟨Z2877,Z6508,Z2877,Z2877⟩⟩,⟨⟨Z537,Z4350,Z537,Z537⟩,⟨Z1376,Z5096,Z1376,Z1376⟩,⟨(R u109 Z2324 109),Z5842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 Z3268 62),(R (R Z6783 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R (R Z7200 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4744 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5299,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z6128,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z181,Z3821,(R (R Z7451 u16 16) u80 80),Z181⟩,⟨Z1024,(R (R Z4858 u8 8) u96 96),Z1024,Z1024⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5475 u102 102),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2764,(R (R Z6322 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z4134,Z7601,(R u65 Z440 65)⟩,⟨(R u24 Z1214 24),(R (R Z4991 u91 91) u96 96),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2223,(R (R Z5656 u91 91) u96 96),Z2223,Z2223⟩,⟨(R u62 Z2965 62),Z6552,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z568,(R Z4422 u91 91),Z568,Z568⟩,⟨Z1430,(R Z5137 u91 91),Z1430,Z1430⟩,⟨(R u109 Z2359 109),Z5962,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,Z6836,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R (R Z7298 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z924,(R Z4770 u8 8),Z924,Z924⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5329 u96 96),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3878,(R (R Z7475 u16 16) u80 80),Z244⟩,⟨(R u93 Z1082 93),(R Z4909 u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),Z5517,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2818,Z6368,Z2818,Z2818⟩⟩,⟨⟨Z486,Z4190,Z7760,Z486⟩,⟨Z1311,(R Z5024 u102 102),Z1311,Z1311⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z5704 u91 91),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3042,Z6592,Z3042,Z3042⟩⟩,⟨⟨Z600,(R Z4538 u96 96),Z600,Z600⟩,⟨(R u93 Z1488 93),Z5182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6004,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3359,(R (R Z6943 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R (R Z7404 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z962,(R Z4795 u8 8),Z962,Z962⟩,⟨(R u100 Z1854 100),(R (R (R Z5370 u60 60) u96 96) u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2617 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4006 u8 8) u96 96),Z7494,(R Z298 u102 102)⟩,⟨Z1139,Z4936,Z1139,Z1139⟩,⟨Z2170,(R Z5554 u102 102),Z2170,Z2170⟩,⟨(R u24 Z2844 24),Z6424,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z506,Z4250,Z506,Z506⟩,⟨Z1347,Z5057,Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R Z5743 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3216,Z6674,Z3216,Z3216⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4618 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5221,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6038,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3458,(R (R Z7077 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7164,(R u1 Z18 1)⟩,⟨(R Z747 u16 16),Z4720,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5261 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6090,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3773,(R (R Z7438 u16 16) u80 80),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1002 24),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u40 Z1936 40),(R (R Z5443 u91 91) u96 96),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2719 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4074 u91 91),Z7555,(R u103 Z346 103)⟩,⟨(R Z1195 u88 88),(R Z4970 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,(R (R (R Z5605 u60 60) u96 96) u124 124),Z2198,Z2198⟩,⟨(R (R Z2890 u88 88) u104 104),Z6518,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z545,(R (R Z4359 u60 60) u124 124),Z545,Z545⟩,⟨Z1383,(R Z5104 u96 96),Z1383,Z1383⟩,⟨Z2329,(R (R Z5851 u60 60) u124 124),Z2329,Z2329⟩,⟨(R u62 Z3278 62),(R (R Z6789 u16 16) u80 80),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7218,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4748 u8 8) u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5306,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6136,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3842,(R (R Z7456 u16 16) u80 80),(R u100 Z185 100)⟩,⟨Z1031,(R (R Z4875 u8 8) u102 102),Z1031,Z1031⟩,⟨(R u40 Z2044 40),(R Z5480 u102 102),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2783 u102 102),(R (R Z6332 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z455,(R Z4156 u102 102),Z7624,Z455⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4997 u91 91),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2235,(R (R Z5662 u91 91) u96 96),Z2235,Z2235⟩,⟨(R (R Z2993 u124 124) u126 126),Z6560,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z575,(R (R Z4458 u60 60) u124 124),Z575,Z575⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z5145 u60 60) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2383 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,Z6883,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R (R Z7304 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z929,(R (R Z4775 u8 8) u102 102),Z929,Z929⟩,⟨(R Z1791 u39 39),(R (R Z5337 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z6192,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z267,Z3882,(R (R Z7479 u16 16) u80 80),Z267⟩,⟨Z1095,(R (R Z4918 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2136,(R Z5526 u91 91),Z2136,Z2136⟩,⟨Z2822,Z6384,Z2822,Z2822⟩⟩,⟨⟨Z492,(R Z4212 u96 96),Z7781,Z492⟩,⟨Z1321,Z5038,Z1321,Z1321⟩,⟨Z2269,(R (R Z5720 u96 96) u102 102),Z2269,Z2269⟩,⟨(R (R Z3049 u91 91) u124 124),Z6636,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z607,(R Z4551 u96 96),Z607,Z607⟩,⟨(R u93 Z1492 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6012,Z2435,Z2435⟩,⟨Z3385,Z6987,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3730,(R (R Z7408 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z985,(R (R Z4802 u8 8) u96 96),Z985,Z985⟩,⟨(R u100 Z1864 100),(R (R Z5400 u60 60) u124 124),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2650 u60 60),Z6252,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4027 u8 8),Z7499,(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1144 u88 88),(R Z4941 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2177,Z5566,Z2177,Z2177⟩,⟨(R u24 Z2849 24),Z6432,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z510,Z4262,Z510,Z510⟩,⟨Z1352,(R (R Z5070 u60 60) u124 124),Z1352,Z1352⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z5751 u60 60) u96 96) u124 124),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3237 u61 61),Z6692,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4662 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),Z5229,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6050,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,(R (R Z7081 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R (R Z7191 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z768,(R Z4733 u8 8),Z768,Z768⟩,⟨(R u93 Z1595 93),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),Z6098,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z172,Z3797,(R (R Z7442 u16 16) u80 80),Z172⟩,⟨(R u24 Z1006 24),(R (R Z4845 u8 8) u91 91),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1949,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1949,Z1949⟩,⟨(R u62 Z2742 62),(R (R Z6308 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4099,Z7578,(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1199 u88 88),(R (R Z4976 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2210,Z5639,Z2210,Z2210⟩,⟨(R u113 Z2921 113),Z6530,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4386 u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1415,(R (R Z5112 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u45 Z2333 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3298,Z6799,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7262,(R u1 Z39 1)⟩,⟨Z905,(R (R Z4757 u8 8) u96 96),Z905,Z905⟩,⟨(R Z1735 u36 36),Z5314,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2555 113),Z6152,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3861,(R (R Z7460 u16 16) u80 80),Z194⟩,⟨(R Z1038 u88 88),(R Z4890 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 (R (R (R Z2055 u8 8) u36 36) u39 39) 40),Z5493,(R u40 (R (R (R Z2055 u8 8) u36 36) u39 39) 40),(R u40 (R (R (R Z2055 u8 8) u36 36) u39 39) 40)⟩,⟨Z2787,(R (R Z6342 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z471,Z4168,Z7692,Z471⟩,⟨Z1278,(R (R Z5003 u96 96) u102 102),Z1278,Z1278⟩,⟨Z2239,(R Z5693 u91 91),Z2239,Z2239⟩,⟨(R Z2997 u126 126),Z6576,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z585,(R Z4494 u91 91),Z585,Z585⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R (R Z5162 u60 60) u102 102) u124 124),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2395 45),Z5980,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,(R (R Z6933 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7314,(R u65 Z71 65)⟩,⟨Z934,(R Z4784 u8 8),Z934,Z934⟩,⟨(R u100 Z1799 100),(R (R Z5349 u60 60) u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2603 113),Z6200,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,(R Z3974 u8 8),(R (R Z7483 u16 16) u80 80),Z281⟩,⟨(R u24 Z1107 24),Z4923,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2151,(R Z5531 u91 91),Z2151,Z2151⟩,⟨(R u103 Z2830 103),Z6398,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z498,Z4230,Z7827,Z498⟩,⟨Z1330,(R (R Z5044 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2275,(R Z5733 u96 96),Z2275,Z2275⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6652,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4599 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5197 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2458 u16 16),Z6020,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3424,Z7054,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R (R Z7413 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u24 Z990 24),(R (R Z4814 u8 8) u91 91),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u100 Z1868 100),Z5407,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2654 u36 36) u60 60),Z6260,(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨Z331,(R Z4034 u8 8),Z7515,Z331⟩,⟨Z1148,Z4951,Z1148,Z1148⟩,⟨Z2181,Z5576,Z2181,Z2181⟩,⟨(R u24 Z2855 24),Z6440,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z519,(R (R Z4304 u60 60) u124 124),Z519,Z519⟩,⟨Z1356,(R Z5076 u91 91),Z1356,Z1356⟩,⟨(R u109 Z2316 109),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,Z6742,Z3258,Z3258⟩⟩,⟨⟨Z696,Z4671,Z696,Z696⟩,⟨(R u93 Z1532 93),Z5234,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6062,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z7086,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7093,(R u1 Z4 1)⟩,⟨(R Z721 u80 80),(R (R Z4684 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5247 u91 91) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6076,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3760,(R (R Z7419 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u24 Z995 24),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5416 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2667,Z6278,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4040 u8 8) u60 60) u124 124),Z7525,(R u103 Z336 103)⟩,⟨(R u24 Z1155 24),Z4961,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2186,(R (R Z5585 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2867,Z6496,Z2867,Z2867⟩⟩,⟨⟨Z531,(R Z4334 u102 102),Z531,Z531⟩,⟨Z1368,Z5088,Z1368,Z1368⟩,⟨(R u109 Z2321 109),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3264,(R (R Z6779 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7197 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z776,(R Z4738 u8 8),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6118,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,Z3816,(R (R Z7448 u16 16) u80 80),Z178⟩,⟨Z1018,(R (R Z4853 u8 8) u96 96),Z1018,Z1018⟩,⟨(R u103 Z2022 103),(R Z5459 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2751 62),(R (R Z6314 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4118,Z7587,(R u1 Z408 1)⟩,⟨(R u24 Z1208 24),Z4987,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2217,(R (R Z5647 u60 60) u124 124),Z2217,Z2217⟩,⟨Z2942,Z6546,Z2942,Z2942⟩⟩,⟨⟨(R Z564 u91 91),Z4407,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1424,(R (R Z5127 u91 91) u96 96),Z1424,Z1424⟩,⟨(R u45 Z2338 45),Z5954,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),Z6817,(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R Z7294 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z921,(R Z4767 u8 8),Z921,Z921⟩,⟨(R Z1763 u102 102),Z5323,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2576 49),Z6170,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R (R Z7472 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2110 109),(R (R Z5500 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2812 u39 39),Z6358,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z480,(R (R Z4180 u60 60) u124 124),Z7720,Z480⟩,⟨Z1307,(R (R (R Z5009 u60 60) u96 96) u124 124),Z1307,Z1307⟩,⟨Z2246,(R (R (R Z5699 u60 60) u91 91) u124 124),Z2246,Z2246⟩,⟨Z3018,Z6586,Z3018,Z3018⟩⟩,⟨⟨Z594,(R Z4510 u91 91),Z594,Z594⟩,⟨(R u93 Z1485 93),Z5177,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),Z5994,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3353,(R (R Z6940 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R (R Z7400 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z958,(R (R Z4790 u8 8) u102 102),Z958,Z958⟩,⟨(R u100 Z1848 100),(R Z5366 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2614 113),Z6220,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3992 u8 8),(R (R Z7488 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1127,Z4932,Z1127,Z1127⟩,⟨Z2161,(R Z5541 u96 96),Z2161,Z2161⟩,⟨Z2840,Z6414,Z2840,Z2840⟩⟩,⟨⟨Z503,(R (R Z4242 u60 60) u124 124),Z503,Z503⟩,⟨Z1344,(R (R Z5051 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u100 Z2286 100),(R Z5739 u96 96),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6664,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5216,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2484 u80 80),Z6032,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3454,(R (R Z7073 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7123,(R u1 Z9 1)⟩,⟨Z742,(R (R Z4710 u60 60) u124 124),Z742,Z742⟩,⟨(R u29 Z1565 29),(R (R (R Z5255 u60 60) u91 91) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6084,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z141,Z3765,(R (R Z7434 u16 16) u80 80),Z141⟩,⟨Z999,(R (R Z4829 u8 8) u102 102),Z999,Z999⟩,⟨(R u40 Z1927 40),(R (R Z5428 u60 60) u124 124),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2682 49),Z6288,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z4054,Z7549,Z343⟩,⟨Z1190,Z4966,Z1190,Z1190⟩,⟨Z2193,(R Z5597 u91 91),Z2193,Z2193⟩,⟨(R Z2887 u104 104),Z6510,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z539,Z4354,Z539,Z539⟩,⟨Z1380,Z5098,Z1380,Z1380⟩,⟨(R u109 Z2325 109),Z5843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3272,(R (R Z6786 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R (R Z7201 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4745 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5300 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6130,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3823,(R (R Z7452 u16 16) u80 80),(R u100 Z182 100)⟩,⟨Z1025,(R (R Z4869 u8 8) u102 102),Z1025,Z1025⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5476 u102 102),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2773,(R (R Z6326 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z441 65),Z4136,Z7614,(R u65 Z441 65)⟩,⟨(R u24 Z1216 24),(R (R Z4993 u91 91) u102 102),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2224,(R (R Z5657 u91 91) u96 96),Z2224,Z2224⟩,⟨(R Z2970 u60 60),Z6554,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z569,(R Z4426 u96 96),Z569,Z569⟩,⟨(R Z1439 u60 60),(R Z5141 u96 96),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2362 109),Z5964,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,Z6838,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R (R Z7300 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z925,(R Z4771 u8 8),Z925,Z925⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5331 u102 102),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2586 49),Z6178,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z3879,(R (R Z7476 u16 16) u80 80),Z247⟩,⟨(R u93 Z1083 93),(R Z4910 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),(R (R Z5518 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2819 103),Z6374,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z488,Z4195,Z7763,Z488⟩,⟨Z1315,(R Z5025 u102 102),Z1315,Z1315⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R (R Z5706 u60 60) u91 91) u124 124),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R Z3046 u124 124),Z6594,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z601,(R (R (R Z4542 u60 60) u96 96) u124 124),Z601,Z601⟩,⟨(R u93 Z1489 93),Z5183,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6006,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3373,(R (R Z6944 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3725,(R (R Z7405 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z969,(R (R (R Z4796 u8 8) u60 60) u124 124),Z969,Z969⟩,⟨(R u100 Z1858 100),(R Z5383 u102 102),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2626,Z6238,Z2626,Z2626⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4013 u8 8) u102 102),Z7495,(R Z299 u102 102)⟩,⟨Z1140,Z4938,Z1140,Z1140⟩,⟨Z2171,(R Z5555 u102 102),Z2171,Z2171⟩,⟨(R u40 Z2846 40),Z6426,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z507,Z4254,Z507,Z507⟩,⟨Z1348,Z5058,Z1348,Z1348⟩,⟨(R u45 Z2302 45),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3232 u61 61),Z6676,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4620 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5223 u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6040,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R (R Z7078 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7169,(R u65 Z19 65)⟩,⟨(R Z748 u16 16),(R (R Z4726 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5262 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2520 113),Z6092,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3793,(R (R Z7439 u16 16) u80 80),(R Z165 u36 36)⟩,⟨Z1003,(R Z4837 u8 8),Z1003,Z1003⟩,⟨(R u40 Z1937 40),(R Z5447 u91 91),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2720 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z347,(R Z4077 u96 96),Z7556,Z347⟩,⟨(R Z1196 u88 88),Z4973,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,(R Z5620 u102 102),Z2199,Z2199⟩,⟨(R (R Z2891 u88 88) u104 104),Z6520,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z547,(R (R Z4360 u60 60) u124 124),Z547,Z547⟩,⟨Z1386,Z5109,Z1386,Z1386⟩,⟨(R u45 Z2330 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 Z3279 62),(R (R Z6790 u16 16) u80 80),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7245,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4750 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R (R Z5307 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6142,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3843,(R (R Z7457 u16 16) u80 80),(R u100 Z186 100)⟩,⟨Z1035,(R Z4885 u8 8),Z1035,Z1035⟩,⟨(R u40 (R (R Z2051 u36 36) u39 39) 40),Z5488,(R u40 (R (R Z2051 u36 36) u39 39) 40),(R u40 (R (R Z2051 u36 36) u39 39) 40)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z6334 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z459,Z4162,Z7629,Z459⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4998 u91 91),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2236,(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),Z2236,Z2236⟩,⟨(R (R Z2994 u124 124) u126 126),Z6562,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z579,(R (R Z4459 u60 60) u124 124),Z579,Z579⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R Z5147 u96 96),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2385 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,(R (R Z6902 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R (R Z7305 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z930,(R Z4777 u8 8),Z930,Z930⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z5340 u91 91),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u49 Z2590 49),Z6194,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3883,(R (R Z7480 u16 16) u80 80),(R Z270 u8 8)⟩,⟨(R u24 Z1096 24),Z4920,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2138,(R Z5527 u91 91),Z2138,Z2138⟩,⟨(R u103 Z2823 103),Z6386,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z495,(R Z4218 u102 102),Z7782,Z495⟩,⟨Z1322,(R (R Z5039 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u100 Z2270 100),(R (R Z5721 u96 96) u102 102),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6638,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z611,(R Z4594 u102 102),Z611,Z611⟩,⟨(R u93 Z1493 93),Z5193,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u40 Z2440 40),Z6014,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3412,Z6989,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z113,Z3733,(R (R Z7409 u16 16) u80 80),Z113⟩,⟨(R Z986 u91 91),(R (R Z4804 u8 8) u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5402,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2651 u36 36),Z6254,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z328,(R Z4028 u8 8),Z7500,Z328⟩,⟨(R Z1145 u88 88),Z4946,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2178,Z5568,Z2178,Z2178⟩,⟨(R u40 (R u24 Z2850 24) 40),Z6434,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨Z511,(R Z4280 u102 102),Z511,Z511⟩,⟨Z1353,Z5072,Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R Z5798 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,Z6694,Z3242,Z3242⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4663 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5230,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2502 49),Z6052,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3467,Z7082,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z7192 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),(R Z4734 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5267 u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u49 Z2524 49),Z6106,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z173,Z3799,(R (R Z7443 u16 16) u80 80),Z173⟩,⟨(R u24 Z1007 24),(R (R (R (R Z4846 u8 8) u60 60) u91 91) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z2016 103),(R Z5453 u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2743 62),(R (R Z6309 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4108,Z7581,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1202 24),Z4978,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2211,(R (R Z5640 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z6534,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z560,(R Z4388 u102 102),Z560,Z560⟩,⟨Z1416,Z5114,Z1416,Z1416⟩,⟨(R u45 Z2334 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),Z6803,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7275,(R u1 Z40 1)⟩,⟨Z906,(R (R Z4759 u8 8) u102 102),Z906,Z906⟩,⟨(R Z1736 u36 36),(R Z5316 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2556 113),Z6154,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R (R Z7468 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z4891 u8 8) u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u40 (R (R Z2056 u8 8) u36 36) 40),Z5495,(R u40 (R (R Z2056 u8 8) u36 36) 40),(R u40 (R (R Z2056 u8 8) u36 36) 40)⟩,⟨Z2796,(R (R Z6344 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z472,Z4172,Z7694,Z472⟩,⟨(R u93 Z1286 93),(R Z5005 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R Z5694 u91 91),Z2240,Z2240⟩,⟨(R (R Z2998 u124 124) u126 126),Z6578,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4498 u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5164 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),Z5986,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3339,(R (R Z6935 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z7317,Z87⟩,⟨Z936,(R Z4785 u8 8),Z936,Z936⟩,⟨(R u100 Z1800 100),(R (R Z5352 u91 91) u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2604 113),Z6210,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,(R Z3980 u8 8),(R (R Z7484 u16 16) u80 80),Z284⟩,⟨(R u24 Z1108 24),Z4924,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2152,(R Z5535 u96 96),Z2152,Z2152⟩,⟨Z2831,Z6406,Z2831,Z2831⟩⟩,⟨⟨Z499,Z4232,Z7832,Z499⟩,⟨Z1335,Z5046,Z1335,Z1335⟩,⟨(R u100 Z2277 100),(R Z5734 u96 96),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6654,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z615,(R Z4602 u102 102),Z615,Z615⟩,⟨(R u93 Z1497 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2467,Z6022,Z2467,Z2467⟩,⟨Z3427,(R (R Z7068 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R (R Z7414 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z991,(R (R Z4815 u8 8) u96 96),Z991,Z991⟩,⟨(R (R u100 Z1869 100) u104 104),Z5408,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u100 Z2660 100),Z6268,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z332,(R Z4036 u8 8),Z7516,Z332⟩,⟨(R u24 Z1149 24),Z4952,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2182,Z5577,Z2182,Z2182⟩,⟨(R u40 (R u24 Z2856 24) 40),Z6442,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨Z522,Z4310,Z522,Z522⟩,⟨Z1357,(R Z5077 u96 96),Z1357,Z1357⟩,⟨(R u109 Z2317 109),(R Z5806 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,(R (R Z6749 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z715,Z4679,Z715,Z715⟩,⟨(R u93 Z1534 93),(R Z5236 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z6064,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,Z7088,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z7094,(R u1 Z6 1)⟩,⟨Z722,(R (R Z4698 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1556 29),(R Z5251 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6078,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3762,(R (R Z7420 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u24 Z996 24),(R Z4825 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5420 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u100 Z2670 100),Z6280,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z340,(R Z4046 u8 8),Z7532,Z340⟩,⟨(R u24 Z1158 24),Z4962,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2187,(R (R Z5587 u91 91) u96 96),Z2187,Z2187⟩,⟨Z2868,Z6500,Z2868,Z2868⟩⟩,⟨⟨Z535,(R Z4336 u102 102),Z535,Z535⟩,⟨Z1369,(R Z5090 u91 91),Z1369,Z1369⟩,⟨(R u109 Z2322 109),Z5839,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3266 62),(R (R Z6780 u16 16) u80 80),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R (R Z7198 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4739 u8 8) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5295 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6120,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z179,Z3818,(R (R Z7449 u16 16) u80 80),Z179⟩,⟨Z1019,(R (R Z4855 u8 8) u96 96),Z1019,Z1019⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5460 u96 96),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u62 Z2754 62),(R (R Z6316 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4122,Z7588,(R u1 Z420 1)⟩,⟨(R u24 Z1210 24),(R (R Z4988 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2219,(R (R Z5651 u60 60) u124 124),Z2219,Z2219⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4408,Z565,Z565⟩,⟨Z1425,(R Z5131 u91 91),Z1425,Z1425⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5956,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3317,Z6829,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R (R Z7296 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z922,(R Z4768 u8 8),Z922,Z922⟩,⟨Z1765,(R (R Z5324 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R (R Z7473 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z4904,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2115 109),(R (R Z5503 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2816 103),Z6362,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z481,Z4186,Z7722,Z481⟩,⟨Z1309,(R Z5011 u96 96),Z1309,Z1309⟩,⟨Z2249,(R Z5701 u91 91),Z2249,Z2249⟩,⟨(R Z3020 u60 60),Z6588,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z595,(R Z4511 u91 91),Z595,Z595⟩,⟨(R u93 Z1486 93),Z5179,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5996,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3355,(R (R Z6941 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R (R Z7401 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z959,(R Z4792 u8 8),Z959,Z959⟩,⟨(R u100 Z1852 100),(R Z5367 u96 96),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2615 113),Z6228,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3994 u8 8),Z7490,(R Z296 u102 102)⟩,⟨Z1128,Z4933,Z1128,Z1128⟩,⟨Z2165,(R Z5552 u102 102),Z2165,Z2165⟩,⟨Z2841,Z6416,Z2841,Z2841⟩⟩,⟨⟨Z504,(R (R Z4243 u60 60) u124 124),Z504,Z504⟩,⟨Z1345,Z5053,Z1345,Z1345⟩,⟨(R Z2291 u124 124),(R (R (R Z5740 u60 60) u96 96) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6668,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5218,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6034,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3455,(R (R Z7075 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3553,Z7125,(R u1 Z11 1)⟩,⟨(R Z745 u16 16),(R (R Z4711 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5257 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6086,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3767,(R (R Z7435 u16 16) u80 80),(R Z162 u8 8)⟩,⟨(R u24 Z1000 24),(R Z4831 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1931,Z5438,Z1931,Z1931⟩,⟨(R u113 Z2708 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4070,Z7551,(R u103 Z344 103)⟩,⟨Z1191,(R Z4967 u91 91),Z1191,Z1191⟩,⟨Z2195,(R Z5602 u96 96),Z2195,Z2195⟩,⟨(R Z2888 u88 88),Z6512,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z542,(R (R Z4357 u60 60) u124 124),Z542,Z542⟩,⟨Z1381,(R (R Z5099 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2326 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3273,(R (R Z6787 u16 16) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z7206,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4746 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5302,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6132,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3824,(R (R Z7454 u16 16) u80 80),(R u100 Z183 100)⟩,⟨Z1029,(R (R Z4872 u8 8) u102 102),Z1029,Z1029⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5477 u102 102),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z6328 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4137,Z7618,(R u65 Z446 65)⟩,⟨(R u24 Z1219 24),(R Z4995 u91 91),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2225,(R (R Z5659 u91 91) u96 96),Z2225,Z2225⟩,⟨Z2982,Z6556,Z2982,Z2982⟩⟩,⟨⟨Z573,(R Z4436 u102 102),Z573,Z573⟩,⟨Z1453,(R Z5142 u96 96),Z1453,Z1453⟩,⟨(R (R Z2381 u102 102) u126 126),Z5966,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3321,Z6873,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R (R Z7302 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z926,(R (R Z4772 u8 8) u91 91),Z926,Z926⟩,⟨(R (R Z1788 u36 36) u39 39),Z5335,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u49 Z2587 49),Z6182,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z256,Z3880,(R (R Z7477 u16 16) u80 80),Z256⟩,⟨(R u93 Z1088 93),Z4916,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2128 109),(R (R Z5521 u91 91) u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2820,Z6378,Z2820,Z2820⟩⟩,⟨⟨Z489,(R Z4206 u91 91),Z7776,Z489⟩,⟨Z1316,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1316,Z1316⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z5718 u96 96) u102 102),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R (R Z3047 u91 91) u124 124),Z6596,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z605,(R (R (R Z4543 u60 60) u96 96) u124 124),Z605,Z605⟩,⟨(R u93 Z1490 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6008,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3375,(R (R Z6945 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R (R Z7406 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z983 u91 91),(R Z4798 u8 8),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u100 Z1859 100),(R Z5386 u102 102),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2628,Z6242,Z2628,Z2628⟩⟩,⟨⟨Z300,(R (R Z4015 u8 8) u102 102),Z7497,Z300⟩,⟨(R Z1142 u88 88),Z4939,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2175,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2175,Z2175⟩,⟨(R u24 Z2847 24),Z6428,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z508,Z4256,Z508,Z508⟩,⟨Z1349,(R Z5062 u96 96),Z1349,Z1349⟩,⟨(R u45 Z2306 45),(R Z5746 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3234 u61 61),Z6680,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4658,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5224 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3462,(R (R Z7079 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,(R (R Z7173 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z750,(R (R Z4727 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1593 93),(R Z5263 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z6094,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3794,(R (R Z7440 u16 16) u80 80),(R (R Z166 u8 8) u36 36)⟩,⟨Z1004,(R (R (R Z4838 u8 8) u91 91) u96 96),Z1004,Z1004⟩,⟨(R u40 Z1940 40),(R Z5448 u91 91),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2731,(R (R Z6300 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z380,(R Z4078 u96 96),Z7558,Z380⟩,⟨(R Z1197 u88 88),Z4974,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2205,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2205,Z2205⟩,⟨(R (R Z2892 u88 88) u104 104),Z6524,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z551,(R Z4374 u91 91),Z551,Z551⟩,⟨Z1413,Z5110,Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 Z3280 62),(R (R Z6791 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7254,(R u1 Z37 1)⟩,⟨Z883,(R Z4752 u8 8),Z883,Z883⟩,⟨(R Z1733 u36 36),(R (R Z5311 u60 60) u124 124),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2553 113),Z6146,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3850,(R (R Z7458 u16 16) u80 80),(R u100 Z187 100)⟩,⟨(R Z1036 u88 88),(R (R (R Z4886 u8 8) u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 (R (R (R Z2052 u8 8) u36 36) u39 39) 40),Z5490,(R u40 (R (R (R Z2052 u8 8) u36 36) u39 39) 40),(R u40 (R (R (R Z2052 u8 8) u36 36) u39 39) 40)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6336 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z460,Z4164,Z7688,Z460⟩,⟨Z1254,(R (R (R Z4999 u60 60) u91 91) u124 124),Z1254,Z1254⟩,⟨Z2237,(R (R (R Z5690 u60 60) u91 91) u124 124),Z2237,Z2237⟩,⟨(R (R Z2995 u124 124) u126 126),Z6564,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z580,(R (R Z4470 u91 91) u96 96),Z580,Z580⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5160 u102 102),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2386 45),Z5974,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,(R (R Z6917 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R (R Z7306 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z932,(R (R (R Z4781 u8 8) u60 60) u124 124),Z932,Z932⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z5341 u96 96),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u49 Z2591 49),Z6196,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z3885,(R (R Z7481 u16 16) u80 80),Z275⟩,⟨(R u24 Z1099 24),Z4921,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2146,(R Z5528 u91 91),Z2146,Z2146⟩,⟨(R u103 Z2827 103),Z6390,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z496,(R Z4219 u102 102),Z7788,Z496⟩,⟨Z1323,Z5042,Z1323,Z1323⟩,⟨Z2272,(R (R (R (R Z5722 u60 60) u96 96) u102 102) u124 124),Z2272,Z2272⟩,⟨(R Z3051 u91 91),Z6640,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4595 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),Z5194,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u40 Z2443 40),Z6016,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3413,Z7028,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R (R Z7410 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z988 u91 91),(R Z4809 u8 8),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5404,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6256,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z329,(R Z4030 u8 8),Z7512,Z329⟩,⟨Z1146,Z4948,Z1146,Z1146⟩,⟨Z2179,(R (R Z5569 u60 60) u124 124),Z2179,Z2179⟩,⟨(R u40 Z2852 40),Z6436,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z512,Z4288,Z512,Z512⟩,⟨Z1354,Z5073,Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3244,Z6696,Z3244,Z3244⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4664 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5231,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2505 49),Z6058,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,Z7084,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R (R Z7193 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R Z4735 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 Z1611 24),(R Z5278 u102 102),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2525 49),Z6108,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3800,(R (R Z7444 u16 16) u80 80),(R u100 Z174 100)⟩,⟨(R u24 Z1008 24),(R (R Z4848 u8 8) u91 91),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z2019 103),(R (R Z5455 u96 96) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2748 62),(R (R Z6310 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4110 u60 60) u124 124),Z7582,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1203 24),(R Z4979 u91 91),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2212,Z5642,Z2212,Z2212⟩,⟨(R u113 Z2928 113),Z6536,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z561 u91 91),Z4402,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1418,Z5122,Z1418,Z1418⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5865,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),Z6805,(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7284,(R u1 Z41 1)⟩,⟨Z907,(R Z4761 u8 8),Z907,Z907⟩,⟨(R u100 Z1752 100),(R Z5318 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3868,(R (R Z7469 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z4895 u8 8) u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2083,(R (R Z5496 u60 60) u124 124),Z2083,Z2083⟩,⟨(R Z2808 u39 39),(R (R Z6346 u16 16) u80 80),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z475,Z4176,Z7698,Z475⟩,⟨(R u93 Z1287 93),(R Z5006 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,(R (R (R Z5695 u60 60) u91 91) u124 124),Z2241,Z2241⟩,⟨Z2999,Z6580,Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4502 u60 60) u91 91) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1473 29),Z5172,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z5988,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3340,(R (R Z6936 u16 16) u80 80),Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z7351,Z88⟩,⟨Z941,(R Z4786 u8 8),Z941,Z941⟩,⟨(R u103 Z1809 103),(R (R (R Z5360 u60 60) u91 91) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),Z6212,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,(R Z3982 u8 8),(R (R Z7485 u16 16) u80 80),Z285⟩,⟨(R u24 Z1111 24),(R Z4925 u91 91),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2156,(R Z5536 u96 96),Z2156,Z2156⟩,⟨(R u103 Z2832 103),Z6408,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z500,Z4234,Z7833,Z500⟩,⟨Z1337,Z5047,Z1337,Z1337⟩,⟨(R u100 Z2279 100),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 Z3169 62),Z6656,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4604 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1498 93),Z5208,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2473,Z6024,Z2473,Z2473⟩,⟨Z3434,(R (R Z7069 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R (R Z7416 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z992,(R (R Z4817 u8 8) u102 102),Z992,Z992⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z5409 u60 60) u124 124),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2661,Z6270,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z333 103),(R (R (R Z4037 u8 8) u60 60) u124 124),Z7519,(R u103 Z333 103)⟩,⟨(R u24 Z1151 24),(R Z4954 u91 91),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2183,(R (R Z5578 u60 60) u124 124),Z2183,Z2183⟩,⟨(R u24 Z2858 24),Z6444,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z524,Z4314,Z524,Z524⟩,⟨Z1358,Z5081,Z1358,Z1358⟩,⟨(R u109 Z2318 109),(R Z5807 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,Z6758,Z3260,Z3260⟩⟩,⟨⟨(R Z718 u80 80),Z4680,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1552 u96 96) u126 126),(R Z5238 u102 102),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2509 113),Z6066,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,Z7089,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,Z7101,(R u1 Z7 1)⟩,⟨Z724,(R (R Z4699 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1557 29),(R Z5253 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z6080,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3763,(R (R Z7421 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z997,(R (R Z4826 u8 8) u91 91),Z997,Z997⟩,⟨(R u109 Z1917 109),Z5425,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u100 Z2673 100),Z6282,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R u103 Z341 103),Z4050,Z7533,(R u103 Z341 103)⟩,⟨Z1164,(R (R Z4963 u60 60) u124 124),Z1164,Z1164⟩,⟨Z2188,(R Z5593 u91 91),Z2188,Z2188⟩,⟨Z2871,Z6506,Z2871,Z2871⟩⟩,⟨⟨Z536,Z4342,Z536,Z536⟩,⟨Z1370,(R Z5093 u102 102),Z1370,Z1370⟩,⟨(R u109 Z2323 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 Z3267 62),(R (R Z6782 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R (R Z7199 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4740 u8 8) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5298,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6126,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3820,(R (R Z7450 u16 16) u80 80),(R u100 Z180 100)⟩,⟨Z1023,(R (R (R (R Z4856 u8 8) u60 60) u96 96) u124 124),Z1023,Z1023⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z5461 u60 60) u96 96) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2757,(R (R Z6321 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z4124,Z7599,(R u65 Z434 65)⟩,⟨(R u24 Z1212 24),Z4990,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2220,(R (R (R Z5654 u91 91) u96 96) u102 102),Z2220,Z2220⟩,⟨(R u62 Z2952 62),Z6550,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z567,(R (R Z4410 u60 60) u124 124),Z567,Z567⟩,⟨Z1427,(R (R (R Z5135 u60 60) u91 91) u124 124),Z1427,Z1427⟩,⟨(R u109 Z2356 109),Z5960,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z6832,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R (R Z7297 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z923,(R Z4769 u8 8),Z923,Z923⟩,⟨Z1785,(R Z5328 u91 91),Z1785,Z1785⟩,⟨(R u49 Z2578 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R (R Z7474 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z4907,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),(R (R Z5507 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,Z6366,Z2817,Z2817⟩⟩,⟨⟨Z483,Z4187,Z7738,Z483⟩,⟨Z1310,(R Z5023 u102 102),Z1310,Z1310⟩,⟨Z2255,(R (R (R Z5702 u60 60) u91 91) u124 124),Z2255,Z2255⟩,⟨Z3037,Z6590,Z3037,Z3037⟩⟩,⟨⟨Z599,(R Z4534 u96 96),Z599,Z599⟩,⟨(R u93 Z1487 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6002,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,(R (R Z6942 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R (R Z7402 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z960,(R Z4793 u8 8),Z960,Z960⟩,⟨(R u100 Z1853 100),(R Z5368 u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2616 113),Z6230,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4002 u8 8) u91 91),Z7492,(R Z297 u102 102)⟩,⟨Z1131,(R (R Z4934 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2166,(R Z5553 u102 102),Z2166,Z2166⟩,⟨(R u40 Z2843 40),Z6422,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z505,(R (R Z4244 u60 60) u124 124),Z505,Z505⟩,⟨Z1346,(R (R Z5055 u60 60) u124 124),Z1346,Z1346⟩,⟨(R u45 Z2297 45),(R Z5742 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,Z6672,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6036,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3456,(R (R Z7076 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3555,Z7158,(R u1 Z16 1)⟩,⟨(R Z746 u16 16),(R (R Z4712 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5259 u96 96) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6088,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3769,(R (R Z7437 u16 16) u80 80),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 Z1001 24),(R Z4834 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1934,(R (R Z5440 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2714 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4073 u91 91),Z7553,(R u103 Z345 103)⟩,⟨Z1193,(R Z4968 u96 96),Z1193,Z1193⟩,⟨Z2197,(R Z5603 u96 96),Z2197,Z2197⟩,⟨(R (R Z2889 u88 88) u104 104),Z6516,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z543,(R (R Z4358 u60 60) u124 124),Z543,Z543⟩,⟨Z1382,(R Z5103 u91 91),Z1382,Z1382⟩,⟨(R u109 Z2328 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3274,(R (R Z6788 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7209,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4747 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5304 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6134,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z184,Z3830,(R (R Z7455 u16 16) u80 80),Z184⟩,⟨Z1030,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z1030,Z1030⟩,⟨(R u103 Z2029 103),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2782 u126 126),(R (R Z6330 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,Z7622,(R u65 Z447 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4996 u91 91),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2229,(R (R (R (R Z5660 u60 60) u91 91) u96 96) u124 124),Z2229,Z2229⟩,⟨Z2992,Z6558,Z2992,Z2992⟩⟩,⟨⟨Z574,Z4442,Z574,Z574⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z5143 u96 96),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨Z2382,Z5968,Z2382,Z2382⟩,⟨Z3323,Z6875,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R (R Z7303 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z927,(R (R Z4773 u8 8) u96 96),Z927,Z927⟩,⟨(R Z1789 u36 36),Z5336,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2588 49),Z6184,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z265,Z3881,(R (R Z7478 u16 16) u80 80),Z265⟩,⟨Z1091,Z4917,Z1091,Z1091⟩,⟨Z2133,(R Z5525 u91 91),Z2133,Z2133⟩,⟨(R u103 Z2821 103),Z6382,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z491,(R Z4211 u96 96),Z7777,Z491⟩,⟨Z1317,Z5036,Z1317,Z1317⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z5719 u96 96) u102 102),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R (R Z3048 u91 91) u124 124),Z6632,(R (R Z3048 u91 91) u124 124),(R (R Z3048 u91 91) u124 124)⟩⟩,⟨⟨Z606,(R (R (R Z4544 u60 60) u96 96) u124 124),Z606,Z606⟩,⟨(R u93 Z1491 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z6010,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3382,Z6982,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R (R Z7407 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z984 u91 91),(R Z4799 u8 8),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u100 Z1860 100),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6244,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4016 u8 8) u102 102),Z7498,(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1143 u88 88),(R Z4940 u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2176,(R Z5558 u102 102),Z2176,Z2176⟩,⟨(R u40 Z2848 40),Z6430,(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨Z509,Z4258,Z509,Z509⟩,⟨Z1350,Z5069,Z1350,Z1350⟩,⟨(R u45 Z2308 45),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3235 u61 61),Z6690,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z671,Z4660,Z671,Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5226 u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2495 49),Z6046,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,(R (R Z7080 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7188 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z767,(R (R Z4728 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1594 93),(R Z5264 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z6096,Z2522,Z2522⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3795,(R (R Z7441 u16 16) u80 80),(R (R Z167 u8 8) u36 36)⟩,⟨Z1005,(R (R (R Z4840 u8 8) u91 91) u102 102),Z1005,Z1005⟩,⟨Z1943,(R Z5450 u91 91),Z1943,Z1943⟩,⟨Z2734,(R (R Z6306 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4094,Z7561,(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1198 u88 88),Z4975,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,(R (R Z5635 u60 60) u124 124),Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z6525,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,(R Z4378 u96 96),Z556,Z556⟩,⟨Z1414,Z5111,Z1414,Z1414⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5859,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3284,(R (R Z6792 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7258,(R u1 Z38 1)⟩,⟨Z904,(R Z4755 u8 8),Z904,Z904⟩,⟨(R Z1734 u36 36),Z5313,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2554 113),Z6148,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z188,Z3854,(R (R Z7459 u16 16) u80 80),Z188⟩,⟨(R Z1037 u88 88),(R Z4888 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 (R (R (R Z2053 u8 8) u36 36) u39 39) 40),(R (R Z5491 u60 60) u124 124),(R u40 (R (R (R Z2053 u8 8) u36 36) u39 39) 40),(R u40 (R (R (R Z2053 u8 8) u36 36) u39 39) 40)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z6337 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z465,Z4167,Z7690,Z465⟩,⟨(R u29 Z1255 29),(R Z5001 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,(R Z5692 u91 91),Z2238,Z2238⟩,⟨(R Z2996 u124 124),Z6566,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z581,(R (R Z4472 u91 91) u96 96),Z581,Z581⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),(R Z5161 u102 102),(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2394 45),Z5978,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,(R (R Z6932 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7311,(R u65 Z70 65)⟩,⟨Z933,(R Z4783 u8 8),Z933,Z933⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5345,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2602 113),Z6198,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z3886,(R (R Z7482 u16 16) u80 80),Z276⟩,⟨(R u24 Z1106 24),Z4922,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2150,(R (R (R Z5529 u60 60) u91 91) u124 124),Z2150,Z2150⟩,⟨Z2828,Z6394,Z2828,Z2828⟩⟩,⟨⟨Z497,Z4226,Z7824,Z497⟩,⟨Z1327,Z5043,Z1327,Z1327⟩,⟨(R u100 Z2273 100),(R Z5732 u96 96),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6650,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4596 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5196 u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u40 Z2452 40),Z6018,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3417,Z7039,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R (R Z7412 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z989,(R (R (R Z4810 u8 8) u60 60) u124 124),Z989,Z989⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5405 u60 60) u124 124),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2653 u36 36) u60 60),Z6258,(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4032 u8 8),Z7513,(R u103 Z330 103)⟩,⟨(R Z1147 u88 88),(R (R Z4949 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2180,(R (R Z5574 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u24 Z2853 24),Z6438,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z518,(R (R Z4302 u60 60) u124 124),Z518,Z518⟩,⟨Z1355,Z5075,Z1355,Z1355⟩,⟨(R u109 Z2315 109),(R Z5801 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3246,Z6735,Z3246,Z3246⟩⟩,⟨⟨(R Z695 u16 16),Z4670,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6060,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z7085,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7195 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R Z4736 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u24 Z1624 24),(R Z5281 u102 102),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2526 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3811,(R (R Z7446 u16 16) u80 80),(R u100 Z176 100)⟩,⟨Z1009,(R (R (R Z4850 u8 8) u96 96) u102 102),Z1009,Z1009⟩,⟨(R u103 Z2020 103),(R Z5457 u96 96),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u62 Z2749 62),(R (R Z6312 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4111 u60 60) u124 124),Z7583,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1205 24),(R Z4980 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2214,(R (R Z5644 u60 60) u124 124),Z2214,Z2214⟩,⟨(R u113 Z2933 113),Z6542,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u91 91),Z4405,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1419,(R (R Z5124 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u45 Z2336 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3314 u96 96) u126 126),Z6808,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7287,(R u1 Z42 1)⟩,⟨Z908,(R Z4764 u8 8),Z908,Z908⟩,⟨(R u100 Z1753 100),Z5321,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2558 113),Z6162,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R (R Z7470 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1042,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1042,Z1042⟩,⟨(R u45 Z2084 45),Z5498,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2810 u39 39),(R (R Z6348 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z477,(R (R Z4178 u60 60) u124 124),Z7700,Z477⟩,⟨(R u93 Z1299 93),(R Z5007 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R Z5697 u91 91),Z2242,Z2242⟩,⟨Z3011,Z6582,Z3011,Z3011⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4503 u60 60) u91 91) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5174,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5990,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3351,(R (R Z6937 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,Z7380,(R u1 Z89 1)⟩,⟨Z955,(R (R Z4787 u8 8) u91 91),Z955,Z955⟩,⟨(R u100 Z1846 100),(R Z5362 u91 91),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2612 113),Z6216,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,(R Z3986 u8 8),(R (R Z7486 u16 16) u80 80),Z287⟩,⟨Z1114,(R Z4926 u96 96),Z1114,Z1114⟩,⟨Z2158,(R Z5537 u96 96),Z2158,Z2158⟩,⟨(R u103 Z2833 103),Z6410,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z501,Z4238,Z7834,Z501⟩,⟨Z1341,(R (R Z5048 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2281,(R Z5737 u96 96),Z2281,Z2281⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6658,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4606 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5211 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2482 u104 104),Z6026,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3451,(R (R Z7071 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R (R Z7417 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z993,(R Z4819 u8 8),Z993,Z993⟩,⟨Z1871,(R (R Z5412 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u100 Z2664 100),Z6272,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z334,(R (R (R Z4038 u8 8) u60 60) u124 124),Z7521,Z334⟩,⟨(R u24 Z1152 24),(R Z4955 u96 96),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2184,Z5580,Z2184,Z2184⟩,⟨(R u40 (R u24 Z2859 24) 40),Z6448,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨Z525,Z4316,Z525,Z525⟩,⟨Z1359,(R (R Z5085 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u109 Z2319 109),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R (R Z6764 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4682 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,Z5243,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6068,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3501,Z7091,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36785 ok36785)
