import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s29439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 9003074076237361938520) (lf 57349)) (node (lf 90673421238059478307651620) (lf 1008889885857398808) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062962225558880396) (lf 85222217875478) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 8560181044298291658772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1646737) (lf 13423108168) (lf 1646737) (lf 1646737)) (node (lf 134702591025317) (lf 123156980039726) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 138004682096688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280365750) (lf 7231871364596804927524) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14161436819) (lf 963875879145463872) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 918839882200645662) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 1130537662727225452) (lf 6510338079) (lf 6510338079)) (node (lf 9482770506746634698944) (lf 1153022670817132582) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 2080579601) (lf 1080943082922557456) (lf 2080579601) (lf 2080579601)) (node (lf 1613893) (lf 9372081006510169096264) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 8560027918612425900046) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 1153029269094957112) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 819744752043212816) (lf 1153056760375722092) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 7527091320773662916632) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510190665) (lf 747687708499165220) (lf 6510190665) (lf 6510190665)) (node (lf 62129856913457) (lf 7969732112650693017622) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95117487743115) (lf 16107724912) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633159703) (lf 139650191573046) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972287513) (lf 140754334187576) (lf 48933972287513) (lf 48933972287513)) (node (lf 1693418338862825528) (lf 1107975676205858852) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 30238650343447) (lf 131948912214083) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575925) (lf 8265006130714777223212) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095064) (lf 6051207673089068548108) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244303) (lf 9076897053841562697766) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 7379508356586416799760) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 882790748511567884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 1153022669206519822) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 1153051259327840312) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 1144003925214478352) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672337) (lf 9371864807339775852568) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1098968479434702884) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 1071939182068629526) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603750407) (lf 138546787147806) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653869361651925142) (lf 13690896460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 140754334285892) (lf 778323) (lf 778323)) (node (lf 141304224719085) (lf 9002893903664964468772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 819738705199775878) (lf 6420151563962208682000) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523358271) (lf 9371810776238875213870) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1044912086343614476) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 1107993268392067120) (lf 3260709) (lf 3260709))) (node (node (lf 10846928735012479320070) (lf 9371810759746200797200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 747682759824424974) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 9076861011850404134926) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 1153040265016705092) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 1335326) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 16912449566) (lf 16308920467) (lf 16308920467)) (node (lf 52232641372183) (lf 1071947981182058534) (lf 52232641372183) (lf 52232641372183)) (node (lf 1135041812513980596) (lf 1153029266813255702) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3288473615) (lf 810743601377476654) (lf 3288473615) (lf 3288473615)) (node (lf 101717107974297) (lf 139653010145376) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 1130534362850115672) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 8707908128071660404772) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5973155865) (lf 109960827043856) (lf 5973155865) (lf 5973155865)) (node (lf 141300197744825) (lf 8265042165009354391606) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 9076861010750892507148) (lf 7852564549) (lf 7852564549)) (node (lf 3211569) (lf 1071986461069115440) (lf 3211569) (lf 3211569))) (node (node (lf 127555698213028) (lf 100065759117336) (lf 127555698213028) (lf 127555698213028)) (node (lf 1925323) (lf 1130537656418992142) (lf 1925323) (lf 1925323)) (node (lf 130307497500845) (lf 828743699055116308) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408249) (lf 9076770970644182138950) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 878285499884830736) (lf 1153055659521900632) (lf 1106053)) (node (lf 130304812884109) (lf 7379472332187444281368) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040681671) (lf 1130511268676403222) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 9002983966861419020308) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739467) (lf 13690830915) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 112162266251316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 138005219033136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372058511608756486326) (lf 8781397866791225835556) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10182981044251920580612) (lf 963880277192015939) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564851) (lf 1008916274136809502) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1130538762238869612) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 8707745999584586399782) (lf 3187075) (lf 3187075))) (node (node (lf 6509813777) (lf 6715389541134645952528) (lf 6509813777) (lf 6509813777)) (node (lf 97926681079912863791333380) (lf 1135039055815114836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1153011674090078222) (lf 7449927751) (lf 7449927751)) (node (lf 3178821) (lf 9076689898154307928120) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 918813493921341456) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 7379562404179991855128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510190609) (lf 1130504672546062372) (lf 6510190609) (lf 6510190609)) (node (lf 7584194609) (lf 1153011674626949142) (lf 7584194609) (lf 7584194609))) (node (node (lf 112709673787525) (lf 17046986878) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104703966975552176150) (lf 117660629778496) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 1130522266879852612) (lf 5973286937) (lf 5973286937)) (node (lf 1024123) (lf 7969822192339821985828) (lf 1024123) (lf 1024123))) (node (node (lf 30238650327047) (lf 1080981565829988419) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107765) (lf 8855337969871575646252) (lf 8389107765) (lf 8389107765)) (node (lf 140752589652184) (lf 738667307924226060) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277077) (lf 1044936275599491120) (lf 3277077) (lf 3277077))) (node (node (lf 29140078338053) (lf 7084369458605781860368) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503909063) (lf 1044920335097200652) (lf 15503909063) (lf 15503909063)) (node (lf 7047274569) (lf 8707745986390446866446) (lf 7047274569) (lf 7047274569)) (node (lf 3375445) (lf 7969885260326791331908) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1543626759) (lf 13087473688) (lf 1543626759) (lf 1543626759)) (node (lf 11216124826914795126800) (lf 8265105198911463276568) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 91269867372582) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 7231952421693516349462) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387275) (lf 810742501865848876) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 138552156323916) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1130531063107223622) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 8560181053094384680996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963870386017198214) (lf 7526956208386795044880) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228243487) (lf 9371846805035894243374) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 7231952416195958210572) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 1062958370958917680) (lf 3211559) (lf 3211559))) (node (node (lf 12282355879) (lf 8265060158517142978576) (lf 12282355879) (lf 12282355879)) (node (lf 13490512069) (lf 882790748645785614) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930637) (lf 8559964871516177481748) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211625) (lf 1153049061109858372) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10268844167) (lf 13087637548) (lf 10268844167) (lf 10268844167)) (node (lf 64325255864371) (lf 100067101294636) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 101165472088112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 8560262110191096102934) (lf 8523800679) (lf 8523800679))) (node (node (lf 139277) (lf 1135002774548742190) (lf 139277) (lf 139277)) (node (lf 12953526453) (lf 864785690750451742) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 140754334449752) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002337) (lf 1153049058962374692) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12416393367) (lf 123154966773776) (lf 12416393367) (lf 12416393367)) (node (lf 1153027620231151800) (lf 1080963973643927606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 6051207674188580175886) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 1108016358136594480) (lf 3391797) (lf 3391797))) (node (node (lf 11611234443) (lf 10201235480) (lf 11611234443) (lf 11611234443)) (node (lf 7315497029) (lf 738675560972320788) (lf 7315497029) (lf 7315497029)) (node (lf 8855504637150434525356) (lf 1098959680723877908) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3219847) (lf 9076843028238220197958) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 89619861585936) (lf 9076861061328427384936) (lf 1597573)) (node (lf 1062952877763674252) (lf 6715398552731947221016) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040648847) (lf 1044920335768289302) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 9003074038853966594068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11476787339) (lf 1597524) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603545) (lf 1130511270958104632) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986815065) (lf 828752495148138532) (lf 7986815065) (lf 7986815065))) (node (node (lf 810731505810817156) (lf 112155823800387) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466539) (lf 1008923970718318622) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 140754334629998) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 8707755006783841157158) (lf 3449251) (lf 3449251))) (node (node (lf 6510092313) (lf 8264916043329066860560) (lf 6510092313) (lf 6510092313)) (node (lf 918844288368394372) (lf 738675560435449868) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6912794663) (lf 1098956382188994574) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 9002983986652628320312) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 107212048072720) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622125) (lf 7896107267041817853976) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583899665) (lf 1130512369127571492) (lf 7583899665) (lf 7583899665)) (node (lf 141303419363561) (lf 8781397859094644441110) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 918813498284261508) (lf 98966985670686) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802102669479) (lf 139650862661696) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622395033) (lf 1130533261996294212) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056435) (lf 9002839860469435924516) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546404981246148614) (lf 1135039055815114819) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980123837) (lf 1080958476085788716) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 7969732107153134878732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1107986671322202160) (lf 3359007) (lf 3359007))) (node (node (lf 10773348927598900822020) (lf 9297978747454954586128) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899528773) (lf 1071941932861472780) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 7969885230639977381902) (lf 15638257865) (lf 15638257865)) (node (lf 3359063) (lf 9002902928456405270596) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764917767) (lf 819744752580083736) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 12214255646) (lf 3691421747) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 1130511269750145062) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566549) (lf 9076626829067826954262) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745239183) (lf 918828892922937388) (lf 11745239183) (lf 11745239183)) (node (lf 3825655833) (lf 16107044948) (lf 3825655833) (lf 3825655833)) (node (lf 1827027) (lf 1130537660177088582) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529118) (lf 9076689887159191650340) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31337759301653) (lf 8855121781696298680336) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 7969876222341210996748) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 1044953867785797680) (lf 3326247) (lf 3326247))) (node (node (lf 1368229) (lf 1134986279256752144) (lf 1368229) (lf 1368229)) (node (lf 14564270277) (lf 972862741193359374) (lf 14564270277) (lf 14564270277)) (node (lf 68726792233005) (lf 7231862348601457147924) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195245) (lf 1153052359644790852) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1646727) (lf 12080930868) (lf 1646727) (lf 1646727)) (node (lf 64325255864341) (lf 11543412780) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 108862053597232) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975031351) (lf 9076861016248450646038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9731948684) (lf 1008905283517022260) (lf 9731948684) (lf 9731948684)) (node (lf 864792845495992472) (lf 1144009971319816222) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369933) (lf 1130534363923857512) (lf 8389369933) (lf 8389369933)) (node (lf 141304358772929) (lf 828753594659766310) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14563877013) (lf 774698303697960976) (lf 14563877013) (lf 14563877013)) (node (lf 565315) (lf 918839882737614912) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 9076473702282449567758) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 140753998102576) (lf 3424567) (lf 3424567))) (node (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 1130504671472320532) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 1153022669609173012) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 1153051260267364422) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 878296495001272336) (lf 1153056760107286632) (lf 1597575)) (node (lf 26941189316623) (lf 7379508360984463310872) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855441318030) (lf 1130537656955863062) (lf 130855441318030) (lf 130855441318030)) (node (lf 1974385) (lf 738672805482364950) (lf 1974385) (lf 1974385))) (node (node (lf 42334217707533) (lf 15033172035) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772698647) (lf 12214501430) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106505241) (lf 1130533261190987832) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852597305) (lf 1044925280483147812) (lf 7852597305) (lf 7852597305))) (node (node (lf 98966046916740) (lf 1135019264605519939) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056363) (lf 7527082324569524437036) (lf 2056363) (lf 2056363)) (node (lf 794713) (lf 6051171644292049518604) (lf 794713) (lf 794713)) (node (lf 3195149) (lf 1153049059096592422) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 7379481334988652527632) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 85221546786828) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 7969822180245194080270) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 9076843020541638803512) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 1080953530431176720) (lf 1351813) (lf 1351813)) (node (lf 62126769446959) (lf 9371846792941266337816) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890715664) (lf 1062939682415673380) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 132507124990184) (lf 882787994900496406) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918828891648401540) (lf 5637693470) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008925627905540248) (lf 1107993268392067099) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 7969876235535350530084) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118207768879239) (lf 1144052852273938499) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564735) (lf 8264961095818015064110) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 828739301008605196) (lf 1876163) (lf 1876163)) (node (lf 3277089) (lf 1044942872669356080) (lf 3277089) (lf 3277089))) (node (node (lf 15369412773) (lf 864770298930003984) (lf 15369412773) (lf 15369412773)) (node (lf 7047028807) (lf 698140415144149006) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 8560262105793049591822) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359067) (lf 8707836088069808390212) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 1008913529116033048) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 688158) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 1044926383417786406) (lf 65426915254343) (lf 65426915254343)) (node (lf 138554908754148) (lf 8560172038198548529174) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1187857) (lf 1080971124496269356) (lf 1187857) (lf 1187857)) (node (lf 4362543129) (lf 131955757547606) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 140754334302278) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 8781623046772594769956) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 48932092846103) (lf 95667175669776) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325167) (lf 1144013269855010868) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 7969885229540465754124) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 1062977062656868400) (lf 3359023) (lf 3359023))) (node (node (lf 1515685) (lf 10200793112) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 1062934733740933134) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 8707601874500905631764) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342703) (lf 8560262136579375169606) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1253509) (lf 13087719478) (lf 1253509) (lf 1253509)) (node (lf 101716973740197) (lf 138550008840236) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 127553751547952) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323415) (lf 9076897045045469675542) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 864791188308672542) (lf 516147) (lf 516147)) (node (lf 138553499295948) (lf 140753058881640) (lf 138553499295948) (lf 138553499295948)) (node (lf 141303419248833) (lf 140748628820006) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1269907) (lf 864770297587548176) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 1008916274136907848) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 6789140487533087719438) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 8707746009480191049784) (lf 3359035) (lf 3359035))) (node (node (lf 59926672416805) (lf 864774695634059288) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 1130537656821645332) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 8707745989688981749780) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3359103) (lf 1153056757825585222) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 9076861052532334362712) (lf 90117)) (node (lf 90673421238059478307651596) (lf 1134990677302820888) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 137998776008726) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114734831) (lf 1153030366190682132) (lf 17114734831) (lf 17114734831))) (node (node (lf 1646745) (lf 13422362691) (lf 1646745) (lf 1646745)) (node (lf 134702591025301) (lf 100067638165556) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 134150821412912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280234678) (lf 7305658340891777351716) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7748434236364146507923) (lf 918844286085726280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 1135012667535654942) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 1108015258624950299) (lf 8523604055) (lf 8523604055)) (node (lf 1157564758318907584) (lf 7305793449980110340134) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 4362330137) (lf 1134986279256309776) (lf 4362330137) (lf 4362330137)) (node (lf 46734412161093) (lf 1080976068271833164) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 8781388847497343172622) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 7969885253729721565240) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 864780748316999696) (lf 9076897093423981297774) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 7896026202248525037592) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583932489) (lf 1130494776941264932) (lf 7583932489) (lf 7583932489)) (node (lf 7584210993) (lf 8560027923010472411158) (lf 7584210993) (lf 7584210993))) (node (node (lf 112709673787531) (lf 16912769148) (lf 112709673787531) (lf 112709673787531)) (node (lf 93694038668630720082395158) (lf 109964048269376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385241) (lf 891820488761327684) (lf 5973385241) (lf 5973385241)) (node (lf 1693418338862694456) (lf 140748494602276) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 47830836387863) (lf 138549404860500) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 8855301941074556616748) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 7231799293808627335180) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260687) (lf 1153055656166457382) (lf 3260687) (lf 3260687))) (node (node (lf 1400995) (lf 7527082309176361648144) (lf 1400995) (lf 1400995)) (node (lf 14430052551) (lf 1130511268005314572) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 7305793436785970806798) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 9076897063737167347768) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 1144021517400522768) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446929) (lf 963853888913047576) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309182611) (lf 1130537657895387172) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 1098960780235505686) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961376916589078724614) (lf 139646432993310) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9076626847213796245654) (lf 117661435084876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 972886381565771846) (lf 680011) (lf 680011)) (node (lf 141304224653533) (lf 9076680879959936892964) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963853893275631750) (lf 6715299469142098378768) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309039) (lf 7896107279136445759534) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1062926485121531916) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 140750642249776) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912193109418018) (lf 7896107262643771342864) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047159881) (lf 1130494775464869902) (lf 7047159881) (lf 7047159881)) (node (lf 16040943819) (lf 1153052356020912142) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 8707908145663846449220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 548894) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 17046683678) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 1130537658029604902) (lf 65426780905495) (lf 65426780905495)) (node (lf 138554908639412) (lf 8560181045397803286550) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 139279) (lf 819750800632234030) (lf 139279) (lf 139279)) (node (lf 12953526455) (lf 138554572243056) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956932425629850) (lf 1130537661385048152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 8781695104366632828964) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10330573028832560988180) (lf 112159850332176) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197728441) (lf 8855337975369133785142) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 1153051256375050252) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 1108015258624950320) (lf 3244337) (lf 3244337))) (node (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 1130538755930636302) (lf 1663115) (lf 1663115)) (node (lf 139104127393965) (lf 882786895388868628) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424633) (lf 1153040265150922822) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 10939924496) (lf 1153056759033544792) (lf 1138821)) (node (lf 846771849111306380) (lf 7527046284777389129752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624729743) (lf 1130512368188047382) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 8781695095570539806740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9597722763) (lf 13691805772) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 12080283700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 17181138992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913385) (lf 9002758795676143108132) (lf 7986913385) (lf 7986913385))) (node (node (lf 83418980840614172431630340) (lf 1080973869248479299) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564843) (lf 1080973869248479262) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 140754334613612) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 9002893904764476096550) (lf 3227907) (lf 3227907))) (node (node (lf 6510092319) (lf 7084324422609508073488) (lf 6510092319) (lf 6510092319)) (node (lf 97926681115941660810297348) (lf 698136016963354636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 747675606690611214) (lf 7449927719) (lf 7449927719)) (node (lf 3195205) (lf 1153030368606601272) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 918823943845543952) (lf 2483134469) (lf 2483134469)) (node (lf 1071952929991475342) (lf 9298023787849274884120) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583932433) (lf 882795697320525860) (lf 7583932433) (lf 7583932433)) (node (lf 7584161841) (lf 747680004737122326) (lf 7584161841) (lf 7584161841))) (node (node (lf 112711552868493) (lf 17046683715) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 123158187999296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509769) (lf 1044942876092203076) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 8560118002699601379364) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 1135024762163740739) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 918828887621337132) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 6789140486433576091660) (lf 843877) (lf 843877)) (node (lf 3211543) (lf 1062950674377408560) (lf 3211543) (lf 3211543))) (node (node (lf 55528894341157) (lf 7379517363785671557136) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036103) (lf 1130531059214909452) (lf 14430036103) (lf 14430036103)) (node (lf 7584161865) (lf 8781532962685419290638) (lf 7584161865) (lf 7584161865)) (node (lf 3391829) (lf 8560181070686570725444) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617368583) (lf 107212584501272) (lf 2617368583) (lf 2617368583)) (node (lf 11216124835161333678096) (lf 11543085086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 64327135043605) (lf 137999849750566) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 7305739397988488773654) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 819749701120606252) (lf 9731956875) (lf 9731956875)) (node (lf 31339772813337) (lf 139651667968076) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 1062958374113345606) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 8707755005684329529380) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963870385950048390) (lf 684626313834856464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 1080959575597416494) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 8707691942095406694412) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 1098987168514752560) (lf 3227943) (lf 3227943))) (node (node (lf 15503581351) (lf 8855355968876922372112) (lf 15503581351) (lf 15503581351)) (node (lf 128107668906183) (lf 1130511268139532302) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 6125057704176870785044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3228009) (lf 9003074065242245660740) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1187975) (lf 11678277678) (lf 1187975) (lf 1187975)) (node (lf 64324987412517) (lf 105564659515436) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 138001057775664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800663) (lf 9076770944255903072278) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1144009973803499566) (lf 3288473613) (lf 3288473613)) (node (lf 106115288703129) (lf 918828887084204062) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389402717) (lf 1062977065811017832) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002305) (lf 9003074047650059616292) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14563877015) (lf 131951059927056) (lf 14563877015) (lf 14563877015)) (node (lf 140750441922748) (lf 8265105215404137693238) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 6124994650483552600078) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 140753461166128) (lf 3424565) (lf 3424565))) (node (node (lf 15772000427) (lf 117657945423896) (lf 15772000427) (lf 15772000427)) (node (lf 5167947789) (lf 1130493676355878932) (lf 5167947789) (lf 5167947789)) (node (lf 9298240007368015970476) (lf 8707691946493453205524) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375485) (lf 1153049061244076102) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 107212047630352) (lf 1153051262549065832) (lf 1138823)) (node (lf 8707709974640019669132) (lf 7084333434206809341976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845455) (lf 1130531059885998102) (lf 16040845455) (lf 16040845455)) (node (lf 16040911023) (lf 9076861015148939018260) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 14362001475) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 1130512370469748792) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 882795691481890852) (lf 7986815033) (lf 7986815033))) (node (node (lf 83572884127876) (lf 112163272949836) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466523) (lf 7379481350381815316524) (lf 1466523) (lf 1466523)) (node (lf 2089183) (lf 1130538762775740532) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 1153030367398641702) (lf 3547567) (lf 3547567))) (node (node (lf 6510092305) (lf 8855211853688846254096) (lf 6510092305) (lf 6510092305)) (node (lf 8412634141899923931268) (lf 1130493675819008012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1107963581577953294) (lf 16040927463) (lf 16040927463)) (node (lf 3162439) (lf 9076770962947600744504) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 963877532305375248) (lf 4630814725) (lf 4630814725)) (node (lf 26941189365777) (lf 8265042148516679974936) (lf 26941189365777) (lf 26941189365777)) (node (lf 7584096273) (lf 1130522264732368932) (lf 7584096273) (lf 7584096273)) (node (lf 141303419347177) (lf 9076545764274534137878) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7527046280383705464964) (lf 109955994902558) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669463) (lf 112163608428616) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687688) (lf 1071964473856475204) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056427) (lf 9076626836764408348708) (lf 2056427) (lf 2056427))) (node (node (lf 84023517546408279848181766) (lf 1135039060579942512) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685058221) (lf 7084369475098456277038) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 8560027917512914272268) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 140749836845104) (lf 3440927) (lf 3440927))) (node (node (lf 12148121765) (lf 9371765723749927010320) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 1130534357749841932) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145189) (lf 8560181040999756775438) (lf 16175145189) (lf 16175145189)) (node (lf 3408215) (lf 9076689904751377694788) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4765048839) (lf 878307490654584856) (lf 4765048839) (lf 4765048839)) (node (lf 3557187603) (lf 12885426206) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726246480931749908) (lf 1130512369261789222) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 1153022669743390742) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745222795) (lf 918841537910636588) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542169) (lf 16912449620) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 1130538759688732742) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529086) (lf 1153030367264423972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 48929945346069) (lf 9297843639466133225488) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114341567) (lf 900818887158333492) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 8707745985290935238668) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 1062968266563715120) (lf 3375405) (lf 3375405))) (node (node (lf 1515687) (lf 8265105194513416765456) (lf 1515687) (lf 1515687)) (node (lf 15638012101) (lf 1130522263255973902) (lf 15638012101) (lf 15638012101)) (node (lf 110016382146554406048989228) (lf 7305649324896429572116) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162479) (lf 9076897070334237114436) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10268844165) (lf 12080144436) (lf 10268844165) (lf 10268844165)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 138001997414448) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310421719) (lf 1153051257046138902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1204243) (lf 1080962877555081268) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 864790088797028382) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 1130537662458789992) (lf 15101305037) (lf 15101305037)) (node (lf 141304224686305) (lf 882796790993518630) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14564139161) (lf 783705503086919696) (lf 14564139161) (lf 14564139161)) (node (lf 581699) (lf 1080969471202066496) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1153003977508569102) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 7305793459875714990136) (lf 3506487) (lf 3506487))) (node (node (lf 26941055131661) (lf 139648178307096) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1130511268542185492) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574767) (lf 7305793440084505690132) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473789) (lf 1153052359779008582) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 783715955024183312) (lf 9076870070726705397868) (lf 1204363)) (node (lf 61026184060967) (lf 8855247886883911794712) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783528078) (lf 1130538756467507222) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584211053) (lf 6789140491931134230550) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887652990688889487364) (lf 15033983072) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 1130534360702631992) (lf 5973401625) (lf 5973401625)) (node (lf 7852466233) (lf 1062939679261065252) (lf 7852466233) (lf 7852466233))) (node (node (lf 98966248267908) (lf 1135019269370642508) (lf 98966248267908) (lf 98966248267908)) (node (lf 2056347) (lf 810742496564248620) (lf 2056347) (lf 2056347)) (node (lf 141302345490649) (lf 639588116121894924) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244301) (lf 9003074048749571244070) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 7895990169053459496976) (lf 319523) (lf 319523)) (node (lf 12027736550504451858498) (lf 137998104920076) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 8560117990604973473806) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 1153049060304551992) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1613957) (lf 1080971122617221136) (lf 1613957) (lf 1613957)) (node (lf 62125695688721) (lf 918817892505059352) (lf 62125695688721) (lf 62125695688721)) (node (lf 1513271053890682896) (lf 1130533259848810532) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 140753663541484) (lf 891795194289455126) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 117653516083230) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 131954818023496) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866572952) (lf 1107993268728021060) (lf 123159866572952) (lf 123159866572952)) (node (lf 14020088513050675216444) (lf 8560172045895129923620) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782161559) (lf 83572547584016) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592311) (lf 9371765740242601426990) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 882782497342357516) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 1062957271447273520) (lf 3178789) (lf 3178789))) (node (node (lf 99517413499013) (lf 8265006115321614434320) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 1130485979371716622) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 9002983963562884136974) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 8781623064364780814404) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 1080971123154092056) (lf 1630343) (lf 1630343)) (node (lf 16308936883) (lf 14362001438) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1130531060959739942) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 8707745990788493377558) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140973581) (lf 1135001675037114412) (lf 1140973581) (lf 1140973581)) (node (lf 11511056563710617616408) (lf 139652339056726) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056403) (lf 1044953871208480856) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 9002983975657512042532) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3825410069) (lf 98965710602256) (lf 3825410069) (lf 3825410069)) (node (lf 1581121) (lf 9298167918430513791028) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 8707754992490189996044) (lf 7852630117) (lf 7852630117)) (node (lf 3408175) (lf 1071984262045827120) (lf 3408175) (lf 3408175))) (node (node (lf 15637880997) (lf 94568200896536) (lf 15637880997) (lf 15637880997)) (node (lf 1679563) (lf 1130533258372415502) (lf 1679563) (lf 1679563)) (node (lf 139104396091597) (lf 9002749779680795328532) (lf 139104396091597) (lf 139104396091597)) (node (lf 3482023) (lf 8707836089169320017990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646725) (lf 12886237248) (lf 1646725) (lf 1646725)) (node (lf 134702591025331) (lf 139649520484396) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415255) (lf 138004279394352) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 1153056754604359702) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 900819985864507422) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 140754334580840) (lf 1826911) (lf 1826911)) (node (lf 1157564759124345056) (lf 7231952430489609371686) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1269899) (lf 900799095143383056) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 8265105225299742343240) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 7231862345302922264590) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391803) (lf 8781532985775163473976) (lf 3391803) (lf 3391803))) (node (node (lf 33538393350157) (lf 900803493189894168) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629901) (lf 738675561106538518) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584177088541540398) (lf 9002893894868871446548) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3383707) (lf 8707908156658962727000) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 9076870059731589120088) (lf 155655)) (node (lf 130303739125901) (lf 6641602569237720039448) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1130504671606538262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 8560262109091584475156) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 900803498022584452) (lf 13423370312) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 103915996881045) (lf 105565196386356) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 138005084799024) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 7969741127546529169444) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 1144019866924613662) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 1108015261108060268) (lf 6376054815) (lf 6376054815)) (node (lf 1157563658807279808) (lf 7969876236634862157862) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 6509813785) (lf 1143993478645268496) (lf 6509813785) (lf 6509813785)) (node (lf 42336097181701) (lf 9298167931624653324364) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047274535) (lf 9002749776382260445198) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 8560181064089500958776) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 878307490117713936) (lf 1153056760509939822) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 8264961083723387158552) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167980561) (lf 90170355744804) (lf 5167980561) (lf 5167980561)) (node (lf 7584194665) (lf 8781388851895389683734) (lf 7584194665) (lf 7584194665))) (node (node (lf 112711552835723) (lf 16912449603) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 112163071557696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 1130512371275055172) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338057388088) (lf 7231952429390097743908) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47832447000599) (lf 138546787287107) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389140541) (lf 7527172396562072010796) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 9076473701182937939980) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326223) (lf 882806686598234160) (lf 3326223) (lf 3326223))) (node (node (lf 1466531) (lf 810727103401459728) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 891797947766325260) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 7969876223440722624526) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 1153055657374416952) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 1008889885857841176) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1089988771729391762) (lf 1130538757407031332) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 1107967979624464406) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961448974183116652550) (lf 783720904101576748) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 1130522267014070342) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224653501) (lf 1153029267752779812) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 963870386017198226) (lf 7084234350616960499728) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309023) (lf 8855337970971087274030) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1098955282677366796) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 972886377069330480) (lf 3326245) (lf 3326245))) (node (node (lf 10847144907794593103878) (lf 8265042144118633463824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 85221681004558) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 6051207677487115059220) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309923) (lf 9003056050843736145988) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355901063) (lf 1597470) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 1130538757541249062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 9076689879462610255894) (lf 2023543) (lf 2023543))) (node (node (lf 3288473615) (lf 1008901984982138926) (lf 3288473615) (lf 3288473615)) (node (lf 106115288719513) (lf 783720896249823262) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 1130538760896692312) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 9003056033251550101540) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10268893333) (lf 9664364560) (lf 10268893333) (lf 10268893333)) (node (lf 106115624304824) (lf 9371846809433940754486) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 6051198666989325418510) (lf 6778560549) (lf 6778560549)) (node (lf 3309873) (lf 140753326932016) (lf 3309873) (lf 3309873))) (node (node (lf 3154485291) (lf 109961363914776) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 140747891392526) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 972858889278455828) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3449251) (lf 8707908146763358076998) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 8781713156148537688168) (lf 1204357)) (node (lf 1062952877763674276) (lf 9297933715856727310360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681615) (lf 972862741730230294) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 9003056024455457079316) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 1335380) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 123157382692916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 17181925424) (lf 1777753) (lf 1777753)) (node (lf 7986913369) (lf 9076545771971115532324) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516071190675) (lf 1135017065582231619) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564827) (lf 131948912214046) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 1130537662861443182) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 1153029267886997542) (lf 3293443) (lf 3293443))) (node (node (lf 4362280977) (lf 7379472327789397770256) (lf 4362280977) (lf 4362280977)) (node (lf 97926681115943859833552900) (lf 698139315498287116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 7231871352502177021966) (lf 7986798663) (lf 7986798663)) (node (lf 3227973) (lf 8560262128882793775160) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 918841536031588368) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 9371810764144247308312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096329) (lf 1130511269615927332) (lf 7584096329) (lf 7584096329)) (node (lf 132507192107241) (lf 7231871356900223533078) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112711552835717) (lf 17047249022) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 131954281152576) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509721) (lf 1130531062973005892) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072827) (lf 8707691955289546227748) (lf 2072827) (lf 2072827))) (node (node (lf 84022336846697872777953286) (lf 1144031961552699459) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559221) (lf 8855355984270085161004) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 7231862344203410636812) (lf 876645) (lf 876645)) (node (lf 3277079) (lf 1071957873766367280) (lf 3277079) (lf 3277079))) (node (node (lf 10773348927599370608674) (lf 7527091316375616405520) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466154191170060422) (lf 1062934733606715404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 9002893891570336563214) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424597) (lf 8707755023276515573828) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764852231) (lf 774708756306296856) (lf 4764852231) (lf 4764852231)) (node (lf 11216124835161333661712) (lf 11677319198) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762974726248130400632900) (lf 1130504672680280102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 7969822184643240591382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387271) (lf 900814494413422636) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 14362001492) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 1130533262130511942) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 8781541981979301953572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1253401) (lf 7895891089861657165840) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 8264961099116549947444) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 1153022669072302092) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 1107994367903711280) (lf 3260711) (lf 3260711))) (node (node (lf 100617059360903) (lf 9298077826646756917264) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270279) (lf 891797947900542990) (lf 14564270279) (lf 14564270279)) (node (lf 62129722466349) (lf 738671705970737172) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309929) (lf 9076861041537218084932) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13490069639) (lf 11677491246) (lf 13490069639) (lf 13490069639)) (node (lf 31339638464533) (lf 109962706092076) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 107762541953072) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 9076843001849941131286) (lf 8523800631) (lf 8523800631))) (node (node (lf 401425) (lf 819754099167117364) (lf 401425) (lf 401425)) (node (lf 12416622745) (lf 864786790262095902) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1130533264412213352) (lf 6241820749) (lf 6241820749)) (node (lf 141304358904033) (lf 9076861023945032040484) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 119309428007063) (lf 138548129792016) (lf 119309428007063) (lf 119309428007063)) (node (lf 140750441922744) (lf 9372080996614564446262) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 675618012652552206) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 1108019656671526960) (lf 3359031) (lf 3359031))) (node (node (lf 11745452171) (lf 123155503644696) (lf 11745452171) (lf 11745452171)) (node (lf 7315496973) (lf 1130494775867523092) (lf 7315496973) (lf 7315496973)) (node (lf 9298226494919463764140) (lf 9002839851673342902292) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391869) (lf 9003074066341757288518) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 774708755769425936) (lf 9076897090125446414440) (lf 1204359)) (node (lf 1062952877763625100) (lf 8264925054926368129048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528134) (lf 1130533258909286422) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718383) (lf 1153055654958497812) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 14362894422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 1130522266074546232) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986683961) (lf 891802890870849572) (lf 7986683961) (lf 7986683961))) (node (node (lf 98966248267922) (lf 963882476215304259) (lf 98966248267922) (lf 98966248267922)) (node (lf 2056371) (lf 8855220876281263800364) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 140754334679156) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 8560262118987189125158) (lf 3383707) (lf 3383707))) (node (node (lf 1297089471254298640) (lf 9297933711458680799248) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1026930679425286276) (lf 747682759690207244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 140747018207246) (lf 16577798375) (lf 16577798375)) (node (lf 3211591) (lf 1153040264211398712) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 1008895936393117712) (lf 1155205) (lf 1155205)) (node (lf 62125695688749) (lf 8855337958876459368472) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890715720) (lf 1044925283906158628) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 1153054011731837160) (lf 1153012774138593302) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 918828891648401546) (lf 112155286855710) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135801968418983) (lf 13422461000) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687640) (lf 1130534361507938372) (lf 123159866687640) (lf 123159866687640)) (node (lf 2072701) (lf 1153022670682914852) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 1144046257687216240) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091061) (lf 7379517380278345973806) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 9002749775282748817420) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 891820483057057840) (lf 3490079) (lf 3490079))) (node (node (lf 11611185285) (lf 7379562399781945344016) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 1130537656284774412) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 8707754993589701623822) (lf 15638241481) (lf 15638241481)) (node (lf 3424599) (lf 1153030369411907652) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1171591) (lf 918841536568459288) (lf 1171591) (lf 1171591)) (node (lf 92487031301390908245950482) (lf 13422362654) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400518164) (lf 972868789379727398) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 7305793441184017317910) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745222791) (lf 1008900885470511148) (lf 11745222791) (lf 11745222791)) (node (lf 4362543157) (lf 17046683732) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 140750777180230) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 8560262117887677497380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825410071) (lf 9663922192) (lf 3825410071) (lf 3825410071)) (node (lf 12819292335) (lf 918833285667848244) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 9002893890470824935436) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 1098997064119550000) (lf 3391789) (lf 3391789))) (node (node (lf 15637880999) (lf 8855446040869469945872) (lf 15637880999) (lf 15637880999)) (node (lf 15638143177) (lf 1044920335231418382) (lf 15638143177) (lf 15638143177)) (node (lf 132507057873069) (lf 7969732111551181389844) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244399) (lf 1153055658179723332) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1187973) (lf 12215148598) (lf 1187973) (lf 1187973)) (node (lf 93091568025198314593337380) (lf 123156845821996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 118757658394672) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310421687) (lf 9076870023447705403414) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1543675923) (lf 1135006073083625524) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 98961684070430) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 1108013062084804712) (lf 16980386013) (lf 16980386013)) (node (lf 141304224686273) (lf 1098969576328527910) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 972878684850667668) (lf 810727101253795856) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 614467) (lf 1135012667535818816) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 6125057700878335901710) (lf 16443547845) (lf 16443547845)) (node (lf 3211577) (lf 7969876246530466807864) (lf 3211577) (lf 3211577))) (node (node (lf 24741897609229) (lf 783709901133430808) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1130512368053829652) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324271) (lf 7969876226739257507860) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506557) (lf 9076897071433748742214) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 878297594512916496) (lf 9076897092324469669996) (lf 1335435)) (node (lf 61026184060943) (lf 9297969744653746339864) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783495310) (lf 140747555692566) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946225) (lf 7231862349700968775702) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887797105876965343236) (lf 16107462768) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424767508503) (lf 123157516910646) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288981) (lf 1130537659237564472) (lf 6510288981) (lf 6510288981)) (node (lf 7047159865) (lf 1071946878650023972) (lf 7047159865) (lf 7047159865))) (node (node (lf 1237015) (lf 1144026463994478659) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 7527091331768779194412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474265) (lf 7231790286609372577804) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162383) (lf 9076861025044543668262) (lf 3162383) (lf 3162383))) (node (node (lf 417827) (lf 8855220860888101011472) (lf 417827) (lf 417827)) (node (lf 12027736542807803314182) (lf 828747552983023628) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 8707691943194918322190) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 9003074058645175894072) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 1134996725959720976) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605713) (lf 7896125281440327368728) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 1071946881670430756) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541480) (lf 972859988790083606) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 25840603766799) (lf 131948912074782) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010591510958326464662) (lf 138551887888456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1130538759554515012) (lf 778333) (lf 778333)) (node (lf 14020088513050138345532) (lf 8707745998485074772004) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782145171) (lf 684626310210977808) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 7379562416274619760686) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 891789696731316236) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1071964470836232240) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 8855301925681393827856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 738675560569667598) (lf 5973286981) (lf 5973286981)) (node (lf 7449976939) (lf 9003056021156922195982) (lf 7449976939) (lf 7449976939)) (node (lf 3440987) (lf 9002983993249698086980) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10134610055) (lf 1134996726496591896) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 15033171998) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1062940781927301158) (lf 65426915254295) (lf 65426915254295)) (node (lf 138554908754100) (lf 9002893895968383074326) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 26939175854093) (lf 1135014320024813612) (lf 26939175854093) (lf 26939175854093)) (node (lf 106115288719541) (lf 131956428636256) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1130531064315183192) (lf 1728667) (lf 1728667)) (node (lf 141304358887647) (lf 9076770951952484466724) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5972893717) (lf 100065222246416) (lf 5972893717) (lf 5972893717)) (node (lf 4362543153) (lf 9298023804341949300790) (lf 4362543153) (lf 4362543153)) (node (lf 7315693637) (lf 8560262104693537964044) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 1108013059601662000) (lf 3457327) (lf 3457327))) (node (node (lf 1908901) (lf 95667712540696) (lf 1908901) (lf 1908901)) (node (lf 15772262603) (lf 1071941932995690510) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 7231871355800711905300) (lf 139104396091565) (lf 139104396091565)) (node (lf 3252619) (lf 8781623065464292442182) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1253521) (lf 12885450816) (lf 1253521) (lf 1253521)) (node (lf 99517816152213) (lf 105564793733166) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 129752774836272) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 747687701318516772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12013723795) (lf 1144014371850010678) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 1008906378532012062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 1071986464089030764) (lf 6510338135) (lf 6510338135)) (node (lf 1157564759124345024) (lf 7969822193439333613606) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 2080563215) (lf 918813493921300496) (lf 2080563215) (lf 2080563215)) (node (lf 1663171) (lf 8855446071655795523656) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 7305649321597894688782) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 9002893914660080746552) (lf 3440955) (lf 3440955))) (node (node (lf 59926672416781) (lf 918817891967811608) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464516) (lf 747682760361295894) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194347) (lf 9076680871163843870740) (lf 16175194347) (lf 16175194347)) (node (lf 3408255) (lf 9003056061838852423768) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 734170311808974864) (lf 9076897081329353392216) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 882790749182656534) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194287) (lf 8707836061681529323540) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 13691543628) (lf 1138699) (lf 1138699)) (node (lf 134702322458773) (lf 109963242962996) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 135250333057072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050110474928310) (lf 8560036937906308562980) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 46732801155093) (lf 109956800512067) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056381) (lf 963880277192015902) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 1108015258960576620) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 8560172046994641551398) (lf 3162371) (lf 3162371))) (node (node (lf 4362330129) (lf 6420241635954756255760) (lf 4362330129) (lf 4362330129)) (node (lf 97926681115943860034904130) (lf 1135030259721961556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986864231) (lf 9076536752677232869390) (lf 7986864231) (lf 7986864231)) (node (lf 3547567) (lf 8707755016679445807160) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 900827137522073616) (lf 1153056760912593012) (lf 1089541)) (node (lf 855780147877691534) (lf 9371765728147973521432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096333) (lf 137999715532836) (lf 7584096333) (lf 7584096333)) (node (lf 62129722695729) (lf 9076536757075279380502) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95117487743109) (lf 16913031292) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407855638) (lf 12885590080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 972885282054144068) (lf 6510288921) (lf 6510288921)) (node (lf 1693417238545760312) (lf 7305739405685070168100) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 47832446984211) (lf 139646433132611) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094074925) (lf 7896107278036934131756) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668568) (lf 1153003977374351372) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195157) (lf 972878680487821360) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 9297969740255699828752) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1130512367516958732) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 8560172033800502018062) (lf 1908841) (lf 1908841)) (node (lf 3293521) (lf 1153056756886061112) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (node (lf 11216124835161333678124) (lf 1134990677303263256) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 64327403610181) (lf 140754334023716) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 140747555078166) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961448981879765196806) (lf 878297596391964716) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 7969885242734605287460) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7896026202252887867526) (lf 7379382255796850196496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 9298059828740921819182) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 140746883989516) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1044943972181000240) (lf 3162407) (lf 3162407))) (node (node (lf 10847144912192639614982) (lf 8855337954478412857360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 1130504671069667342) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 675621311187435540) (lf 1941613) (lf 1941613)) (node (lf 3178857) (lf 9076843027138708570180) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 11544059948) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579237) (lf 98967589650476) (lf 31339638579237) (lf 31339638579237)) (node (lf 103366625961301253300994070) (lf 140754334040102) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523800691) (lf 1153030366324899862) (lf 8523800691) (lf 8523800691))) (node (node (lf 3288473613) (lf 1080959579020197934) (lf 3288473613) (lf 3288473613)) (node (lf 12416639129) (lf 810742494416699422) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 140751984877656) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 9076843009546522525732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101715094462613) (lf 117657408552976) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 1008906378532257846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 8559955861018387841038) (lf 15906709733) (lf 15906709733)) (node (lf 3195187) (lf 1099009158747635760) (lf 3195187) (lf 3195187))) (node (node (lf 11745468587) (lf 112160387203096) (lf 11745468587) (lf 11745468587)) (node (lf 5167996997) (lf 140754333843470) (lf 5167996997) (lf 5167996997)) (node (lf 9298240007368016167084) (lf 1044916484390125588) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3187075) (lf 9003056051943247773766) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 9003074085033454960744) (lf 1335429)) (node (lf 1062944631225090188) (lf 6641611576436974796824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966907023) (lf 1130522263792844822) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 1153049057888632852) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 688195) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 131953475846196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 882806692436803640) (lf 5973401685) (lf 5973401685)) (node (lf 7986913337) (lf 1153012775078117412) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516071190661) (lf 1144024264971190339) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056383) (lf 138546787287070) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1130538762373087342) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 7969885243834116915238) (lf 3350935) (lf 3350935))) (node (node (lf 6509764625) (lf 7527046280379342618640) (lf 6509764625) (lf 6509764625)) (node (lf 1026932878649893058) (lf 1130485979237498892) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798631) (lf 1153012773601722382) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 8707836081472738623544) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 89619862028304) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664227982) (lf 900803493995544600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510157841) (lf 891802896575283236) (lf 6510157841) (lf 6510157841)) (node (lf 141303419363565) (lf 7969741119849947774998) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 774698310208405636) (lf 95668450738206) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091735) (lf 138551351017536) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441666201) (lf 1062957274601717828) (lf 119311441666201) (lf 119311441666201)) (node (lf 2089211) (lf 8781478931584518651940) (lf 2089211) (lf 2089211))) (node (node (lf 84023517438318590189256710) (lf 1135039058432458864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559213) (lf 9371864818334892130348) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 7305649320498383061004) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 1098979471933243440) (lf 3490073) (lf 3490073))) (node (node (lf 10773348923200854310916) (lf 819734302656217104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 1130533258238197772) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 1153029266276384782) (lf 16175145191) (lf 16175145191)) (node (lf 3490133) (lf 8781541999571487998020) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2617434119) (lf 810737553325326360) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 12080021534) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 882796796832153638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 8707691947592964833302) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 900827139401121836) (lf 9731956871) (lf 9731956871)) (node (lf 4362543159) (lf 15033172052) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 1130534361642156102) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 9002902910864219226148) (lf 2089087) (lf 2089087))) (node (node (lf 1677910037) (lf 8264825971336519286800) (lf 1677910037) (lf 1677910037)) (node (lf 12953575607) (lf 864790090139303988) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 7305793435686459179020) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 140750776483888) (lf 3309863) (lf 3309863))) (node (node (lf 8486322024707295297670) (lf 963849490866536464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 1130512367651176462) (lf 15638012103) (lf 15638012103)) (node (lf 68726792429645) (lf 6789140490831622602772) (lf 68726792429645) (lf 68726792429645)) (node (lf 3342697) (lf 1153051260133146692) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1253511) (lf 13087653934) (lf 1253511) (lf 1253511)) (node (lf 64325255864357) (lf 112161729380396) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 138001863180336) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 1153049058022850582) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 98966985932852) (lf 9731956877) (lf 9731956877)) (node (lf 12953526425) (lf 1008901980485435422) (lf 12953526425) (lf 12953526425)) (node (lf 8389369941) (lf 1071984265065775208) (lf 8389369941) (lf 8389369941)) (node (lf 141304358904001) (lf 1153055656032239652) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12416393365) (lf 139647641436176) (lf 12416393365) (lf 12416393365)) (node (lf 140750441906360) (lf 7896107289032050409536) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 8781325797102559870990) (lf 16443613413) (lf 16443613413)) (node (lf 3408183) (lf 140753863868464) (lf 3408183) (lf 3408183))) (node (node (lf 8633859947400709554314) (lf 131951596797976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 85222083657748) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007367613317292) (lf 9076626827968315326484) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3416479) (lf 9076861042636729712710) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 774698305241579536) (lf 1153055660595642472) (lf 1335431)) (node (lf 1433647) (lf 9297942723055982067736) (lf 1433647) (lf 1433647)) (node (lf 122059348295822) (lf 1130534358420930582) (lf 122059348295822) (lf 122059348295822)) (node (lf 9372026984762366017710) (lf 6125057705276382412822) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1155085) (lf 15033720928) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 109963377180726) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401673) (lf 1130531062167699512) (lf 5973401673) (lf 5973401673)) (node (lf 7852597337) (lf 972867685371478052) (lf 7852597337) (lf 7852597337))) (node (node (lf 810731505810817156) (lf 1080976073842098252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1400987) (lf 7084360466799689891884) (lf 1400987) (lf 1400987)) (node (lf 6510321753) (lf 140754334695542) (lf 6510321753) (lf 6510321753)) (node (lf 3178765) (lf 9076770953051996094502) (lf 3178765) (lf 3178765))) (node (node (lf 10625756967207314849808) (lf 7084333429808762830864) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1026932878448541828) (lf 1130494775330652172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257863) (lf 7231952417295469838350) (lf 15638257863) (lf 15638257863)) (node (lf 3227975) (lf 9003056044246666379320) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 1008913528579162128) (lf 1220741) (lf 1220741)) (node (lf 35737416622097) (lf 9298059816646293913624) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513271052548505616) (lf 1130531060825522212) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 1153054011731837160) (lf 828744798566744086) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 918828891447050372) (lf 112163272884254) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 117661166649416) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311374549144) (lf 1130537660042870852) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347548) (lf 7305793448880598712356) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118207768879251) (lf 1144046255204073539) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091053) (lf 7896026214343152943150) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 9076536751577721241612) (lf 1990885) (lf 1990885)) (node (lf 3178785) (lf 972885277557686320) (lf 3178785) (lf 3178785))) (node (node (lf 15369347237) (lf 7527136352371890192400) (lf 15369347237) (lf 15369347237)) (node (lf 5973286983) (lf 140747891376140) (lf 5973286983) (lf 5973286983)) (node (lf 16175145161) (lf 1153030365788028942) (lf 16175145161) (lf 16175145161)) (node (lf 3490135) (lf 8560262135479863541828) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 83568521404440) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 13690830878) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1130522264866586662) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 7969876227838769135638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783705509597364358) (lf 1080958479508570156) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825639449) (lf 123159664394326) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 140750776918086) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 8707836070477622345764) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972893719) (lf 94567664025616) (lf 5972893719) (lf 5972893719)) (node (lf 17114325175) (lf 1008905279020630068) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1153029266142167052) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 1108004263508508720) (lf 3457325) (lf 3457325))) (node (node (lf 1908903) (lf 9298239956233342550032) (lf 1908903) (lf 1908903)) (node (lf 1044953874296258756) (lf 1130531059349127182) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307900154029) (lf 8560027921910960783380) (lf 130307900154029) (lf 130307900154029)) (node (lf 3285391) (lf 1153056757691367492) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490069637) (lf 12214362166) (lf 13490069637) (lf 13490069637)) (node (lf 93091568025198314593337364) (lf 131952938975276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 138003205521456) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 1153052356557783062) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3422740499) (lf 900819991971561526) (lf 3422740499) (lf 3422740499)) (node (lf 499755) (lf 1135006070465789982) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 1130538761970434152) (lf 16980353229) (lf 16980353229)) (node (lf 141304224555201) (lf 1107976775717486630) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 253979) (lf 819734300642754576) (lf 253979) (lf 253979)) (node (lf 680003) (lf 8855355999663247949896) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 738668407435853838) (lf 16443547813) (lf 16443547813)) (node (lf 3277113) (lf 8560172056890246201400) (lf 3277113) (lf 3277113))) (node (node (lf 26941055082509) (lf 819738698689265688) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 1130531059751780372) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834670) (lf 8560172037099036901396) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3539325) (lf 1153055658313941062) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597579) (lf 810737552788455440) (lf 1153055660864077932) (lf 1597579)) (node (lf 61026049777679) (lf 7084369463003828371480) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770662473870) (lf 140754333909014) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584211049) (lf 7305649325995941199894) (lf 7584211049) (lf 7584211049))) (node (node (lf 81000834017446539126980612) (lf 16107044931) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 138550679928886) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 1130538758749208632) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862825560) (lf 1098968476816900132) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 17044108140563) (lf 117653516222531) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548349) (lf 7527136367765052981292) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 8707529812508821061644) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211535) (lf 1153052357631524902) (lf 3211535) (lf 3211535))) (node (node (lf 1351843) (lf 7084360451406527102992) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 1130504670935449612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 9002839848374808018958) (lf 16040911015) (lf 16040911015)) (node (lf 3457357) (lf 9076861034940148318264) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 1135014318145765392) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 9298077831044803428376) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 1130534359360454692) (lf 16309215443) (lf 16309215443)) (node (lf 140753663525096) (lf 1062931982679670806) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 25840603750411) (lf 131954482479134) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 140750642962500) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 8781532974780047196196) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118209782145159) (lf 6346364587667236257808) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 7896071250339426730030) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 972854491231944716) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 1098986069003108400) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 9298023783451228373008) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1130493675953225742) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 1153049057485979662) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 9076770969544670511172) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208351879) (lf 1143997876692082712) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 16107044894) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 1130533259983028262) (lf 47834326425623) (lf 47834326425623)) (node (lf 134706416615604) (lf 9076680872263355498518) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1140973581) (lf 1144008874291871788) (lf 1140973581) (lf 1140973581)) (node (lf 12416639157) (lf 138553498501216) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 1130533263338471512) (lf 2056395) (lf 2056395)) (node (lf 141304358887615) (lf 1153040262869221412) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 48932092846101) (lf 105562780467216) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568176) (lf 9371810780636921724982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 8707836057283482812428) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 140753058463792) (lf 3178801) (lf 3178801))) (node (node (lf 1908921) (lf 98966247473176) (lf 1908921) (lf 1908921)) (node (lf 13758980235) (lf 1130534357884059662) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 8560036929110215540756) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375481) (lf 9002983994349209714758) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490135185) (lf 13087801408) (lf 13490135185) (lf 13490135185)) (node (lf 103916265447589) (lf 109962840309806) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 138004547862576) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365782) (lf 6789149506826970382372) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14161207443) (lf 105558753960000) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 900825483422728222) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 1130534364192292972) (lf 8523620447) (lf 8523620447)) (node (lf 1157564759124213952) (lf 9076626837863919976486) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 86441664369572064459407374) (lf 963849490866094096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 9372026963314640552008) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 7969732108252646506510) (lf 7449944167) (lf 7449944167)) (node (lf 3522875) (lf 9076680890955053170744) (lf 3522875) (lf 3522875))) (node (node (lf 59926403915789) (lf 83568521101336) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 1130494776001740822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 1153029266679037972) (lf 16175194343) (lf 16175194343)) (node (lf 3441023) (lf 9076843038133824847960) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p29439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8628585248cc7144c30186e082930d6483f4145829200540a2465d87b6105a2f7c6630a6e19722f5c5ef0a6a17aa89bc4f50de6149289ac6a909e2026485d85d1040644ce3f987578fb61d5a5bac6530caa2dd2049c41d082a024c06b513183ca088a0dec579037944be15d82b303c144b604580ae9b7b190432d4dbb86aa0af26ccc0e31b7636626cfc0f90285366e29985350c2d36666cc8d9b0d2e367a6ddcdbd0d3a1a646dd4dbd9b721a6c6de512b89aa105a81cc2230d5640e2384c7090f8d44a607c8116a24f022c06b51258a1e138a059c08b01651a1e35786ad0dfd1a0e341853f0d0d448e0d081cf8b46073a890c4f32195447e0e98228a23b0d448414805898e201288bc50b0a4220162658414872f0de427983968a5342cc88b45278a52131c2934787900a1dfe17e87870efd446e15387ff0ee31f943b84a278cde19ac51351198b361b6c340511793da060452e51158d0219fc15d8482a2271b7c888c3510c2d42c68588193031e278a886d10d221f06340c389d8a21b278c0c08a52a217022c058510982f602c2856c40d09c5346e07180e901da346a855d0ab215907a60d181e90049441e81782ef0221441614d81c68f270d441b247098e121e4c1ce5103802e153a880c591073b0dcc1ce438f86f20e3a803d0070d321a5c7c950079f461a7480350ff89ae105a87ec37300a60e7a87dc37900760e5a87cc68f0d1a3e3287bc045022543d60d0859f0a9d43ce1e985b8a1e3142c20b50ef83b2082a4d3d0ef134e19444d250ef8ca619544e847638fba1d8a876c5ad038a43ae3c287c68f4f1f043d350e98fce1d7a869d0e10f411fe63fc87fb0f5143460f3822697f332741368bf8a19b015420b50c9889a43163f887ad8fca1eb2321c37907a20fde01d839487e7153c358864709c509ee317856f0d8217942f3827b07f20fcc1fb86430d5e43141fc86c10ade198c18b90488c871bf437d86f1219a146c33186590c860c3418b832f21924162322c6450cb109ee2b7862f0d82179413d90d10dbe434a873c33d06bd43963f887e38d461c4638887e2a1c713ac35b438986e20e221cdc373073543863f38792a1bf29340c289dca1bb133c27083fe835f06640d750d9954629540c189e48d731aa435c50c380ae021213dd0d10dba09ec2b7862f0d8217942f380ad07ea02941fd90c302f219642a5854d21b2009286dc05500b6105a86cc6db0dba01bc26e90d88d6f1aa435b50d980ae016c03890d7891612da86ac5930b71434613d862f0ade1b042f385e50df6146c28e90d102f205ec186831709c20ffc05686590a7e152c2a68617004a03541138067082d4346360862f0df6147428d908f0ade0fd4861c6590c871ac4861427b8c5e15bc36085e504f61bec27990cc84f715bc31786c10dba1b7c13d84cf0a42434213dc6df0dba1abc317856f0d82179c2f290d507ea0fec10282090a42138c18e87050c860d9413d865aa1ab1b7c2b7862f0d821794869d08d09e64346382902f0cc5433e1b88557077e0e22863c71b0e7d4316360856f0c5e0fcc1fb90c7219a1b7486250cd8df6432e2858520a1930a0410550c78d8218bc863851b0dba1bea863c56f07e60fdc862c6592187190c27150c184da156401781b0817303e408940b5816a002c05c50bf8d5e144433d86e2a17b1aac33586d0a1770cac2e886bc8d971abc1a9850d0de21b8c2cd833109ea1b2c2df811aa173143435786f1216f0d4c37250b593de060452f50b3831e06244ec50b193da0634555436f89ee1b2a08dc6ad0d921b2c320856f0a9d045608a800d02350db61b782ff06d942be0228390a15b3d4479486951eb942ae8558f270d263d5a855c69d0d223cc2854c3590dcd429e2b5838ea14b15640d750a38582095c08c50a188ee0eb284fc2bb0e8942762d0864105661a1277fcefd0d223bfa84dc69d0d263c5a84cc257057d425e07c81468dcf1abc37347778fae1dda84ac379033e011c01250938ae20fdc1cb4bdf83ce082a393c7e90e4d1f4e3e387e70fa52f765ef8bdd09c542462bc804707251e3e3e0878e8e7b1fa439e47458c821a12143c0f900860a1c08b470f8e1e1d1204ac17b0129423e279908d87b60ffa845c1a1039d422607e8140a10f03e40a050858a8a196a841c1e7045942061779058a0ff1abc28986150dc941f60d085a5039d41ee3c6871b8fba1c6a83cc33106d51ca63eb8728a0ef190432c507589e60ffa590c6eb0bc62c82839c6ad0d9541c63f4878a8f631fec3d847558fde1d52837c7b10ff61faa3dbc7c30f6d41b638887b4a0d71e3c3e08742a0d31e2c3f487c8a0cf194c19486baa0cb16fc2f3506383ce08a2830c5950b71417e2998680a0bb166c340505ba0661faa82cc32f06c9415e1778364a05b0bac816505585ea0a9a829c1a3034a0c72828c1e70421413e1ef84e2a09b1ab419b85e30d991c5638a876d054d412e3c1835ea09306cc199820a8ed31fbc3b4504786fa0dfc2715045887a11a2821c6a905aa194c1af86b90f071fb43c1504193ca06344b0503f84a20a9a81ec575072940ee39d87858fce1d1a389c7130f0940e636b88010ebb1f6c3ae47598ff61d6281bc0f900491fb63f787ec8e631fec398503590061cd63e18734a0671fec3fc503186020afa817c2e9205b0cb41b2502b86660832814c3e10829) (ReplayFast.packedGroup 6 0x3141ce8089076234c48be8eb893a742f4164851913a644540f049d38a3242f44e950678b0a012c3a7879b20ce3b1c1dc839ca2a31f542fc51359d2e35fc0f08e852176086402584191d8e164c2c891890c3218a476b85670b714456876909b138a43e61e183b71d9143b62d283ac93a742ec84d89d3092e271285ec0e301da35da85dc5970759429607189aaa137432c28591d4a0cf44f477fc6931db92c860b285f6839f014c0e747fb8b464452097c051025d04b62c2812c8fdf1ba459047e98b0a43b23f3c55323591f962cd91be8b1316248b747dd865644d213dc5bf04f51f6e84d8efe8faf0de48ac47c580a645423e1c05323291f0634590f88f7f066485247bd8d5242ea365c6cb21711eee28190bc8d7f1aa435f41ad833206b20d8c19903610e1e1b88386871b0dc41c6417f82ee05fa0e0c19b03810e7e1b9839e838b066c0e241c38336070a369c6ab0da51b6635586d88dab1aac36a46d18d561b423dcc6a920cd1aee35486ba87430dcc1d046bd8d521af236bc6ab0dad1ebe1e091568ef71f0c3bd47818f861eba397c7c30e5d1c963c087248e1b1f04386479b8f821e6a3cfc7db0f3d1dae3f2876a8ecf1fbc3b3470b8fde1c2a3bec7fb0ef91db63fd876c8e731f5c39c47a58fba1e9212ac7e904a91c663f487188e0f1f9c38345318f8a14c2262c7bd09891df63dc84c48ef71efc26247678f76131217ec77d05f91c2e3bd82fc84ab1d9c12a40078e16001a383c707000d1c363868006a2bb1b042b7915ca3d715142f342b9809a0ae28b9c05322e50b161bd82c4837b067c0de46638d5e198a880c05322010dbe356836ea15f0de485751e986a2416285bc6af216d424e1bc9092a14f0de4853410382f2040a326c6b10c9907be0d181ee8dc71abc37146e58d5e1b921c8c3790721171635985c48d931ab436446c78d5a1b1a1d6c37b0759098e0d28262888b0dfc22246cd8d5a1b321c9c379072542a628990a8a27b168489e50bf86ae42fa83ec06720f942461bc9090a09b13dc82651e7809a014c6ba51e586220c2c15f51e392de19b44ae514b8e3a1e2210ac56f2295083e107830304294786265841aa3bf15d41fb51dd820a05d28abc03122ad45361e6805b06f616748a683ad08da1024271851d22a9476e1e6837b08ee0b128ecc5bf0bc9475e26391d58996105a8bec57122f9474e3b1824a8ea31e043a851d18db61a0a8e7c29508ae051a3ecc17d0112030a2fbc0370171073e0cd858306e6188410d90ed038a14b43a887810f3a1f641cf85f708ae073a8e6c3db080546ee2cd91baa1db066c10d862121d9472e87585aca39316fc8145161a2c216b28e3c4d9091547161ed8414a38711e425b47ab8fde1eaa8e0c6c10cb5455e1b8855722ad46d61b991b4a37f458c33f51bd8336087c0e2438b86e20e2a0e3c19b038d46160cd8585230945be0cd82b9043e45ba8ddc6db0cfd073e367868280c7018c0d082bb039d45de2b79176a373160c1ce51b78a5a16b2069c0d3004946d622d839ea2bf066c8af47b588ca13143da87e50f7946ce2c29170a363155c2bf86210b591d1e3f38747227d46be3368a38a153185485451ad8c4e16b28d5ca3509761bcc2f7514580ca4512207c40f09c544f61bd806508fe0eb23e8c04f227910763f487d088331064269841c8e3b1f9c38e47d58fba1f52874d0e90491460e0b69182a3531644029819b043646a28c4c19b231146a62de81c5234f17e43a887810fb1469637691a38a1a14928d0c17d018d1de63fd877905f9467e0a684b6878f165c1e3519d86a61bbc1b55171833645c28cdc50b0a3d46662b385bf0c5a17a28cbc52b0739465614c9172a32705c48c8c0370109463e1a9902ea31b1a1414a916d80a645b48b9516b80a645aa8b6d16d0ea1462e197820aa20b11244a5439586f20e52396c4d909a61202099c7d702fa1cb4099478b8f161fa40299104a313071412590e9a1d21d1a8c3c303044d461614c81c6a2fb0de4020917ca30711ec1598144a2d745ac8b39096a3030f6c20d50978336425a8a2c59706f60f2c8a2517f8a82150c012515186e60a848a8917322cf459c3cd517d87f20e4a1e3c56b078d42861bd85950796428215cc58907390ad615a82b9063945ee00180c4a20b1e5488050978b1e44121e3c3c70b71059e0b39096a2f3456c2f251778c821b0432c517586ba0b6a8b9c19b0b22071a8b8c219038945be3cd9167038945b63c0879d220145ae1b9858d08b20e7a89dd0710f2904b60cd8155053204b489d81c6a2d31a0c342859b2171459e3e0874ea2cb44648b1c5450c2d11d623a847109c5458687087c6a2bf086c0e2515d8bce456e2a2865889130dc42b0844707150fde1bd83c907ed121e24384d10911456632085750a9d455e224838aa2ab12ec1d184b4a2a715d4321503d86f240f23ccc2a1227d04be1b9839f025e0a4c3cc51518b1a118c1cf42c58b42016c1d642c385860c2416240b3806a03bc059514f809205f409750c1833243028a6c05b0b3a11cc1d6513f833644fa8a5c6c10bca0f6c1ff84f30df612ec38285ef22930d4c81651478e961c863ee8720a28b11e41d65143801a00240a051418012050a89fc585009e071a89ec19b01ea054414c81c7026244ee3a682938fae1cb2147c29306020a3a89cc50f0746120283fc5090a41)) (q (ReplayFast.packedGroup 6 0x5340ca80c323aa02740be80f112f502766908e1f1c3a022401683eb009a027438b871b21c21e348cb40c380b60b1485d90ed0586030c6b48d79135635d2061c2c31dfe0124096819b160e2bec09380c31a5634ca061c371011200b4061419ba44e26ac91440c3818622cc922412d825a3a020cad1d5032a445491d9224832b066c6e9804924360ec46968dd1011200a40be80c30e3e1c8c38c8739013a10840ca521b80923adc697802d07d602240be809d0e2e1c740614dd39c3e0ec470e419b80b642ec876921b1ba602240cd804b227604b41b883bf005a375c91680f5018649163908006825b012c6e88ebb1d4a03d40be812ca277388c1df8e1c8fb3490415789d30fb234646bd8d691afe452c6be805108b644ec6c089d3249144ee0168583240244ec1cf514b80b642ec9238d80a0f7134c29047d98fb249044e992448fb347543ec924113a60abc84d807d138934de3d2878c8fb349044e982af00b60b1487691f10fb134ae69586931a6d26ae14c807d13553bfe7118e1b0d26389a3ecd1d522261f640b782c324122d8490c8eff1da92d867108e271c2e146414d8b608fb341ec02492191d723b5469887d9005a452c900521982fa1464584507b9a4238847118dc51c3a02243d7802907d641ec04e49d393a6016c85d92191d720efc76a52499afe0abc6b4923b1afa116c5bdc51921362dea923c2c50d22361a922d1d524760abc84d80f113891f6669887d91c4127164e2897b02fa14647105241a40e4902921ce1b1d4e3aa428c845b16f5490601d91d7072a0e4491fc571239948f628c8ec6a40f00ec6b2c05b1ac947de8fb920696fb38947108e230c3e14645be523b80b642ea91cc593083148de01d92358ad60e52919cea7076e3aa2918ce21076e387a917c3df012930be6178c3109c548b60be8e22a457361c6c086931af13ace71083c31c4525fe161897f12ee26143388eb324423a32914c17d1c2d489e0be8e1aa4430a6414d8e26a43f0fac1c45197a32e0e22157c2af2441419e02b8142855f419c1578035243d419e02b906721760abc01d800d13a605ac0a152259afa0ec46bd522381ca037c6945067a0ce488602b82af001a050a833c2af001a00ec01a9067243f01cc8ea8960a0cf015c90c91ff227a43b40a1816902d6419c754521da0d2484a875d0eb242547fe8ff8ec9077e3ada90dcd33077e34b290cc3c3077a3aea90bd2130aae00c43e4907107151b167648d7d1d063a548d6858523661e143e385ad2426154c75b917d1d950abe02b82af21761b140eb81df1cfe35e47488ea70096455c1db83b11d523a940b5856b0726197428584b882cf0a540b35215a42a36046be8d750c56372c8805215a42a10ec3d0878521c2485c76491011d0d485e8d98e8323ce46e28d9c04b236548568d6862b1d0e45648b652138aae16b28f8c59d07590abe8fa82aea22b36041df8d7a9ba73a1c1df8e809acb0eb42998394855f1b141578d649b9f160c315839d1b97434c21d4d65a13643e402b8d65028603e46e9911503a63aa46e58dce9ba73b1c6e58dd2a22b43e48fe91f11b9714640ae91149acb05a403e8d791d52038c28c89c4855f1b1402b83ad227a43b42be859d222648240b480850286036407c9213242e48346e582af1afe48546b24dcb9d0a48546e552179d2e373490ac51902ba28ca909d20b241a483c15792119afe0f0c6c042af809608648a391890306062c0a28a15055e08ba907ce8507863a1a8a3c04b043207148a380c6a41b18ac3118ee2a4173a5c1e18e98a4133aa4903ceb30d223aaa902d16722e5480e8a381c0a4030fac86751ff87720ec475d51fda3ce35fc74b91571d0947ee02691568ea31d4488051f98ae20e4a50dc5830c56286a8fbc6950d3a3b9a770c62b0c523b828fac16b096d47ce26884d9082d47c68f38dcd1aca455c6e551ef843246228f6c6f906d944d685e9134a3ab038c0748d18a37f13cc2925195818a451c0e250f9a1f23b1c1dc8ed4a2af44042c8879d84321d463ce87510389444e865850b23c1375674c8d811d0e3b8c1ae82190096188c8c449d393a63b1c1d88eb893a70ef41db8eb68d8b015c4e9808501b2050c07c915701e246540eb90ed0d8a056c6ea8dcd1aca375c6e9804d0c56160c1dc8a1b873a1e5c3d28a198876145425c46c580ae43b420c859f03ae050c07c82c9143628c436286030c0e28e40318a1914520db437c84b90cd63b7250cc35d1d321a4c75046c5859228d48df835d0c5618a45148dd71dd23b842df911306ca40bc19786c51432179c138856f1dc946fe25b8e96a35b3a543158ec89437286c3038063235a0ee41d88ed51dce3aec8a9868f1dc946b676486931da1286e16491ad07720ec474c8dd71daa3aec8be91531dc20a3c7728629143546b61648ec71d2a3b246e9862b077e3adc8a9828f1d9e286e1388a1aa32b12dc89a516f8a16197289ac2c9226a0d7474b5159852a0512833cd7f1daa3a1476e804b20ce425a8abc2c900ae14640b0915703c243b488a5157891a42ec84d8a49092e28ca88ac48d213643e451949d38592015c0b5807d217a274c6bf8e9706ba44540eb90ed1daa1064763862b077201342c189c7073a26d4870836d0f8e18bc3f38ed6a22b3a5c0f08e85217608640258ec70b2246240e286290e961d3c76b87210f36) (ReplayFast.packedGroup 6 0x47446c4478d8d2e36143a28d888b130ebc1e683c91afe35ec34886970aae361c6c28d890fd21ce46c141cf813a07840b3808301020ebc02481cf0b1239f474180e50c56160c1ce879721c21e943e3843b24263a041e891fd08b6129c4a64589813a0ebc2c2878d0b1246cc315874f0f0a1e6c3e3910124263b1c459c3d11d6d162602483af1d2a1f142c4916d14323a7414a91d11d451e361d786910d2e286450d91b30e9e1e6c8808ecf0e8f3b4c3a2c7390831073e1d783cd0792073c73e8e851d0218ac34886971d1a3a2c74785a10c821ce433f8e890d9e15fc10e85fb0fa6484a0e7c5851166161434886970fb2073c8d987850f8e484c2d68ec31d823b142a885530b421d143208ebd05be47020e7c5851d263a8474f92130b421d143e382950e8d059e0f0809d075e059c3c68d691aea35dc6be85850c56479c0e78d7f07a235ec3849212839f1a4434b8d871b0a36241598739039e360a3c6c09d03c2059c0418081075e1e344d58e7d1d060394315804d0b060e7490a90e10f8e484c74083d123fa28d62538493129928c63e3921293570ebc04189ab009645642c283af038e45b43c291ad1d8e1f1c1e892131d6d26ae34889ab0289286e0258e951d3e3a8c2c487391d3928660258ed122ae3a824d5c295225e45b4768416780e20ebc1e683c91356059c6b48d7f0d221a5c6c3909d1b0926ae70b8e850d221a5c746909d1d15059e2c2816711673a5c75c8725a36618ac87541678b0a012c34886970e4a155c3ec85ad0f921f1c83887850f5e46cc0e38dcd02ce38623ecc61f0c563a747508e9f0e723a8a392ce1d1d86427476046c5873a187c8b042af82b20a7422e8a22832b1f1c093d0e12201031e27983fc81873aec76a80f9220a375a04ec127013a030c06382af1ad201648768d7d03ae074c6c08d770c56065225cc5ad2426155434e8d7b1b0a454c6bf41959aee35e40aa835d146228d4514845b23da12e46bf4127818e075c157809d0186031c362805921da074c3ec804901c61c940ca812702aa286c75547258e4a3a423ecc7251d4d1f3e01692008e7319048dd46c59c4601648768e1f0b0601341ce87970f4a074c3ec8e1901ca18ac50c40c78d8a031c91d8d7d1aea0abc6b480c303be26aa362c0c70186027415786c48ac315841c5471982aa3a42362c1df0f9e1ce438c81df1cfe48a43624719809a455c38c8e908f9f077c91d8ea71c3e1c960be86c582aa27ea063c0c70d8a35d238fc1c722ce0e7a362cd811aee0abc061809d217a18ac2c28d69128e01d403586c51afa44043cb90e10f4a1f1c21b92130b5a0f944598d7a8d8b161402782c523e2361c6c1879904361fa43a5852d22a106560be89fa818f031c061809d055e038c3c68049128e03c40be86c513f60784583812522da2bec7438e7d05c6160c3158aff073a06446e54127a136055492140c7855e0274061805b23e20eb42be8b611612036402482c5032a049c7438e8924523a0473e861f043a031c90987250f9d049e09380491d423a74150821f02fa274a0cac195055e030c02d91f1075a15f4162809d0e3d2c2602d8085006a488c4a3c9471386048c4bd471fa226038c38f89fb160e2c2424a8e85228e3a5a5b0ce231c2e3894025821f0c3e07143a587850faa1f1c8db85f89617181c20c40c3813a12dc06149d3a406031a4e2c56b0c8526d60aa817d1279260626985248e6f03940934723843246520cbc0e5228d065602d83ad0a66190a061c195018648446bf923b076e35f20cac05921da075c87c40c3813a030c157819503be43e20cac9d30076016c85d83ad010a3acc907857d01b2482c093c17d228d030e157809d018648cc91880e302fa049c0ca806b032e0edc89a419786ba05f40718155009248f474181970532086439b87850381049e91881551279030e02d82c521760b0c759920f024e0a640aa817d13ed027603e872302e626046bc809d055e030c4e281d71b0235dc85e835d0c5626d434989c706da1bbc6c385a30cfe1a643208d84938b35a46ba8d7d02e626ae38c8d789303030c03e80e312c125fe071817d00fa25ea391c09d0e4635f41578d691afe116c0618b7a8e73013439c8e16916715441c947d99c42386c34e8e228f1b385c0258e1f0e73455c70c4723813a030c157807d2136038c4e24719853245b204ec0c3055e016c16290bb21da02740b9922b00fa1c8c161922724524884852419b88360f6c096c08f0161027615780c3025a016c8f890ed21760b1404e9113033601f438c471f82fa388471186911c4d1c660b7805b075a15f48f890bb0e32186431c917d0e3e05f4391c0e312f51c7e7108e1d1b8a388c22492168e332df40be897b161210cc585419b858648245b0921901c626ac742412da29635fa061c2af0186274c0b88173025a47fc0eb80c3055e274c0b88173025a01f48ff84190b26475c6e9922502fa038c0cd897f0cfe12cc28585250a6e1c5e31885b88337106428986030cba2604211897c825b016c85d90ed23e20eb488a913b0afa04b41df8eab01c637520cace97076e3a52093ceab07863aa2061c1270186027401a83910cba142c25941278186027401a923521f1030e04e80351ac902760a682af24821f640b8817323aa0654061809d1a3235ec1f591d7211a2aca04ec2af24821f640b8817323aa))) (q (q (ReplayFast.packedGroup 6 0x5343e98fcd0e0e05bc81e90068fa71ebc4da479d875e1f4a3a0c0f520051ca673880f31b82400c09780491ec616443ce87288e0f273c70940f583a61c92079c0071ac239c480180f301ea04be78e81d303ae2bfa07ac083075e07cc77680f51fde0f241e78fcd202222cc2c28a3081eb06fc0f98eed0b22288c09381df0f8e40442ac89ab0b5903ce8018e71000e35840f98eed00aa00d47b18085029a03cc7cf81d303be0bbc0b78f1d2022384c02785850ab203d43838fef090e0eec22d89c316de061c097470787861fa43ec40f380aa00d4042814d011639c47b182c90d3a1a6c808901d2042075c2b48f1d0586013c14c87070e9a1d3c149879b0e2e406c2c587291fde0dec85d84570262477c0798fcd004a0ef447b472988b60edc1cf47178b261c5a383c1c122e6047e10d87d91fdd04260eb8f1c800f39c480180071b82047c08481f383b2077457f410983e6015404b8f631dda083c01581f7131a0ef47e6803b010a05343838f9f03be05bc8088e130f7e127c07a87410e520422383c03b207a1a6c80e45b18aca06bc835838a83e7039c7b1411fa0063d8c0738083075e39c47b1811f1e3a07cc7cf81d903be3bb4808802b03ee15642c287bf0e7a1f240fdc62b0b5907ce164815905320b0c4a1411f812e3d8c0e981d11f3e3bb4107815903ee24fa003c0070106001c7b180dd011239c40249003023e3fbc24385b0823f025c1e483cf1f9a40442008371005a0fac3e7882912fa25243c4811f0e0d001e7b180dd012e39c4801800703e6121c02d8085007200dc776820f1c2607dc0a9893e83e739c44a384a9092e2532014c1df1f3d001e7b180dd012e39c480180071c2600dc0b78f9f06ba05f44bd8979005206f6197836501370c2c10840299ec60374738817d06ba25e40148eed1a06341c4b881fb03e6026c81681bd03ba3f341e0901081370ce41a8834f06a625cc4bb8985043a0a5c3c386d28053037404b81a703ee083c4b840079ec603740448e710092025c07a802923ba0764776820f033207dc40b809b0e36001a584c03b07211f4e1e487d2960f143c8c04a23891a04741cc848708b63c747cf82c302b20a645114aff8e4a40424dac9b51c252bee34e9010946b05a43924a31806615642d687c920e21cf41c481af07ca07c405949b58d3a05bc7cf49ab8c563d8a459c61f0fb3104480d47d39f9a37042038f628e4b1a747cf44078b0a1c92200c4010996101a3d2c59100a6086c3a84709844a17ee2cf908a897348743e7409da17a0272071c0512369030e2d1909e813b038c061809d0bf635f43d28d6900a20ebc0eb81d31b0235e46bb85830c561c2425c47a581c617ec6be80c3013a0ebc0eb81d31b0235e46bb85830c560d7425c87cb0ec6092c10b80630d26361a3cbc2e506c917ee06180e3013a0f3c6c083cd1afe074c34e8d788b770d3c1b344d18c56187c74e42bb84ae0a2215cc22d062207b4012810309a2136420d427b82060092071c0c303a6038c2fd804d018602741d781d70102020c3e985bb07a21f644da8eab11660aec773858d0d1e0e7477287970f4a26ac21d82b91dd209ec77048b381c622ca4dac04d0b0618ac1ce879721c21f543e392130b5a3b14752852d0aaa1a4c2fc8ec11d861ce475f47d99d323a4c74885830d261a641ce87d921c228c22ddc04d073206841d783d71d523b5474b86930d32160c3158edd1db63b7c1ce85a30fae1ce43cb85bb1db21f542fc47d3813a020c04080c30bf601341cc83af146a1f4c6e78afe929f135c27084168bf308742fc42b99dc648346e582b8916726d471142bb857605123e9c48d03ae074c04080831d56038c28c81612136253a3a2c53d0bc917ee061809d075e2bec45987451612155c3e981d30c563a9c34986991da23b3c76985a30c821ce433f85fb1d991f4e3158557018602741d783cd0b4a1f4c0e98ea88fa71a4c34c8edd1db63b7c32087390cfe3b642fdc6cf0afe08742fd87d30b5922ce57d80c311662c1c0eb8ec8960f0394061809d079e074c04080831d5605844a6848f129522ce06185a7160e074c4594b0795f6030c04e83c9160e2d825bdc04923412d8631585a701ca0ebc0e9808116c210ec3d287cb0d3a1a5c8fb8ea51d6a3ac490987390afe3aba5b0c0e514692c265848ec907aa3b1a584c3cd079e3b5257dc09d15f63a541e68e96960f020c04e4aff8d3a074c7484afb95f6030a3a3c7cf07d61d1a57dc1d703a63a6434e8e90943706549094a1986a60daa4e9c35d23dd273e07a914e9357145425a48b39d921a74753478d87d2433a3a3cd37086d1d163a283cd11651d1676383c91d7116c60ab845b129916261ab831c839f475c8cd4167809e4612061c09d075e030c1ea83cf0b62077c0b38e7f1d0a1a6c34a8e8b1d1a1d14747416782ce35e46bf8d7d0d361a546c28d870c8246320b3c04b02ce3b1c8ab8e9682cf059c8fd8ea70d361a5476787471431059e74a8e9122d61a6c50d8a1881870274038808301020ebc0b38d811d0e3a64072821923f63b241e683c9018616242c5858f1dc63b9c0e78d8100960a5491689d28b133a1c9168196839f474477440c39daa03940a180c30946126c4e74167813a0ebc0b381cf1aea35dc02785850c5616246be87c51b0e1e346bf83d11af6155c90987e90f8e360c3c2913f052a) (ReplayFast.packedGroup 6 0x4bc2d487c6823f18ac1dc85ac821335840148f9f1ec607640ef81d31dda404478e855903ee161421d873b0e7e1cf43c287630f9246cc6e0862b01d616b412483b9023d00a60028f630a560f5401481091ac203ac0ee87251dda083c73881f7228a0b6c4c68fef00760ec47e64725823a3d8c0848d6101d600a429582c903ba075c776820f1e3a0b0c0fb82991311042601480050a560f5401a82db1ce204244e28fcc85b705ac86141098a56077477680330aca00a400281d71e3a04241648f63023a0a6409b82c30e921cf414981b11c260b5c0b880ed128500a62958f6303ba075c03e8eed1e3a0b6c6e080ef1ac2083c0fb835d0e4a3f34200802907d62c7c16882d716322c74393c34f205d1c9629589c500090b6e06c80050a5604247b1804b0432065c1ae817d231239c416d91450ad63fbc7e683b123f51c1e025903b22e117e60be8af88a5714ac80845b1871241a42d6452b800a1a6480e91531f9a3d8c084862b077e484c3e3852b079a3fbc09785a9824e3c72097c3bf1ec618ac25c8d6124261f1c870839d009a04bc6e0452b8a563bb42d481d11e3916a67b180050d3240748a98fcd02120efc31584b91ac200d490987c70f0a101c09b8dc11ce214b602a80ef02d60212295c1091ec6001434c901d22a63f341df862b24261f2439e90210266430401981b11c26099416b8171235504260028d091a0a042480885a90afe160c810901b1fde45341e6841102d637044bf8e70821300147b1810903ae3c742c8858b1fde406c8a284111ce23704027829904320702084c74b0e4204240028f630b22162c7f7901b228a10447388dc1043203945bd443b805607dc0d742db800a0f547b1862320361c5c8104293806209b40d841f388ae0e8209bc04f0532071a099c0050aae15547e69153203904be51881d11dd903d612b8355058103ce2638484809302ac2004007826e040a002c00500923bb2002c00520063d8c0d3800701ea03bc6b0820f005607dc0978fef076e03cc1e990110ab218ac3df858302171cf43e485ac81e7400c00280f5000e03bc0d3820f1ec635840fb812f021639c403e80f302ba2c84709412f80760f2420892351ec6406c31190110c720f0c59440f59b82001c8018519200603d4025812e81eb001406c813301ea48dc80840f5800a03648018f63078618ac21d87a10f0a46cc07a41339ec60ebc1e483d31fde373c808410b823a400c7f7848708b60edc59340f394120f0c1db90111fde15ac1fb4007800a01f40038e712006055c7e69003077a001c7388005005203bc6e0817d010227ea014cfcd034e3d8c6b0820f080207dc1f58a0a800f3f3400290031ec6015c00380291ac203bc6e083bd02163e7c1ae816101e61dd40f98e1302ca04ca0f9c0330aca091413687910e1e06c2099d129210e099414a82da81e700cc2b290710e7a09140d88e1304ca03cc894410b9f9a400c1de810b03a63c72085cf63080e03160ef901080533d8c019856503ee06bc3a1878f243e0ef4801400780ea00168018f63000a3fbc0248eed000e009c01d8037006a3f347098d61076611240fb85b0800f400c0028fef009203148088007075e0ecc91a8fcc800f400c00380051fde012406290111dda00a42b285631f9a40741e9903c805303148088eed03e6042c0998fcd01f200cc70982450f221c3c0d8826d005107ce06290111dda3d8c13281f302ca05a4709828f005e15a40d8873b0e861e143c79021048a3f341e981d70e2e3c7480d80530b22457a122c449071507ce02b808503ae0f4c78e8fcd006606c4093873a8267015c0f987490f2a042c7e6803302661e4438781b101e6075c78e80530b2245cc8e7839e81e705940b480f282173d8c1e9810b01da26820f9c05720e21cf40998fcd07a6042c04281b102ca00bc709413380660e2c2248e1302ca045a085c05707a602140ef816501e73e7c1368e12818b3bb439285590776160c7b181d31e3a18ac0ca85ac809307cc8014005a0063d8c0028027007600e401b80351f9a3bb47098d61089207dc1de85b0800b001c80180491b820dec02b8f63018a3c7400283af07920f3c7e690110aae161431585ad09721f246b09071011628c43d78eed1c26067c81b4005818a3c7402b8f63010a05340b281691c263e7c1ae80f320220774776841104da00bc28c80ed2036086c2c58623049646243b08765000a1c9c3d3810b093e10ea079c057146a0212062cf63018a075c80884110c560f0c31c80ed138d03160e98f9f079e2bea024c007200602ec02483cf20221e7407a404980ae02140b48f9f00922bea043c04b043216148c440499ec6015c04281691f3e0d7407081651c26075c2cb81dd1e3a3bb4025821904da00bc02491710a5606c439d873f0e3a1d8c062808701123582043c24503e2031404380ae80931d243a5873d0ec606c412585510c3216e2003cf631ce2001c6b0803501e6370402487291fde016c1499011079e075c85d80851e3a115c0a681df04323e7c14c81c102661d32149d0030526161407ac0f51e390a4e3948fef1ce203cc6e08049052614b43a08f1c8a5b115c02d8dc120063d8c10c879d038a47c43a5901b0faa18842fc852d092e1fa2149c7291fde016c73880f31b8201240038d61006a400c7b187411e3a08640e287490e9a41c4149879d010a)) (q (ReplayFast.packedGroup 6 0x2a1c58e84b70692079435f90bf0fd6252454b463794aa141c36781631d9e1be429391ed091a0b2457d84e509ea3b9416e8a970c6e28dc51c8a2e8c6f0b241a6812114da2af4336832b0c6e2dea772ca87022a17bc4f28abd156a194c771c1071c292bee52a8afb1d9d3b7e35189a10da93b7609586d9206a05fa76dc6f123453b661a78e228ea71de43a982009da3144c85b4ecf93ca061455c4aff95fe279217ec77105f93b3627986e09d9313cc8d246a18be61b4a13ac251068e194c166866d04ea1a8415281a70b4e06fc0f04ec386060bfc18081c904521b6c15f4ec184a20b3413a4ebf8dea0db2759c2eb06d93abe37b8eab89ea1b82754c4a30d45286619886eb1431253627f894c8f7b13c43de4ea787b60ff2747c3e908a93a3617c82769d17181c068841a9d13123c32886a29d0f10f424784689d0b14242924e838de61b826eac7ad089d17661f18dd48bab17642ea854e85ef140c17b4e7f86821b523cbc34f0f2d39c61a7836a9c4f0ba41b64e2581a2089a31bc76f0ee21db43f687ff0fbe1af436986a50b8e17c42d3863682c7058c52a4e2385c60d92710c4ff12f51fe621e848f0cd6113c3fc86d49c3f1434374852495f30cdc57c4e1d823a477270dc4f30a41028605380a09c2f079c068861506b208b2709c1b30511375e2f986d6814302840124dd5819602526e9c25705190f9e1f3844c9ba315c41ca47f58ef61fd26c4d04b0d75058e0b18d8921b1372e283897a91ef13bc35188f70d75362603e8d891b8b061c4b04dc18dda149a6cfc50d0dd2148a6c4c1631545361e1288d7d865235f2399c3450a0a04ac337817f054e1dc43994af989ea2be26c2c5071299360e33686d513421a826c0c60704512be63798af89aeb1bcc29342f78cd61b520b1c32f02c635d417b4d7f82ee1aa427583290ef21fac3dc42f785ee2afa6bec2770ed635e63f886ba9aeb0d4c82b4d19957206244b042f785ee34640b1807d12c135a60d98d371acb1b041064d618b36459269bc1b3051534ce19789889a57141c4bd87fd0fda2ae427587b9150d34861d4854e9a33062455c4d09836608325a1c2ef23d90bde0b1893f02c60bbc37c8abb23d2141c1a682f70dae1b542f986650cd619b42858b43166a341609d84ad090a2d4e26490ca85ef2d4c2f982f696a747a453f42f78dee2af4682807d10021d743fe87ed069a0cbc17b8961017a08ec11181e30422171c5a94d058ffa1fb41978365069e341455980ab09e6200c39a8507069a258454b80bd02fe04ac55b8d07895a432a5a9c6bd09de2ad217bc2f716a62582682c4f10b921adc3288ab49a070bbc8f44b7d80be00925a9c23b017a088a590c53710512c76328865316a5058e0b189e495f317748394a398ca228e48d789ab12f51dce4bd86510ffa1fb48714163829a061457c8aff21b22c840b18ab88e5f0b44336897b0ca2128c4d54163963a1be48f6836b06120c2c1a790ef014e028437c8527091a47b41648507069a22144408a9702422dec3b987350e5e05fc05d850b0dc2475c0b184c90996016c082841b004a47c423c810296f70b241748a870cda40fa5b0c0ab04212c8659080ab15762ae458e84f3069a141c5b080f101761b5c3fe88030fda1cd40bf812302422adc54b85090e4e149455a8a870dee2af45b7c4ef0f712c865598b2115722aec283834d16de2d84283834d0dae1ff43ff88030fda1dc439a8b7b06da0d9437b834f157a2a5c27885c902420b4433690550d792dee1a682c916f61bdc55e84f10b921ee435e8a8705ea1c9c54b81210cda0a9a5bdc2c90a0e0d341b58989069e29fc54b81210cda05fc15582191c8e3dc48c190ca96df139427a8ab5157a17245b086d70ffa1fb432886b696c317c42f98a7f01a24472593c2830bdd2c8655c8b1d93f62afa57fc18112c12bee37c86e095f30cbc86c4ae3a266080251ac3311311288e3fe87ed0f7128261b2830b041927ee1a986f106d5273e27786510d75271e3369024938b174457149b5a0b61aea4d5c6a313431c443ff498d8f5a11324c4c35106d525fe33886d492f70d1c4a6c66d0da925261288778927f0bbc1b648f78e221fc23dbc7b7100522ce3f887110d4d20a62a285e4902f0d340bf86d5023a199416047d98392089a3eac34f05ca0da23e9c56508751e9e0b28d9e8f3b0f3c91d405d80ba40da3a0c5910389114e3be87a908a51c2602f870883f716142ac81fa8ac310ac3a0444b8896158238fc457052a1c7a3bac5450cbd1d960be89768e931de43a982028e831e2c1c447298f6611921e2c3c507211c962ac843a8e470d3c81647218a8a14d432f46c58ab215fc310810b087516a62bc8047072911ce239846d09c514ae2bf86c4881f011481e41338816103a097c58b22bd031613780c4821315a42dc40c58ac606c2014c257058100163908b7a8007001408480c51fde016c01a80291f3e05cc1e6808503be40447b1862b03a63c742c2813301de37048d987850f8e16b41df8fcd22a640743a587210e921cf4025821903b23bb406c872316f6000c73881b108f209cc6cf8e12818b00a47cf812f0b060312097c0291f3e03147b18133025e016402a8f1d1b8246cc3c287c7023d04be0848035000a00a47cf81731ec604bc04281d301de3c746e083b923f504be09980051ec60ebc1e88fcd023e) (ReplayFast.packedGroup 6 0x1efc18283170422206401d8caf00722f7426784e1080a2eb4463c3eb14dd037604480dd013d1efe1828317042220643df81fd01ce01d44ab47bf804e138418284cf062600ec01c8037080a2e845ee8b910f7e2ea47b1807903be282c5ce828905ae2c623dfc7bf0e861e3c3c6486f8e7a1d8240cc305062e08442708179099e05ec4678819033e069c84a8ccb004a1014463886f03fa3bfc776902490df0c5c1868cfd03a208a462e821b10dd231e1828317042220640bd8179033e21a40124819919e0c1418b821102f20c340bd8ceb1ee2206411481a1004a2f74434481997ba400c0bc817b118e30e480d8cfd0436087462e8bd90342035c01280d9103130e6463817902f62eb45d8821b172a068401283791ec52f765ee8d2b17592f760fb81fd18712f065e0821d043231825e0c4e109ae133c26e8bc104362f72675c305062e084427084cf18fa33ac5cc48cf860a0c5c10884e1099e233c63e8b99199633ae2018c2503fe406a665cb9918fa13840bc84cf02f6067c84a8025080a31b41f7888a919f0c1418b821109c205e418684cf02f6233c6659011044e33ac0cf9095004a10141bd901d172a2e2c5d08ba50096455c1da902583ba2ea280ec1fd204a231a675c30d060a0c5c10888cf2022089c66584e102f2133c0bd901d03fa33ac463802506f21014812d00307de40866278219179140765ca8b8b172208640fc88c699d7332c0fe8305062e084466590110a76138426b84cf0806105c8018ceb1ec540466658305062e084427084cf080640440fe901b87da400a808c17902f618a480d8b9103f2400c7b18379004a14ec46b90110725406e2088ba502f205ec0cf9095004a2e847b183b1122e2414808c6070102035a801c17902f62344469802499970c1418b821102f205ec6658025175a067c61c81f710cd3dc627084cf080533ae27084cf0792100c1c94ccb860a0c5c10888cf175a13842678379080a32bc6658c3903ee0fac4694ccb999607746754ccb98ba0dec66580530b220de465783b50aae3dc43cd839c9ee316443e6811e919f05e40bd81a1004a3dc45d688cf03a230e2467c1f710d1206640c81d719d5206640c837b19960de465783b50102233a7b8c4cf09c20de42028f711dfd3f3608587be9ee3133c2708379080a07e44698f6387da0fa45d04eff9dfe07f41f688d29dff07445c84eed97622eb42a98305062e08445cc8179061a05ec5ca82290436231c0fc8b91033e42540128ba106f62e9402983b50fd1231e0bc817b118e23140124d2b83f22e420c9c1931a55170e35985c309c53a3e0d181a1044d3a0e0f6822c9c3f0de41be83fc9b8b14fc299865e9aff257c695c18914a534160e4822a9703033c1d58418839b14cc29e85ed0c71058e0b181cd21b12d9627786570d7e43145b24b7f88e6105a237c46f09c52d9621e8491089d28a60c2818b14512d8e3228288968f0c8c1188b468f0315bc84285e6845f13a43c08e8e845708bc185822a96930344303822c968f07941014aff82fa11a255fc5db07f92ad63028ab4957b19ec7764abb839247941144ab98cd63a1a55ac3590dc92a5e2848d0494ab13d470f42b989ea3a0a0e6c16314aa01f40e6427589e641fa0e6cdc51545058e52a8163039a0ae413a4a7f8df2149a4a6c4f515691cce12882cd017a1cca442c4eb0f7109d653682ef04ea253455d8ebf06da1bbc442832d150d22163cb8ab915fe2af455f8a970a0222123eec1e504661f7213ac275129b24fc37c8aba84eb2ae453f82ef04ea2d1c4a6833906c92d1e7728b7e929b2c741778ebf233a1e5c5c08b49129a2d9213ac34d157229fc58e8501064e05dc13a8b4503ca1e5c4a48b6284eb2c741778ebf0f2e09d24a6c1e504a235fa13ac34d0a020c9c0bb8a97129a25243fe87ff03ca1da43b8871104ea2d1a68cc441020529fe280826505de0c0417f833115762af449f84eb0dde2afc1a68d2b0f722a5c3f590330daa19943358efe857329547b882b91a31279628783ab0cb90ae60e68f63157e29540e6816314da27947e6832b05ca141c1a682b90fd640cc36a8a7f0cca19ac55b813b1fdf07241614fcd957a3e7e19886f70fa9279654b89e502c629b41958a550a0e2216442897a9dbb141c1a686711db93dc603e81cc9ec71bc449f4369865a0bac1b44dd59baa1fc253fcabf14fe3c762f98ee69dff2adc776c13b05813b9e1a685070dad3b961a983649d9f0d4c375836896f70b943c94b1d85de1e4a57fc32b15792bee1a8902c8eeb1bdc36490730ade1dd42f44ab58dee41ca51cc53f22c528be27886bc8e9307943a449498d5619b412887870da918de24e8a2e839b18dc52a816312923b3c53681cd13cb3abc55e41cd95fe0cac2e589e5039a22163fe87ed0573273c55a41cd91022214283834d1d9e2bfc36b86d512f617c42f9866b152e432c53f8ab7069e0344393822f01e2106408a81cd006a11e415c49e58a0e0d3426384cb09ca1af43f590330dae17c42f9841b01a229fa4a4ca551d9e18dc30c816313ca29b44428881157e0d4c36586f10a1a2af4371832b0b96199437084e509e61af42f58ab50fe2128c3288711203e1a8c2f782c9065a0da231bca5502c63b3c55d86370df2149c0bb8a6d110a220455f86cb21723b248ce91a5157a1814559831f065a13943548a7f0ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x1541f7410b8e36042a3e9c499024630323c8c3b91b9d1c6e4aa818b12d11c3e39284b990de0922202c21b21d204ba06dc027080a2e6406d80551789101607380e100aa2e2a0fdc0330aca12e43e9410b9afe26ea016c10b005a0ed41e08cc28217328c65583bb194d00b60168cc681bb14e429d8024805b0ecc66d402789c2133c06e81a114360ffc013831702f20c140bd840501d6075c0e8820b005a0dec012807500f6258408583bf03f6255a085ccab186a07dc467402d821632ac61a8cc707d600b40fb8565035e0ec425cd06b0711042e27084d7099e1374315840702161f3c25c87910b061c3c3928c2e8217328c61585830e4a1564085440787720efc651440581ba068450d8ba1004e075c0e981d117522e745c883bf176e00cc2ab817902f600941bd8ba50b06047c3e4873d03624304132811917190f1e1bd841483f732bc5d04195820e2d9206ec317061a05ec06e8405032a08a448980d706f605e40bd807510d600920cac0dd07de009c6478305062e082c0ca81fb078d101606e8195060a0c5c647820b004e0fbc38d81fb01ba009c6478305062e082c0bd821701ae101c27084cf172a086c61081f7080a0ffc3f78c4e972b13842678c3d03ee10141ff8cb30fdf0fac03a90028e370f1c203871b1842086c61e471b83ee101438d8c59189e31841df86c48e37086c6598cef077e18ac2c284b8880f2e5410d8bb0880b219c50d43c789c2135c26784dd08222e946178cc703ee1c9431587430f1e1f3c6518cd5143618bc46b40dd832a0c1418b8c8f0416009c1f7830d044e10142038bc1078e112401581f719161c9439f87430e361e3c06e87cf2041037607585710076286c40a808107260f9406e8bcd0076206450d8571079223343f7862f17c9322e5ea821918b11fbe2df85e70c2e235c3158239085a1fbc67c4449984208645de43c789c2135c8cc862d21ba0f1c20b4407861a0c5c113886b004e1014075830d062e089c0ca8305191e082c1f784e102f2133c0bd8a1b07fe101c6458025089233ac0fb8c2b077e30d2675c075130d112627084d70891286e0bc817b06f200ec0124407804e1014075819509c205e4267817b07fe322c20380248893466420d440780f601d44b04405862e06541828c8f0416009c1f784e102f2135c267817b174a2e545c5837b08361124012803b07fe2e842029199080e2ea2224c30d062e089c0138b951716039410c80f11035101627084cf07fe2e848cc83bf1751065627084d70732105c2028399060a0c5c647820b004e0fbc0ca891303f6112450d83b9197f0ec46554a1b94362ede03d8162943703ac0bc817b14360092224c0eb02f205ec01d80250892286e0b18a1b03ee020440a4a1b81d605ec61a862b0102035c303883888930ebc6e841fb87de0c1418b8c8f0416159c22491990c5a43cc86e41958732138426b8b951722286c86e819517520f4c6248414832b0ee40ca81fa943705e40bd8a1b174215c401d8393004a0ebc2a487a50bd22ec43178bb6943716441d887a5176246645d4862b143510161828317191e082c01383ef09c2133c1bc85390a8e0ffc2f48619080a2e845ca83b10b221e945d8919914362ea2202c305062e323c10583ef09c2133c1bc83ff080932be0fb8c2a880b151c29c85e906f20e6427084d7082a18bc2028cbe991f13840bc84d702f6067c01c802506f6105c0bd8179212a138426783ff033e00e40128c8b004e323c5d08b95076232bc665c08102c532be2c8805302f6035c10b8750991f05ec0bc819f0072009484a840503b20c141868365191e0d7443f4c8b86f62e942028ca2990f067c01c802498fb0c5c186817b01ae31a6208822898bb0ed40b14c498ace18b486a4c39841617aa5eec305061a0d924dec4e109ae107a4cec99d17ba262c11a89bc97bb08c411c8992933b261c4ce823f132d027e863809e96330894610491389c2135c20a47e980a61fa2482c62b2425009e482802718f20fbc3488c870d2e244a482c02718f2241458c803b077e31b258cc90517321384267803b18da0ffc1f5807b1565244e64191771915241663a802718f20fbc18b8179060a05ec4828025033e068429d8549041631242c28643173213842678c6d07fe0efc25c86190bd124165cc84e1099e0de463683ff080b0fac445402797320fbc2708179099e05ec0138405004a0de41bd8c6d18e20ffc1f583b1120a244c1ea8c7492270de463685470ace322c31985e50d82320c2238912880b067c182831704161524013881907de159c20285b70bd20f4c86e44058ace10124d1c29522e520660bc817b22fd112627084d70b26165c20a438d8762058a06fc53d0bd9009e01d8c6d004e0fbc2b38317060a037c63a88190c5a16fc01c8037041630945f785e90aca11241f2838d0f221c3c0ef829318d1206601d8c6d006e00e44d140df807631b45cc88190b2600e401b80de903300dc1f78b1907aa206258cc039007631b44d1cb9901bf43741f58c2517de0c5c182830d062605ec03a81d703be08a4634828901ae09b45e280df1345101620285b89033159c31685b88f7f45cc3a7879b074110163198c8a87df20643df83ef007631b21f7c7bf173231f440c83ef03fe00e461243ef899e13841c084050f7e2e6463e83ef060a0c5c1088a6e919f03ac1f5898e8f7f) (ReplayFast.packedGroup 6 0x308612d831c981b14dc29986848427084c14843c786fa0f1a0a3c01b028d191e323854e812302440f7427984f20c72308c6110a9d2ff60d988af051128be2e48a2e84270c4410945fd8bfa17fc2a74bd98a1e106a5e8c3a3090d15862188560979b0d1c6c1481d8b222072224c3b908911e4607287908ee713fc3b9452b877214aa08fc583023d2e361a58dd6928f0f6c4a347d383021f4a38dc5630e35101e2038b8c957b0d5c55e4195865206525e4c3331a6d0916018824484ab012c8b8419d833a09524cdc507133525fe1a3897e977b142c8c04bb98a1625025d4c4f323992e5628a8b949723166c5d4474180a61d025c5c3311d9d112e018844a8f4f015c3d34b7d89ea367a061c47b01852c6619290429387401c34586930d223e424a6c331129926f61e990a680cf019c87641cb86b218440e5906293370d3436a4999839236ea4bfc50312fd11f62d0847d0759251e91f83fe928313cc28f49138616239617f820c847308e487348cf8dea41e23ecc3550fb122be18883011a110be6114822d01162df2155c325139d0aa615582f9055120e602b80f902ca051a40ec0e322ce04da40dc56f22f11f4e0c289688e3709cc0d844d784ca17ba224c0530a5507168388bac81b7472c0e2402d805a036c20fc0551721036e1f7871b005a036c03583af1966138418b817909ae0c34267817b004e45f4290841f06f62e2c0128227083611246368ca71792313c28c821911c911261868317044e0efc1de8cdb18ea2f4462a862d0432239421688e6883f107c66183bd1945107e1d883b7194d036e665802d99660fbc0bc817b01b6009c88483f9005a0684012837b03ae2c62016ccb302f6036c01380af03e20fbc88483f907ca33ac01683af083e449c63e821718422e8465f441f81b6009c65983ef19d600b41d7910907f22f640bd80af03e20f9418b8179061a089c20f87d30892206c40e80248fa700b41d783ef1966036c0138ceb22120f941fc817b015e07c45ec841f18c205e44678ba106f60f3c65580250c5620e220fcc8717422ef206dc071005b1c6c26b84dd005a009c06d805b00ae120c20f87d318f231c46008c75115e116c4e147d38e3600b401380db061a016418b8055044e1f4c20f805b09ae137402b8483191622bc489806f128d244e5fe8219177122be1dc83c319851f4e02d84d709ba015c2418999133625cc03787d31281107e016802707de312402d841e805b32cc38d83ef09ae1374675917d115e206402d805900aa015c241809d119e00b42c989bc919f05ec05781f122120f941f78ceb17b22e8461548af87de32cc0bd917d19d61c6c0bc84d7099e244c467808516320dec5c5802503c20bbc29088ae963344241f7817b015e07c41f28ceb18c21c6c0168bd9163230d46558ba18aca2f32489ccb322120fbc0bd80af0bc2244a457cb95112d1c6e1f7871b06f632cc02d83cd1716037440c80270fde22bc63085b9137522be38d805b079a0dec6598b8b02f605e401287ef004e0fbc8be8819075a11e445784e109ae03bc20d8c4917aa2e844304c0781561792457c02719660c5c18685a7137603bc1138bc518da2f246278c07043222ba5e2c3bf02c522be0be88ae937702140b981e0922731842dc471b922626ec1f7871b004e45f420381629227244c4dd83ef09c2135c866802722fa2e340b149bb9226138426b83af195e0f4465989bb18f2331c66a8bc518b2105c27084d71722303420a4bc599aa05ec02991fb17aa2e445e280d699ab016402a8c5923f62f52659c009006a009a4ddccd5196626ea675c17b19d532ce0368cb3004d26ee1f7817b137633ae10380ae99ab26ec1d784e109ae32cc5ec90cd163130ae6518c4f23f62f2258cc17b01620f9405781f109c205e426b84cf09ba33540128c2b0aae2f346178583023e18ac3e3883b177a449c0938b19082930ae27084d7194630ac2c1862b0ab216b441d87c7190e049c8938c4f044a105266ac1a1129e449c10b8c210ab22f3465fcca30ea2313a610c4e109ae133c26e8c2f18421d460298750979b00cc5e64bd9984a31b40198bd89967138426b8c8e995f32bc0388026995f0fbc27084d7006a3184647c0ef082d244e1ea83ef1892244a643c0e517912ef60728bbc883f138426b8055083d31860bd80af187b177c0584c0d82f6089402f80d697cb00648814bd987de05ec05880af07ca07c41038c250aca2f361c4906b035d2f1610b87509783062c4ec47518b221d42149c56505252ede4ad810712752ec62ab862b0b0a16b2189c4d7061a0c4c26e864d0d821b8a5d6c55707112ea62df86db0c5e185a5d2c571071d2e860be8c10973b04ec0ba4b9990ca21fc0c5889a972b064c0854b9181de009a5c6ccbf198d2d96886893a81bb05e40bd80dc9377138426b90db004d0fbe27084d716ca105c1f78bad137601041bc817902f6016c1e480250a760e525c5c17902f606840338024937726ec26784e107fa0fbc5d68317060a05ec01a820d016d2d964dd83ef175a0c5c182820d01de286e27084cf02f602d4057804107f926ee1f78bad09c205e4267817b007e233c84a83fd221203bc1f78bad02f600fc2708179119e067c012837b21fd233e02d871b89c2135c86643ef87de2f6404b871a8fdf05e40bd8c8687df02ec270809709ae105c02d83ee8e37)) (q (ReplayFast.packedGroup 6 0x164487e4b8384de07e40d64b31966217445c1501b802a406a8f0c0ab041d477e19886c68d931bdc364508584a242128eed0e518f94756197879686bf08fc1af436f86621bd41b751d18b5e18e26eac34d05ed1e1e35581e50f0e2e3232bcb6f0cae37528a7c34d02fd11ae335846a97b32f6420c44698a0a11a23c8c04d0f2141561a2914e8e370b9c82a402f805e1c6a862c2612189401e18b802d0b8e0c141084215a2a6085240bc507102d1dd627a877485f3401c17c4b7f8a1e2dfa3fcc5030ff125261a389489ad30ccc6b451cf868e2cca8dbc865030a2122032c47900c92cee8db80b686770d0419e833b1675472e145840f0511470619586baa36f006c089410d8a2a2e62003c10d000d22464488651114d46d626a84df083546be3188418a35b143c241406580ca0eb28d5c013001202ba8d1c5a50a9d2f665ec83ac808f011c1c845c58a9e07ac2e24335866a1b328d0c30905fe0a2a8ccc0fb022546360cf918c83770ccc10681bb0421465e1968792a2f314548bc519586660ba41b2830b1a1145fe10d917e86ff0dfc2a585410d02122a8c6c1a3041946162e3802c800f11040034ceb827633aa8c1d091071e42bc2ba828e98db31b45d28638a2b715bc8ad85eca2ff162c8c44efd9c9a3e4c1508efc842719bc7354047808e084a8bcc52922f214542948954a2f31f4c49d51718cda2a6a8b3c4e712c945962e88772a2c700fc05b40a9815200928b0c53b0a9217b2003c259000d037e29980de8017002c00480d6a2bf13ac2738ad2a2b301f45e0cbc122b2294c5e0c191178145660c289e296c70ccc5b1467586ae19d412f4c4f86460c9453c427f894e09fa13dc16f02d209ea521c09914ad09fe2498a4284f309fc13c45898d5e095c2c449ff8aea1962109c333008201141094237846e27fa576c3ad0a7e1112574d053189e0c724ffcae915da08cc4bc49738a7e25c62998658847b129c24e89fe846f08f4572823712e108f6118823d12e53a5e69f81ff1d2d455e1d68414927b1454858893d030a06444bc493d927a062c4a24a43893a290a4a1c2cf128531b62db90a68d7f1afc636515185a226a20a3c013028d453e282812b02fd4536164836ca297322c12890f90edd44fe5c6905b145d38960e48e24a1c7416c35e4c5584a243e2524ca4918a943762d58162996715dc32d4b5b9966438c5ad4cb38ca643725f2d0e917ca153a588c05519660212524cb11149144ee1a9907ea26b006c00a80d68c8f411c32384e297cb2f9400f80d6a26710441eb512f83c2020c2dc512385de2e2a88ec11d02fd44560bb8a5c8cc315bc3305045a08a439a82ac13520a9439e555818714b91e0e3c190e6934326843525045927e14a23bfc12b208907d619381f504de099c3bf50f38b9643ca77cc21f1df144162e58b1887e716841f9510385de3afa87fc7710cda322a87cc1e5064e1c2a879c6530d71322e12882cb19151d5629985731d5109ae3f686b90eaa1c2c1358200a1db41942df9094a1d7082c2df85730bc943a600e801701ad438e32a8b86a1bb19445ab50d9a0b6372a12fc25f057d435626391e0a18f07241aa9062a18b110c3264b6b8cda2daa861c01b001a02c2860c01b016135f632b84ef020e35f2368c5f10da142fe1c18454a173041c56750a5865228ba84fc19f0342078284ec035016142562998616a10b0494822508384ba0b0283fc32f06d541e62db863e9c470d447114c7986ae31e2835c6411b8a1a02834c22905ce0c444cc4d058c0e341282ac25d1331412e171836c8f033cbc3c08f2a8fc71fc416b87e2a08b0d1c338911b12fd1dfe3bf87f70d71410e82d82f68c77181c31d50378ad2196a81ac35106cd409600e800f0161408626983fe807f00fc01e82888c230d44467460b8c16184280ec66d1355406e004811280870a34021828a96f3007c00880ae948b13dc8e64a33946612a42518b789467291424f8a32962304940908b10a023151429e8684a00f068c0d082288c2744cc35c460d8c1a184c2a750038a7a179a610c6b118413e463db84649ee311042714d21883610641f08d209ec702ec2f88b069dff1fac4e746bf851215dc14642038656080c89986be9ddb0cac4e74ecf89de1ada754c1e100b2422a0f7c1ef0639375e01b81129aff0d4c6bf4dcf808244b26cfc3530dde0da2111c34b0be6088a6c1c5a10d0111a6337843d091e04ac2344d7f8dde176a69bc4c10f56113a695d1270012442a67ec441091533e633686a28d430d0c350459f8b3e185a677c1e10c660db22e2c5d50b8a153a5b5c66b16d533ae12b82bc987b30f41054cdb80ae050266ac3a3198f143c20a4cc3806a0212148c65905210f7628783dc997f16543404cb38016035a657c34b05ed32ae2cd8a390d01329e0f08059224517ee02c85fa8ac315940198560994712448224c8b82420a9a163c1bf0cca04741634c8786220a4263ec3250d7531e633d86e68d4319b43504c718bbe083a1eec3dd0905176e3018c7086df176c1b74c758746106214fc29f044131c628986e481a7035406948f78ca2128c47b41bb8376442a636c659051931862bb8658949329240958a0098b30c44181828a98ab28945b5812315f917161f085c4989f09640124c498ca23aa21eec4d9082907be1ee83df03dd30d626784e11436100a615c3592105) (ReplayFast.packedGroup 6 0x316c63d814318261ac4357816717ae086402582550382425c2be8295091233da0b3c1dd03a207640718c7b0f4a0dec3c48785192e316c359831909be0c6c26a830f099a067c208822919e2162c10d81c302ce0a6c1f98cf682cf33c46568cdd18f615cc2bb8ced19e6111c30e86391695050e02787c3053204bc66481c1026f241467840e38f1243843c281d903a20c3c18a81670aaa1f248388143057a071c2c291b3040e091c0278137025e2f1c64d8c9501c6104464942478d62135435784db180a2eec607824718360a1c605848300a61a24097859b182d0a1e35984df06361354266819f06f616841f9855b0ae615dc6048c15070e3062123cc0f053645ac1434207a36616141038c051776091c60d829b22e60a1e0e18c0b0436104460b4247a3b6440460542078b0a04dc3cc8c9f23b6440464941c783a2050c3c490e117fe081c9058c5300a20e720a1c1d103b21e240b385550f9241c40a1857d0b0a091c905414383a207643c481670f0a1ac43578143050e46cc0e3829508960e7c2d0848988fe1a221cfd0e10f0a04bc0e3829509121ac4357839f0d12166c8808cce873f115c23d839f0f5f1a7466244898d621abc64d859b0d12115c23f839f1925112e3c48785025e07642258bc7193610440938c9288971e243c2812f21c2425c5f18d0f082244046694287828607443c490e1040e0e74629420783a20764626878902ce15543e49071040e47fa123c1d106f600e435986b1033e156c2a78c510aee06e4631844b17da0594894420786f61acc26f831b09aa13340cf85a123b60fcc2ad8c570ae615dc6288c5f070e318a0a1c1dd03a207643c481670aaa1f2483887850d66137c358831b09aa1334357819f00021f6c0a1837b0b42476c23f913d07e6156c34480810ae615dc0db8295040e315c628848918c5081e8d981c3042e081c5e98bcb09122f82103c307061e44cc31c836501da26720a1c7db000207440ec878902ce15543e490710f0a050c0298bcf048e0a1c10d8ccf0b36156c6528bad07ca1e343e78ccd174e081c059428780a62844183830f03860a541b2835d142605840ad8cc517ea11ec41c424786321ac418786af042e08a40e1859b052a156c3448ca508f633143d7848917ea33440b28286828707440ec8a110fb600043c481670aaa1f2c3b187c920e2438418c830f18a601345e18143042e08a42cd855b18a22eb41f2835d0c56092c12380e703e202cc5cb414398a6058c5d8804d1786015c04091351806050a5d8c08302c5284e59e808314251f6e0e881d90fb62ec25e7d1b300a62f3a5d8ca11176247fa601c45707352ec6029869319a52846649805318991f6e0e881d90fb628424d1c64f0b8e1ada3edc30f062a0afc3e289a30fb52cd6290868693471f1459a89a3193d2cd63e2829b0d3a3392508c1d103b21e240b38785142248048d98be30d262f1a508c315061e07440ec82bf0f121e1418c8bb1038631346348a1116692ec60e881d90f12059c5d88c65043610446874bb1862a0c3c0e881d9057e1f144d14a118f8a315c26a84cd0106148428c81611449268e34986911929059e3c2816718951f1623c816b0289059e635816718061abc3498c890d3a31dc8ed847b18e6268c341478983b20774356878918f631ac34c8c850aee1a4c83b8c888f131f1c3c481d903a2077418783150aaa325c62d8a111992014c5d8866522d61f1414d9097057e3374609874f02d61e6c87e845710722fdc64b8307061e0d94686c35d02b6287a5d8c1dd03a207643e385550f1228446648bb10ea2316a5d8c1dd19ee284466481d118b61ac4357821b19e245b414a905c8ab71acc358819f06f215e42a743878ab60e1a508c1dd03a2076435984df06361354266819f06f61e946568a1119ee0fcc8ed85510ae615dc66e8ced19e60e1e22383e9070d28460ee81d103b20dec64b86b30d620c3c18a819f0cca0afc1d3854f0aee1a3c6794905843210445eb43a798b60a6c18c830f0b3a08a4678821b166a0e9c04183cd166e284466e845d02be304c41c8bf68f4b0dec62d8c970d660c6426f86b10636135418784cd062a067c2bc83c907e6153c67b82bf0b3a0a6c1148cf104362cd22aac6b309be0c6c26a84cd033e15541bd87a50af20fcc68647a58f4a31345d88c908f4b0dec35984df0d620c6c26a84cd033e1e941f9854f0b3a24143498cbc920b46c43498d0e8f4b15cc2bb87a50b0a1a6463147a58fce1a6468045558aaa480c9059209042e241462987a518a124163a8890519494826905920919261e94648520b8b06161462952098d661abc3f392090b36185c30c921319622e4466052098d2632f43d28cd2a4071acc358819f06f215e42a7859b1a19480662691ff8d263192686cd0d23fb1a743488c9e9a1b343464a8c9f22a647ee3458c9c9a1b1a6468691f78d263392686d1530d26344a2aac5551926333c8d886990d3a32946689153198915562aa8c9b0d3234343d28cb522a61a7467047a58aae047a2aac5830c4246c42d6855523ee1e9462851f78f4a3134631869d22a6315a364c3310d91036e02980daa3cf07e40d74d318096086406d49d783f234c2437c86f0499272e8f389d70ba2272a8f3c5cd0b96273206dc58501b545d60aa91749f833f047da83bd1fc53f061db83b11f81479602a8084a1fb))) (q (q (ReplayFast.packedGroup 6 0x2e5e12b82dd05192afe12b82dd069e0af2508c433105922561be8379157d216644a8859172e149a424c87f0306212244aca110a1621642a3853906f60064008837d003e432c20b83c709ea13cc2f885e50162035c30a8bcf111622544534bcf83ba083a44ac8950fd640cc5e788131dce210a5e7c42b114122563de886890f322b443288951dba21e2508c8590a8214e446cc0810b71234e00c80112212009a1f7c3ef208d216641b837b06f20f5a429c853122e174446c48538b92172c46948378972058a2f4c5e91e8920967a48e9503fe34f228cc35121a112e625c8519077a284228cc4b9077a0dec1bc8bff179e12e41d781df1e6a214c607851901da3ebc41288370c4647b441d485380fa0dec5ff837903be3dcc5e784b9075e150429c851902c2216442991ed0b71303e1bc837b1e6a14e407688250e2e0db25ffc3b709712f3e25c83b7179d2fd61ae8f34979f0de45e7837b0972284479a81df06ba3dca5e7c3bd09712f0e407818710c928461bd8379076e0f0c7d544b986f60de425c8bcf03ae2fd45ff8f0514223f0430c8bcf0c6218cc5e191a91f71302e27a85090a3d300e0ef836c942312e41bc8a11179d2ffe1d884b890df46dc44d44b986f60de47d484b91e1e075c5ff472590de1c9225cc37b06f23ea425c8f8303be2ffa25ccc0b06f6300c7a282c906f63b1c0df81e101da0dec1bc8fa90aca00cc7f186190c6218cc7ee8fdb043607e425c91e698170dec1bc8fa9075e150429c83bf0b723f62602d1a1205d300e1bd83791f5207745ffc3bf1fb12fd61d88f3697e70cbc8ce4bed83ee357a5e7c3b907623eda5e1c3b11f752eee28884e2975b40744bd4b978c620f1a5aec4f31c3d0f1e28583c6967f19ac0014a138a16138a508c3af0a8214e42dc499d866606cc643904892e30ccc709493d85c233aa482c51d0a36411a41fc603082920e6357850d208d17a67ab84631c79174e0c289ee8a7b14cc29e85e88a5f095429785d28fb70a6c10d81c28faf0cac2e584eb0d791f2e2b786c11b7907ee1f581fa8ac7158c137835d10de06b23e2c36d06ca0cc437d47c38b7e42542f2438b80660e2a364c4f50d911ebe2d087d68f4b328434e8cfa8f3313542668b3482cf059c67d478989be135486647778b8e0c64183821117460fb40fe8b2c8e9f137c895474d8cb232da158c6b10d5e168c15886808e3f33ec3458d148d1320fc2e4882c8cfb14a48bc89688af342c449e89688aef33242adc3b1195915561e183b719911226310804b080907060e08c9d0d2e3252225c6b30d620dec8d144478c56187c64043f78b4619fa1d9c6b10d5e0eca1f9c68b18c50eee35886af1b050ece2d084770cfd0e9e2ce8cc8873f0a5490290fc870f11ec33f42478b22014c35886af0cfe1c7c34041c18d3a1a646714137860e0c3c35686af06ca1bf2097c6b10d5e32fa071c6b1061e1abc18a81d103b2038c0978137057a07046c1824686370f0c1df8ca8848f091c18a830f057a135435784db09061a0a143cc950776324a123c3af23b616a418a830f057a091c1da8c910d621ab435786990d0225c465b4247862a0c3c15e86b10d5a1abc64986990d0225c466841c1825e038c0ec828703820c6c1c382470d26324a123c3b5048d0e1e66983b519790c6e8a9831b193e1a64689431b8d2647ea143c12f01c607641df82470af20fda123ccbd0d263242103cb9521ce25a20f9cbc113da29740c18aaa82cf32843498d16826f038c1d781d903a20c3c18a8137227a0afc3e28166828747f40a1416783b2038c1d78137227a04bc0a1813701c60ebc0ec913d23fa04ba09bc1d103b2038c09783af026e16a402b8307061e0c540b3816b08f60afc1b29087040e0ed46498c7318a6334c0f98bf4840f0c1c1878365062a0afc65e8c51192231bc5f981f3853634320e3c3b9077e32920e0c1c1078633120e0c3bb028747dc64a4137826e050a0b3c167076a0eec6544167998a0f04652414387721ebc6494137875e47d2097c0e303b207440ee86af192e316c63d81371992014c2c8814302ce0a5414d8cf70382166c678812f0e9e1e6c0f9868283831ac4357855b038e1a220b3cc970d621ab435781c102ce417467b868f18c233ca0b3cc7b18b60c64187822919e2086c0b341c198b633242c8805300720c641878315057e081c33e859b045233c463d821b192e0ebc183830f06ca0d740e08b3f01b2125c16d8cdc840f1ac4357855b0cfe071e656847b076633720e0c6ad0d5e086c8c486190dfa33ea0a1c1dd03a2316c09b8cc903b2325c1878315057a304c3e182990e9a1ddc63d8c970d620c1c18786ad06ca0d748ba8b5d04ca194c6598cf2826f077463d81d118b607640a1813718b6325c6098299062a0c3c15e83190382104411481668383316c64b8c1305320c5418782bd0632071a0a1c1dd03a2316c0ec8c9701c60ebc18c830f062a44f467b82bf0536050c0e081c7844e059e63d8c97060e0c3c0b341c1828607740e88c5b03b2325c07183af227a33dc14d8315061e0afc63d8319060e1044114816786ca0d74599414383ba31ec0e88c5b026f086c09b40e383b207440ee830f062a1e243c280e3192e316c63d814318260704664816723b60f3467b82bf074e01920e0c0e303ba1e240e8812718b5059e07181dd0f121e140ec8c9703a2) (ReplayFast.packedGroup 6 0xff40718319060e08342d8855d0b0216141df83e9164a07e462282b1184516c632780e306320c1c10681df05921abc61b81f907d218a45928b2d165e0ef431c86a70be21f7c8198ee715d515761df86270aba135c1f480e30d5a16c40188b2717d5135e313855d006607e47e6438b81c61ab461d8ced0c5600cc2b283bf07161a4490987c90e7a135c0d846918b02161400182b118bd0e2e0088ced01c61acc358857b1a020e2c2be85850a9e068462f438b81c630ec2b2803324261f24838873d071619540d8459583fa2e4a1ddc0e3187e07e467f43878b22014c3df412f825e165467d412f870e0eec66c83b9025d091e10d8b14825f04bc34882b118ce038c623855907763364123859b1a221fa464646919a2e058c1dd8cd90b4e0ed438f8cc08777004435986b10f4a0eec67d85970ad6153c007839487771e943488ce90776345c2d3871fa2a61c7a3d2c163198216541df8cfa8d230eec68b85950d2233ea2cac1df025d0eee09783bb03be33ea1ddc3b3070f33a40b3c3c302c504be650831909aa0c3c18a84db191a04bc02a805900b6015c5f3822718ce336460f82bd04320a644098d170916118c59b412f8776059c09781d70d620c3c3578315057e0af42ca838687131ac43568388825f059c35886ad025e0e262b48658825f04bc68b8ca10d1e34520b3cca102ce038c62386ad04ca09bc2f78d1482cf33ec1dd816723b633642c180e3188e156464686ad0f4a454c6608033076a06c43a1873d0f1e1f241c485ad0fce0f9430c881b1a151e9667d8ca10d3234521ddc3bb18ce075c3d28ce8877733a465087f9183e0eec66c83b710390eee1878315037e0af41dd81bf01c6135426d8485217607823fccce919421fe489e88088ff332846468ce9037e0c1c18783670632336440787f91a2208a410d83b706ba2cf2409c0e30d621abc65f8ca6901f33a465088098d2a345a3fcc59b076e091a3f7c03700ae059404247878a6619fa387c31106060a22382c1f70e1d16ee2dd8a748e071ab435786fc8153004405180a88dbb00dc088468980221fba33ac00d2281182e00886750c15195e32b83ed07d2354232bcd5f07d63ee22ddca4b031629aa2adca4b030a276a07ac2e101e9152e32884ef0ff1151e37d893e86f30d3c1bc453989fe2e32259cd951df23daa203c35120c50dfe1bf8d92878f408c790821b1ed90dfe77b821f1ed10df637590b686f70b5c353437985ba00a2024c34b0f0d0046024837906fa00441bd84150a1e12cc0b1437986f20124381889a86f30124626422586322022024c011078d008e82d87bc803313bc21e81070cad0046024889b003213cc0088b5d0c5e1b8200cc88b0032156c00880491136089437c85390a960de432c8891203e0fa47ea40198ab60044024889b044a1be442c85f10a8e14e41bd8023003217b400f907f069e142c20380bb10f212b40a0837e8ab70044024889b044a150637c8eaa844b089443f440786f60df48784225978601f41124049942201242108cca8093012444543ef865a16ea0c7c557006616c2024c01106fa0de444a818f07fa284402488a710d20cac4538011107e22b427285f110ca3b9c3fe87ed11221aea0c7c0110bbe171c44a883f0be222b4453886910ca13ac195810da1c63b9a008c011031e043452a83ef16ba1abc29c854b080e2414450888b114e172432c8891203d101e2a0853906f60de42678edb044a12c42dc840702c50fbe2a385390b8e1794279802d1071043600883ef11360434891886e87df004444d86890e0a1b7436f855b07de2de443788a1085a01fc0b143ef8d5e0fba344cc0f173115862b0868920321a3c7cd46898d161a647d345619f4a409c349901687df151c29c85e709f20fbc429893311ba173448d455b865e415c43742259092219200fc32f13f5004645080110a82151c30b837b06fa007c2ad850b09e62d7420b85c7044a00b482380ed01c60dec1bc8c73184e31bc2b08c4a8ab7007c425889a803f00442a085470c2e063c2f8848d0a8214e41bd8379003e1a2442188131dce141c3ff906d1422226c28584f3095a12c441988310b72209c335843d080e16ac232855b208d1a261bd837d01a2105c285889b021a0d440b987c4803f0dec1be880f01a2105c285886e802315042a38617031e14e41bd837d0a9600442f2801f0a16105c068882d096212ac33f883b10aa210c3448b3f1065215621588b70302215241dc8bf1076060442d482d82c620b448b8425107520b646984231059234e2128431122d2026071820c803f007c44d880902c61c0e03f91b6803f226c2168421122d00462a3854111a6142c30b8011146a2e62008c5470a82234c285861708260044381851903a647a2008c8d318a6104c008801f016e03c2629c8d30a163132469c6ad0a82151c30b837b06fa105c06888d3208e13d4626483781c60c64183820c831f20dc42c889b0102020c0c74c4d9422226a5bcc5470a720df41bc8b7907fe100427b85e69013202441d8429122d2846407884b83122192404c427142112e61928a2e831f12e4425818f102512e60c48185101112ce25984b8907f0dec1be8513107d306e33680028d8f0cdc2ee86c6912b13dc44a4c198ca63cba60bd05b1dcd303e1b682ef10dd16ee16e85ba972f0cb45cb4bff864a3622457c8af1791)) (q (ReplayFast.packedGroup 6 0x1052122c2d911ed02ce35680e306320c1c09787030c66083431886af0dfe137c2cb805b0f3a12b45ec80b3048a281458b818315cd045e187830706ca1ac43568265206e0e2c381801104ca0ac40b880370d661ac42d785b30a9e008408b438b861e0c1c1b287988563038c1588c29188609c45f542b197f209bc1398bf084f7159c12a424581c609146138b9b03fe31fa12ac6330bcd039e002827b01ce038c18a8307051231ec64b830f06ca0d7454240e784f6038c0f08c37192e31ec183830f006e0d941ae825502e201f40b18cdd01ce0ac40fc8ced22fa0e2a158cc7b06ba039c158822d07170ef465642b1931603848968bd681cf31ec0718c3706320c1c5d5820b03ee039c4c54255806e01640428255195a31ec64b835d061e0c1c1b280e3186e0c6426f84cd056203bc5d5820b07fe07dc1f58b1e856332b464b830f062a2f5c0b18127077a019c66e847708f233dc1608c13053a17e212acc7b192e0d74187830706ca038c61b8315045a103c1458b17056207e412a427b81c630dc64b81e100b209b45fb827b195a058c183830f06ca0e2c0b883bd19b90e2e63d835d01c630dc1368bf7006e099404282b101de2f5c36e80f9182605540be89f8856331ec1ae80e3186e0c641838bab041607dc8948a0702aa304a13dc0e3186e09bc1368cf3081e2fda12ad17d19d9091e2ad8a74838f0ba42f7400582c6077c0028c7b000a077c0e383c318ed071e06d83bf076631bc64481c70d621ab44ff41c78d163212093c1c70aed036e63d83b918e5001606d803b1ba2001208fcbab07722e9a002c16309be135486d812f03be036c00281d3023e00ec07189bb09be135420b803b09be133407784030721047e08f8005048e00ec093808501b21ac426a84cd0d5a1abc26d85210f320d6c17186fb0c3218e482e8481049a1d8439e8145099a13542908247007608b426f825508060e4c2ad8551149210ec5c7425589aa137c647424783f2155466f412789aa13341778b34800b047c1168319061e074c0028ced18b607e43148127082218e46788229048d049e67686290abe07e462d8bd70432012c07282490ec21d7c39e871d22f606ba002c1d3000a0f0c62b83b322a60fcc6324005823e074c11686b306320c3c3578127044e46d42ce91f10c2e1864002825504320f0c5e983b322a62f8c3458be084ab004435986b1118a153c2ba825517c20f0c5e983b30d162f8a12ad1b30e961d8c0728248800b07e41e18bdb19be039410c91b308f21d2c0028c14824f0c6418784110c7208a412a8447024d09560779126824f137c2668403048a2cb458a821b19fe0fb45d9411f845a038c26f84d5099a136c61b811f185e049c1e18c330766454c622868b1885049e26d84df01c613542668c37023e30bc61d85531dc20c6418781d3184634c45df841104aa18e41dd822904362d1208fc0e3077230ec2a9811f0f8e074c0938c2284ab01540718c3b09be1334466827b08062e4c1f68b24848b038c1228595187509160fc81f7175d08b60718319060e082c8be822481b7077c06d8cad045a0c6418380e3041607c461b85650066074c62d81af0e761d0c3c2878f0562332412a817302de33745fb83bd04890ac61d8812684ab00d402d808501de2f5c0b18255077a163c66e83b319ed08b60ef80db195a038c61b82b1025e137c26686ad0d5e058c1d883bd199233740b9822d071646d458880ef17560ffc0fb88c6871718bc876422d86320c3c244822d1d1e18bc1c5844889130c641878411223d1126071831909be0c1c26686ad07fe30e21c5c38b06320c3c22484d704f7004401a831509b603bc045827b0109112635686af0aba43b21c5c05b0f11036e09781df05622f1431580e3185a036c0f881f71746074c62880e3185a156401a838b1a622f2c077912c871700d462880e3038e0c6c02d89bb01b203bc5e5808706b61c0c31791b481b70c6418380e30716082c61685590c5600d406d8cb503a631442248ca500b612244dd831b02c5122606c80ef09122f2a06dc319060e038c105862f0aba074c06d455d8d66135435686af0c2e1f0c2ce865d01560e9e02a912681b731440718c2d0ab20c641878217044e104465281c701b50e2e31586b306320c3c357838b038e03b41d3859d0c5e104430b84d783a6089a1d3c1d3196a038c6168319061e3144114821b0912261c3828bcb01de2e8a1c5c319061e2ca431781d3196a3144114821b16250ac60ef80e30632137c18384cd041a0ff41588c2d195a32c4315855f03f20e2c59283ed1746074c1d3438b871614cc65680e3196218ac26684df07fa0c64183820d038e0c6c1d98065197a3024076858109ae2f2c20880b30c721dda26bc17d228e074c628438b995a1ac435684d707161d3226bc011195a038c6168cb103f2157c31584cd09be0ff418c8307041a1acc3588b2516520fb431c8ba321ea0e9e0598c511a622f2a1c5c1c706360ecc3458cbc8563133426f83fd03be038c1c582b10af6157400883a70c4e038c35986b107d20efc5bb84d7120618e4621854f0b361a2c62243a78022038c18c8307041a1acc3588c3703f20fa43148b25165a23441d88639074e153a2aec011099a137c1fe80e306320c1c10686b30d6215f42a7855d186e07e41f488d08abb0efc1f489028563077c1c584cd09be) (ReplayFast.packedGroup 6 0x44ba13dc18f04f60ff61a8886a84f709ec3558177031e0d3c19c83fd09663abc24444b39d5e23d21fec8710d56063c1a7833900fa0ff2244c8db18aa23ea1fec17707fa3154244427b831e0d3c3fe827b11ea23b471086a111e21504479427b831e0d3c19c853b0a9a09ec25987fd1b0912ce47d865f0d9109ee3fe850702ee09ec710887484f7235413d88f8891323540c2884c87fb23e40c2885086f717c4259821d0436363a024c25100910a464388655111909ee0f283271291095632988b0831f14ec2a682550d5e1ab4183902f0cb60a441bd836b0df618642258005075e1ab42a481a1033e310c6318c8503ee07e45da8d0122c209ec1f283f919e632dc2c2818e86f70954183836b052240bc29d854d04aa1ab432d85490df2179c1fe837b125e18a42258c8487fb14ec2a686ad0cb6112c680437b8a761534356865b033e172c2bb8c4303f23212148d02f0a76153412a86ad0cb6152426d8c851a2a0a4437c85e711ae18a46804291a05e14ec2a682550d5a196c26d88db0d5e237c68a80051192235437d84eb09fe16dc3dc909f0fd60b8c819897b119509b6174909e84ab0954198826d05d20d92139c54301020422136c25503460694198831d099e00b42e386cd0a76153432f425584aa09cc136836303be171c31f854f113909b6433827304aa171c29d800f0346005c0d2801d063a133c27080270b0202dc1fe829104da01fc1ca426d833e14ec2a6865b06f6005c010826d05c6050426b848903f22fa40a78bfa89132fbc0a78c00852314ec00780210a9a06940cf82eb02260a421bdc00f004205bc088427390ce0d9412a832d1146172c2a6909f206e0dec2a1853b001e067c00e85770b7209cc04080ae86f7153484f90370b4e003c0cf801d0b6e47b443888971102122425284eb04e6470405787f100fa1c441bd884484e709cc0ff81fd1d3d09ce69a81f91a8909c67b781f91ddd09b60cf8c83188207e44334255805a414c196859504aa0d8c405800f004201f48838871091214ec2a6865b1c2a1354422425590160db42a4853b001e00842a6819f04da427c03e8255206e04447ce8ead1bd609cc438426da13e0db42a4853b0a9a095481b807d001e00840cf811104da167c438426d833e056c427826d04e23baa2cfcdeb1c2209bc6ec4595801e007406c80af01da1654007801d01b202bc2a4853b0bce03a406c85490a8614ec0d081a30a9a346c2cf822917c9167e3178d468b2b03a46a14581801e005c00e80af004d15fe0d181a5065e46348c2831c8aef23cc329892e8ac720f4329881e8abb0cbc00781a3033e007461e918c8aab03642a9c52b10c1153e45185cb10cd14b608388708a5721ec0c3880a8897122422588f48913194c24444db9192194c46d44d7909e194c42e44d5820e2232244c65512450af617f82bc88971944477431983924262157c09914f508964e5898f132617244ca412f9c723d0479282af1e6d02c60718319044a082c317812e8027004c00480b08893143c1d1865c888f04ac166866f068a40fa21bc6a909de1d9a207c56920ed0f9e27683e70ef90fce1a8902e852f0a5c37143c38cf219cc05943c1874646b21ddc50d0de20d4c371438b8c2a30aa1c4c60f0c1202ca14ec29d05323bda18dd1f322710be61dc843521a646e2158c08b007a004214bc59b20e616fc08b419d83ce239483141318b7e167405940f781ee0a5c0ce872b02610a1e28983e10c12106a116c5870fb5017634285890cfd0046008805c83f700442e241e980222ba20e0c0110c1906c60088d20828700442fe40d38022034a097c01105f1049e00885d481430044050411f802207a208dc0110d95045e008811a816700442a7402580220092019c6fb2089001600280b30066038c1c440e7a0822a8a072c0510a55036e01a852c8067058c0978005016600cc2d380e5024e08b48a980db026e18640718307061e0d94343874f01ce0364077811f0772324c6188cd103ee158a073c03b07620e446e88ba881cb039c03384770b4e068422581170ae203940b141178c7204da073c31500ce11dc18785a500ca0b0483e8607026d03960728693077e3242072c3bf197900ce05980050d660e2c0d08033028607043d782b080670a1c1c581a1016600140fd8ca90562112c01987a30f9231dc8d88ce108222f4c31580e5086e07041f4856f19bd00ce0718c3300661564838873d0362039c2b7811685631ac426a86af09b61fec0a141fb8166001407181fb0d3a30a20fdc38b050e02cc002812f0d661abc18d8c9118d607ec15886190c42167c64d42b198d6324415883c119360eec3628b9e878331ac64880e30632137c18384cd0c5e326410683fd03f20fa459242b18d661abc2cf8b45193608742bf86c5178e28c45cf41fb98d60c1c18784cd0d5a1abc31581fb173e0eec30382b08777326c8da857f14610c6e34e80b2850f0014059838b050e193c0e0428783420c6c64a8287193a0f04225857519210c6e34e8ce3063600440d086b30d6215d42a785a302850ece82d899a876300d4896438b800a038c05983898b4e0782158c36521961c0208bc78d19bd039e64a826f19c502ce073800501c60c1c18a80b307120a2a059c0e7025e0014187830706ca1e6491b812f000a045c187830706ca1c0c31984cd09be0ff431884d50166))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3a0fdc50b238907067258e5108b239320d8c56f0b8202c2007c00f0ba9069600782968347003c1be41a1801e135a0cfc00f056104c6007813082a7003c1c44143801e0f0a054c00f01510506007860a8023003c008412f801e07ea094c00f0381049e00781b08237003c0a140d3801e034a08bc00f024d028600780a08223003c08d40b3801e045a058c00f016500960078024813f003c2df859b0826191a010c15302be38da00ec34b2071005e2838bac801f0a440078017034a00741fe807d1045005e0d2801d0541003e0d1819f013e154c00e8223065e07c4106902507ca0fe400b82ef05d209c41d7853b0a9a196c00780210222067c094844b1bb62e846fd4017813e154c00e832f033e068c10685c7005a1654111902507f20f941fd81f10aba15242a1853b0342005c010854d03c247a41b2834f01622f9412a912f0b721a040a083af09120f540978ba101390956259880a813f0a4443d81a10346067c00e832f041a027c677801d065e027c5f988a9003a0cbc04f837f0a560d8417481df0c7a17c429d854d0cb60074197819f034608342e38223015607c405888a31ede0dec77382548447068c0cf918b003902260f2822280570224015467986561ef42e88ae28b130ccc2c44673936a375232fc2d517fd189e27b86cc8c1f19ac17b849b13411836360881a8bfb097468c45f98a660e4a2f3c4eb0ca643943dc45d582f20284803446b8a0611aa2e2c2cb210916c61aa8e248b4b0cbc81a45a38a0e453a2c0c0e3184d07d60ff81f48aff0cc43ba41b18a1e06c2023cba5008d07ee0a181fa8ac70c9c879423f847e441226dc5670ea909e607182788327064c8734345868a322a26bc51107861b8a26ac34f119d0df6288829786620d4c375829706f90f3e12e81351b7509b619b85e316c102c643380b1034b0f3c26d40b1834a219c0d081a309ae02c417f8d8110d502c6136800f004221ac4c483510162135226bc1a510ce135c04f85530afe21aa26bc1a103460bfc197886b044e03442a943cf866e135a1b5c0ab18e1069643381a504db0a4443d41a5865e46342e3802d079e17742ef826d06d618cc0d181a506fe160418e437f810200121b5c32f231a0f3c2ee85df0b8e00b42ca836b11460dec1a788751c4e228c29d854d0cb622a46e5825506fd0dee3fe87ed110e13c435e83291c4e21c2136c5c7005a165410b81a11db203b441e88411056208427885a521d220442d1837b0c5a3b9c3fe87ed04da158c35b45a58df220d43b9882e8b030d8484f43cf865e0f3c04f85808b470dec6e182191e3d16560d181a50d5e0d4c18e45819016157411d889c8aff085c0d0800f0346067c20384d5065e146441b80050416442c1d783e507f210440d0819f0afe1d446118ba118a115fe6188ba1194906be1a99110813f152429d81a3033e082c603918c805700ac04f81ae8aab12c486544db879e155426d457784a21dfa2aac07d0541153e8f8865c85430a8443d452d8962149a1e7c3cf09b6150c29d852d06c2236484f452d8d5a14ae2bf801c879f0cc41b58353146a0d3c454854d0a861a042a48617079e271c43a44db87fa202a26bc5dd231913561a8857e87fb0ff4259c8970312218218dc3a30635122625590ca87fb3aac37b8554879f21ac44e85f311510f1e0b4817309090ce62d590128633108c0b142a585be0c62148c291054321140c18860853b13bc328848f23b90a46430835b00fa14aa13dc2511af909ce27f86d684e3003c00b808482532114296888c803b04a4174801c831f0a8414e8ef0803b067c0c782ff02520694145853b0a9a1964094826d031e0bfc0d2819f05160d441a985490a8614ec00b801d1d7e185c2dc8273079e035c20c4129831e0d3c1a8827b11c623b41a988fd1196218409486b50522150c29d81a10a9a067c32d827106c2427c19c912f0b7202041524339a13e09c40cf86f911f218cc19c82d70312214403e882086733ac479781f91f3909c619581a1033e3dbc79182710436305c35c427b82521ad4148818f06a20d3c1a985430a761534340865b04f60ce447082cd0cda3e8c1b09026867309ec29d854d02521ad419c865b0522063c1bfc54d06a60d3c2a18681034219b481383c706c218c484f4339867204a435a8291031e0d441a783530a92150c29d854d0c2e1a0432d837f11be23ac11a893486ff152429d86b50bce0dfc46288e70b96306a1bfc1a10cda0f1a19cc1290d6a0a440c7834f06a6150c29d854d0d02196c7b681a11dea005c01082a10536390c79782ef028104a6430812904f7063c1a988a88253063c1fe812904f60a96010818f069e005c0a08351003a035c1a983390a86153434082a51042060442842a583420a9405e837f04660604426437f9b16364c1508d6c854b1aac0bb881f102a201c336914a825309ec244818f06a2005c00e80d705220d3c29d854d0252232c4108233017a197c6c841298a9a063c1a9834f0a861a040bb850704f612241a88017003a035c355833906b60684259881f102a19b4166825121f21ff43b786a10db20a9c15285f1025245fc1bf44b38a9a063c1a9834f0a861a0413d848906a2005c00e80d7052202f425984d5047608cc88188d689ab19b46c944b38a76153446d865b0cda08cc7b64489831e0d4447485430a7606840cf82ef1d7e) (ReplayFast.packedGroup 6 0x1b5436b86650be20e5a1b8c1e500390d8608e85a2834b1ef4118878282db0dfc44c846706fe22640b684ff0d560ddc1ba854310fa06944318177098a1eb41e9888e834b0cc41bf889902da13fc355837706ea069437a889f10c605dc3bd8803030a14e4710884710da2dec43b41a589660cc41bf889902da13fc355837706ea1dec40181a510c6061442387d50cda21da0d2c99b10c505b60b6889306fe22641b8837706e60dd4455851110c605dc280854310fa0d4c0d28361114a1bac371888f030a211c1fe84c50f5a11341b4865510e50ff666b847719cd0d861bf889910c614041fe41a586fe226427284eb034a22920b6c8630a4605b42a488aa82db150c43e835302ee148c1bf889909fa104c1bb837502da0474095887705ca2e2c45286a906c21df433287eb00521ee4439416d8a8621f4291837f113213f420984370d5222943758b8b19ce05b460e454386fe22640c588628a470dfc44c846789ce223a209c413108d1156335859488a3016c8f844138826218a225c10708a9104e1bf818511310e2625b852686ff150c447852306fe0e24277841308961bdc233892a88970e2427286e08827150c1c484e51db6223c27784ed1272154c48e438988260e2422885430dee223c291841306fe16fc484892b093e112c45d45bf911e123c2a4438986fe220c37085231126149c24683890a9312cc2a4438989e616fc25984f50a4e12342a18389123a24641dd86a90cca0d8428288b4871313cc2df84b309ea149c2468423111e182c49c83891185182e2a183bb1afe199449886a9117a14141b045bf8a86148c4968915084635fc49443898a0a0e221b0c37706e60d82233c90d11820d34233459585ae1a8a2a9c6f71d9915362d5869e8a931aac1bb837306ea140c33587b48a47150c28484130a4615243d487ad20661fc4444888f237e1bdc37c8451114a227c27786510d6e186c77388628a47150c291848d06fe223c44184230966227c6bf82b910c622ac4528507071115262a18523091a1424444888f07a61bdc8df43d3914a0dc41bb83d28a47148c2a18a7f113d150e209887c8a4744842a144fb89ea1bdc29144b382ee218a21bc37706e610da209c549082612cc890848d115613ec44944b38a9a4484256884688ab19541be4413896611542098a551231104e22a84b30aa6244424f84128a9312cc444445588aa1234890445588aa295445244b38a92182c490837f0966165432d8b7d0b7d182e25985951b81119e24b84668bab13d432344b38baa182c34388b90a9224842ca837f120e125c48f84a910ae141c6ba8d07124a1394259468786fe1a1624f81628cb7127c485460b8a92227c44784130b2a182a323c6f30a45182e6ba88a48bab16542a48937124e17546ba860a8bab0dfc24f890e8b2b16542a485d5126e12344938413057224e22eac6470baa13d48d245d5891a1754447436186c21ca2323c549113d182e20989388b2b12342ca84ad0c16215c0c188b88c171524284889f226e175620988a48b2b12342a484fb1252165420982b91255165624685948b7f248420989308b2b13ec48f455d8076016c042455386fe058a2a6c18310c515261bf84231105150e1bf88830846222229dc4ab0912149c295c4f50df913ee1a0846786ee0dcc33582f70a063e42229c25705c22af221bc3610f66119a1fdc65121910f0e37c907e86ff218c1bf84f507850dfe21b837f11490e5e1d1872d19a90dfe1cb837f0a0e22aa1bfc37f07f605dc229888e87f705dc0ae83fa872f1b3c1bf818308a10dfe1bf839709f6149c37c887c89f722941cb837f224213ea229c6a906e20ddc1ba84ef0ca2114a27dc50b0a7613ec2a186a906fe05dc1bb83750a4213943be876711121fac3fe887d0a560ca4439889f108e22ac57d8b8d10d914ae2958a2f1241150e1bf85270d9e114227dc37f0a4e13ec28285210992132c2a1837f09f6148426584c90a0a141c293885f125a0e8c89c8cd52136120c068813b1ac1150e37884d7120114ee444880d0856227a1cbc37f072e149a295c6a906ee0dd4277877d1dfd12ce354817706ee0dd43be87670fd61ff463e868d13350e5e452852b09660dfc86584e509961324285835b0dfa14ec1d18cd52272426c24186310bfe44cc01d83970a6e1a0409d88468a771aa40bb837706ea247c49682ab0a0e1fd2295c4b306fe432c26584c91126135e66a86db227112ce1bf90cb09ca1aa40bb837706ea14143be87eb18fa194444744558826223a228c87d0de222aa225c1771202247c37883890a0e24b221bc37f0a4d104e1b883770ca213bc86482aa87fb05dc1fdc389111d0fe637885268787432c1bfc4b106fe211a1c4c4ef07110dfe255848d1126060c1e1837f1156044443e437f8a0a0dfc83687ff1ba90f0e25583c311261234282837f030641b43ff83f909ca0fec47f8edb1baa249a1fdc17706ee0dd421b88a487f314140bb83610d5222921e9c65109de11321e1c4ab0786141444943c38f6612341bf889287130dc41bb83750d5219444c684c486ff0ddc1b9812308cd0df622884bf08a90dee16f8dd286c30dd41bb876686bf018485d432380760f4c91a42b1807a430408942a186460d7a14bc4eb14463882148c35505c62aea138c34f13323fbc0e483110cca1b44114425588ba1164725422383ba)) (q (ReplayFast.packedGroup 6 0x3c3fc8500801f45e400784210aa62f02210c00f0ea21844210880914511d460c587f90ea228b440a8a0714561ef43f590331336202c3c64815801e1acc5e048138ae215d48ef47f98ff245e2408c0d11615203e52f85c914c11fe63fc8bc0901b3a2c395c0f107c61caa405c7fb001d2026068860718e9201e0c28a628aa714442a947fb81a234123fcc2ad0ea3003c359835101a2181c741874b81e21cae01a80b68d670d440f38b48801f003c2eec5dd13cd003e3598bc10e56003a101c1e5046a080a395cd7f0a011ace5e0800f0bcf06146bf822e801f179c00789e68bcf003c2eec18514ad003e00782ad0a03109c4f742ad830a08be2138a5e801f003c86f4091830a2932007c0911782003c37a836d119e0c2c0ed8515048e27cc467834f0dea27640bb89e11c421ff43ec8e2713bd076e37a83310bba08340ed863e81232f0400781850dea0db4467834f059229445318e210cda129c3ff87110d46296432a8e27149d003e1178091001e1402117c22f012302448258bc08123003c5e080910559140628a824713e627844f8916513d10ab60078515048e13e44ec89f10f7a17443f5802d0e6240cc4f984ff0696143c21081631dce266c2f886650e9633543598c74812308bc0c28515069e091c5318a6109fe0d2c3de85d10e4e1fac0168a4f084240cc16b865302c6143c36b86d5074617c43328a590bde04543a5902918ea1d440838ded01220ab41b1831c845f06143fc400f8ff6003c4ec850113e227a44f989e112f60a5c328849d0ee6200c4ef822f175a171c08282c90e55003e3fd8bc1065e14541a7872706ca0b2427c89d90cb614041a489f113d2277c4f9849d16de179c21087eb0cca143c0b1873120663b9c2f8874b1702335463a800f0d67136405d911d0d651fee0c28bc10ef61fe65318a5114c2296411e87f589fe191a3f4c5cd13891f9e0c4896e8fb70cc48ce47d986961aac62a47d58616233a3dfc09914951d4628783a30ea11ed62e485cd1419018e03184808f5f366c38b47a992b2026453242af855e25ba31bc34b13e9129625384a50c6d1e2e375913a89232b1c2168ab2831f19940c74131947204c20d0c1a11da1075637c81d4811308d4044444b8946112a00cc49100310f261e492068abb0f242ae45c383ce1f62152c3550549082e8f481e706a2401c197820a876b0ed43c541f58d5207d218dcc750b86166c18d47a5867a0d0419f8af08f33194455347038a1e1c0a0d2c32503491e3e05080f08f1b19b450f45ffa0fa422c2ff84188263366c09847898b2e12023c1c9730c663aa23bec9c31ff91dee1978ed884bf19dc12f45c38746253c1d1850f18ea1d348f985c28ac325cc2b047779b56086c6c647758b6602c20d0c35303411dbe1978e708e87143c20687428db7144436d848a84f31954587420b84f2082a357c6af17751d9e1888103023d1d562888c788ea3471c66a474f8a6e417a031c06309051d361d191d68bfb04f42fe47458a661d1230bc4eb09d228fa2ebcde51e4e054471e45c38b86185a0f5ca390c2e175c0f5474b89be335400247438e3a034a396d14301711cae1998bfc808f0e3c2ba8046895f139c5534139895e04e2204c40908e51ca632a895a8e3f0c944b6471d82f23dc2360c6c1014a0092108cbb712c907ae0f582108e1f250c4a2470d85b24542381d1f3091509861308d1882730e8c09c4701827e04f401246dd85a22cca36cc1b320551b463288b548d9b2dd45a88651169d03ce26480f28baf17842eb80b08d831b0401246cb887e122a227c651089d1b161a0834b239d1b0608f922e8c9b10fc32646b38266122a07ac13b01e91a4630390c68cb7145433e82070cb61a361a990808cb7196c28a867d040e1acc4b6869112b60bac34646918d22196c359896d12de140428a82070cfa47541778ebf12ba25ac16686c1179a16ac04189608d8319544b246b38cb625bc359895b0a2a081c33e82eb22ce0cbc3cb902d12ba0c241858e210ffa1fb40d98bc9134640aa35cc42d02c51ace32d896f0a2a19f4103832f0f2e1ac614b895c8d23196c4aa468da05e24fc184830b1ad11a1e6558f2c8cbf195452c465b8a2a081c33e81890cb610cc52f45478a2a151a32dc1890cb6440c530465b83122fcc531832f0f2e294471087fd0fda13ac3dc8a4f205a0c2c2148a570bbe3422323c65105a22eb21eece210cda0b344d54139812604e41ee427b859609ea305c70f1aca0a3a304c1b32092083c3608c588357373c75341a9802a0eb20b6c1a9035605b22edc53723d5052e02b814a8b4b12c470d45558b4a13f42a489670bb613cc76685550df22adc2188ad88bb7169427e854912ce2b0c2ed84b1084a2ada2edc42b14fe2b622a4caa90a92259a2dfc2cf0471169656b89670312296a2a9c6ef156905b62a9816c8b2b45c456d454f815e101a0eac60703aa18f2298c54f177905b60b685308aa705b43864549830e296a2a1c6650be20a4227ec4fd13d5101e5d48dd1211d07562d281d5080d148e3788ecc89fb259c0c08a5a898b0d5c259c6ed0bb5119e0838e08886f0b5c2f3405d98420172209c6530cbd0ff627891dc87a702ec28c4397939e416c71041a18c1206821bfc3a307b6331a0b6c16d06fe22621bbc0790e3601bc012416d82da127444743758116015401a802486e7) (ReplayFast.packedGroup 6 0xc9c4c4866d150207941138a5c84632a7402484d503e5089e128817705fa0d12024cadd00fa012418d83f3048e0c6c02482e917160f0c57089ed153a0b443368a81046a17cc0f1c6871e610126123831b00920cc43c9835114322a3457083271db227b4355911505920344040816303a616ac25482270456078c2f8844f15fa09441a3866d0e161f8435240498092091a0a9c2cb0625012618d84b314322a341e184f70d5a0f6c03580490a1e1c741188152809344545708049028a29243418b6b1c8a08d4311844f15dd01261938a01142a289428380488967207c562444f869a3b9c54e90ff0ffd0f0e18d836186623b6218dc31b15550d5e11a874886270b5c5a6428785ea1c52101c3db040503d633280f484071c740a9c50f160e197409883ab0405050e28884f70d5a0f6c8c0865d0e3a0a1c1d580a90806251c0a98143087e0c4c357431b86b608e603e81f2840702a48e6412f829a07ca07bc12f02364742050c07d008d018e16a8238808f27b4023806313ce03dc0508a7f0956058c212893a8143279c050842b127503de07b89e683ab140c3358e8720de273a07bc0f70636080c35a86f906c207544c4832d06ad0d8607b8a7f091a0c6c10184fd06c20f0c8f6834f0592140c40a436189660d3431b431b81ee0ae44f840f781ee279a138c653065219ca081c9d90256278207bc0a11d5e15540818eaf01ee1b84272855513e627a44f883bb0ca2172433286b70fe21c448a68e8881ef155405080f70207140c4f484ed0cd627c42e486510d6e1fac81987b11baa32bc4bf8e8713ea27dc08e827081ef1bc44f940a1a16a2542031c04713da018c08182030df2142489b852706da0b2424680a113fa28fc51d85070ca22eb44058a20814303dc37c85270a1214941e1830b06120cbc265836d21de389c08a806b0142346423c8c8e81ef1be4284913713e2389c4ec80f70fd640cc6e5880b13c1040e18d89ed008e018c757810306c2279a081c6f90a4e12dc03686e109920db419783c306120c2c1a790ef028a02840818e2702290d8637c8e2706af113c4f8431b808e018c101cd7f13e5018e03189ee834313d437b852480c7279c0d08203008e27b475783570c6a018c2e48a03142e3c74401873506321b3c28484ab0746122418d84c901760d84241406380c6277427889d91e3a1e343fe40638d9e14245238423146e12ac1d1806309120e7c32a84c914722874240872720b90e7e1d1880509110d5e0d0804713da3abc101850906ae0344078874b011e105c1d1831886af27c419c8a2f0fd640cc4ee8f1d13b10ce619589da8343080c02389ed06ae0682031c50908ae0ebc25583a3091220142648d9b14721f0c89c80630cb2417478d839f1fd906864f78eaf0bd617745208a0b147e28ec37884d70342172c328901f02c615a419c45dd93e6135c18c4203808e27b410185dd13ce18d42fe89ee8c6b47a428cc0d103a614622feceaf0c6a27c42fe85c90d9e1f9440480028c6b3abc36787c30bfb27c44ec86cf13d617f439381450d06278409586711cea188c72245fd8a0e13c42f6913f141e194c33945ed8652277a2eec203008e27b475785ed147a282c4fe8a3f065637542ee87fc8bdb011c4f68eaf13e2080c4f589d9069a12ce01189da889f27641a689eb208603da101c04713da080c1abc01f13e5080e4f6804713ce0d5c4f986f10a4e12dc37885271d5e052422789e90ca2277427889ef13b61ed4101444f8bd627bc3da83eb07a23f3a1abceaf13e10cf621e844e808f011c4f1402380460bda023c04716c906961c18d5681ef13c43de87b91409011e4f389ed104203dc0d289f306822be44f884f113d2194415587eb0fe240cc3d682f713d6011c255848d02c60e0c226837d098204144bd86d713c217c42fe8b810679011e0d289f315f227c41a089e905561fac81982f713d61fc438887ad0ca2011c1ae806b0102058c24f83830d460df4336810513c217f419ec78f0463032c03a8024808f02040b1849f07063d5479b80470bdd069637691a51b82180c33190d5100a18f406790a081ef20844f6850b01ee2774068880c81ef0d5c15c89f3189e27c4355833d13b2276c0bb85070ba2079411881a50f7a2c643f587f30e6240cc3ac87790eae375473f8b470cce025c07880bb0b46088402780f686af0ae437691a51b8212cc301866321aa0d5c40280cf08ee42848088c0d0bda18d2415c4ab07ad15366ea866b092e1ffc388854c89af122425584c90996135c29348278b56332a410c9e710422d92411c4ed217e058a410c9ef103f108c66542918cca0a4240ec35f083520564f089e90ca22eb2405c2e323d9202633589ea86e712ac1b947f99f020fac6a6478d8fda1adc32889e88bbb1fb44e78a3a89d30ccc27444959512041c5604437892a10da156c2ad0bb900f601e8b3a8c230c0c1b345e785ba0aea156cbc10bce0ab22e2c125024625da02ec59b00b90c461888303051913a60d98bde855b13a415644378cd610da274c4e9178114062e28a5089d3061421084e914b61254308818514c62984335843707e6293a274c4e90a0206145318a4d195e1ff43f6878d149e1ee42e28a6109aa29423c6c18514c619ac3938683028a29443a8c12505a20ba47284501830a296a210c00f0bb909c61718270801f003c3fc89d8801f))) (q (q (ReplayFast.packedGroup 6 0x1acc08142fd858201f417e421380fa084c16082fd80fe174c21389e6842701f4210806d00fa4564467834f14321bd403f8212858301f403f89d8855b1b145a0834316bd0a762e98a5e851713bc19e426d85162b7212cc5031571018e1908062847b12945194231819e27920d2c617008d0406080825880ff0534156401d803a29c403f823d034a0074189800f14ce29e45b787eb206609b41188a7a84db0d3417b8dcb133629cc534866505ca0b0203fc1a5003a0a7400e8a77003a10b403f8a6c847b007417e831306620c6c189801d047a19541ee826c86370074189912314f50bf60078a66853b06244ab41a59496007600e8a59031201f44b2801d810612740b1801d00fa0624193401d834a01f400e829c85830d3c160401d8626003c4aa895b12da22143f58d7f206625bc00e834d05ee266c172834f12ce1994160c13b05820c043cb429d92c210b44b541a582c60c4c03e829d0dea0dbc05a831b05fa062452181a514ad0bf61898d7f05f90c6e1b786f510260e3a17ec00f0626256c37a833112de1ca41ee8e7112b90a7603e86b90517297c0c4896a84d709ac74b81fd13ad09ae76b8bed1ea5099e32a8ad284631bbc49f4203848209aa0f5c2e71fdd03d6335866f15410076358896c801f03d400784e705fa06144f4400f81ea003c00e915f067212ba00ec0f509ce0a2a007c1eb01ea139c145800f04ce03d428b84e7097e12f48af82fd095e29c456a823103ca32bc101866b0ffe08d42f9906d15fe0072145c18b14b107ae07a8afb09ce29640c584ae81eb03d404a8bc081eb01f404a8b94819b19b43524095863601f404a80f51b3e033207ac09501ea0fcc133800f14960cac5318caf0ffa1fb44e78a5881eb01f404a8a6101ea0dbc0f58a5681eb0254066ca5f0866255204ac185031602544f18313012b0c6c8a480f480d3025403480cd053903d61a2818b156214542dd828b155e0cac37f80f5001e1e6433940f58a2a16ec0c5828b155e0cac0f980f50ffa1fb435e87d70b8e18ec55640f59b9637544cd8a9501ea2aa21a2c31b051606241f9800f00fa25bc4b68957065619cc328896485170a2c146833997161bac1758a3502050a2e146828b06370fcc081428b80fa0a2c0c4896f1baa1ffc836896508d21c9c4ae428b87e6003a136ced914d1054e2708152847b1274538422f8ca22a62064c7bf14862baa051c6cb0cb102560f680c907be028c04a421388ae1a0c5138515096a09fc80541db83a20a2a081c00f04ce115c11781db1782084c4f984931baa19ac3ff880320da1cd439381450d062784081905508d6391405d8219073210642fd8e32842708bc4ec412b8256084a117c1db17820cb476c81851782115c0a2868314c62944335875083b72f041a9902f178101ce27589f0801f003c036807d0aa901b652d818513d5003e146806d07ca003c0ed807300fa0f940078d9f0312196c117823d0fcd01ce1f2800f00fa099c32d8073045f0f94118800e83d710a44aa41db83b60f9403e800e83b708bc0c4842712d501ce4aa8a4b0fba2982036c28d00e601b40f581db031201f44b141db8312001c13681db00d109b61b78d9f0cb625bc11ec95712da0cac4b28727072e25720f5c189231e07ac4b1807f092107ae2a3823d031209b44b5406981e201a405441a381960042036c073051a099c8bc81850842463c4f9806d06de1c9c4f889e113d21dcc1cb85c7232a0ce2036c185231e27cc2e98f1d10061cd4400875d065a1ae4210850f0ba606144f9844906fe0e8c05d80cb0112168c2ad811d015607ac2cd8cfd00d904e6119913080e70a3413381a30272295c1758007065a01ca09cca570636367c09c8163064f10bc4aa41398a1e196c09c84490be202ec5318955149613fc11983708637297c136c0830d7101ce1b2830b00e601a401280a90bb108f6003814303b7033c065829c83470a3413381a3047a10841b78a61065a4674531872713b213fc52c864714a1068e8bc81a30e4e29844ec8a51094e29648c787f514c5068e210851509ee068c52f831b0ab609b418581da8637079453184ff084208d42f9801d0176050a189c51500fa081a17ec4e714b10a760398024851b45645ca428192e60422135c5f306e109a606584168407139c56841438a1e1ab427b81430405099e86f807d149a06244ac426383b20daa12cc64b04c50806174828c83eb19bc4d941ef85a233e20edd04d0bc60a048f0415389be07ba09ac2cf0cde0a72097c5db0889029e19486a904d5028609a908280ef07942e586a900ee099c0fa835680ef1aa43a982690c26080202fc05f083101b603b806d004901260a9812f1c4e04bc0a980490142053419b81b305d2182430580a703b6096408941db85d235a4185902e82a704bc0a98049066e0d4428c836482a704bc1e182fd151a1bd402486c7014205345f9906b022a054c050804915c242e454e866d03b637ba17eca8d0786028418982fd15c10c4e56e8a8114ba17cc22742fd80921e2c097c12f01410a0614087c485973fa41c68fc683b71f540ed40a180920284113c0ab0bc62912024c049044e0dbc11c42318dea3aca113c227009208c437a8e26846308c40f942bd86020af2113c07d044d091e38e80a8846305340504227848e08c402481f306de0cc437a87db15c22a341a386ab008e) (ReplayFast.packedGroup 6 0x2e5c2b58a67020e3832233c50b05f9113e2118a6e85d70bf422789db05d60ae453c42eb94e20bf437c852d14da127c6bf8a7b08ce0bac8f6446794e2194427786b505fa299c2f78271201212b4539444f85fa1be40a6846714f2113c6bf8a7a889f141c22744678a820bf2227ca7113b61ad4328872f089d115628486f9237d113e53483ef14ce04542f78ee28873194c3288b1a886f29e42e48a6e886b446c4cd443387b6142c8b78131083506ae27981ab175110be68f8d4b02be357a216d1ab23e245ba1bfc53320050d862798ea6855f0abc565431794de172c564431594ee1fa4563430d844a25341b0830d0b9a0dfa182c179083e034c0048289804e1a2418b8305005a171c1068a1a81c70c540718288885322cc35b44278ad615c431f44218c52188c315900c8817001438e43fd888234643b3830104190f7e27782d2801f003c85c4049801e0122023c00f008d00ce007803285f3003c17c43dd801e41121e1c00f16b50e5e0079114871f003c3c8437f801e27521b8c00f17090dae0078ade86c3003c4e44359801e2ce21abc00f15390d4e0078b66867b003c5c34339801e2b5a190c00f14b90c3e00789ec861b003c4c842fd801e29d216dc00f15890b4e0078ace853b003c4b44275801e10e2139c00f086906d60078adc832312b4890414183062942073c275218e1a440738263179d039e13a90c70d2209cc19781e720920a740db81b519962ec42bc80e70be207240ec81410a7606442aa41b5801e0a740da85c305a6011c38d80d285a70ebc0a680d101aa021214ec275218e1a44139832f03ce41242e1820f23b215bc068829c85832ab40c18a5e853b07240f082e70c2a1bf488689a7052f04541088e148323003c02382970322267c0c18974832306440c182d3130a25f44c1849b0ca619ac1fe419192f227044df8191136d0a5e0078047031a060485a8b0315e62c0458290a520b61eea146c08b01de427213ccaaf0306298213ac5c301a2022c84e427383ce43ac828426d895609d2131c56723b1026e17f809a8473016c1d6402383260bbc84091d5127e0d4c68183090616008c0d98d69234240ac3c186fa8427003c570402381b2008c136820b810602ae2188162804724fc84083091a06475417780d90416084c11c806f04c606f43178d1b0a1e024c1d481170c9a476c01180ed0155098e8ea90811a060bbc75f820b047201e40378213061e0c3418480d9224e020c6cc80d9224e05c416d8d19004a1b0404784f908e6143c237870284734204185893f065e18cc0ee820c84270bbc75f85ee8417003c06c855504062a7452e87331519080e0078a8083eb102c23941ed801e2a320c8c4f104e1062e5448423150d06160c28af50ca22bda0c2c65304f1040e081877d13863e5c34a90148207193c3e089c31ffe1a6c7cc405fa0fa017c845402381da008a055c0ab1e521a6c7a840ab8d321a5c79340958c92180433f40918c0a0d640e4822903da0dda044c1c920d101fe0078b5680e72cc42e585c9165501b633581f4804703a41d38d44803b02f4101400f801e062c0c8801d13b1003e011801d051a01b48bc80730642084c105800e80e701cc0c2829d14c601b48bc829714a21fec1a8829d0a2a0b8c3e24073853a27cc4ec834d09fe01b414b888513c21fac81986d50a863b9a036c4eb00e606148bc809500e6040c0488185053a298c1a5807f0d6a14544428653086e129c3f5806d206609cc2f883db198e045452c85ef22aa119a039c10313ba0b048bc82130bda276404485d304c6276c0f289d90112174c039806d02ee084c14e89f306961aa414b888513c21fac1a7873120661de4773824f0be22c1c05d82e3102d022614e89f309fe13ac5118b8c803b01f400e4023804642cc06c801c804702ac044829d04720dbc37a807f004624fc49d418988aa1f7c3f090330ed23a3436a4089811202ae4b6807d05f902260c482390672022410980ab001e0cc43c982c909ee01f435683211db20cf4036834581a2143c11883db048e03c219ec33d13c215dc4ec408983120d8403e8103064202240c28a51030a129c32f83dc811301f486f8361011201f4081832104260cf44f089d913ba25fc0bb82270ffa1f642ad433d830a140219cd179003b196c00e42398a2a08e44af418986720a740c48a6286730ce414e896e867301f414e880713e5050e1ed91248113084c03e89ef13e227ac29c8227028620044ed80bb0eba022214ec29d22b20a745ca43218642277a193c2e31d863b62190c185149d0a7614e868d003a0a768bc8ccb1afe10b414e431b8b320b0a07ac0f50b290c4e8d58cc285fb0bf44f8427f83ca1c2a0d2c38302c502ae05585e3066e4142039c073034a084c03e818504fe13ac04ac21300fa14540f98a4f012a040a13fc51505fa0dbc0f941a5834a01cc0c2827f086e298a17ec18514c109fe0398213030a45641b78a6080e7084c03e827f22b20dbc03982c113be025604a820b8156082a160c10313bd09fe03e821308ae4564160836f0dde09fc4f842c1858201f4109915906de01cc4f9827113b1098e05585df04c606f2160d15904260dbc03e89f084ff099428a85ef04fe12d4329900884270bf401181a59afe4562011c2fd00fa108403682c100fa01fc10981a522b227c44f989e7069a09c401189df0ab6)) (q (ReplayFast.packedGroup 6 0xf541c683231d250426084879d095a30942c0846d097e011c8a28e1903be1c62084d14523b60d646bb81090b5a063a084d1db1d42165c1e5810903be3a7c3478e9086b3476c75083cb08223a742c3835f08ae451470c84bb02e605c47488dcd03ae1f4473e418f9d3a3a8470c80bb03be075c0c782c31cfa08ac10f83588b5b18c475145ab94ae061c4b145a3a1aa1b8222dc45b0b46087410c8e308b4735ac10d8d6e88b738ac720821f1ad9095687691cc8383070412a8f8308c63e4a12ac45b04a9166e6bf82128b2b0e8c41543fb86560282155c3fb0555005e5498a8b149e2a4454186850ca2005a02ec05d0dc915e6146841a8aef1d348654563954e29640c389648abf157c3428a588abf1a144b28187154d156e2ad81870f322aba2adc9650ca225b22a6c6cd030a061c4d344e789ce0edc1c68fbc89cf3f7c1de8fb084d3142c13444d19f8a0ef47fe44258d0a2a9a1d7c3af0b590e761d7839c87370ebc1cd4163884a058a254c4a902c50e161c28162893312640b14497892e058a1dcc3b902c50ede1db816287570eac273428b891e0a2a0e2c3b9038912ce90684d081e712b4079430d8b8e0c321dfc6310f5d0d061df874684b30d0412c43b1829a144219dc0ef07610cd602584b284c718b413142ad86760ab2183cd750091038e18380e283330be419a4077865601da0b6c19902d90ef61de8162894312840b1452f951e22bc5914529830e203c52b4459853a40b4294441d8bd2116c22c8e4487570eac73484631ffd09260fc855f043209243b0875f083a1e14297445d9c7617a422e8f4c8a97079c19783510639139e7318fd908ba3fa2145c54b0516194427782f30f5a35e2210c42109ce187c3128f608a8f07d41d64511a21a14444af454380ea01ac0124541892214e603e804689c307d425b422780fa089c023804909c23abc57c85390912108e0b18423058114e602484e109eb432c04084b68847108c248410b8092042a17cc4e109ea042a139c5710c85071613982f90f4600040e244bd8ca2194c5ac406d80da259a23ec82508fa34bc0fc8d5a88fb07dc0fe8eca847b08f425d85ef022a0f0c0078e0888931c34387420b893a0fa46a4410b8cfa0a7435a820b021510c617e86b506ae042c2f986a110021d7409c8431085602ec0b1844905b5062616b849b0cd6140c0c4446f868e12f2216c5630ca61f8a06ac3db0a16185485481fb0836035423e41ab835647342168bbc866f178c19b846f239914b67668046897b0b4433681ef1dbe1f8425e8d368a57256c04c8a88819303244aa451981322b02007c30f001e07b228bc5a92395145633d8a9688df3a9c056846e8a23060c4aa43558c56404a044c355011113fe0f885cb04821e0217ec0d905fa19f4011c07d00460a7227bc32d0bcd0dbe3798c0a832713dc547410b836a13fc085836b0326011c1b790b08a0b0d5c33682128327042c28282ef032514161b5810b036a3afc0c9410b86d613fc0da810b0092440c49d410b8092042a280c0490cf913fe0a6867d09fb01241b542878006186c14342678ca6099a27cc5370f0d13462688e9889ef194c32a8b8889d70b8c1a88365060616c2273cf590c363d6a270c4f50091137e5b782d2897f13cc1ed8a12839b165c0e644b38b1646f2010c5d70042371c0ac8de082232a9c5588a9502222aba257c5af0ee9129e40286e0894b08444d38e1484f709ec1ab409981320282248c49114ad127e7878f1708c638ba12ac2551f110eae22c845b1cd90e961d583a5096d12767bc83eb1a95124e2398aec8923060c552446f9ba20e4481e862688d7132c4c04469a02e2f147ea4467899641ea079c0f31a0d113e27990211c350bde251811084b3096417b443780fa27ba1c1ca8f020e2b421b9cf650c4a3d7a175c5270a561482143c6291ed1044616881108323194427791dc822319b41a3865103de23dc14387de8143292c17e837308ce255c0508a7b0de20e0a050c3730222276c17e8a7105d629dc2278a6b0dee29e432884ef014229a46e587fd0ffe1fb483686b708d210dc0c88a72814329c41b982fd089e29ac37b8a7909de04444ed834f05ca11ac5338b6f04e21fac5399033095a04ec4cd8b9d0cca00dc05090a288d7113c3938a6a85d7119c4ab82eb0705119e088807d13b5113e08889db00fa061c4ab43738222276c1b9807d12ad0dce1b98383830e29aa1b9c111127e276a088c18314d60bac1b98a7b022229dc53682fd0de214348df844e8223060c53582fd06e629ec3788527030629ac17e837314f6044453c83bb0cca12342558a7314e214140918ca30f661ec43d587df0516056c744437385fa0e0c1b984ab14e629c4225c1231baa09663db825886e70bf41c1818314d60bac283834d0a4e1bdc53c837314e6048c24d8dd50ffe200c836873508d605fc1cc80bb21350dce17e8a770a12122470d8a7109ca29bc32885c90d6e1fac81983728707060c53582eb14ee0d3453685ab089629e41c18a730a9a183c32982d114ce1c9c534444b830629ac75782fc87070bf4538818314d60bac53b8a6d08ce16ac00285070e5e19442778a69070629bc279846f0b8e1adc3f59033171a0604532834512ad0e0e27786510b920e0c35b87f10e4e1eb42258a6688df29c40a682fd09e60f6c5d48ea70e3a43dc020903d072a) (ReplayFast.packedGroup 6 0x2fc2e880a0817f381c0ad8f8e817b0074293872709e6132c263867b056644f41759183222e20441348b910e0200d432b4033803a1c9c2798023098e132424184850cf619dc1758033082231b416f8047014f12442548095034a29640c1819a812b395c0aa8f7480ef060c192824514b100ce26384cb0e4e0bac74586650a4e13cc02382f909ca444c2f88b910c62046c584827905be06e42bd864f006601dc3f587f120661eb4254807f0f4a060c3698a6280ff066c1be8aa680ef31f435d819b1562294c21282f30a0e3b7c0aa8e568067056c0ae814f1c99008e03e82f9003a12b409d84c9098e121439184f305c22c24241800704ae2e7402d810f133200cc05a807700fe156c2af802322b602267de8bc51ff901fe05a8237019234e46a0869d1a7d01de17081d7081e07748d0893c80670be412b84cf099a0ccc0d98bc9023e0ad420781e08047157c32b80e4803b003c0f9809501b2081c007c01d0112003c04481ed00fe286401982030046028405382ef00ed029e6bf807e8113463c03fc01d06ae00cc101834304261aac03f82d1061e042c011836b01420fec1cb832103ca141c6e587fd0e16022404ac07d053901fe190801d06ae01fc085836b05ea084c283897b0ffa1fb44e782d28113200c39a88010eba0bec1a180bd05fa08cc14f817e80ff084c00e83570066080c1a1807f06d61dfc024833908620a7203fc2130a0e05dc355801d06ae00cc10183430a0a25ec3fe87ff0ee20a9c03f830f004602841fd827e806700cc0538212806702fc00e835706420fcc0f682510112025401987f10e221dac3f5876d059a194c22382770672154c0da80c1061e057441386a6818301f405fc321003a0d5c1f981ed011200cc3f5876d0d6a0a7433e82fd014e084c1668653088e0ce42a982ef09fe06d2053c01d06ae022401990d9064102560448351003a0d5c17982f5063e0ca41fd836503da008c164830f0642116403f8e17012902261b5804906622c7433e4033817e02848f482c900460c3c00e835700662fcc1098505068e0c8403f8dcb0a0e1ffc40187710e6a0aa40bf81bf07a500ce05f80a11a661ad437d80231c2e19f200ec32100661354024829d07ba1bac1098507036a0cc417e8e23003a080a019c089040613ac01987d3064102261a782e301124164050408985c60dac044834f00ee40bc0f64077836a08d41b585cb03e20c841a4839704ca01dc79585db0cc23062019c30f00fa0dac044829d07ba029c10183270065029e1a7845903da0a7401180a103ca0c8405e834901da02240da85cb072e0d3c03b80a70ffa1d6c3f08f1d0272084c2f885130eaa1b9c19c86650ca61a8c0418496817f3bb41694089869e0c8404484eb04061dec0508727017e07b416d82e31db20db418086ef0426137c3f58731206632bc77388171ec60ce2044c29d011207c417e40898b36028414e83210112080c11980bd02d90226190834f08b2028408686b507b6181c060833919aa08f409d8088821b0b6c3de810d0fd6181c8198291133505b6050820303ca35fc1098321069a141c1cb86ab069e0fec16989cf0fd61cc481987590ef205fc4cd8221049e0b1a086c2030fba02fc14e40c19afe084c190834f09d6116426a81ed06d60f7c13840bf864235fc109804906d61ef41d9872703da0d3c1908397040635fc109834b03ca01241b585d109e207c41fd86a90cce1ef433487eb021a1cc481987790bea093c12982e3102e030405f821d02da19e219ec33106c909ee251846e80ff0d5c0908320801f140418781ed001e09ec1e1833d06a601fc1ef82d11b0d09ee13d836a86bf0454704435586aa0c3a006c01b001a153a1aac0471d9a011c27986f113e613d41aa435981de087a1aac9d9008e448424686f713e215544048dd50ffa1fb41aa916f03f602ec2f88edd13c20d3c4f489cf205e17b21aacdd50ffe41b4281839908ca10f44f443358c520d5210fd08d128e190a0f5c2ff230d073e07f8cda833f034c25f81fb088604a20cdcaa7034a2a920c7d1af039d02561098505086902460488094825b2ab40c38a5e821340ec14940f981b203962d58aa48187142c06191f10335030e285865d025a43c204ac08903d602544cc409da3b60d62045c66f0cd612f45b640518b7a0cd42c5821f234d00c689080468003063c01884ab0962042474c83d1079a02747498e950aae160c02883af0f921f1c83890e1000101460c780310956027402a83cd1d2a0f44749805102123a642c08c25096618947518e9b0a361474040807b03a6155473e80c31a52022c01280e51d42118c70c80ff215903968dd840d0a6e027a061c3b50f9d01460848e99031e0f447498557079a3a5401884ab1d22078434986991d463a8474f80c30e7238640728e9c8063063c01883cd1d2900c6018818f010612d2000c39d0f9e34a4000805100a6433c70c8e7d07ca067c0e980471b9a056c748403186be0424749818f1d32115c040807100f60a741e580f90f2a41c43e78d2901160094287803081f3160c1cd40318882063c0848e990b060e642ab85810f2a1e6c83887cd075e1864259862508560f7474d90cf0062373407c848b0db62e4437d86c30e850f2e85e829c86bf0f440c7435980ce0b0a0c7c1091d322f141dc8e931d2a454c8ed8e9f0d163a82084c1091d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x741ed80a904f509c600e912104e2423c13780ef04fd0a1e00e80050a1613cc06883450a6109fe8f88bbc84f70074279848920ea100c01d8dd084ef448400e421f843e011c01883d1079a09be00e84f3211a03bc8b7421f803a011c279803104de02a410f426f808e09bc0188271803a13cc1e4835922dd09be00e804709e609bc285908d07b603bc20d84510cb909be023826b803a13cc054908c806300c400e4009803a0f6c279850b001206ac8d590ed06fe455a134cba90039094e200815b021737ac085849483cb01b40f24245a19600720dcc1b9003908c6370801c821b39647e384631f55037606e810d12c5003e00785b884070d3c818879682fb0e347a040a989e60f6c28582310912102c05441198ae243ea011c0830045043618c80dd12d5035e0bd80c582f20092011c01d095a031453f91211f3e1dec2f5813b048a01e41738b9d00de01f486580b5004617bc08c801b0e36035c68d89a7044a0432062c01d00f204ec256912105ce2c245ce806f04d201f4287852721960bac1b7817d0046094c08c801b21861c6c06b8d1b2226269c1df8ffd018a080a134c5150039094e0b3825284ab43741274253803a2f14256912105ce2c247ba86990d263ef47df867b02f9093e096896a82fb0074256850f21960bac1b780230bdd03162b180c5034a0392062cf771cb2369c0be80c4849709ac050424585ce08f60078237063616e211bc00f20c108ce0d28fbc8443056c0aa8e030fde399a10ec20f0141085e897800f03c1084e288804684173e6c7c08c5d1f15081e2ac81ac84070ef40b38f3883ff3cdc5e28f5083e712ac8cd41ed801e1c5a0f2c30d0bd6000a0dcc57722660e7a0dac32d05d240bc0d991a1103628220d7c7f30d6d068e328898283370bdc0a7827a82db107422e413982720ef41db8fac82733ee41c68fda81c303845e2838d1fc903867e183b91f5903760558163158d03161ae80e112f101ce039896b12c617244b640738a5203e409685c9155d014e0ff80a0809f172413c404980d642ea007c56d0ad6159c2b485b30b6a003c0248ac7009e077c0b1896b077a0fa41c683eb070a014c0d2807d03ae27bc0398f9d20020b448a291db05862da2039c0731d5a3b5c34791db000501ce3ce807d13de03140aa868f00e638fc23f8002818b3e3c085914501de393c6ce817d161901ce1ae826f02da2dca029cf491d963fb46ad81df03ae03bc7c38f111b6a0d74062821923a61cfa027c00f0b6616d40248ac702c625ac21b81df009e003c2d985b500922b1c0298073036a058c4b580ef213501ce2b585670271014e0eb800f0b6616d40248ac702c625ac2b680750ad2159c2b5804f00e6154406e80ef0336014c1b68fcf1e863b1416b835d03f214ba029c1b50a3a014a06ec56b0ace03c4085815b02aa15ac2b380dd07da348c0d18d1c81bb37e40d18e5a80a725ac077819b01ba3eb46d48f3b1e12164402989d283373dcc7928efb1b2e164402981978432065c0c1918881bb03747798e8106ba07e4137852f02db301454740dd92d603bc0a6815b02aa037471c85f71bc503761ae80dd04961d843af873d0f0a1d045c18eb681bb06d410b82191af61ddc0fc826f077e3b6c297407382c63f2c79f8fb107da077c0eb8d551efa3c2c077835d0b22014c8f78dac809f003c2d985b500922b1c0b1896b036a00142b6856b0ace15a403e807500d6077c0eb89ef01ba12a4039879d009e3dd404a868f08fe3efa027d14508ee05b47bc8f251f023bec7528e490a3a07e40278409080a3dea0b6c1550d1e397a039cf7d02c205547de91451cb901262b585b3001e066c0da400f803a159c2b58361001e06e42da816c801f06e402485b5063200142b6856b0ace15a42d981af001e07940f686290c3601cc34286511ede3d546418f3f1ece14741c684091e9507b60ef8c0500fa011c08a84951c22167c36841e58ada159c48981df20b106be2da831905b606e402485b50632159c2b485b30a6a14cc29b81e50cfe01f41c481ed00060a1c2e58629035e0efc7b6902f0c6a10e20f6cacb0cd62b0a0f2c6f1127e0e220dcc5b503720c640558962837316d4055829d0ad6066e2b3836082ef3fd41c68fd2809316d418c80ab0ad6159c2b4817700920a743648361139901262da8319033606e40248370837305dc2b486c9033616d418c8ac8833705dc2b5856706c2003a0bbc5b5015605dc27e829c82ef16d418c80ab0ad6159c0bb836112c505de2da85670ad60d840b6c3190a8104e62548656823712442e680a0801313cc12a8ba9080e0dfc00483ad03f5043e27881a5087a0aaa086d00f02ce4002085c49d07da082a064c3150142173418b405d80ba1b8a060c6df063902f6886895e8053007439384f30046011c17c80330a3a2c240148491017a069405fca5903062a9a05ec0470922132c7da83b91f92331c8eb826301de3f3c1f68d568053007427980330a3a1234393802305f2139423b847905be0b0c014830b05fe011c0e881d7057646840828dd70c9e006c05e874b041a171c03fc27909221adc3f887ad00fe060c4118a58817b104431e881b08420b02019c01d09e6008c02387270846131c2648033003a13cc01180470e4e124425480bd09020be413c82df027a04fc29380bf2226032c03a8700817f1044317878f1bae) (ReplayFast.packedGroup 6 0x3c404b85c7017e1d2c2488279034a13b408b83f1218a1e7c32781ae80bf06c40a783eb00bd06c61f581759caa0ee472c4131a33e029a030c00705a60ec2003cba5000e029c18091c901ba036409881f1044e17942b98175036203bc0da835b03160ee45e28d4f1d6e01843928f34836b01f402390dd058106c600380a701ba04c4113841923e6062c37e86db233e14e20c5c227031505d600380dd0262089c0ba841900fa011c211818b858e18d43e1417581ba14e406e8007014e0bb406883010262089c590829108460b1c19787c3082a13642118ed90d020b2c24580f4826303742f580f3859a0f5a02fcdf7077237ca003c00705220372003c0a7054e171c002800701ba00b402f82390e5611ca030c61f0c563cf202fc0610a8d001e02f8ba50472001c1e3405f801e029c18082a70b8e001416382cd1642037431a8ba5005a04c4079841b0472001c8ed81b10ef6011c02f81b5022a05d40c58bc51bfa1a2c6fd418b9b92377c6b38e0b1bce162c39b417587060c6424a40f3819e151a053c0a705a60b343a2800f0bd62e943068089036a064c133818a814f2e9405381750636159c830800f0e8a0ecc19080f30746155218dcba502ea029c0574175814e2e9431982f302ca0a4c0038555058a0e8a053cba501b20f5c30c863305ea18bc1d7816500fa011c17d831b1d1602fc24884a904f2032c0ff80ef034a0ce47dd83ed047205d478281d320fa150c09e80a682eb011c2548491034a3edc10d87050ca23ae404481750bdd0fb64b9865101110f5e03e83c78846011a1d1c24b01ca10dc2b181a51f7d0e6e24b8ffe848725641218a7c87232fd47b9402b87d600aa19ccd51178a3572178c99d05e10bb63198291001d03a607480dd02ca258c1f681390c660aea0b2c16508490aae21c843085330a7c20083ff0c66134c15442938a222d92125c66b023108ce738834f2061046608c896e845b001c041807905fe09dc1c8411994c6061c55840af8ac6093c072855f21ba06947db408d852640ec11640078466020c046824b05fe0c3c15582f900fa001c2f7855f0a9a3ef2046c2ff01060ebc01180c700fa023420580dc811b0bfc18782ab01060be41d78023018e01e403e855f01ca046432b81a3213a023405780890db217ba119c2ff01060ebc01180c700fa08cc06e840b053210d41f480e485330bfc15d830f00fa0ebc01180c7010603741de81dd0c6215e40b7424b85fe0ecc20580f28467020c5e242239dfa0a6414d8e6a837318ac3148ffa82df083c12540af815e02d404780c682cb059c1db83bd1f55050e7ba8bc51f19031618780f9018a050a08cc08302c5001e00383a30231001e17f800700460c8c0ee807900de01f41b080250866083c2af824a82330c3c17f83b309020ce417c840f02320bb4111411985fe0c3c1d98165090503e614f817b209d03ce187800f046e1e22044c4d102ce2f147de40458a321954295402385fe0aec19c82f9053e110c19c8089008a0bfc15d816501e645dc07c82ff07660c3c0448165090603cc2d0816f06720a7c17c83350736008c3a788290d0103e617f8339023206e414f816301f1046617f807d06720a7c17c89630ac6068c08c855f0465046617f81b8811304642b783c701120ce414f82f907ae2d8c8ad43d782320f1c19c829f05f205d60d9915a8233022417f817506720a7c08c82f90576110c21e83d709ce0a7434d8424878f022417f82bb06720be414f8443078e0cd42f591e90e8a0e6c2f78b9d09b617942a286810205110e31987450106003a1e3c33905f217bc04482ff02ea0a7c08c807d078e0f5c21ec47f02050f1e17c85ef0a9a040c89e84e681130ce414f8119061e0bfc03e82bb05f20ecc1e382ed0106077c17787cb0a9a157c0444045808a424a0d1c55b0346158a219c0b5011a40aa14ec433076e0a7221cc3b7077a3cd221bc4970d0a2b3221acffb077a3f0a219cf83071a3dd2218cf45071a3cda212c4251f520ee47db4425871a2f147ec401d8baa00721b0c361003910762ca801c83e707cc00e440b96860072006c00d0039101e2d1801c8187030c00e419f833e00720c7c18f00391016296801c81ab035400e426d84da00721fcc455003906ae0d5801c818f031c00e43df8a4600721eed11700390f4e878801c879712fc00e43c3894e0072079c0f300390efe742801c8777113c00e43b588d600721d9cb5300390ebe233801c85d70bac00e439f886600721cec4c500390e6e1fc801c872f202c00e438989ae00720d0c1a100390e162d2801c86ff101c00e437394fe00721b8c4fb00390dbe29d801c83f707ec00e436ba2de00721acce1b00390d5e244801c85730ae400e4353877600721a6cecd00390d2e8df801c803f007c00e43498d9200721a3cbbd00390d164a0801c86872ee400e43399a0e007219ad1ed00390ca64a6801c864f3b2400e43259b820072190cb7d00390c762bf801c8637444c00e4317a2d2007218ad08f00390c3e284801c8603146c00e42ff895a007217ec4ab00390bee285801c85ef12c400e42f58de60072179c6ed00390b7e286801c85b71ba400e42d38df20072166c6f700390b1e378801c8577149c00e42b58a4a0072155c52100390aa628f801c854f147400e429f89e6007214ec3bd1ee50a4629e82270e8909fe19a83728153)) (q (ReplayFast.packedGroup 6 0x449a0a0cfeb178a3ed209cc0fd029e00aa099c2211f1504c61ed82fb103a07ea093cfd5071a3fda090c26f19860c52028c3e91df63dec0288d9682232f1473740fd81fa05d2085c15b005503fe8f2836a802f005c73340fd978a0e3473140fb891e2592079c32f010207740ef8a09000e0db2068c26715161944548405d85be0172067cfb507723f22060cebd071a3b2a05dc38d178a3d1a053cd53071a356a029c0bb00a6029a05dcd3b071a34f2058c0bb071a2f147c240a986ba3d02018c03123e202c405440bb9eee0ee47b940b387220d741dc8f768163001c31c40a98f3a47c431e40a79e920e3479d409b815212da04ac05b081247c2020c36107b60a7c2398040811340ec017404184d20f2c02083950a6e14cc0d4844480bf0f44584403780760f12018c05b04e100ae01583b9178a37ca015ce01071a37da011c9eb00462a6a014c2fb00520d645844029857600dc018802901de0eec0038657158e017c1558629027100a601b802b005200c4033809a806f00ac03e8037043d017e0188067005700ac03e84a9043d00ae014803103fe00ac07782bb0776017a015cdb9178a3692014c2bb017600a401580f080bf001c0dc80948057017c03e803903b2087c0158245014e0a7c089811504fa006c0d9828522c500a601481bf00be00ac0ff803100fa087c13b8245000e0be40f081b908460ba40e381930111017e018805f001d025632b8ac680bf02ec2cb9238805701f410f802b006f00dc0ef8161053900de01880668057017c01b8167077a01f410f81570055017e0b383bd00fa087c02f815d1bed017e1db83bd006201f410f8029037e02ec04a85970b260aac1158faf0432188c02f40958062003a014c029012a01f410f83bd02ce3c1c058815d1bb902c601b81df01723bec0ac8e2c812b059c1de807d043e02540eb8df702be074c7bb409580fa087c01b81d303ae3ddc0ac802b81723962014c0d900522f1403e821f012a3c540ff81d11daa074c7c6802b1aba00d40538155017239a204ac0310162019e2cb800e805715940fb802a805302c4782806700fa075c0e9809520fa087c12280a70052045204ac1d300fa087c0e480a70e5a0252058c03102ca02cc0588f0481670594018838d1e1e02c62cc800e813736941c68db080ef35441c68d5880670fa4124403180ee00cc03e803080ef0ebc15d8633018e01f402384a9013500ce12282bb05a605941838325053e001c31c8411017e00cc0c184a901b2124413c807714c6069433482d91e6e36948a38f7503a63c12019c16500b60aec14f80070c72104418382d323e2181c05f8619095203645578491034a194479b8fb71b4a022404385ef1e0a00cc83e40a78286056c7028bc51be9026e1d782bb0c620f74063805b0b2e07745ec828d02dd022e17c80b280cb164c007405f89422d2a027c491009e0b02011c1250242296a00bc38d1cc100460088301083603c40478035000e02dc29c841900b60c0420d80f1011e00d401291db029a005c01181b7096e11e4130812680470c0448980230dce11e40a2877b0df9005e20c814d0602476c00b89130dce1bf48178114802f05340d981148023005c02f801116120192008d0a7002e0324008823700fa011c003800301de07740ef8281051e094c085868f1c210196003806480bf005c153800500be04cc064802c80bf0a9c00284dd00fa1382008c0cf06020a9c002801109b2137407d849308290046857801701960c041538007000a00dc20f8171002204cc02f80658192038200bc007002d017e11b90d680470ff425b401781de083c04d81dd084201f402381d920b20b02003c0050b8e029c1538301000e008c02f808b005a015c04b83e3004a03f400b83e30b8e00b4206874b01e2089c0c582050412030437e4017800e008c04582ed00be47e4053829100ca015c00282a70602171c016809707c6009407e85c102d6106407780d10022085408284b708f61c0432680b109b60b2407985eb133a0bc413382c7002d03ce045802301e5025e0b584e308ea03fc833408b8046037202fc023000e029c02f82cd0bd605ac3bd914280bf001c053816b00ea0a4a011c007014e0a9c24685c7000a0b4c31982f305ea18bc016802300be018423a8293083220441f18075174a03bc05d80470e02004405f8279011617bc04b408b808e12440d284ed055a2e942e3808b22b6025e3288104811704744ce864f0d6e1fac3f887310f5a1134260811102fe05043978a6280c3029c01184b680bf029c00391c30047001c0b580a6800f029c00382d30c660bcc17a8ba500be011c01180610aaa05cc0b880970116045e08280df81ca058c0d1408b804605cc0b8809700ce08e48ed81e101be0b0c0d980a3134e03b40458f41178a3d72051c0f51fa62f1480a40978ade19142f7897122b5018629c805f974a001c31782f50c660b4c0538301054e01840988097022e2abc02f8b710ca204142b791770145017e030800705a60bd405382a7060218cc3178ba50262045c5578097091a171c02f4105820a2f141c68fe6820b3ec41dc8fc480bf13c405f86511d9e06943f887f30f5a1e7c1be844d020a130c02f83f0822f025c2468116835f3ce41dc8f34822f060c20a8a5909b2122c33282d9032209e204bc5c7005a001423b847307b20f8c0fa83a90a86) (ReplayFast.packedGroup 6 0x5e7338017077226f4737410d87a239841ea83cd1cde399c08681c507d6349c723838f051a35ca086c62b1c8d040672382fb0c3218a43118e731cee098c2c982f9001e0f5415440fb92de0604531404f8582046c113804e81ef190418b40bb817606ba074c38d07723aea06fcbc51e0616140258196813302644ae40d580be0592064c0970271030e6d98bc51b4502be0528555003a02bc02380a50732126406184b702ca07740c7805519860914402862d02dd030e58480af814a0e6400e82fb0cba01548f2803b024102a608389d8814b007403b40a38cd60754145815111ed01e6169834480e7155403689a70b8a39e2034c18112c9017e00584b68083406c8c8403982d2003201ac06503f500b60058276801b020c006822d058a01f400582770012016c85d80030a92001c001801d049e095424b80e91ff6092c16d8072801b00740068237001a01f400581df03ae000c243854903820b0c24b816d093e0d741118a94801b002c13b807d0006007458480ae801701f400482f705fe0034005805f00760f2413985a906d607ec05280550e1226ea006c2f705fe00740f6813101b9002e03e82f7003a001400482a7001603741b5908d06c201541448035224e0cec2f0819e80170bdc17f807d0012007411c805b23e201e440c80dd05ee00141538301068e42341e5912d224e03541c2829f0006007419b86fc801301f41a682bb05ee0074001824f06320392001c07d00720bdc00e800305be0b1c15a829f01b9000e001877b002a01f4006803905ee08b400e800901b9000e11680f50d060bbc001801d127e04dc5ee802c800701f4006803905ee002c00183a706fd000e00a82ef00fa003401c82f7003a34ac001893f000e06f2001c5eb0192000a016c07d001a00e417b801d01ba0dac1cf8040802b0be41668230801b0d4400e800d059a34cc1b4834d06390036034803905ee001400a80a3053e0d44116801d069a40b40548363001a06ac1b081e70b520832006c5c7005a0f2c080854b001a04ba054c29f23d22f7400681ab025e0f2a034c2e500722c740e4816b05790056051803905ee01a400a8286814701f400e803905ee037201cc22d00fa0bbc00e836d059a1554061803901461e5c19780a112d609dc4b185eb016a0c3407d80df1ea608d43d440a38072007403e80c312d608b4177836d0aaa0b1c166868300da09dc4b180a312aa03ec7ab80a9200a1f0c0de8003218617240a5812b136102a6310861d1ffe110c001403985de01f406191e9045a0db407b803904ee028a01cc35105de0d94181822903d647a4061822d00fa0db42aa82c7059a007410183cf09f2419413b80d3007202a207bc07d01860bbc8f4822d06da09dc0e480a3858e1a0c05140e9a1ba0e6a061c277018608b403e82ef06da155416390c3016a0cbc3cb868301da052c0b6879d2155030e116807d05de0db42aa82cd003a020c00381bd0186125c06fc0c91abd030e116807d05de0db42aa82c7059a024c15783fb0a320a2c70e81d4815302d407d816e808b0db42aa82c70d060b341aa804500da126c7c982d102b626bc4d9828b136101161aa8045213a0ac40a380a8808b0db42aa82cd058e0d5468d804506ca0d440a2800b226a044c054c0ed0041011619a831f065e0cb408a80a9013214ac1578045092a0622054c5eb019210ba051c2cd05a60d4c0f2409f86161842049c96d01322b22048c441096d01de25b802880df3fc41c68fce80c313c427689d0803b020c00e806f06e608b415d82f300c200a42a482e702d2077c341809080c301bc15d82f5045a08e413b853f0a6616740e6800701ed0076116801d00c201dc01d85f9047101de037827680c301bc049807700c102461d583b902ce092c7f04077853e47340fd862f0685018600e806f00c200ec116809080c30c8c00ec22d00de024c00e806100ee0edc1de8d4e80c301bc0498165053200a4074401d85f60c5400e879d047214fc299859d039a03dc030863c81230e4c2ba809102050276169863c812701bc11682770052004c14680350185024627c839d181901be17f82f7000a0564153806f012608e402d83c90122423401a8818812701bc0ac82a700fa024c139836b239a07ec02a8607224d024e03e815900de024c17982ff02e60cd40b582f702ae152412580de81270a9c17982f7000a0bfc8ed84f90c860dac1ed8ea703f60154144809e8123016c8f883c9008242341a385df067501be02f815905e60ae40b9833505fe01f417b809d23b613e483b811705fe0bcc34191db05ee0c040b9816b03da02440378092813b0bdc17f815900fa018417982b902e60cd42a4816b013a028c327824b00be1234054800281bf037c1dc838d0219037e7d98bc51fd102a60548fb31e9a3e241f480ed06ba26da054c3b9071a05f434f8cb91efe397c65d80a901da1f7c3f0846108be26e44b187ab07cd028e17f82f702e605ac04e805f014605dc125854881470bdc06f409d80be08e404e879d12e6037c0514159857205cc17b82ff02b2476c11c879d0ac105660ac807d02e60cd40ae82f705fe0d3402f85490496158c07281a51fad05760ac82b900fa0d3417b82ff09f241dc3218173066a037c093415982b2476c33141598c060f0a0abc34d03da07ea0a1c2f906ad029602a83db053e100c0d580a506ee))) (q (q (ReplayFast.packedGroup 6 0x2abc328819b160900ae00080e48053000404c4027865a0802011c0270096000c011812502462942013c0010d06000c0a28e4501da009c17d802923020dac3ce859d00b639b41d6862b079a01e44b5402980021a0c00181451c8a03b4013829f12ce012c0148315128e190c24d8e6a8053000402a82fb000605140258683224e06841f980010bde01ca013c001000605143418e4506b6009c736862b12d60b4c04e86070052397c01b8d25051a004c6b885ff010e38ca014c42721f5009e00086830006051401380dd03be0f5402240278b6e02bc3ce8e64802f02a45274011a3c60006040807d0052000400b806b054e0014013854302f2024404a84e1079600ac02480310022089c3a5402b802e0014013854302f201f401480910796001c02382a70066138c1f0800109c203c404a807508f202dc11380110c72075c0ee81df095e244c12f819d01e600ac0aa82d908b61b72015c0270a86000401491db002e0014153803302f201f404884e307c20f2c04a84e101e201d405b82270022001c31c84af218a193c0ef81d70b4e1864023802f091a09e424884f100a210a2013c017000a00a41538001006605ec06583e3012a106a000c001004e003c0158291006a0ca41eb4035805600a4000802700ca00cc4028011056900ae0008035004f00bc06a826b005e005c03e8001043e009c003804f01c1009e017807d043e009c03a80b9021602c401981a105d217bc0154027805e01f410f813901fa0554058811505060ba40178105002e035403e821f011200ec0cc4001800200bc06a826b005e000401380ef002e001401482a700d60354019807d008e013438e85430f1e05ec01e80c8809b01f40238001005e009c077804d0186005c16982f500ea02ec30c80d9011e022408285ef04ca02dc05f849103e206cc0d28fab1d6e081c06f873f03a61d8c059824c809b000401780d5002e01ac013805301c203bc01482d305ea01d422b80bb0c3200cc246807d01b20ee41c68da7009a19741e983e3008e022408285ef04ca02dc05f849104f207c40d984ef0b9e03a40d6873b0e7e43843b183a1049a16341ae91dc80a7001401482a70066001c1fa8246804f0004017801701aa009c01dc26b000d009e017800100d6009c014801701e200141538075006601f431c8401081a011c04b84e3233204e2000c017007600040ee80170c6600bc1078053014207e40fb80a68003077400b8633005e00a400091af01de087406081fd08fa0e34696403b81de46ba017c02f161100ce03e830f00ed00be014807d013500ae0688104802f0aec040807d00ee0024019802f07020e340a0801703ae3c4a00bc00908f601d4019802f071a0e040a081dd1da63fe401d86191e9e01f406c80171fe618b403783e9049200ac6db4017871a00240ee8ed30702077c05c8017011a380a01dc38d1e9e0e040a0800900fa003c0ef80650afa166400b80751fe63c4c05c821b0536070c0848e02805f0024019803b005e033a01dc02f001200cc01d802b01b23ed47a18daf009a016413a87a10f0a438403f80a508ae11ec1d0858d1fad01fe00781df046e166400b8fd7212e3c3202cc6190c4601947e8403b801200cc03e83e5137a3ed425b845708f63f5c0ef801703ae3c3414d8386806701f423c80768057002406d807d096e0ed413d804700662f141c68feb0056056c03a80b91c0500ce00480db00fa12dc1da827b1612011c019815b00ea02e46ff40339f6a0ee401d8fc880570e0415d83d503be005e7c5838d1f01002600684050056003415d8009002e053c0aa803303be016402d9193010901660068041027100ce6f88f8123220e3402d81328057002400b807d005200ac019841101de0ed425b827b008e016431e81df06da05543fc849080b301f401983b5005212dc077827b000a00ac20f847305f20024033805900fd02166ff8bc51c1d01fe014806700fa011c25b8085103602242344033805600a403e8009002e12dc187834b008e00cc033842300b301f401484b7077e0be403f836c806701f401484b7061e0d2c02383bf05f21394246803303be18fc2e3814f00b201fe71381c701a211a2019c07d005212dc187834b008e0efc17c84e5091a0db4019863f0b8e053c02cc08900fd00ce203861900fa00a425b830f0696011c0ee81d70c5a055406c8f011f0236847998eb500663e82015c07d00ee01f40048017061e00ac02c834b008d01660a0815503be3e2a015c30f00fa002400b83bf06960be4023814f02aa0164015820b164e04541748127011302fc3288278810b01f4187834b008e09fc31f82c080b30e3401dc1df1f010026004802f805e0c3c1a58b08805f017c0144009801203ac2ae803b23ca021402c810103be022480d802e811300ec2ae857501fe0e4a017c02f1da6380c7898db71fee3fac0448f4e805f0ee40174089811246ca017d0171b7e3c647748e0f1ebe00bc2c88706820300ec042805901d60c8c0f040eba12200ec004855d01fd012e0018354802f0d3400b40378c5603ac1a04017857604340058047002e476c01b8e7b1cc2044408081dd1c8e38a408980d9022e349c07781d71ae638d4025858f032d045e2b283eb04ea1e8c39e843a8227002c00b80371cc2044472391db1cf6016c66181df03ae349c72982c31c6a03ac1f5829b1359) (ReplayFast.packedGroup 6 0x6e0028015029a1e9c00f8115065a006c7728012803f00140a682e90229006e12b81db157d005e001800514b2128c00a8349029a061400b8e08802b005400f80070036103c32089ff0839007e002800700360be416681f28037001400a80f7069e190400f832d00362afc16e83f7058e0d9a00dc005002a007c19680f7069e19040a690670cea015c15b87a70566006c0bc80e303d21afc166809e803f371400f4015800a05341a9802300260d3c00a90670f4e097417182bf03a213dc19e85ee802b00141a9802300260de400a85ee8047008c00382fd17a2001c0a681cf005d008e002834f004617bc19682dd06c9008e0a18006803f17bc3908331059a022a009c0f50045001e002800706620b34001814d000a007c4c48c0321ba29340048f5e800f000c00280070022293c1749197231e1c9c526803914a200242f982d10cda00a2008c14d003d001e001814d006e296413282d7015219542f78ded03be383486e801e800b05340124003800e0044009802b000a00cc1368003008d00ae0258035001609dc00e802a8023001c0088003005900ce1c48032800300042aa4039800203ea01bc001008100d600080bc802300444f7400581560012016c005002204b2014c01103c500968868004803f004485a8004803b10ac0024013830e0012007c01114bd00361208004801308ec0024007830200160008005000e000c0238009094601a4012400980220004003800f059a00340028003008e00244b1896b00c2004c2e489650ca21adc3f8871103de257439385ef0422007414582fd12cd00760008007001e0b3400189a706bd004e0008007001e0b344b6400f85f6000400280070006011c007837100261c9c4ae82d1003a128c1748f94803b00044b2400f85f6001c0d08007001e1c9c009c001000e269c2f78003052d003e00682fd000e0024367803c801b0044000800501b900260008009000a001c00180fb008d002600382c700121dbc0088001000a001c001804706a6002433d89670936199450c82c712d6028411285eb016a00342168d630e4e14aa006c0010022001405a85eb044a024c6b140098002004400383530cca286416380050006011c00480a1044a17ac4b68001000a02d44b187bd1ac61fc4014871105a231244b24009803e001e000895f001e0bec008835b005a0004008896b000a258c1ad800b064225b425c87f70e261fc43b587eb0eda13c40048955067e001c4ad823f05aa194c20980630142090c0e580e712ba094476081a7001a047415181bf00720072003c00106b6255419f800512c6002c190896d0012158c003895d08a6259c0418034800f0044000896b000a258c25c87f70e26001c16785bf0542256427480a0800f0044000835b001625ac0028963016a00dc190800912da12e43fb87130076256c009856312ba04d42df854912b20e240f381490716001c0dd403b802200044b5800512c60d6c012800b006e0c844b684b90fee1c4c278833f218602d4209806304860dd41c5403785f600441ad802d80160baa012c00112a9004e000800506b602d419990c30026095c1708563007e0034884811f023a04ec2c4896704b20462007c001000a0d6c109400980021c7a002c02d000200ec4af83df05f600040d080050096259c024877b0142000400489d10896260a004c0110002126c335896b065610b4051872713490016008800112d609dc17e800521ba0024166802500220bf4171823d0e4e00040018211001d009617d82fd027a04fc23c847b08e203e40128001059a000c3bd80370422055c007403780220b8c1a7832d04ae0a94021851702a64574063400f8002000c4d385ef022a3832004c00100220bf400183ef001211ec08a82111c1e003c2cc8036807700ec02283df009300044b740458002257a01dc2fb0002011401d8049070a02f2024c0110002011401d899712d625e478e87ff0e2226a413b848d0016112486e80cc80771b3c001803d04da0014000826d04ee2c4417d801100020f6c14f8417073e2dfc23683a5239a30d4056803a808b0bec00880010d9e0a7c4b583db04ee011401e826d000a4374024841716fe019c23b847917aa33d4608866d0ec9012617d800107b60a7c38e800b01a60c141e58473087e07ec0948947015a0c4a022c00104ee002c05e402d80020d6c0168292807b0004036802280770a7c062403785c608ca01ac685021d00ce008836e80630bf41e0402f85fa44e200ec01d042d00460008011057200bc2aa8031066a0b4c1cb804b05d200d483c85c7153e2a0c0ca8a988063000400e8292805f00cc00e803b00620ae42f780370066004400e8115152a0fe40238a9f153208bc0178a82806300dc0088031152a0ba419a403b872e443201bc033003a443a01ac05f057500ce000801112ba00c6000801d072e0a4a008c00100220b4c19a82b9038e00741748115094a004416983350572071c17480d101da3dba017c10701da37a2008c02f0022063417d802f059e0ae400e804706b20c9c24689f30cda27a40c889f080230bec000802f059e0ae400e8011008e254c1ac8327091a27cc336819112950046000801d0062000401782b90022060c4c14011805e0b3c14a80bf094600440c8402f8002257c00e803313c606040178a588067000400e8031864e084a017c2b90302)) (q (ReplayFast.packedGroup 2 0x1c000807b029a02e48cc8030800b000c003800105fa01c40028015029a005c008832d004e0dec174828f06220c2412d9089036607740e8802106ce040c0068009223208a4572400180062964003807100f6035c00280150692000400d8013149e00645304013865a009c1bd82e906220c2400982c700b9) (ReplayFast.packedGroup 0 0x1800f003a000400189d9001609dc52b4001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29439 : (runProg 6 (evenMask 217) (s29439,get4 s29439 0) p29439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h64 h68 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,Z7824,(R u1 Z3 1)⟩,⟨Z1117,(R Z4932 u79 79),Z1117,Z1117⟩,⟨(R Z1973 u104 104),(R Z6246 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2820,Z7259,Z2820,Z2820⟩⟩,⟨⟨(R u84 (R u68 Z186 68) 84),(R (R Z4150 u14 14) u78 78),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1348,(R (R Z5110 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2236,(R Z6480 u88 88),Z2236,Z2236⟩,⟨(R Z3047 u124 124),Z7491,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4531,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),(R Z5259 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z6680,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3314,(R Z7587 u64 64),Z3314,Z3314⟩⟩,⟨⟨(R u16 Z782 16),(R Z4780 u79 79),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z7089,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3613,(R Z7696 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R Z7848 u64 64),(R u65 Z31 65)⟩,⟨Z1169,Z4993,Z1169,Z1169⟩,⟨(R u40 Z2041 40),Z6350,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2847,Z7313,Z2847,Z2847⟩⟩,⟨⟨Z276,(R (R Z4176 u14 14) u78 78),Z276,Z276⟩,⟨Z1380,(R (R Z5137 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2257,(R Z6532 u64 64),Z2257,Z2257⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7510 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z518,(R Z4659 u106 106),Z518,Z518⟩,⟨(R u29 Z1501 29),Z5459,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6918,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3385,Z7630,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4828,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1791 u39 39),Z6062,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),(R Z7127 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3689,(R Z7726 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1217,Z5028,Z1217,Z1217⟩,⟨(R u109 Z2122 109),Z6390,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R Z7339 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z317,(R Z4247 u79 79),Z317,Z317⟩,⟨Z1409,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R Z6568 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3195,Z7528,Z3195,Z3195⟩⟩,⟨⟨(R Z559 u79 79),Z4737,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1557 29),Z5541,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z6976 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,(R Z7650 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R Z957 u20 20),Z4858,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1832,Z6118,Z1832,Z1832⟩,⟨(R u113 Z2713 113),Z7165,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3756,(R Z7753 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4122 u14 14) u78 78) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2207,Z6434,Z2207,Z2207⟩,⟨(R Z2997 u106 106),(R Z7361 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u16 Z361 16),Z4370,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1442,(R (R Z5186 u14 14) u78 78),Z1442,Z1442⟩,⟨(R u109 Z2326 109),Z6640,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,Z7552,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4758 u14 14) u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1639,Z5667,Z1639,Z1639⟩,⟨(R u49 Z2530 49),Z7029,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3546,(R Z7678 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z4909 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6160,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2779,(R Z7227 u88 88),Z2779,Z2779⟩,⟨Z3859,Z7780,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R Z7831 u64 64),(R u65 Z19 65)⟩,⟨Z1141,Z4956,Z1141,Z1141⟩,⟨(R u103 Z2015 103),Z6256,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),Z7275,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4155 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1354,(R (R Z5118 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2240,(R Z6488 u88 88),Z2240,Z2240⟩,⟨Z3051,Z7497,Z3051,Z3051⟩⟩,⟨⟨(R Z481 u14 14),Z4567,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u93 Z1489 93),(R Z5272 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6684,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3318,Z7592,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z786 16),Z4801,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1735,(R Z5848 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z7094 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3632,Z7703,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4013,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),Z5002,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2045 40),Z6360,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u40 Z2856 40),(R Z7319 u64 64),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z286,(R (R Z4186 u14 14) u78 78),Z286,Z286⟩,⟨Z1384,(R (R Z5142 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u60 Z2262 60),Z6544,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7515,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z529,Z4679,Z529,Z529⟩,⟨(R u29 Z1507 29),Z5469,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6947 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3417,(R Z7637 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z900,Z4838,Z900,Z900⟩,⟨(R u103 Z1808 103),Z6078,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2636 60),Z7132,(R u60 Z2636 60),(R u60 Z2636 60)⟩,⟨Z3707,Z7734,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4052 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1224 u20 20),Z5042,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2151,(R Z6402 u88 88),Z2151,Z2151⟩,⟨(R u113 Z2934 113),Z7343,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z329,Z4318,Z329,Z329⟩,⟨Z1413,(R (R Z5163 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,Z7533,Z3207,Z3207⟩⟩,⟨⟨(R Z563 u79 79),Z4742,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1567 29),Z5550,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6982,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,(R Z7655 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z967 84),Z4871,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u68 Z1848 68),Z6130,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2748,Z7182,Z2748,Z2748⟩,⟨Z3794,(R Z7758 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4132 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1311,(R (R Z5090 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2212,(R Z6450 u88 88),Z2212,Z2212⟩,⟨(R u60 Z3004 60),Z7377,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4414,(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨(R u84 Z1450 84),(R Z5211 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2331 45),(R Z6652 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3293,(R Z7556 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4763 u14 14) u78 78),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R Z1655 u80 80),(R Z5689 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z7054,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,(R Z7683 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4914 u14 14) u78 78) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1936 40),Z6178,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2783,(R Z7235 u88 88),Z2783,Z2783⟩,⟨Z3868,Z7785,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u79 79),Z7835,(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),Z4967,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2022 103),Z6270,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z7284,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4164 u14 14) u78 78) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,(R (R Z5125 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2246,Z6496,Z2246,Z2246⟩,⟨(R u60 Z3060 60),(R Z7501 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4595 u106 106),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1493 93),(R Z5298 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R Z6700 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,Z7600,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z796 16),Z4808,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1760 u106 106),Z6046,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2591 49),(R Z7115 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,Z7715,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1203,Z5015,Z1203,Z1203⟩,⟨(R u40 Z2049 40),Z6368,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2871,Z7328,Z2871,Z2871⟩⟩,⟨⟨(R Z295 u78 78),(R Z4202 u79 79),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1395,(R (R Z5147 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2286,Z6552,Z2286,Z2286⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7519,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z536,Z4715,Z536,Z536⟩,⟨(R u93 Z1530 93),(R Z5490 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6952,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,(R Z7641 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z907 u20 20),Z4847,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u40 Z1819 40),Z6086,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u84 Z2664 84),Z7138,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3716,Z7738,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5061 u14 14) u78 78) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2160,Z6412,Z2160,Z2160⟩,⟨(R u60 Z2958 60),Z7351,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u103 Z336 103),Z4334,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u60 Z1423 60),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2318 109),Z6592,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3232 u64 64),Z7537,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z568,Z4747,Z568,Z568⟩,⟨(R u93 Z1581 93),Z5606,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6994,Z2522,Z2522⟩,⟨Z3506,(R Z7667 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z4887 u106 106),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u68 Z1859 68),Z6142,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2754,Z7205,Z2754,Z2754⟩,⟨Z3811,(R Z7765 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4138 u14 14) u78 78),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1323,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1323,Z1323⟩,⟨Z2219,(R Z6458 u88 88),Z2219,Z2219⟩,⟨Z3018,Z7390,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4450,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1462 u124 124),(R Z5234 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2337 45),Z6660,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3300,(R Z7567 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u68 Z606 68),(R Z4769 u79 79),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5718 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z7066,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,(R (R Z7687 u64 64) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z1095,(R (R Z4919 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1949,Z6192,Z1949,Z1949⟩,⟨Z2787,(R Z7247 u64 64),Z2787,Z2787⟩,⟨Z3876,(R Z7790 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R Z7842 u64 64),(R u65 Z27 65)⟩,⟨Z1154,Z4981,Z1154,Z1154⟩,⟨(R (R u103 Z2026 103) u104 104),Z6284,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2840,(R Z7308 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z263,(R (R Z4171 u14 14) u78 78),Z263,Z263⟩,⟨Z1368,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1368,Z1368⟩,⟨Z2251,Z6516,Z2251,Z2251⟩,⟨(R u60 Z3067 60),(R Z7506 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4615,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1497 93),Z5434,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6887,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3373,(R Z7622 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4816,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R Z6054 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7121,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,Z7721,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4034,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1210,Z5020,Z1210,Z1210⟩,⟨(R u40 (R Z2054 u39 39) 40),Z6382,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7333 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4227 u79 79) u106 106),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1404,(R (R Z5152 u14 14) u78 78),Z1404,Z1404⟩,⟨(R Z2293 u124 124),Z6561,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3180 u64 64),Z7524,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z547,Z4731,Z547,Z547⟩,⟨Z1553,Z5527,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R Z6971 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3472,(R Z7646 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R u84 Z924 84),(R Z4852 u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u40 Z1824 40),Z6106,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2675 u124 124),Z7152,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3733,Z7749,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4104,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5066 u14 14) u78 78) u79 79) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z6426,Z2197,Z2197⟩,⟨(R (R Z2993 u106 106) u124 124),Z7356,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z353,Z4356,Z353,Z353⟩,⟨(R u60 Z1432 60),(R (R Z5179 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z7548,Z3237,Z3237⟩⟩,⟨⟨Z575,(R (R Z4754 u14 14) u78 78),Z575,Z575⟩,⟨(R u93 Z1594 93),(R Z5637 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z7002,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3536,(R Z7673 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R (R Z4904 u14 14) u78 78) u79 79),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1871,Z6150,Z1871,Z1871⟩,⟨Z2773,Z7210,Z2773,Z2773⟩,⟨Z3825,Z7776,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R Z4144 u14 14) u78 78),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1335,(R (R Z5100 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2224,(R Z6470 u88 88),Z2224,Z2224⟩,⟨Z3042,Z7395,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z434 65),Z4494,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R Z5247 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6670 u64 64),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3310,(R (R Z7577 u64 64) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4773 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5769 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z7084,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,Z7692,Z3589,Z3589⟩⟩,⟨⟨Z1108,(R Z4926 u79 79),Z1108,Z1108⟩,⟨Z1969,Z6224,Z1969,Z1969⟩,⟨(R Z2810 u39 39),Z7252,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3880,(R Z7796 u64 64),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z7825,(R u1 Z4 1)⟩,⟨Z1119,(R Z4935 u79 79),Z1119,Z1119⟩,⟨(R Z1974 u104 104),(R Z6248 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2821 103),(R Z7264 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z4151 u14 14) u78 78),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1349,(R (R Z5115 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2237,(R Z6482 u88 88),Z2237,Z2237⟩,⟨(R Z3048 u124 124),Z7492,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z455,Z4554,Z455,Z455⟩,⟨(R u93 Z1486 93),(R Z5266 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z6681,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3315 u124 124),Z7588,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4782 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1723,(R Z5798 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z7091,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3615,Z7698,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,Z7849,(R u65 Z32 65)⟩,⟨Z1172,Z4996,Z1172,Z1172⟩,⟨(R u40 Z2042 40),Z6352,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2850 40),Z7314,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z277,(R (R Z4182 u14 14) u78 78),Z277,Z277⟩,⟨Z1381,(R (R Z5138 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u60 Z2258 60),Z6534,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7511 u64 64) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z519,(R Z4666 u106 106),Z519,Z519⟩,⟨(R u29 Z1502 29),Z5460,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2484 u80 80),Z6922,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3386,(R Z7631 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4829,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1796 103),Z6064,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),Z7128,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3690,Z7730,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1221,(R Z5036 u106 106),Z1221,Z1221⟩,⟨(R u109 Z2128 109),Z6392,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),(R Z7340 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4251 u79 79),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1410,(R (R Z5159 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u45 Z2306 45),Z6574,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3198,Z7529,Z3198,Z3198⟩⟩,⟨⟨(R Z560 u79 79),Z4739,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1564 29),Z5545,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z6977 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,(R (R Z7651 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z958 u20 20),Z4862,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u40 Z1835 40),Z6120,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2719 113),(R Z7169 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3763,Z7754,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4123 u14 14) u78 78) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R (R (R Z5072 u14 14) u78 78) u79 79),Z1304,Z1304⟩,⟨Z2209,Z6440,Z2209,Z2209⟩,⟨(R (R Z2998 u106 106) u124 124),Z7364,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4374,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨(R u84 Z1444 84),(R (R Z5188 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2328 109),Z6644,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z7553,Z3260,Z3260⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4759 u14 14) u78 78),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1645,Z5668,Z1645,Z1645⟩,⟨(R u49 Z2531 49),(R Z7030 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3547,(R Z7680 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z1042,(R (R Z4910 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6164,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2780,(R Z7228 u88 88),Z2780,Z2780⟩,⟨Z3860,(R Z7781 u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u14 14) u78 78),(R Z7832 u64 64),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),Z4957,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2016 103),Z6260,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,Z7279,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4156 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1355,Z1355⟩,⟨Z2241,(R (R Z6490 u64 64) u88 88),Z2241,Z2241⟩,⟨(R u60 Z3054 60),Z7498,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z483,Z4575,Z483,Z483⟩,⟨(R u93 Z1490 93),(R Z5273 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6688 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3321,Z7594,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z787 16),Z4802,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1736,Z6030,Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R Z7095 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3633,(R Z7704 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4014,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),Z5010,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2046 40),Z6362,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 Z2859 40),(R Z7320 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z289,(R (R Z4187 u14 14) u78 78),Z289,Z289⟩,⟨Z1385,(R (R Z5143 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2273,Z6546,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7516,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z531,Z4687,Z531,Z531⟩,⟨(R u29 Z1509 29),(R Z5474 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6948,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3424,(R Z7638 u88 88),Z3424,Z3424⟩⟩,⟨⟨Z901,Z4839,Z901,Z901⟩,⟨(R u103 Z1809 103),Z6080,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2645 60),Z7133,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3708,Z7735,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4056 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1226 u20 20),(R (R (R Z5058 u14 14) u78 78) u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2156,(R Z6404 u88 88),Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z7344,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4322,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1416,(R (R Z5164 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z6582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,Z7534,Z3208,Z3208⟩⟩,⟨⟨(R Z564 u79 79),(R Z4744 u106 106),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1568 29),(R Z5568 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z6987,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,(R Z7657 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z969 84),Z4872,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1852,Z6132,Z1852,Z1852⟩,⟨Z2749,Z7202,Z2749,Z2749⟩,⟨Z3795,Z7760,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R (R Z4134 u14 14) u78 78),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1316,(R (R Z5091 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2214,(R Z6452 u88 88),Z2214,Z2214⟩,⟨(R u60 Z3005 60),Z7381,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u40 Z369 40),Z4418,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1451,(R Z5213 u79 79),Z1451,Z1451⟩,⟨(R u45 Z2332 45),Z6654,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3294,Z7558,Z3294,Z3294⟩⟩,⟨⟨(R u68 Z600 68),(R (R Z4764 u14 14) u78 78),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5693,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z7055,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,(R (R Z7684 u64 64) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4915 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1937 40),Z6180,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2784,Z7243,Z2784,Z2784⟩,⟨Z3873,(R Z7786 u64 64),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u79 79),(R Z7836 u64 64),(R u65 Z24 65)⟩,⟨Z1146,Z4968,Z1146,Z1146⟩,⟨(R u103 Z2023 103),Z6272,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2832 103),Z7285,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4167 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,(R (R Z5126 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u60 Z2248 60),Z6500,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3061 60),(R Z7502 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4596 u106 106),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u93 Z1494 93),Z5421,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6704,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3339,(R Z7604 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z797 16),Z4809,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1761,Z6048,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R Z7116 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3642,Z7716,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1204,Z5016,Z1204,Z1204⟩,⟨(R u40 Z2050 40),Z6376,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2877,Z7330,Z2877,Z2877⟩⟩,⟨⟨Z296,(R Z4213 u79 79),Z296,Z296⟩,⟨Z1396,(R (R Z5148 u14 14) u78 78),Z1396,Z1396⟩,⟨(R (R Z2289 u106 106) u124 124),Z6554,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7520,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z537,Z4716,Z537,Z537⟩,⟨(R u93 Z1531 93),Z5521,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6953,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R (R Z7642 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z920 84),Z4848,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1820,Z6088,Z1820,Z1820⟩,⟨(R u84 Z2667 84),Z7139,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3718,Z7739,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1260 29),(R (R (R Z5062 u14 14) u78 78) u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2161,Z6416,Z2161,Z2161⟩,⟨(R u60 Z2959 60),(R Z7352 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4336,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1425,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z6596,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3233 u64 64),(R Z7538 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z569,Z4749,Z569,Z569⟩,⟨(R u93 Z1583 93),(R Z5610 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6996,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3527,(R Z7668 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z4889,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u68 Z1860 68),Z6144,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2757,Z7206,Z2757,Z2757⟩,⟨Z3818,Z7766,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z4139 u14 14) u78 78),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1327,(R (R Z5096 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2220,(R Z6460 u88 88),Z2220,Z2220⟩,⟨Z3037,(R Z7391 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z406,Z4454,Z406,Z406⟩,⟨(R u29 Z1468 29),(R Z5236 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z6664,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3304,(R Z7568 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u68 Z611 68),(R Z4770 u79 79),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5734 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7067 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3578,Z7688,Z3578,Z3578⟩⟩,⟨⟨Z1098,(R (R Z4920 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1956,Z6196,Z1956,Z1956⟩,⟨Z2796,Z7248,Z2796,Z2796⟩,⟨Z3877,(R Z7793 u64 64),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3994,Z7844,(R u65 Z28 65)⟩,⟨Z1155,Z4987,Z1155,Z1155⟩,⟨(R (R u103 Z2027 103) u104 104),Z6288,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u40 Z2843 40),Z7309,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4172 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1369,(R (R Z5132 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u60 Z2252 60),Z6520,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3068 60),(R Z7507 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4616,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1498 93),(R Z5436 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2467,(R Z6889 u88 88),Z2467,Z2467⟩,⟨Z3375,Z7624,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4820,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1786 u39 39),(R Z6056 u88 88),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),Z7122,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3649,(R Z7722 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4036,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1211,(R Z5022 u106 106),Z1211,Z1211⟩,⟨(R u40 (R Z2055 u39 39) 40),Z6384,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7334 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z300,(R Z4231 u79 79),Z300,Z300⟩,⟨Z1406,(R (R Z5153 u14 14) u78 78),Z1406,Z1406⟩,⟨(R (R Z2294 u106 106) u124 124),Z6563,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3181 u64 64),Z7525,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z548,(R (R Z4733 u14 14) u78 78),Z548,Z548⟩,⟨(R u29 Z1554 29),Z5531,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z6972 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R Z7647 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z926,Z4854,Z926,Z926⟩,⟨Z1826,Z6108,Z1826,Z1826⟩,⟨Z2681,Z7155,Z2681,Z2681⟩,⟨Z3735,Z7750,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4108,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1287 93),(R (R (R Z5067 u14 14) u78 78) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨(R Z2994 u124 124),Z7357,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z355 16),Z4362,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1434 u20 20),(R (R Z5182 u14 14) u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2323 109),Z6630,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,Z7549,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4755 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1606,Z5645,Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z7004,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3538,(R Z7674 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4906 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6152,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2774,Z7212,Z2774,Z2774⟩,⟨Z3830,Z7777,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z4146 u14 14) u78 78),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1337,(R (R Z5101 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2225,(R Z6472 u88 88),Z2225,Z2225⟩,⟨Z3044,(R Z7397 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z441 65),Z4506,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),(R Z5248 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,(R Z6672 u64 64),Z2382,Z2382⟩,⟨(R Z3311 u124 124),Z7578,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4774 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5774,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z7085,Z2574,Z2574⟩,⟨Z3591,Z7693,Z3591,Z3591⟩⟩,⟨⟨Z1109,(R Z4927 u79 79),Z1109,Z1109⟩,⟨Z1970,Z6238,Z1970,Z1970⟩,⟨(R Z2812 u39 39),Z7254,(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3881,Z7818,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,Z7828,(R u1 Z9 1)⟩,⟨Z1131,Z4953,Z1131,Z1131⟩,⟨Z1975,Z6252,Z1975,Z1975⟩,⟨Z2822,Z7272,Z2822,Z2822⟩⟩,⟨⟨(R u68 Z189 68),(R (R Z4152 u14 14) u78 78),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1350,(R (R Z5116 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2238,(R Z6484 u88 88),Z2238,Z2238⟩,⟨(R Z3049 u124 124),Z7494,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨(R u93 Z1487 93),(R Z5267 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6682,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3316 u124 124),Z7590,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4783 u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1725,Z5809,Z1725,Z1725⟩,⟨(R u49 Z2579 49),Z7092,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3619,Z7699,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4008,(R Z7851 u64 64),(R u65 Z34 65)⟩,⟨Z1193,Z4997,Z1193,Z1193⟩,⟨(R u40 Z2043 40),(R Z6354 u88 88),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u40 Z2852 40),Z7316,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z283,(R (R Z4183 u14 14) u78 78),Z283,Z283⟩,⟨Z1382,(R (R Z5139 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u60 Z2259 60),Z6536,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7512,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z522,(R Z4667 u106 106),Z522,Z522⟩,⟨(R u29 Z1504 29),Z5464,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6930,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3390,(R Z7633 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4831 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1798 103),Z6066,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),Z7130,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3691,(R Z7731 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4050 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1222 u20 20),(R Z5037 u106 106),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2133 u106 106),Z6396,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2928 113),(R Z7341 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4314,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1411,(R (R Z5160 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u45 Z2312 45),Z6576,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3199,(R Z7530 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z561 u79 79),Z4740,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1565 29),Z5547,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z6979 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,(R Z7653 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z959 u20 20),Z4863,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1846,(R Z6122 u88 88),Z1846,Z1846⟩,⟨Z2731,Z7174,Z2731,Z2731⟩,⟨Z3773,Z7756,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4124 u14 14) u78 78) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,(R (R Z5088 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2210,Z6444,Z2210,Z2210⟩,⟨Z2999,Z7368,Z2999,Z2999⟩⟩,⟨⟨(R u40 Z363 40),Z4402,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1445,(R Z5208 u79 79),Z1445,Z1445⟩,⟨Z2329,Z6648,Z2329,Z2329⟩,⟨Z3261,Z7554,Z3261,Z3261⟩⟩,⟨⟨(R u68 Z593 68),(R (R (R Z4761 u14 14) u78 78) u106 106),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5671,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z7039,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3550,(R (R Z7681 u64 64) u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4911 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z6166 u64 64),Z1924,Z1924⟩,⟨Z2781,(R Z7231 u88 88),Z2781,Z2781⟩,⟨Z3861,Z7782,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3979 u14 14) u78 78),Z7833,(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),Z4964,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2019 103),Z6266,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),Z7280,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4162 u14 14) u78 78) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R (R Z5122 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2242,(R (R Z6492 u64 64) u88 88),Z2242,Z2242⟩,⟨(R u60 Z3055 60),Z7499,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z488,Z4583,Z488,Z488⟩,⟨(R u93 Z1491 93),(R (R Z5294 u79 79) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6692,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,(R Z7596 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z794 16),Z4803,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1737,Z6034,Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z7097,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3635,Z7712,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1198 u88 88),Z5011,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2047 40),Z6364,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2867,Z7322,Z2867,Z2867⟩⟩,⟨⟨Z292,(R (R Z4188 u14 14) u78 78),Z292,Z292⟩,⟨Z1389,(R (R Z5144 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2275,Z6548,Z2275,Z2275⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7517,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z533,Z4691,Z533,Z533⟩,⟨(R u93 Z1527 93),Z5477,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),Z6949,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3427,(R Z7639 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R Z905 u20 20),Z4840,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1815,Z6082,Z1815,Z1815⟩,⟨(R Z2651 u20 20),Z7134,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3710,Z7736,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1227 u20 20),(R (R (R Z5059 u14 14) u78 78) u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2157,Z6408,Z2157,Z2157⟩,⟨Z2942,Z7346,Z2942,Z2942⟩⟩,⟨⟨Z332,Z4330,Z332,Z332⟩,⟨(R u60 Z1417 60),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2316 109),Z6584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,Z7535,Z3209,Z3209⟩⟩,⟨⟨Z565,Z4745,Z565,Z565⟩,⟨(R u29 Z1569 29),Z5593,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),(R Z6991 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,(R Z7658 u88 88),Z3503,Z3503⟩⟩,⟨⟨Z979,Z4874,Z979,Z979⟩,⟨(R u68 Z1853 68),Z6134,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2750,(R Z7203 u88 88),Z2750,Z2750⟩,⟨Z3799,Z7761,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4135 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1321,(R (R Z5092 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2217,(R Z6454 u88 88),Z2217,Z2217⟩,⟨(R u60 Z3006 60),Z7386,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4422,(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨(R u84 Z1453 84),(R Z5224 u79 79),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2334 45),Z6656,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3298,Z7559,Z3298,Z3298⟩⟩,⟨⟨Z601,(R (R Z4766 u14 14) u78 78),Z601,Z601⟩,⟨(R (R Z1657 u80 80) u88 88),Z5707,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z7056 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,(R Z7685 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4916 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1940 40),Z6184,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2785,Z7245,Z2785,Z2785⟩,⟨Z3874,Z7788,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,Z7840,(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),Z4974,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6276,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7291 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z244,(R (R Z4168 u14 14) u78 78),Z244,Z244⟩,⟨Z1360,(R (R Z5127 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2249,Z6508,Z2249,Z2249⟩,⟨(R u60 Z3062 60),(R Z7503 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4599,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u93 Z1495 93),Z5427,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z6708 u64 64),Z2435,Z2435⟩,⟨Z3341,Z7612,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4811,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R Z1762 u106 106),Z6050,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2603 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3644,(R Z7717 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4030,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1205,Z5017,Z1205,Z1205⟩,⟨(R u40 (R Z2051 u39 39) 40),Z6378,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨(R Z2887 u104 104),(R Z7331 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4219 u79 79),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1401,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1401,Z1401⟩,⟨(R (R Z2291 u106 106) u124 124),Z6556,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3158,(R Z7521 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z541,Z4718,Z541,Z541⟩,⟨(R u93 Z1533 93),Z5522,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6956,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R Z7643 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z921 84),Z4849,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,Z6092,Z1821,Z1821⟩,⟨(R u84 Z2670 84),Z7140,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3719,(R Z7740 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4088,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1278,(R (R (R Z5063 u14 14) u78 78) u79 79),Z1278,Z1278⟩,⟨Z2162,Z6422,Z2162,Z2162⟩,⟨(R u60 Z2962 60),Z7353,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4350,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u60 Z1426 60),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),(R Z6598 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),Z7546,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R Z4751 u14 14) u78 78) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1590 93),(R Z5618 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6998,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,(R Z7670 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z1024 84),Z4894,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u68 Z1864 68),Z6146,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2764,Z7208,Z2764,Z2764⟩,⟨Z3821,(R Z7767 u64 64),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R Z4142 u14 14) u78 78),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1329,(R (R Z5097 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2222,(R Z6466 u88 88),Z2222,Z2222⟩,⟨Z3038,Z7393,Z3038,Z3038⟩⟩,⟨⟨(R u1 Z408 1),Z4462,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),(R (R Z5240 u79 79) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z6666,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3305,(R Z7575 u88 88),Z3305,Z3305⟩⟩,⟨⟨(R Z614 u80 80),(R Z4771 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z7082,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3582,Z7690,Z3582,Z3582⟩⟩,⟨⟨Z1101,(R Z4923 u79 79),Z1101,Z1101⟩,⟨Z1960,Z6200,Z1960,Z1960⟩,⟨Z2802,Z7250,Z2802,Z2802⟩,⟨Z3878,Z7794,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3996,Z7846,(R u65 Z29 65)⟩,⟨Z1158,Z4989,Z1158,Z1158⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6291 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2844,Z7310,Z2844,Z2844⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4174 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1370,(R (R Z5133 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u60 Z2254 60),Z6524,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3072 60),(R Z7508 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z512,Z4619,Z512,Z512⟩,⟨(R u93 Z1499 93),Z5445,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2473,Z6907,Z2473,Z2473⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4822,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1788 u39 39),Z6058,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),Z7123,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,Z7724,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1215,Z5023,Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z6386,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7336 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z308,(R Z4239 u79 79),Z308,Z308⟩,⟨Z1407,(R (R Z5155 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6564,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3182 u64 64),Z7526,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z554,(R Z4734 u79 79),Z554,Z554⟩,⟨(R u29 Z1555 29),Z5532,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z6973 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R Z7648 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z934,Z4855,Z934,Z934⟩,⟨(R u40 Z1829 40),Z6114,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2682 49),Z7160,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3737,Z7751,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5068 u14 14) u78 78) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6430,Z2199,Z2199⟩,⟨(R (R Z2995 u106 106) u124 124),Z7359,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z356,Z4364,Z356,Z356⟩,⟨Z1440,(R (R Z5183 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6632,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3245,Z7550,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4756 u14 14) u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u16 Z1623 16),Z5661,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2528 49),Z7016,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3540,(R Z7676 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R Z4907 u14 14) u78 78),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u109 Z1905 109),Z6154,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2775,Z7217,Z2775,Z2775⟩,⟨Z3854,Z7778,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R (R Z4147 u14 14) u78 78),(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1341,(R (R Z5104 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2229,(R Z6474 u88 88),Z2229,Z2229⟩,⟨Z3045,(R Z7489 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z446 65),Z4510,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R Z5253 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),Z6674,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3312 u124 124),Z7581,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4775 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5779,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z7086,Z2575,Z2575⟩,⟨Z3593,Z7694,Z3593,Z3593⟩⟩,⟨⟨Z1111,(R Z4928 u79 79),Z1111,Z1111⟩,⟨(R Z1971 u104 104),Z6242,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2816 103),Z7255,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3882,Z7820,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3974,Z7830,(R u1 Z18 1)⟩,⟨Z1140,Z4955,Z1140,Z1140⟩,⟨(R Z1976 u104 104),Z6254,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2823 103),Z7273,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z194,(R (R Z4154 u14 14) u78 78),Z194,Z194⟩,⟨Z1353,(R (R Z5117 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2239,(R Z6486 u88 88),Z2239,Z2239⟩,⟨(R Z3050 u124 124),Z7495,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z475,(R Z4563 u106 106),Z475,Z475⟩,⟨(R u93 Z1488 93),(R Z5271 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z6683,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3317,Z7591,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z785 16),Z4799,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1733,(R Z5845 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2586 49),Z7093,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3620,Z7700,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z4012,(R Z7852 u64 64),Z35⟩,⟨(R Z1195 u88 88),Z5001,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2044 40),(R Z6356 u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2853,Z7318,Z2853,Z2853⟩⟩,⟨⟨Z285,(R (R Z4184 u14 14) u78 78),Z285,Z285⟩,⟨Z1383,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1383,Z1383⟩,⟨(R u60 Z2261 60),Z6542,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7513,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z528,(R Z4671 u106 106),Z528,Z528⟩,⟨(R u29 Z1505 29),Z5467,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6931 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3413,(R Z7636 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z883,Z4836,Z883,Z883⟩,⟨Z1799,Z6068,Z1799,Z1799⟩,⟨Z2628,Z7131,Z2628,Z2628⟩,⟨Z3694,(R Z7732 u64 64),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4051 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1223 u20 20),(R Z5040 u106 106),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2150,(R Z6400 u64 64),Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4316,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1412,(R (R Z5161 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,Z7532,Z3206,Z3206⟩⟩,⟨⟨Z562,Z4741,Z562,Z562⟩,⟨(R u29 Z1566 29),Z5549,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,(R Z7654 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z960 u20 20),Z4864,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1847,Z6128,Z1847,Z1847⟩,⟨Z2734,(R Z7176 u88 88),Z2734,Z2734⟩,⟨Z3793,Z7757,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4130 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1309,(R (R Z5089 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2211,(R Z6448 u64 64),Z2211,Z2211⟩,⟨(R u60 Z3000 60),(R Z7369 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u16 Z367 16),Z4406,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u84 Z1447 84),(R Z5209 u79 79),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2330 45),(R Z6651 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z7555,Z3263,Z3263⟩⟩,⟨⟨Z594,(R (R Z4762 u14 14) u78 78),Z594,Z594⟩,⟨(R Z1654 u88 88),(R Z5688 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z7047,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3555,(R Z7682 u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4912 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1925 40),(R Z6168 u64 64),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2782,(R Z7232 u88 88),Z2782,Z2782⟩,⟨Z3866,Z7784,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3980 u14 14) u78 78),Z7834,(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),Z4966,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2021 103),Z6268,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R Z7282 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,(R (R Z5123 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u60 Z2245 60),Z6494,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3056 60),(R Z7500 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z499,Z4587,Z499,Z499⟩,⟨(R u93 Z1492 93),(R (R Z5296 u79 79) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6696,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3328,Z7598,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z795 16),Z4804,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1759 u106 106),Z6040,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2590 49),(R Z7106 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3639,Z7713,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4022 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1199 u88 88),(R Z5014 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2048 40),Z6366,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2868,Z7325,Z2868,Z2868⟩⟩,⟨⟨(R Z294 u78 78),(R Z4198 u79 79),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1392,(R (R Z5146 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2277,Z6550,Z2277,Z2277⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7518,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z534,Z4714,Z534,Z534⟩,⟨(R u93 Z1528 93),Z5480,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),Z6950,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,(R Z7640 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z906 u20 20),(R Z4842 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1818,Z6084,Z1818,Z1818⟩,⟨(R u84 Z2661 84),(R Z7136 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3713,Z7737,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,(R (R (R Z5060 u14 14) u78 78) u79 79),Z1254,Z1254⟩,⟨Z2159,Z6410,Z2159,Z2159⟩,⟨Z2946,Z7348,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z333 103),Z4332,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u60 Z1420 60),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z7536,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z566 16),Z4746,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1580 93),(R Z5601 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6992,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,(R (R Z7659 u64 64) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z988,(R Z4883 u106 106),Z988,Z988⟩,⟨(R u68 Z1854 68),Z6136,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2751,Z7204,Z2751,Z2751⟩,⟨Z3800,(R Z7762 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4136 u14 14) u78 78),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1322,(R (R Z5093 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2218,(R Z6456 u88 88),Z2218,Z2218⟩,⟨(R u60 Z3009 60),(R Z7387 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4442 u106 106),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u84 Z1456 84),(R Z5230 u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2335 45),Z6658,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3299,(R Z7565 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4767 u14 14) u78 78),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5711,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z7064,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3574,(R (R Z7686 u64 64) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z1091,(R (R Z4917 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1943,(R Z6186 u88 88),Z1943,Z1943⟩,⟨Z2786,Z7246,Z2786,Z2786⟩,⟨Z3875,Z7789,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R Z7841 u64 64),(R u65 Z26 65)⟩,⟨Z1148,Z4977,Z1148,Z1148⟩,⟨(R (R u103 Z2025 103) u104 104),Z6280,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2835,Z7307,Z2835,Z2835⟩⟩,⟨⟨Z247,(R (R Z4170 u14 14) u78 78),Z247,Z247⟩,⟨Z1363,(R (R Z5128 u14 14) u78 78),Z1363,Z1363⟩,⟨(R u60 Z2250 60),Z6512,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3066 60),(R Z7505 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4608,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1496 93),Z5432,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2448 16),(R Z6712 u64 64),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3372,Z7616,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z802 16),Z4815,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R Z1763 u106 106),Z6052,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2604 113),Z7118,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3645,Z7720,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4032,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1209,Z5019,Z1209,Z1209⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6380,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R Z2888 u88 88),(R Z7332 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4220 u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1402,(R (R Z5151 u14 14) u78 78),Z1402,Z1402⟩,⟨(R (R Z2292 u106 106) u124 124),Z6560,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3179 u64 64),Z7522,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z542,Z4719,Z542,Z542⟩,⟨(R u93 Z1535 93),Z5526,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z6957,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3469,(R Z7645 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u84 Z922 84),Z4850,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u40 Z1823 40),(R Z6098 u64 64),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u84 Z2673 84),(R Z7144 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3722,Z7748,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4095 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1281 93),(R (R (R Z5064 u14 14) u78 78) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z6424,Z2189,Z2189⟩,⟨Z2965,Z7355,Z2965,Z2965⟩⟩,⟨⟨(R Z347 u79 79),Z4354,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u60 Z1429 60),(R (R Z5178 u14 14) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2321 109),(R Z6599 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u64 64),Z7547,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4753 u14 14) u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1592 93),(R Z5633 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z7000 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,(R Z7671 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4899,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1865 u104 104),Z6148,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2770,Z7209,Z2770,Z2770⟩,⟨Z3823,(R Z7768 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z4143 u14 14) u78 78),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1330,(R (R Z5098 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2223,(R Z6468 u88 88),Z2223,Z2223⟩,⟨Z3041,(R Z7394 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u1 Z420 1),Z4474,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1470 29),(R Z5245 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),Z6668,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3306,(R Z7576 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4772 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5757,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7083 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3585,Z7691,Z3585,Z3585⟩⟩,⟨⟨Z1107,(R Z4925 u79 79),Z1107,Z1107⟩,⟨Z1967,Z6212,Z1967,Z1967⟩,⟨Z2809,Z7251,Z2809,Z2809⟩,⟨Z3879,(R Z7795 u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3998,(R Z7847 u64 64),(R u65 Z30 65)⟩,⟨Z1167,Z4991,Z1167,Z1167⟩,⟨(R u103 Z2029 103),(R Z6292 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u40 Z2846 40),Z7311,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z270,(R (R Z4175 u14 14) u78 78),Z270,Z270⟩,⟨Z1374,(R (R Z5136 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u60 Z2256 60),Z6528,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7509 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z513,(R Z4651 u106 106),Z513,Z513⟩,⟨Z1500,Z5455,Z1500,Z1500⟩,⟨(R Z2482 u104 104),Z6912,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3384,(R Z7629 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4827,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,Z6060,Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z7125,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3675,Z7725,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1216,Z5027,Z1216,Z1216⟩,⟨(R u109 Z2121 109),Z6388,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7338 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z314,(R Z4240 u79 79),Z314,Z314⟩,⟨Z1408,(R (R Z5156 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R Z6566 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,Z7527,Z3183,Z3183⟩⟩,⟨⟨Z558,Z4736,Z558,Z558⟩,⟨(R u29 Z1556 29),Z5536,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z6975 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,(R Z7649 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z936,Z4857,Z936,Z936⟩,⟨(R u40 Z1830 40),Z6116,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2708 113),(R Z7162 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3739,Z7752,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4119,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5069 u14 14) u78 78) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,Z6432,Z2204,Z2204⟩,⟨(R (R Z2996 u106 106) u124 124),Z7360,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u40 Z357 40),Z4366,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u84 Z1441 84),(R (R Z5185 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2325 109),Z6636,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3246,(R Z7551 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z581,(R (R Z4757 u14 14) u78 78),Z581,Z581⟩,⟨(R Z1628 u64 64),Z5662,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2529 49),Z7017,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3545,(R (R Z7677 u64 64) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R (R Z4908 u14 14) u78 78),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u109 Z1906 109),Z6156,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2776,Z7221,Z2776,Z2776⟩,⟨Z3858,Z7779,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z4148 u14 14) u78 78),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1344,(R (R Z5105 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2235,(R Z6476 u88 88),Z2235,Z2235⟩,⟨(R Z3046 u124 124),Z7490,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4527 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R Z5258 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z6676,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3313 u124 124),Z7586,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z750,(R Z4778 u79 79),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5785,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z7088,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3596,Z7695,Z3596,Z3596⟩⟩,⟨⟨Z1114,(R (R Z4930 u79 79) u106 106),Z1114,Z1114⟩,⟨(R Z1972 u104 104),Z6244,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2819 103),(R Z7256 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3883,Z7821,Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29439 ok29439)
