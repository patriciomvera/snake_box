import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s26939 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 10201096216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 105565196386356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126457193447558) (lf 675614714117668872) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315742765) (lf 7674674288259443916838) (lf 7315742765) (lf 7315742765))) (node (node (lf 684626317392527492) (lf 12886237248) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964941) (lf 10403037198) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 8560262102494514708488) (lf 5839167571) (lf 5839167571)) (node (lf 16443580633) (lf 9445705851019532632132) (lf 16443580633) (lf 16443580633))) (node (node (lf 10035389090457605750792) (lf 9664266256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973740181) (lf 16846225512) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384921) (lf 108861718052886) (lf 14564384921) (lf 14564384921)) (lf 3522847)) (node (node (lf 118208171532435) (lf 6641602572536254922782) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 1130517868027969592) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764496) (lf 127556503011396) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195235))) (node (node (node (lf 872488965) (lf 864780749256523806) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 963886874261880904) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166948361) (lf 127552476479496) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960209) (lf 891813885987192880) (lf 16040960209) (lf 16040960209))) (node (node (lf 95117487743115) (lf 14227767363) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 1130538755930636302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470319301) (lf 936825693676109836) (lf 134704470319301) (lf 134704470319301)) (lf 1711438234930348092)) (node (node (lf 12013723795) (lf 8264916047727113371672) (lf 12013723795) (lf 12013723795)) (node (lf 3825623079) (lf 828752501791981604) (lf 3825623079) (lf 3825623079)) (node (lf 1827019) (lf 7674728322658879438870) (lf 1827019) (lf 1827019)) (lf 3359035)) (node (node (lf 48929945329673) (lf 7822284265248361283614) (lf 48929945329673) (lf 48929945329673)) (node (lf 532543) (lf 936857584546742342) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 129756868477016) (lf 1990851) (lf 1990851)) (lf 3211639))) (node (node (node (lf 11074183301) (lf 864785697394393132) (lf 11074183301) (lf 11074183301)) (node (lf 2617548809) (lf 1130494775062216712) (lf 2617548809) (lf 2617548809)) (node (lf 14832771269) (lf 9445480638052814864392) (lf 14832771269) (lf 14832771269)) (node (lf 16577880275) (lf 1062958370958917680) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 83572547584016) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 85222217875478) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 140747018862606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3350935)) (node (node (lf 117108257235091) (lf 954846689523990552) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543157) (lf 1130512369261789222) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 127554355527716) (lf 15101305045) (lf 15101305045)) (lf 3293509)) (node (node (lf 828746454143238280) (lf 810742495758942252) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806492703664705568816) (lf 1071971070926241872) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906676901) (lf 9445480653445977653284) (lf 15906676901) (lf 15906676901)) (lf 711647910458277904))) (node (node (node (lf 10134610055) (lf 1008905283517022260) (lf 10134610055) (lf 10134610055)) (node (lf 7046832137) (lf 1130537656016338952) (lf 7046832137) (lf 7046832137)) (node (lf 7449747471) (lf 8560117987306438590472) (lf 7449747471) (lf 7449747471)) (node (lf 1103514964915290292) (lf 7674728341350577111096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 783713206245908618) (lf 7822194185559232315408) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466419) (lf 11141341222) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 114359142055956) (lf 53332287348821) (lf 53332287348821)) (lf 3326229)) (node (node (lf 7822230220957885309074) (lf 94568469331996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548443) (lf 114359611818032) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 13959299120) (lf 1843297) (lf 1843297)) (lf 3473751)) (node (node (lf 10478164998020038606860) (lf 98967723868206) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 8559919828922833928200) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7969885242734605287460) (lf 16040911015) (lf 16040911015)) (lf 734172511369134104)))) (node (node (node (node (lf 1335429) (lf 878296495806578716) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 116560312827956) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 7674521149379438624776) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726061) (lf 9445615762534310641702) (lf 15906726061) (lf 15906726061))) (node (node (lf 83572548509828) (lf 116553870278723) (lf 83572548509828) (lf 83572548509828)) (node (lf 59926403915789) (lf 137998239137806) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309215443) (lf 9445795890026731372552) (lf 16309215443) (lf 16309215443)) (node (lf 17248886969) (lf 8560262136579375169606) (lf 17248886969) (lf 17248886969))) (node (node (lf 114908697043081) (lf 6641530511643681980440) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447573) (lf 16375513115) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905638552) (lf 134150485868566) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3391789)) (node (node (lf 963857191877664914) (lf 7895981169550786134046) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499765) (lf 1130534360702631992) (lf 499765) (lf 499765)) (node (lf 1153045214430691536) (lf 114362497499206) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 954852741804097566) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 15033172040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 6125057697579801018376) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248919785) (lf 1062950674377408560) (lf 17248919785) (lf 17248919785))) (node (node (lf 11610988683) (lf 14362632278) (lf 11610988683) (lf 11610988683)) (node (lf 1433647) (lf 1130504671472320532) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 675618012652552206) (lf 121510330671253) (lf 121510330671253)) (lf 8657838145)) (node (node (lf 1220629) (lf 7822203197156533583896) (lf 1220629) (lf 1220629)) (node (lf 7986421783) (lf 1130512369127571492) (lf 7986421783) (lf 7986421783)) (node (lf 2056403) (lf 9445624760937472376854) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 954849988058873886) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516127) (lf 1044943975603830854) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 135255500439656) (lf 7852597349) (lf 7852597349)) (lf 3219847))) (node (node (node (lf 1105927) (lf 11543085091) (lf 1105927) (lf 1105927)) (node (lf 7046832167) (lf 1130504670667014152) (lf 7046832167) (lf 7046832167)) (node (lf 15906513037) (lf 936823494652854280) (lf 15906513037) (lf 15906513037)) (node (lf 7852679253) (lf 1044949469739221040) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080497675) (lf 7822122127965194256400) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176664227982) (lf 1130512368188047382) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 9445480641351349747726) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 86321931657349) (lf 8265105198911463276568) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288703129) (lf 1044926383417786406) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832803997) (lf 140748495257636) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 972878684850667656) (lf 7822284272944942678060) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620231151800) (lf 1130531064315183192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 1044925280483147812) (lf 7449944167) (lf 7449944167)) (lf 864770297789153296))) (node (node (node (lf 13355901063) (lf 12080930868) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 698136016963354636) (lf 1400875) (lf 1400875)) (node (lf 12322848423588385046542) (lf 7969876220142187741192) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577781975) (lf 7969930289725995352120) (lf 16577781975) (lf 16577781975))) (node (node (lf 9346855575561) (lf 783705504831881232) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089970077883973778) (lf 12349300792) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53332287348761) (lf 135249863294996) (lf 53332287348761) (lf 53332287348761)) (lf 3522841)) (node (node (lf 1677910035) (lf 8264952078723155656732) (lf 1677910035) (lf 1677910035)) (node (lf 1564827) (lf 127553751547952) (lf 1564827) (lf 1564827)) (node (lf 12987084341976450695256) (lf 16509747248) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3391835)) (node (node (lf 990895282651873420) (lf 105564793733166) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940565910645915652) (lf 639585917098639368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 9445777891021384646692) (lf 1908841) (lf 1908841)) (lf 864780748853870616)))) (node (node (node (node (lf 1335431) (lf 954852741669879836) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 963875879145504832) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 90169080578056) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 9445669805729839185958) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1597512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 936833944174329870) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327403610181) (lf 7969633027961332547596) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153056760913526968) (lf 9445705857616602398800) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 114358941237388) (lf 85772107743256) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702859460773) (lf 17180917787) (lf 134702859460773) (lf 134702859460773)) (node (lf 680011) (lf 747680004737122326) (lf 680011) (lf 680011)) (lf 3440943)) (node (node (lf 1253401) (lf 7822203200455068467230) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 936856485035114564) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 135253218738246) (lf 1925349) (lf 1925349)) (lf 3260781))) (node (node (node (lf 4630814725) (lf 1008893184392585246) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 698140414741495816) (lf 6912598055) (lf 6912598055)) (node (lf 99135754527527676485877768) (lf 8707601867903835865096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130857723298000) (lf 891820483057057840) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 1130522263658627092) (lf 61026049777679) (lf 61026049777679)) (node (lf 9002984002601856041108) (lf 91268994875406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17248821441)) (node (node (lf 46731190542357) (lf 7084360455804573614104) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544570687526) (lf 1107975678689460260) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 9224371956932425629850) (lf 9445705825730765193238) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473729)) (node (node (lf 101715094462613) (lf 8265105202209998159902) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 1130534361642156102) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 135256305746036) (lf 7315693605) (lf 7315693605)) (lf 3441021))) (node (node (node (lf 4764803079) (lf 864786796906020910) (lf 4764803079) (lf 4764803079)) (node (lf 3825606693) (lf 1130512367248523272) (lf 3825606693) (lf 3825606693)) (node (lf 1062970472298791108) (lf 1071931485487235080) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13724904574675183108148) (lf 1044953867785797680) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87420906365063) (lf 6641539514444890226704) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189365777) (lf 1044920335768289302) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804116066455) (lf 1044913185855242254) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 117108257235077) (lf 6420178592157042720796) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532881048) (lf 1130537658029604902) (lf 105565532881048) (lf 105565532881048)) (node (lf 794719) (lf 118758396592166) (lf 794719) (lf 794719)) (lf 3457359)) (node (node (lf 1286299) (lf 954857684640268332) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 1130534363923857512) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1153011673150652452) (lf 7986798663) (lf 7986798663)) (lf 954852740864573456))) (node (node (node (lf 1677860873) (lf 105557948653632) (lf 1677860873) (lf 1677860873)) (node (lf 11745468587) (lf 85221546786828) (lf 11745468587) (lf 11745468587)) (node (lf 5436416017) (lf 7969885227341442498568) (lf 5436416017) (lf 5436416017)) (node (lf 17249001689) (lf 7674737355146901635140) (lf 17249001689) (lf 17249001689))) (node (node (lf 44531361898505) (lf 810727102596153360) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 16845930564) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972287513) (lf 1153002877057630228) (lf 48933972287513) (lf 48933972287513)) (lf 3473693)) (node (node (lf 5838675991) (lf 105563585773596) (lf 5838675991) (lf 5838675991)) (node (lf 2056371) (lf 138004682096688) (lf 2056371) (lf 2056371)) (node (lf 123710025179345) (lf 114361557975096) (lf 123710025179345) (lf 123710025179345)) (lf 3375457)) (node (node (lf 10551960965571011592206) (lf 7896161322331974303790) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 6051198663690790535176) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 891803990382477350) (lf 1925227) (lf 1925227)) (lf 107212584845336)))) (node (node (node (node (lf 1597579) (lf 13087506460) (lf 1597579) (lf 1597579)) (node (lf 3557072901) (lf 116561118134336) (lf 3557072901) (lf 3557072901)) (node (lf 48933703852101) (lf 107761266884616) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 9445777892120896274470) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559941) (lf 1008922871206674499) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812884133) (lf 1130531059349127182) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632900) (lf 127552744914956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153055660596461752)) (node (node (lf 1543675923) (lf 8264852997332330070040) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 747687708499165220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1107967979624464406) (lf 1810635) (lf 1810635)) (lf 3522869)) (node (node (lf 31337759301641) (lf 7084360459103108497438) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 1044942876092203076) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 130855843250256) (lf 1990887) (lf 1990887)) (lf 3195253))) (node (node (node (lf 13221568645) (lf 783720904101576748) (lf 13221568645) (lf 13221568645)) (node (lf 126455045701766) (lf 738675560167014408) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663115) (lf 6789149491433807593480) (lf 1663115) (lf 1663115)) (node (lf 1990771) (lf 1153029265336860720) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 6420151563962208682000) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971431) (lf 16845553686) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 118756785979406) (lf 65426915254343) (lf 65426915254343)) (lf 3285391)) (node (node (lf 46732801187861) (lf 864774696171208728) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 828753601303609382) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 101166076067876) (lf 6510321693) (lf 6510321693)) (lf 3178821)) (node (node (lf 119309428007063) (lf 7895990184446622285868) (lf 119309428007063) (lf 119309428007063)) (node (lf 11806208975238779568176) (lf 1153059506604736582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 6789149506826970382372) (lf 16443580645) (lf 16443580645)) (lf 734170311808974864))) (node (node (node (lf 9597689991) (lf 864790088998453300) (lf 9597689991) (lf 9597689991)) (node (lf 7046897701) (lf 1044920334828765192) (lf 7046897701) (lf 7046897701)) (node (lf 1062970471896088716) (lf 7231952413996934955016) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443547861) (lf 1153049056546455600) (lf 16443547861) (lf 16443547861))) (node (node (lf 96217938911367) (lf 6420241635954756255760) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477613) (lf 1130537656955863062) (lf 4362477613) (lf 4362477613)) (node (lf 9076770979996205891734) (lf 9002686729286012026900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457297)) (node (node (lf 117110136348821) (lf 86871887822876) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455200006170) (lf 107762541953072) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778271) (lf 140748629475366) (lf 778271) (lf 778271)) (lf 3539285)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 1130534364192292972) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 9445561718239270469668) (lf 15638257863) (lf 15638257863)) (lf 1008913528579162128))) (node (node (node (lf 79791760533807327459983364) (lf 963875884313002048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 1130531059214909452) (lf 15772016811) (lf 15772016811)) (node (lf 15101206673) (lf 8560226073697495678984) (lf 15101206673) (lf 15101206673)) (node (lf 16577667257) (lf 7969930296323065118788) (lf 16577667257) (lf 16577667257))) (node (node (lf 44533509398537) (lf 7822284257551779889168) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593337364) (lf 16846028880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384981) (lf 7674737328758622568468) (lf 14564384981) (lf 14564384981)) (lf 3408159)) (node (node (lf 118207768879251) (lf 116558702215196) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 1130511270958104632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474265) (lf 140749837434936) (lf 141302345474265) (lf 141302345474265)) (lf 3490145)) (node (node (lf 122606218043535) (lf 117659421818926) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821732469624815622) (lf 7674512142180183867400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 1098969576328527910) (lf 16040943819) (lf 16040943819)) (lf 963853888912908312))))) (node (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (node (lf 8191210140077751713934) (lf 954862082686779444) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575395639430) (lf 6789077433839769534472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639370194860933164) (lf 8560118003799113007142) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 79174032212100) (lf 12885450816) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 747682759824424974) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 9002983960264349253640) (lf 14430150867) (lf 14430150867)) (node (lf 16443580601) (lf 7969930297422576746566) (lf 16443580601) (lf 16443580601))) (node (node (lf 10035389090457605734408) (lf 116557896908816) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 99517816152213) (lf 15838961772) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 114359276273686) (lf 15101272277) (lf 15101272277)) (lf 3408169)) (node (node (lf 118208171532423) (lf 7084324430306089467934) (lf 118208171532423) (lf 118208171532423)) (node (lf 532541) (lf 1130522266074546232) (lf 532541) (lf 532541)) (node (lf 1153045214564942040) (lf 134153572876356) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309923))) (node (node (node (lf 1409359877) (lf 864777994370547742) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049378) (lf 14227767368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259970569) (lf 134149546344456) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936169) (lf 936849882931986480) (lf 17248936169) (lf 17248936169))) (node (node (lf 9731940491) (lf 14228676692) (lf 9731940491) (lf 9731940491)) (node (lf 1062952877763674252) (lf 10403086356) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 117112149942421) (lf 972854491231944716) (lf 117112149942421) (lf 117112149942421)) (lf 1711438234393477180)) (node (node (lf 14161207443) (lf 94568200896536) (lf 14161207443) (lf 14161207443)) (node (lf 3825623063) (lf 1130504672546062372) (lf 3825623063) (lf 3825623063)) (node (lf 2056415) (lf 8560172038198548529174) (lf 2056415) (lf 2056415)) (lf 3391803)) (node (node (lf 48932092846101) (lf 7896071241543333707806) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592303) (lf 1130517868967493702) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 130856380121176) (lf 1990819) (lf 1990819)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 954857689941966892) (lf 13221666949) (lf 13221666949)) (node (lf 7046750245) (lf 85221278351368) (lf 7046750245) (lf 7046750245)) (node (lf 15906513093) (lf 828737101985349640) (lf 15906513093) (lf 15906513093)) (node (lf 16309182643) (lf 1098987168514752560) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603766799) (lf 6641530507245635469328) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260774) (lf 137998776008726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103366625961301253300994070) (lf 747675606690611214) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3416479)) (node (node (lf 99516339626131) (lf 10201137176) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542169) (lf 936839992360697894) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843421) (lf 129753378816036) (lf 1843421) (lf 1843421)) (lf 3342661)) (node (node (lf 972861642219094152) (lf 7896017206044386557996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197728441) (lf 1130534362313244752) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 828752495148138532) (lf 16443547845) (lf 16443547845)) (lf 810737552788455440))) (node (node (node (lf 11208351879) (lf 1008905279020490804) (lf 11208351879) (lf 11208351879)) (node (lf 7046897673) (lf 1107970729612066824) (lf 7046897673) (lf 7046897673)) (node (lf 7449698319) (lf 8707691939896383438856) (lf 7449698319) (lf 7449698319)) (node (lf 7986798679) (lf 7969876246530466807864) (lf 7986798679) (lf 7986798679))) (node (node (lf 783713206245908614) (lf 8264916043329066860560) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 434227) (lf 16845684774) (lf 434227) (lf 434227)) (node (lf 48934106603593) (lf 118757188632596) (lf 48934106603593) (lf 48934106603593)) (lf 3375385)) (node (node (lf 7822230218758660702340) (lf 7084333436405832597532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056381) (lf 138002668585008) (lf 2056381) (lf 2056381)) (node (lf 70925010280529) (lf 14496235568) (lf 70925010280529) (lf 70925010280529)) (lf 3211609)) (node (node (lf 846763051944411276) (lf 864786790799114286) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940565910847266882) (lf 9445363544462503018504) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577781959) (lf 9445624768634053771300) (lf 16577781959) (lf 16577781959)) (lf 734173610880778264)))) (node (node (node (node (lf 1597573) (lf 864780749122306076) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 117659824472116) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 7969669054559328321544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 7674737338654227218470) (lf 1941733) (lf 1941733))) (node (node (lf 1006739467) (lf 116561319460936) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 828747553117241358) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430134419) (lf 9445804897225986129928) (lf 14430134419) (lf 14430134419)) (node (lf 17248755897) (lf 9445705852119044259910) (lf 17248755897) (lf 17248755897))) (node (node (lf 79724123619464) (lf 7084252369413516525592) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 16846323828) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 135249997512726) (lf 778333) (lf 778333)) (lf 3457325)) (node (node (lf 963853893275631750) (lf 94568603549726) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094009373) (lf 1130537659237564472) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 118760544075846) (lf 942183) (lf 942183)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 954849988058832926) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 738665108900970504) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709713) (lf 1098979471933243440) (lf 15906709713) (lf 15906709713))) (node (node (lf 86321394720901) (lf 14362001475) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189316623) (lf 1130511268542185492) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406084) (lf 7674521152677973508110) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105569)) (node (node (lf 29139004465171) (lf 7895990173451506008088) (lf 29139004465171) (lf 29139004465171)) (node (lf 7986372631) (lf 972867689868099620) (lf 7986372631) (lf 7986372631)) (node (lf 1728667) (lf 7969930271034297679894) (lf 1728667) (lf 1728667)) (lf 3375425)) (node (node (lf 10330573028832560988168) (lf 963857187447832606) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228243487) (lf 1130531063107223622) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 140753058660456) (lf 7047258181) (lf 7047258181)) (lf 3375485))) (node (node (node (lf 1006706695) (lf 11544059948) (lf 1006706695) (lf 1006706695)) (node (lf 3825524745) (lf 882790748243132424) (lf 3825524745) (lf 3825524745)) (node (lf 15906611397) (lf 972852292208689160) (lf 15906611397) (lf 15906611397)) (node (lf 7852679221) (lf 1062963868517138480) (lf 7852679221) (lf 7852679221))) (node (node (lf 3154370575) (lf 85771570872336) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959233624260750) (lf 936833944711200790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 828740400520232974) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 1130531060959739942) (lf 12953526453) (lf 12953526453)) (node (lf 1810589) (lf 11140464678) (lf 1810589) (lf 1810589)) (lf 3293511)) (node (node (lf 972878684850651272) (lf 7896071249239915102252) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140750441922748) (lf 1130537661385048152) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986815079) (lf 1062939679261065252) (lf 7986815079) (lf 7986815079)) (lf 79169669324816))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 10403020812) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879407022094) (lf 8560172030501967134728) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 135805928259798) (lf 8560226100085774745656) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 26939175854093) (lf 8264925050528321617936) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 16845832248) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 140747421515796) (lf 48934106505241) (lf 48934106505241)) (lf 3375389)) (node (node (lf 2080579607) (lf 98966515908636) (lf 2080579607) (lf 2080579607)) (node (lf 2056383) (lf 138004279394352) (lf 2056383) (lf 2056383)) (node (lf 12987084341976450695248) (lf 17180917808) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3440987)) (node (node (lf 8117414155484147122316) (lf 954858784151896110) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369674949) (lf 7969633025762309292040) (lf 15369674949) (lf 15369674949)) (node (lf 1621353597059760200) (lf 9445831934216913190948) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 878307490654584856)))) (node (node (node (node (lf 1597575) (lf 954848888547205148) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 12885491776) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 91268592222216) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960495) (lf 8560262118987189125158) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 963886874261880899) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1130517865209397262) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 81373255860236) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913395896) (lf 9445777915210640457808) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 114358941237384) (lf 6420178589958019465240) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322458773) (lf 17181139072) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765570287955020955674) (lf 828744798566744086) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3457327)) (node (node (lf 13745439023113) (lf 7895990176750040891422) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 1130517868833275972) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 140750776959046) (lf 1990885) (lf 1990885)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427527) (lf 1130485978969063432) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 9002749773083725561864) (lf 1663051) (lf 1663051)) (node (lf 140753462198480) (lf 936856480001851440) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10537279629) (lf 15033983072) (lf 10537279629) (lf 10537279629)) (node (lf 91276186993368266130636814) (lf 1130531059751780372) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9003002017000365523092) (lf 9529851918) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 46732801155093) (lf 810731500642664472) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 1153011674963247140) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 9445804904922567524374) (lf 1810525) (lf 1810525)) (lf 3506497)) (node (node (lf 119307280507029) (lf 117658348077086) (lf 119307280507029) (lf 119307280507029)) (node (lf 105565935485086) (lf 1130537660177088582) (lf 105565935485086) (lf 105565935485086)) (node (lf 7852564549) (lf 140753863966836) (lf 7852564549) (lf 7852564549)) (lf 3506557))) (node (node (node (lf 1543626759) (lf 11678277678) (lf 1543626759) (lf 1543626759)) (node (lf 3288637449) (lf 936833943771676680) (lf 3288637449) (lf 3288637449)) (node (lf 990906280788394124) (lf 1098953083654111240) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443662549) (lf 1071975465952673840) (lf 16443662549) (lf 16443662549))) (node (node (lf 96216999387271) (lf 7084261372214724771856) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477615) (lf 1130531059885998102) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061571270) (lf 7969930266636251168782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178765)) (node (node (lf 117110136316053) (lf 6641539521041959993372) (lf 117110136316053) (lf 117110136316053)) (node (lf 499755) (lf 1130538757541249062) (lf 499755) (lf 499755)) (node (lf 6510338079) (lf 127554489745446) (lf 6510338079) (lf 6510338079)) (lf 3391829)) (node (node (lf 1302683) (lf 963864884029227052) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 1130537662458789992) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 7969822192339821985828) (lf 6912794663) (lf 6912794663)) (lf 954842291477438480))) (node (node (node (lf 40133852274697) (lf 954868685058244672) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 882790748511567884) (lf 11611234443) (lf 11611234443)) (node (lf 6510223377) (lf 8560181037701221892104) (lf 6510223377) (lf 6510223377)) (node (lf 17249001657) (lf 7969885260326791331908) (lf 17249001657) (lf 17249001657))) (node (node (lf 44533509398543) (lf 7822230214356251344912) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 13288824902) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287234073) (lf 7674674278363839266836) (lf 53332287234073) (lf 53332287234073)) (lf 3490077)) (node (node (lf 5838725143) (lf 954848888547246108) (lf 5838725143) (lf 5838725143)) (node (lf 1400987) (lf 134150821412912) (lf 1400987) (lf 1400987)) (node (lf 141302345490649) (lf 118759604551736) (lf 141302345490649) (lf 141302345490649)) (lf 3408225)) (node (node (lf 10551960982613777399830) (lf 8265096203806836424750) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5839069255) (lf 666607514862911496) (lf 5839069255) (lf 5839069255)) (node (lf 7449976939) (lf 936839987327270950) (lf 7449976939) (lf 7449976939)) (lf 954852741401444376)))) (node (node (node (node (lf 1335443) (lf 774706001822973982) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 8265105220901695832128) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 108860778528776) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407344877742) (lf 9445804913718660546598) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 24740957921293) (lf 1008922877850550356) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 1071941932995690510) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762089264516544363790356) (lf 738667307924226060) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056435)) (node (node (lf 3422724115) (lf 86871619387416) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 90163174998043) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 1153003976569258006) (lf 2056413) (lf 2056413)) (lf 3359031)) (node (node (lf 48929945346057) (lf 810734799177547806) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 1130531062973005892) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 135253889826896) (lf 1892547) (lf 1892547)) (lf 3277173))) (node (node (node (lf 10000375941) (lf 878297596391964716) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1130493675550572552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027415749) (lf 7231871349203642138632) (lf 14027415749) (lf 14027415749)) (node (lf 7986913395) (lf 936857579513495600) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988677) (lf 6641512492847125954576) (lf 11610988677) (lf 11610988677)) (node (lf 131403384971407) (lf 738675561106538518) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106488855) (lf 127552879132686) (lf 48934106488855) (lf 48934106488855)) (lf 3293443)) (node (node (lf 83418980840614172431630340) (lf 7822284261949826400280) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532537) (lf 1130504672680280102) (lf 532537) (lf 532537)) (node (lf 761941) (lf 108862657576996) (lf 761941) (lf 761941)) (lf 3195205)) (node (node (lf 101715094446217) (lf 8264925065921484406828) (lf 101715094446217) (lf 101715094446217)) (node (lf 96718788228421268288241712) (lf 1130522267685158992) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241477) (lf 7969741127546529169444) (lf 15638241477) (lf 15638241477)) (lf 684626312694005776))) (node (node (node (lf 10134560903) (lf 98966985834548) (lf 10134560903) (lf 10134560903)) (node (lf 7046733833) (lf 1130531058946473992) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472298741900) (lf 7305739390291907379208) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16443547829) (lf 1153055653616320560) (lf 16443547829) (lf 16443547829))) (node (node (lf 6420178585566483398790) (lf 6641602564839673528336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 1130538756467507222) (lf 3288702993) (lf 3288702993)) (node (lf 9076798002144061472918) (lf 90169885884436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522833)) (node (node (lf 117110136283269) (lf 6420241642551826022428) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 138001863180336) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 12348489776) (lf 15101321431) (lf 15101321431)) (lf 3359063)) (node (node (lf 10478020865789331144716) (lf 117659287601196) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630403) (lf 76974940848136) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 7305793448880598712356) (lf 15638257831) (lf 15638257831)) (lf 10939924496))) (node (node (node (lf 84122371432583) (lf 963877535526600768) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 1062934733606715404) (lf 1417261) (lf 1417261)) (node (lf 1712273) (lf 8707800026287440527368) (lf 1712273) (lf 1712273)) (node (lf 17248985321) (lf 8560226106682844512324) (lf 17248985321) (lf 17248985321))) (node (node (lf 10035244958226898321416) (lf 8265006115321614434320) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93091568025196665124454420) (lf 14496784472) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441764505) (lf 8560181044298291658772) (lf 119311441764505) (lf 119311441764505)) (lf 3440927)) (node (node (lf 87421443301511) (lf 117658213859356) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548349) (lf 891813891691561016) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 108864805060676) (lf 141302345474257) (lf 141302345474257)) (lf 3514795)) (node (node (lf 855771350710796430) (lf 123156980039726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023044231) (lf 8559955857719852957704) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 1107976775717486630) (lf 16040943787) (lf 16040943787)) (lf 1008895936929988632))))) (node (node (node (node (node (lf 1138821) (lf 734173611149213724) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 12080185396) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 7231799291609604079624) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941739) (lf 9445561719338782097446) (lf 1941739) (lf 1941739))) (node (node (lf 83572078723204) (lf 13087801408) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926672416805) (lf 1130494775464869902) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309199059) (lf 9445705818034183798792) (lf 16309199059) (lf 16309199059)) (node (lf 16443449529) (lf 8560226107782356140102) (lf 16443449529) (lf 16443449529))) (node (node (lf 79724190736521) (lf 117657408552976) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 15973179502) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368537) (lf 127553416003606) (lf 14564368537) (lf 14564368537)) (lf 3457321)) (node (node (lf 711652314142883974) (lf 774706002158518302) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094074925) (lf 1130531062167699512) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 135253084520516) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342691))) (node (node (node (lf 2483101701) (lf 878307491057238046) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1008923970718318664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 135249057988616) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927441) (lf 972878680487821360) (lf 16040927441) (lf 16040927441))) (node (node (lf 95118293049483) (lf 1008923977362178134) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 16845537300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771141) (lf 8707800028486463782924) (lf 134704738771141) (lf 134704738771141)) (lf 1711431637323710524)) (node (node (lf 14161436819) (lf 7084333434206809341976) (lf 14161436819) (lf 14161436819)) (node (lf 3825524759) (lf 882795697320525860) (lf 3825524759) (lf 3825524759)) (node (lf 1826971) (lf 9445615753738217619478) (lf 1826971) (lf 1826971)) (lf 3440955)) (node (node (lf 10330428896601853558792) (lf 8265006123018195828766) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 972886381565771846) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 135254426697816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 1008900885470511148) (lf 13221798021) (lf 13221798021)) (node (lf 3825606695) (lf 137997836484616) (lf 3825606695) (lf 3825606695)) (node (lf 14027366541) (lf 882780298319101960) (lf 14027366541) (lf 14027366541)) (node (lf 9224480056519836713138) (lf 1153030364848504880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080514063) (lf 7084252365015470014480) (lf 2080514063) (lf 2080514063)) (node (lf 1071952929991475342) (lf 1130511268676403222) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748167) (lf 7969741115451901263886) (lf 119311441748167) (lf 119311441748167)) (lf 3449251)) (node (node (lf 117108525670547) (lf 8265096191712208519192) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825639449) (lf 1130517866820010022) (lf 3825639449) (lf 3825639449)) (node (lf 15101304989) (lf 134151425392676) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 972878684850667668) (lf 8264952087519248678956) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115624304824) (lf 1107999867945271376) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 891802890870849572) (lf 16443547813) (lf 16443547813)) (lf 810727102260609040))) (node (node (node (lf 13355835527) (lf 1008913530995081268) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606016802824) (lf 1130538755527983112) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7449665551) (lf 7305793433487435923464) (lf 7449665551) (lf 7449665551)) (node (lf 1684411689229664342) (lf 8560172056890246201400) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 783713206178758790) (lf 94567664025616) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 1269808) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 127553281785876) (lf 48934106603545) (lf 48934106603545)) (lf 3408153)) (node (node (lf 7822230220957885309060) (lf 95667980976156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 118757658394672) (lf 1564851) (lf 1564851)) (node (lf 106390194929471084095537232) (lf 15570108464) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3277145)) (node (node (lf 990878240020267148) (lf 7822284274044454305838) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940559313576148996) (lf 78074452492296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 8560262117887677497380) (lf 16577781927) (lf 16577781927)) (lf 774708756306296856)))) (node (node (node (node (lf 1138823) (lf 878307490923020316) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 123157382692916) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 8559964864919107715080) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 9445624769733565399078) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 1335368) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1130504671069667342) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 9445831918823750402056) (lf 1744981) (lf 1744981)) (node (lf 15638143161) (lf 8560262142076933308496) (lf 15638143161) (lf 15638143161))) (node (node (lf 936828446616682632) (lf 702645109585575960) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025317) (lf 16510050422) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 140747555733526) (lf 761939) (lf 761939)) (lf 3359023)) (node (node (lf 963857191877664902) (lf 7084333437505344225310) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499757) (lf 891820488761327684) (lf 499757) (lf 499757)) (node (lf 106994141370981130044981282) (lf 127556637229126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 963859941058854942) (lf 2483200005) (lf 2483200005)) (node (lf 385063) (lf 123159530176596) (lf 385063) (lf 385063)) (node (lf 99135754527527676485877828) (lf 6789140484234552836104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17248886993) (lf 1107986671322202160) (lf 17248886993) (lf 17248886993))) (node (node (lf 95117487743109) (lf 14362894422) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 1130512368053829652) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117540287063797563540) (lf 9445408583757311688718) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2105537)) (node (node (lf 46731190509587) (lf 8264925054926368129048) (lf 46731190509587) (lf 46731190509587)) (node (lf 7986274327) (lf 1044925283906158628) (lf 7986274327) (lf 7986274327)) (node (lf 2056395) (lf 8560226081394077073430) (lf 2056395) (lf 2056395)) (lf 3408193)) (node (node (lf 10330573028832560971784) (lf 10603790366) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575599) (lf 1130533262130511942) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 135255768875116) (lf 7852630117) (lf 7852630117)) (lf 3391869))) (node (node (node (lf 1543577607) (lf 11543273516) (lf 1543577607) (lf 1543577607)) (node (lf 7046897703) (lf 1130511267736879112) (lf 7046897703) (lf 7046897703)) (node (lf 15906414733) (lf 1044909887320358920) (lf 15906414733) (lf 15906414733)) (node (lf 7852564533) (lf 1107999865461932080) (lf 7852564533) (lf 7852564533))) (node (node (lf 87420906365067) (lf 6346391609265000529936) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719405) (lf 1130517865746268182) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164807) (lf 891790796242944014) (lf 135804116164807) (lf 135804116164807)) (lf 3178761)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 1071947981182058534) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 101166210285606) (lf 1826911) (lf 1826911)) (lf 3457353)) (node (node (lf 237595) (lf 8265006130714777223212) (lf 237595) (lf 237595)) (node (lf 140750441922744) (lf 1130533264412213352) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274567) (lf 1098968476816900132) (lf 7047274567) (lf 7047274567)) (lf 89619861930000))) (node (node (node (lf 7305658333200028598407) (lf 13087703092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154468875) (lf 738675560435449868) (lf 3154468875) (lf 3154468875)) (node (lf 1712209) (lf 9445615746041636225032) (lf 1712209) (lf 1712209)) (node (lf 16577896681) (lf 9445669815625443835960) (lf 16577896681) (lf 16577896681))) (node (node (lf 44531361898509) (lf 95667175669776) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 13153894427) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287332425) (lf 9445471637450629873684) (lf 53332287332425) (lf 53332287332425)) (lf 3391773)) (node (node (lf 47830836387863) (lf 864776895194464284) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466539) (lf 129752774836272) (lf 1466539) (lf 1466539)) (node (lf 12987084341976450662480) (lf 107764488110136) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3539291)) (node (node (lf 1302559) (lf 963865983540854830) (lf 1302559) (lf 1302559)) (node (lf 14295801989) (lf 8559928836122088685576) (lf 14295801989) (lf 14295801989)) (node (lf 1908967) (lf 828753594659766310) (lf 1908967) (lf 1908967)) (lf 89620398800920)))) (node (node (node (node (lf 1204363) (lf 10940022812) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 7896161332227578953792) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 9127198728) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927727) (lf 8781623047872106397734) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559947) (lf 963886881576763476) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125925) (lf 1130522263255973902) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610133) (lf 9395634188) (lf 64327403610133) (lf 64327403610133)) (lf 1108019664322756792)) (node (node (lf 114358941221000) (lf 7084261376612771282968) (lf 114358941221000) (lf 114358941221000)) (node (lf 6936804533563976614036) (lf 17181925504) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 891795194289455126) (lf 1827037) (lf 1827037)) (lf 3391797)) (node (node (lf 31337759301653) (lf 8264925058224903012382) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 972885282054144068) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 118761215164496) (lf 1876163) (lf 1876163)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (node (lf 95668720124038) (lf 10402988040) (lf 95668720124038) (lf 95668720124038)) (node (lf 876619) (lf 9445471630853560107016) (lf 876619) (lf 876619)) (node (lf 140753462165712) (lf 972885277557686320) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 11611021453) (lf 5756068777307456864272) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943850287122169894) (lf 1130537656821645332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002018649834291348) (lf 108861181181966) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075)) (node (node (lf 29139004465157) (lf 8264952076524132401176) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543157) (lf 91269867372582) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 91270471270436) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 101715094462601) (lf 123155906297886) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 1107994370387132486) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 140753998184566) (lf 7852564517) (lf 7852564517)) (lf 3539325))) (node (node (node (lf 2617368583) (lf 11677491246) (lf 2617368583) (lf 2617368583)) (node (lf 7046832165) (lf 972862740790706184) (lf 7046832165) (lf 7046832165)) (node (lf 1062963874826322060) (lf 1107960283043069960) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16443662517) (lf 1153040260453302320) (lf 16443662517) (lf 16443662517))) (node (node (lf 96217938927759) (lf 711647910793822224) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719377) (lf 1071941933532561430) (lf 3288719377) (lf 3288719377)) (node (lf 8191327264458147414166) (lf 82473304375316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 99516339626117) (lf 7084261378811794538524) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 101165472088112) (lf 516147) (lf 516147)) (node (lf 778327) (lf 134151559610406) (lf 778327) (lf 778327)) (lf 3424597)) (node (node (lf 1269907) (lf 11543314476) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 1130538761970434152) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 8560118002699601379364) (lf 16040927463) (lf 16040927463)) (lf 963859940119330832))) (node (node (node (lf 4899086345) (lf 954868679756505152) (lf 4899086345) (lf 4899086345)) (node (lf 15772000427) (lf 1130512367516958732) (lf 15772000427) (lf 15772000427)) (node (lf 53331750363153) (lf 9445624753240890982408) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577798361) (lf 8560181070686570725444) (lf 16577798361) (lf 16577798361))) (node (node (lf 26939175837705) (lf 98965710602256) (lf 26939175837705) (lf 26939175837705)) (node (lf 93089501971846011145191444) (lf 16845946950) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691760790363645214744) (lf 7305793440084505690132) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522845)) (node (node (lf 5838659591) (lf 10469572636) (lf 5838659591) (lf 5838659591)) (node (lf 2056363) (lf 138005084799024) (lf 2056363) (lf 2056363)) (node (lf 141302345490641) (lf 127555697705016) (lf 141302345490641) (lf 141302345490641)) (lf 3440993)) (node (node (lf 10551960982613777399822) (lf 116559910174766) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912925767) (lf 7231790284410349322248) (lf 6912925767) (lf 6912925767)) (node (lf 7315742795) (lf 972868784883105830) (lf 7315742795) (lf 7315742795)) (lf 954846689523949592)))) (node (node (node (node (lf 1597587) (lf 810737553727979550) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 114358336749576) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960233) (lf 9445831935316424818726) (lf 16040960233) (lf 16040960233))) (node (node (lf 9887652990688889487364) (lf 14227767331) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846771849111306380) (lf 1130534357884059662) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632852) (lf 747674507178983436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056427)) (node (node (lf 10134659219) (lf 7084324427007554584600) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 90170355744804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 7305739397988488773654) (lf 1810587) (lf 1810587)) (lf 3408183)) (node (node (lf 48932092846103) (lf 98966650126366) (lf 48932092846103) (lf 48932092846103)) (node (lf 864795044384964764) (lf 1130537660042870852) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1892515) (lf 140751448047696) (lf 1892515) (lf 1892515)) (lf 3309941))) (node (node (node (lf 11074117765) (lf 810742501865848876) (lf 11074117765) (lf 11074117765)) (node (lf 3288653861) (lf 747672307484549128) (lf 3288653861) (lf 3288653861)) (node (lf 14027415693) (lf 7674593206973476683784) (lf 14027415693) (lf 14027415693)) (node (lf 7852679219) (lf 972886377069330480) (lf 7852679219) (lf 7852679219))) (node (node (lf 11611119757) (lf 684626313029550096) (lf 11611119757) (lf 11611119757)) (node (lf 131403384938639) (lf 747682760361295894) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 130851414065166) (lf 65426915254295) (lf 65426915254295)) (lf 3318163)) (node (node (lf 86321931657363) (lf 8265006119719660945432) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543129) (lf 1130511269750145062) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 114360215797796) (lf 6241820701) (lf 6241820701)) (lf 3227973)) (node (node (lf 119307280490633) (lf 95669054717996) (lf 119307280490633) (lf 119307280490633)) (node (lf 11806492703664705601592) (lf 1044949473161969744) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445)) (lf 734172510832263184))) (node (node (node (lf 11208302727) (lf 954862087988478004) (lf 11208302727) (lf 11208302727)) (node (lf 3825606665) (lf 1071941932593037320) (lf 3825606665) (lf 3825606665)) (node (lf 7449747527) (lf 7674674271766769500168) (lf 7449747527) (lf 7449747527)) (node (lf 16443416757) (lf 1153056753127964720) (lf 16443416757) (lf 16443416757))) (node (node (lf 711647915559436422) (lf 7084324422609508073488) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416605713) (lf 11007123492) (lf 35737416605713) (lf 35737416605713)) (node (lf 9076798001593970114710) (lf 9932505108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195157)) (node (node (lf 6641530511650192507012) (lf 7084324429206577840156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548467) (lf 108862053597232) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 13153894448) (lf 15101321375) (lf 15101321375)) (lf 3408215)) (node (node (lf 10478164980977407000588) (lf 123156845821996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 6124949611188743929864) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 7969876235535350530084) (lf 16577847527) (lf 16577847527)) (lf 9664225296))) (node (node (node (lf 84122371432581) (lf 1008911880586788928) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131661) (lf 698140415144149006) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 9002947931467330224136) (lf 15101206673) (lf 15101206673)) (node (lf 17248985305) (lf 9445669822222513602628) (lf 17248985305) (lf 17248985305))) (node (node (lf 10035389073414974177288) (lf 105562780467216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025198314593222676) (lf 16846094424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272279) (lf 8560226080294565445652) (lf 15101272279) (lf 15101272279)) (lf 3473695)) (node (node (lf 118208171548823) (lf 123155772080156) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575925) (lf 1130512370469748792) (lf 4362575925) (lf 4362575925)) (node (lf 141302345441489) (lf 114362363281476) (lf 141302345441489) (lf 141302345441489)) (lf 3539297)) (node (node (lf 999886538786652302) (lf 7896071253637961613364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126458200121538) (lf 9002677715489687502856) (lf 126458200121538) (lf 126458200121538)) (node (lf 9224444023324234301610) (lf 1153012772662280230) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10200834072))))) (node (node (node (node (node (lf 1204357) (lf 774708756574732316) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 8265096207105371308084) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 7305586267904576503816) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726061) (lf 7969876236634862157862) (lf 15906726061) (lf 15906726061))) (node (node (lf 83572548509830) (lf 116559171977288) (lf 83572548509830) (lf 83572548509830)) (node (lf 59926672416781) (lf 85221681004558) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 9445777875628221857800) (lf 14295916691) (lf 14295916691)) (node (lf 17248887001) (lf 9445669823322025230406) (lf 17248887001) (lf 17248887001))) (node (node (lf 114908697059465) (lf 123154966773776) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916265447589) (lf 16846274670) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272217) (lf 129752439291926) (lf 15101272217) (lf 15101272217)) (lf 3375405)) (node (node (lf 7895918115861830975622) (lf 7822194193255813709854) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 1071957876786708536) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564909264) (lf 140750642741316) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 86866250981406) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682161262724) (lf 14362001480) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852041) (lf 140746616209416) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248936145) (lf 1044936275599491120) (lf 17248936145) (lf 17248936145))) (node (node (lf 10537246859) (lf 14362001443) (lf 10537246859) (lf 10537246859)) (node (lf 1062952877763625100) (lf 137998641790996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307415701) (lf 82472901722126) (lf 119311307415701) (lf 119311307415701)) (lf 2105473)) (node (node (lf 7748434236364146507923) (lf 783709902878392344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986421799) (lf 891802896575283236) (lf 7986421799) (lf 7986421799)) (node (lf 1728715) (lf 7674737329858134196246) (lf 1728715) (lf 1728715)) (lf 3506491)) (node (node (lf 10330573011789929414664) (lf 105563719991326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516143) (lf 1130522267014070342) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 140751984918616) (lf 7315726437) (lf 7315726437)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 1008913530458210348) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288653833) (lf 828747552714588168) (lf 3288653833) (lf 3288653833)) (node (lf 14832771213) (lf 891787497708060680) (lf 14832771213) (lf 14832771213)) (node (lf 2007157) (lf 972891874627551280) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 702640711539064848) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 891797948437413910) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122610110881991) (lf 8560036925811680657422) (lf 122610110881991) (lf 122610110881991)) (lf 3482023)) (node (node (lf 117110136283283) (lf 116558433779736) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 1130522264866586662) (lf 4362543129) (lf 4362543129)) (node (lf 1810645) (lf 135250937036836) (lf 1810645) (lf 1810645)) (lf 3211591)) (node (node (lf 7969822186296669536392) (lf 98967589650476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027620231151800) (lf 1044953871208480856) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 972867685371478052) (lf 15369543845) (lf 15369543845)) (lf 864780748316999696))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786848202760) (lf 1153006725885853704) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 12322920488879407054918) (lf 7674728314962298044424) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880279) (lf 7674737348549831868472) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 7084333429808762830864) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 2056240) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 134150351650836) (lf 53332287348809) (lf 53332287348809)) (lf 3424537)) (node (node (lf 1237015) (lf 810733699665920028) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 138003205521456) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 16375513136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359067)) (node (node (lf 990895282651873428) (lf 8265006131814288850990) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681115941660810297348) (lf 6124958618387998687240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 9445705833427346587684) (lf 15503777959) (lf 15503777959)) (lf 810737553325326360)))) (node (node (node (node (lf 1204359) (lf 107212853280796) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 954868679756546112) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 9445408580458776805384) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941677) (lf 7969930279830390702118) (lf 1941677) (lf 1941677))) (node (node (lf 13624254603) (lf 589891) (lf 13624254603) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 1130512367651176462) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 64327135158293) (lf 78074720927756) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153056760913527000) (lf 9076770976141740277840) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 936828446616682632) (lf 8264843990133075312664) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 16846340214) (lf 134702591025301) (lf 134702591025301)) (node (lf 778323) (lf 738672805482364950) (lf 778323) (lf 778323)) (lf 3408175)) (node (node (lf 963857191810515078) (lf 783713201413275678) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499741) (lf 1130512371275055172) (lf 499741) (lf 499741)) (node (lf 1892581) (lf 130855172161606) (lf 1892581) (lf 1892581)) (lf 3195245))) (node (node (node (lf 4630683653) (lf 1008895937332641822) (lf 4630683653) (lf 4630683653)) (node (lf 3154436103) (lf 123159664394326) (lf 3154436103) (lf 3154436103)) (node (lf 99135164195684672269221896) (lf 7969732104954111623176) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140753462198504) (lf 1153022668266995760) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9731940485) (lf 15033720928) (lf 9731940485) (lf 9731940485)) (node (lf 61026184060943) (lf 936833944576983060) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834406036) (lf 90169483231246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17248821441)) (node (node (lf 29139004497941) (lf 95667712540696) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579666500304918) (lf 1062939682415673380) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1663131) (lf 9445669796933746163734) (lf 1663131) (lf 1663131)) (lf 3440961)) (node (node (lf 84122774184073) (lf 116558836432926) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 1071965573368102982) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 135255903092846) (lf 7315693637) (lf 7315693637)) (lf 3416479))) (node (node (node (lf 2617319431) (lf 13087637548) (lf 2617319431) (lf 2617319431)) (node (lf 7046750217) (lf 891797947497889800) (lf 7046750217) (lf 7046750217)) (node (lf 15906611341) (lf 1062924286098276360) (lf 15906611341) (lf 15906611341)) (node (lf 7852433461) (lf 1153035862406725680) (lf 7852433461) (lf 7852433461))) (node (node (lf 96216999387275) (lf 6420178585559972954128) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622125) (lf 1130522263792844822) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068487) (lf 972855590743572494) (lf 135804653068487) (lf 135804653068487)) (lf 3211529)) (node (node (lf 99516071190661) (lf 6346391615862070296604) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 1130534359494672422) (lf 12953526425) (lf 12953526425)) (node (lf 6510338135) (lf 114360350015526) (lf 6510338135) (lf 6510338135)) (lf 3359055)) (node (node (lf 253979) (lf 105564659515436) (lf 253979) (lf 253979)) (node (lf 140750441906360) (lf 1071984265065775208) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986864231) (lf 1107975676205858852) (lf 7986864231) (lf 7986864231)) (lf 107212047974416))) (node (node (node (lf 1122313) (lf 105564055601216) (lf 1122313) (lf 1122313)) (node (lf 7181033515) (lf 747682759690207244) (lf 7181033515) (lf 7181033515)) (node (lf 6510223433) (lf 7674737322161552801800) (lf 6510223433) (lf 6510223433)) (node (lf 17249001705) (lf 8560262128882793775160) (lf 17249001705) (lf 17249001705))) (node (node (lf 26939175854089) (lf 7084360451406527102992) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 13154607172) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332377) (lf 972858889278455828) (lf 53332287332377) (lf 53332287332377)) (lf 3440925)) (node (node (lf 1677910023) (lf 7896071240443822080028) (lf 1677910023) (lf 1677910023)) (node (lf 1466523) (lf 130852286480432) (lf 1466523) (lf 1466523)) (node (lf 12987084341976316444752) (lf 108863999754296) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3318163)) (node (node (lf 10551816850382935736334) (lf 11677532206) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026937276495052932) (lf 81372987424776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908965) (lf 882796790993518630) (lf 1908965) (lf 1908965)) (lf 83567716098072)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (node (lf 3557138469) (lf 8265096213702441074752) (lf 3557138469) (lf 3557138469)) (node (lf 57729259986953) (lf 101164197019656) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 9445705834526858215462) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 1008922875703066708) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915460010125) (lf 1044920335231418382) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 114358605185036) (lf 64327135043605) (lf 64327135043605)) (lf 1153056760108089528)) (node (node (lf 1204243) (lf 711652308840333336) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 747687700647411739) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 936831191234248726) (lf 1810643) (lf 1810643)) (lf 3424565)) (node (node (lf 48929945346069) (lf 95668115193886) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 1130522266879852612) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 127557308317776) (lf 1876131) (lf 1876131)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (node (lf 126455515504802) (lf 16845438984) (lf 126455515504802) (lf 126455515504802)) (node (lf 1925323) (lf 747672308155727880) (lf 1925323) (lf 1925323)) (node (lf 140753327947984) (lf 1044942872669356080) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 95118293049477) (lf 5829855753602429288464) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 10403102742) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 114358739402766) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 46731190509573) (lf 98966247473176) (lf 46731190509573) (lf 46731190509573)) (node (lf 466997) (lf 137999849750566) (lf 466997) (lf 466997)) (node (lf 794717) (lf 11006246948) (lf 794717) (lf 794717)) (lf 3547567)) (node (node (lf 119307280507017) (lf 7084333445201925619756) (lf 119307280507017) (lf 119307280507017)) (node (lf 70922862534705) (lf 1130538759688732742) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906709733) (lf 747687701318516772) (lf 15906709733) (lf 15906709733)) (lf 3383707))) (node (node (node (lf 4764917767) (lf 864790095440904244) (lf 4764917767) (lf 4764917767)) (node (lf 3825508361) (lf 1130522262853320712) (lf 3825508361) (lf 3825508361)) (node (lf 1062970472298791052) (lf 1152996279987863560) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 134706483601589) (lf 1099005860212703280) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96217938911371) (lf 86871082516496) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622097) (lf 1130534358420930582) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798002144061571222) (lf 7674521155976508391444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408145)) (node (node (lf 117108525670533) (lf 711654507863588892) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 138001057775664) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 135251071254566) (lf 6376054815) (lf 6376054815)) (lf 3473749)) (node (node (lf 1269899) (lf 7896161321232462676012) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 1153059508886437992) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 8707691955289546227748) (lf 16577798375) (lf 16577798375)) (lf 963849490866397200))) (node (node (node (lf 4899151881) (lf 954870336271843392) (lf 4899151881) (lf 4899151881)) (node (lf 11745452171) (lf 936833944040112140) (lf 11745452171) (lf 11745452171)) (node (lf 1843409) (lf 7969930263337716285448) (lf 1843409) (lf 1843409)) (node (lf 16577798329) (lf 9445624786226239815748) (lf 16577798329) (lf 16577798329))) (node (node (lf 44531361882121) (lf 864770298124697616) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 13959913552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210304249880) (lf 7674728321559367811092) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3359007)) (node (node (lf 87421443301523) (lf 8265096193911231774748) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056347) (lf 135250333057072) (lf 2056347) (lf 2056347)) (node (lf 123709890961617) (lf 135252279214136) (lf 123709890961617) (lf 123709890961617)) (lf 3473761)) (node (node (lf 86441664369572064459407374) (lf 8265105211006091182126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5839052807) (lf 7305577260705321746440) (lf 5839052807) (lf 5839052807)) (node (lf 16040960235) (lf 1044926379994775590) (lf 16040960235) (lf 16040960235)) (lf 963859940656201752)))) (node (node (node (node (lf 7158066364012550996100) (lf 810734798842003486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 123158187999296) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 118756383326216) (lf 57730333745221) (lf 57730333745221)) (node (lf 17248936173) (lf 882806686598234160) (lf 17248936173) (lf 17248936173))) (node (node (lf 86321394720907) (lf 14228414548) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674276) (lf 1107970730014720014) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311307530437) (lf 828739301008605196) (lf 119311307530437) (lf 119311307530437)) (lf 8658002029)) (node (node (lf 12013707411) (lf 7822194189957278826520) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 137999715532836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 7674674279463350894614) (lf 1827027) (lf 1827027)) (lf 3424567)) (node (node (lf 31337759285257) (lf 864777994706092062) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1130538759554515012) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 127557845188696) (lf 1925315) (lf 1925315)) (lf 3342709))) (node (node (node (lf 13221601413) (lf 810742495423397932) (lf 13221601413) (lf 13221601413)) (node (lf 3825524773) (lf 747682759421771784) (lf 3825524773) (lf 3825524773)) (node (lf 15906463941) (lf 7969741112153366380552) (lf 15906463941) (lf 15906463941)) (node (lf 16577896691) (lf 1044943972181000240) (lf 16577896691) (lf 16577896691))) (node (node (lf 6346382602072256233604) (lf 7822104113566684741648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458745999) (lf 1130494776001740822) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426780905495) (lf 135249460641806) (lf 65426780905495) (lf 65426780905495)) (lf 3326211)) (node (node (lf 99516071190675) (lf 105563317338136) (lf 99516071190675) (lf 99516071190675)) (node (lf 466969) (lf 891803996086911014) (lf 466969) (lf 466969)) (node (lf 761885) (lf 118758262374436) (lf 761885) (lf 761885)) (lf 3260741)) (node (node (lf 119309428007049) (lf 7084360466799689891884) (lf 119309428007049) (lf 119309428007049)) (node (lf 11806492703664705601584) (lf 1130531063778312272) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906676933) (lf 9002758795676143108132) (lf 15906676933) (lf 15906676933)) (lf 734173610343907344))) (node (node (node (lf 13355786375) (lf 963869287243235380) (lf 13355786375) (lf 13355786375)) (node (lf 7046897713) (lf 1130534357481406472) (lf 7046897713) (lf 7046897713)) (node (lf 5436399631) (lf 7969822176946659196936) (lf 5436399631) (lf 5436399631)) (node (lf 134705544077493) (lf 7305793459875714990136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 783705509597364358) (lf 774698305577123856) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362477585) (lf 16845668388) (lf 4362477585) (lf 4362477585)) (node (lf 1777753) (lf 107762072190996) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 7822122132367603810436) (lf 774704902646890524) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548459) (lf 138001997414448) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 13288128560) (lf 14967038111) (lf 14967038111)) (lf 3424599)) (node (node (lf 10478164998020038606868) (lf 8264952088618760306734) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1728707) (lf 7969624018563054534664) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 9445615761434799013924) (lf 16040911047) (lf 16040911047)) (lf 13087408144))) (node (node (node (lf 684626317392527492) (lf 12885426211) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416811) (lf 1130485979371716622) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 9445669789237164769288) (lf 1728595) (lf 1728595)) (node (lf 17248985273) (lf 8560262135479863541828) (lf 17248985273) (lf 17248985273))) (node (node (lf 10035389090457605750796) (lf 954842291477479440) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740197) (lf 15570526312) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509721) (lf 101165136543766) (lf 123709622509721) (lf 123709622509721)) (lf 3490079)) (node (node (lf 118207768879239) (lf 6420241643651337650206) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 936849887965347896) (lf 4362575917) (lf 4362575917)) (node (lf 9445746397716005191888) (lf 118760409858116) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162467)) (node (node (lf 999903581552459926) (lf 8265006135112823734324) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117661100425350) (lf 82472499068936) (lf 117661100425350) (lf 117661100425350)) (node (lf 1941613) (lf 7231952430489609371686) (lf 1941613) (lf 1941613)) (lf 10939990040))))))
set_option maxRecDepth 524288 in
private def p26939 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd62000c6b700011ace35980008d771aec00046bf8d7e00027b5c1d11ed53d8e20a8f62863f0f6c18f4f41841a3d02799c69b1e653c7e0e98f1e9e37156478d43ff80d20ffa093c1d5024d191634d8644846f083c11b41e383a2078a0f2c1d103c907ae0e881ea845308341144227841a089a111c20d044508961068224846b083c11a45fd8d3a17f2174c21305d10886106822083fb074c0fe420383a6080a0fdc1d303f53ade1c78eb69dcb019c77f47a380ce3d6a2e1c06b0f4513de0bb801e854f16ac3a085c285430a841af82a689b7136c77284f68b8700bc2e14f8780be3e162ef8f008de71bcc1ac877b0e4d3e0e02e8239841e178411c4f8180ba3bfa3c5c43908ad1d063c587409eff01fc00280de9efb083c2f282369e87152c7a14eff841e3bfa3a9c7730f5e1d4a2e1c3d10b56170a7bdcecb07713de61e98f78895301ac77744a38952128a1f3c3d107cd3de625d83f8811f023c2984f6f83763dba7bbc547095d1ea62ec840187b6017c200478f8f521e3a7bac5b3092e19427b9c2870b5e3d9a7b8c1bd1edf00d40424f5d8b76129c7ae47218f6e1c841ac4f6d8232065c249802f027512d60de8035010112c6258851709690fbe1ec83ee9ed715240f24f6986120c041bc4f678be6180a7b2c59b0b3a007a7b1c0511eb11af635e87409e170f4401383e6836306c47854f5d87b23d727b0c6ed0df13d7e01384da9ebb010c1f74f5b8bb6013a7acc3d30ba212e41fc474b8e961e2e3c585ea9eaf1484228478b8ede1e2a26dc3d10b6612441f344d989b2147c26d4ef980d63be27aac48309ad170e24983e6894b170c25287ac81c70f640714f538ba212fc1fc4f51836e016c0424f4f800e000c0c243fd87b60ff218fc06508010c6e18f835d06351e860be855f09ad1e060a68549095d19962c686650f021ea43d0418d87060e344df4189831a003c0c44f4d9e9a3d3c6a082571ae93d3e12d82631a713d366108c1704b230426d9cdb31a920bcc6754f4b97de308c1798c109e93083401e82209e8f0e942a98f149e8b04740ae4f43802a029c75c470b8f2e1c2a7a0c5c70451128e25185309e7f04740b14f3d8d5a022279dc58f0b22186c3184f39811a037a11dc20f0bca08ea79bc6af0b0d16261b383ca8b0f162428a85868e3f1e9438f41e983a207a279ac55d0b013cce24286448f331ea43cc4f31811a0372797c30102b93cb61088273003d3cae1d683c48f3700442d247958f2a1e6a3a2c20f0bc21692366c7450f4e1b32794c4990f621d563d287548f5b0f6401c83ee8c83169434d86410a610eee1d183ba8d871eb436187730ad10f961e883e49e4f1e9c3a24f259e4a3c9c6a9823d1a813c9e12a82491a693c9669b8d650486352a791c05b01013c8608e815e9e3f05f42af82029e2b3c542b44f1d839e0ea40b581f29e37073c1d580cb03e91d961d187649e330e0c29b854f1e2f15ac78ac3bf1e271de43bd873283ff074c0ff43cf8d8a1bea0b2c1cd0ad212540ef416182c2001c0b243cd841a00dc2e2830d044d02261e7835b0799021e0448003010d3c46245801d001e135c26a85e30801100e03484028dcf1dd4268c7a50dcd100e1ed84d10bc6100a027c20f0471012602880f51abe03d402780491df2352a787c54708ad3c3632e86948ecb0e0c1df46b98d721d9427a4f0b823a062a1ffc3db07fd1e761ec820d008a007a188c4830a610c16182831106f11b763d486dc8d7b1af43ce4a9b953a2a6c29844cb8ede1d021ffc4cb07fd3c262ec8f008dc3124c4a046c18d821b82048c1d701213c1e3ca87649e0b0f6c1ff4f0187b6100277cc3db1e011bde77c86f69e0711a436386fc9e03179c2004eff8bca08e277ec20f04753bee1cd81e68e9f1d3c77cc7b70ee13bde0ab8145003d05460a08151003d3bd613882c683cf15240f34ef38a8e12b2778c3db08053bbe1ed85e708053bae0e88eea8f47083c2f3823a8e7b120c25946d58e7a1e8c36a4ee983a23ba2776c7b70e9d1c6609d873f0dbf1e5436f46cb8d961c6239dc7a90e751d6e3db875a8ea31bb43b946c78d8e1d42384c7af0e111d7e75787728d8b1b143af4eeb8a963ba61ca81e89dcf0e4c7684ee58e761ea43b14ea38a963a8a771c7170f4a1bba770c1d303ae037276fc7170f4a1ec276ec27105853b6e36487b29db3024c2ff8ed09daf056c1f684b486930d247534ed5817207a2769c21104260de2768c27105453b3e75f83bc9d9b1b1c36c80fe9d971cb4376c7af0dd93b2675f83ba8403036410047158f5e1c52763c3dd07be14c2152c0bb04360a92762c1290c8e12ba761c271072e0de2760c1cd0a7e077a75fceaf0e593af61cc814b1d313aee06588d49d7307a40f2839902c53ade29f86a08eff054c0e540e38b860fba070c0e1001a038a39ac6cb0e691ad635a877f0b191c4e3cb87128e1b1edc3864eb5823a007a759c1d304013ac624184ae9d5f1ebc3d64ead8e563aae3db86f68dff1dec37f4ea981260a8a753c39107893a961cb829e9d47074405e839b03d13a861d18381039a0b3c1df809b0e660784364c6c90de53a7e0e6809b03c23a7607f86d78dda1ebc36b4e9b8aa215aa0f3c1d1029a079a74cc1d103cd3a5e0e685390702077a2b7c1cf0aa60e940f9456d886e1142285c56f0a1615b21e0c3a107813a562fe83730a61) (q (ReplayFast.packedGroup 6 0xf6400f820f05862db41558839055a29a453d42ad85060a1c59742ab855a0abc1558b4c855b14bc292851d0a562a0c1568a9a96db075c0e980e494e329bc1b08373054614bc0ea83690a3a075c0e98b6d14e22dbc58e828908b20f6400f820f05862cd441c82b101ca2a1a537c52f03aa14740eb8f5914de2c7422b845907b2007c1078b35048618945b44a6f86c20dcc15190a294d329bc5348a6d05560a1441c50a383aa075c8514f598a5e14747ac8458a14708941068595003d2c661d283bc947f2c6411e8253147d2c6658c824714714286850825504922c62850cb2d047a2d227accf590a5e147422b90a104aa08f43128b48a143075c0ea879d15b93d6629781d50a3a075c107801f07b2116241cc1d503ae20ec41c801e83e305b40f846b989721ae47ac46058c0a182c2d2509f8d5214dc76786a28bf31a742fc8530a13b14e4807509b8302060c00f509987b20f74228509785b601c408150958a9e2872849c55f02fa07f2848c4690d8e1d82847c55f02fa07fa846c5392101422e29c90810ea215a2844c4730aa2421e29c90810ea215aa36dc6db0ef9421616d80750205420e05c81ea86a707d4148c6f70ad10a3e1488353051d42061c5809b03c141fe2a989a6a0fb39ec63c840b1d0941ee290845708a6010c821507989fa40ea83bc55b09fa1602164c48109ca1272162c2c906ce0b127b5c14d1ed541a61cc9068a0eb120439350738a8a3af2838c0b303c941be3558582a0db193c17c505b869e416a835c0630469414e82987b085ef1c5c17b50698296078a833c5c10449408e0949022a0cb0eb41a447078e421c1c146506386960f22830c5c10445417e11682b2a0bb1a9c044505b872a0f2282cc0b31dd5415e1aa82f8a0ab11f42c250538eaa1272828c6bb0ed1181e30385a4a09f01f408a504d8a0640ea804c6ad2011412e1c4864f0d4140ae1cd80b103c604f40a4807b1e5a40aa050c0ad01414126283903a8143028400f50478a42115a822c43908ae114c821c5bf07dd410675f86a2a07f12bc81ec52708ad40ee355901ea073054c25750378e3e1bea81ac5e1046d40ce03182c6a063121c093502f848237da816c6f50eb140ae05881e305460a740a485c1044d40a61c7853f0bfe1a8a813c3932005409624184d4a047191c18c50218d5a406a3d3c34f0f4d407e23e8586a03b054c18c501b869e022280cc05901c9405e35683caa02b1ecc39485649feb044408a829d00b23fd2809c60f016a0a8a7fec3b11ff940462f183fc83ef15640b983f31e0607da807c12f03bd3b7e76f82f8a01b1abc804500b82b23a62804c34b0111401e3aa8498a00b156c27e8582a0070eb41e550018d5e3fea7ffc2e30e413fee2818ffa9ffb03543d74ffb8a82160a7fcc5db046d3fde37281a49feb00dc0424ff38b8a088a372c6ed0dc93fc602082209fdf16f41114fed8a8a3ba27f5c2230442163c0018efc91731b6437e48b79172032c45b4fe98b7a3f9e01b82249d6b018475a4fe58abe07fa7f1c0651f093e2e24b8f8a8f2f018c3cb4023804610841f34fe1807a0892263c5c7098d3f560208fd49fbf157c7594fdd800608927edc067009d3f6602085c50626089a7ebc11d0616058a263c04507dd131626384c50a613f562de8fd38616089a7e8c06b1e113f3e0348f088bfb10dc2fe46cd8d9a01e27e6c05d01093f2e0db8f229f9300dc7a84fc78b8a089a7e2c51509ad3f0e2c78f009f83163c1124fbf872e3b427dec0b508a93eee0bc81269f73016c0da80849f6f01747ad4fb58b7a08921f3c49307cd3ece2e382269f63171c11247499ef212ec35cc6b90e913ebe02d81b500fd3eb601b82209f57017c0414fa98072020a7d3c14b1f4b0e6422dc54b1d31115622a851908b53e8e00a818a9f43183c3184797857a1e5a7bcc0571ef13e7e2b487250ee509e613c85a49f3b0ebc1e54f9b8cba12aa36ac5af011600ac143809d0daa0f927ccc6ed1d2d3e5e1af81e89f2b169c2f54f938f1217aa7c8c7270dd53e3e1d683c89f1b051c0934f8b8b660f9a7c4c3951d313d4e1d781fa9e5f0b940934dd580ba020a3d2c7a51baa36e41248dc29e33152c0f24ed78a8e3b562568eb98a4e114a69dcd3b195d3a7e38085129d2b15740fe4d3b9bc234ec69e4de180be3c126edc05f0f092ca621c8090964f2c9c59485309b7b177c778463f8d3218fc34b4d3b88be34ea3dbc09f003d1ebe2ae8eb28f4f1abc04447a58f4a37241228dbc8f4b093412f8db68f2f178477e46df8dbe37842028ddc8dbf10642068dda80031b7c00047858bb23bc20b2c53902c91e0e3548f188ef7074475c477987163a7a3b7c69d1d291db61e98f52823f047c797476b8a8e3b5a0efc1cd03bd07be0e781ee83eb073c0fa47378a963b520f0c1cd03c1076e0e681da83bb07340ee43e387a20f8a1f4c3d107d107de0e781f683e7073c0f941f1839e07c21fcc3d307f108061d882008e031cdc38046f58e6e1bd2374c7370dd11b6e39b86da8e531dec3bc46bf8e521afa368c7290da11aee3b786ba8e9b1e5c3a647058f2e1c1236cc7970db11c5e3d287168e4b1ebc39246b78f5e1ada393c7b70e4d1c6e3db871a8d671e9c359458d8f0a16323b4c7830b19144e3b685128ecf1dac28947278ece144a392c7690a250d6639383588e471c941ac46b78e46) (ReplayFast.packedGroup 6 0xab445d813111850ab609c8133116900965818021855a009452e82af0536008403582ad004a0abc14d802114ba018c1b08261152e2ea4232845f179e18845de4361855a009452e82af053600840318b5d150e119422f8b6f0c422d82157c2af16d2096c58e42af84c229a2012c02514690ab630e8025146a0d841568b6f04ba2e1a156c025055a0a6c51a836100420abc035851d00c6119425f451d965a2d7225fca8b04ba2a1a1b0c67706c10dbe1a6818886c30d8415685b7053600840018227004a28d42ed82af061a3f542ea837306d20b0c2ec851d0a561a341a584af208629b436a4361855a0a6c01080031f6a16dc1138013041a0dbc29584bf061a0d8225fc5b7055a0a6c0108003044e004c0128a35041a0dcc1b4836f0a560abc0318237058e17dc2d286550c890abe25f82af166912fe123824b16a90d863228606853700f414d42ad804a0ab41b08a4314721e8c0128251148e1a245338a310a4a1474295868d0cee135c52a8a63097a18ac529857f0ac628ba1b0c025055a14942958361163a29ec3d18abb0d121a3433b84d716562cc425e8b2b1666149428e862b1a7a15fc213856314490d8612b825316aa14bc1b0837306d23df48198efe86c314942978b6f0f462b0410285db041e16dc1b7852b16ee3f4434185cf16ba13745b9864507a612fc31d85b506c114be2ed820f16b21a343c943618cca22b42f885a4855b28fc59a8b1d0482290a155c6bd1ee90a6e2e0829b044900961558ae100ba00945728021149e14ba155c02515d2091457240258a4a14ac1b08191037606fc0da82ad004a083c77f8a5909ae3d6c77782ab156e2bcc57d8aa315de2c3402b8b20804b0d840da81bf0a4a14ac53e802516ca376a012c2ad14fa0f6c012883894fb0ab453e8ee1020a008253ec36114e206d433b861d14f90ab61b081b500b2017402f8a71055a19dc53eca7d164a2a0c1968bb495072c14232832d153d29f653e8a83158d0d861b08ad500b2017402f805b157a2b0453e8ac704922b4256ac36103aa074c0c28ab6949f0a6c5274ad195a20ab4541c46515a90d861b0800300660082539c15f06390d861b08aff010a059c292852b00b2017402f8839055a19dc26e8d3b164e08f45a18a7315052c9e5b08a73150d20e68508b6910722cd21b0caff0b82089414d837306c23fd40434aff810e0424010805d0c5629c256ec68d0631075e0848033010500960ea81d700492b2e18584ae955f14fc1c786a295233ab41de4a818e5a0ee253bc70b0e6129ce230845f175d29c65728aff04922b8252eca5d166a09845a44a5d848e093c5b446d593de284c169822d16690abe12e8b38855b004400985d516b10006000813a85570ab41558409083e2e92156cb8d1732104c5ca42ab855a2ea2010c021055e00dc1558ae504aa2b72157c2ab15ca092436a804f15c10ab62038bc685572bfc1568021055e083c52c82aa949f00dc85146cd82622a8a297cadd04a22ba2157cae50d9a0abc850852f0a4a14742958f09149d29660ea81d707b200e400f4a4f967e08f459346cd8d9a2bdc22f8a808d9b0abc57286cd169a4282366c37306d229ca157c1d703aa1e74155c52f0a3a114a012c20d006e007a010c37306d2075c0e98b2f16da0abc5d082ab1782008416180e508ca2a42010cb2f055e294c5b68ba100422b945388a7714b201440ea81d704a6097469e8b7f0f3a3f543d18eff17222abc5658bc508161b32010c1d503ae00943ce8020855f0abc5b68a4f0556117452e42ab95ca0aac53b8b2f0c3a2962157cae5165e29dc5b68a59055e091c7ad8b3e855f2cbc5728a7714b20aac7ad845d08be187429783730a4a0da428e852b03ae074c16182ae965b09745bd4a5994b214bc0ea851d03ae094c596879d08a52db653b8f0915fd2d9633b84d696b316dc1b7852b0bee169434186770c892d3630e82aa965f29dc1568afe964b2d3459f8465150529ce1618b6c804300840138a729643124c35c4a9b95de102c5794a7b84a609745904a6d94da10542058b9494db2e342108ba4804b00940108a6c94ef2b941308a3494e303e407a8a7694d7010c7a243f980a20fe2525c5f70e8920e61218b1c8d9b1db40c986cc8f272d941ed8b5d07b22d64292851d0a561a0c33b8b7309562ddc26984910972225236ac1d503ae3d92156c62b05572b9458182ab055a28d428e852f10710ab6535879305560ab452586d504c22a5c5b682bd048e2d2236ac2610daa2e640228a6984a62cb236ac0f508161b52525cf8504c22ea2156ca4b00de0ab451f4a4b8f26175402747938a3a14bc15585250a561dbc1b9836914d20b0c525825304c20974538845889971e4c26583e494e30024005836f0a5601145968a9b1641292e1b9836914d20b0c28e85250a5e14ac3b782ab0012002c1b78a7114f60f84525825504a229645238a9b8bb616ec77f85a50d06191253dc52f0a3a1162538c37306d229a41638b0514e2041c3188f0915ee11745794a7183ae074c1b9836914d203741634a4b9496011401c8a389497292c01b8b2494d30ab45348adc94df154c1a94a6994d20ab451f825304aa3bf42ed8a5894d3147429782ab107300e422c42af81ca2a6a156c51d0a5e075c0ea879d08b10aae1b083730546428c5388a6f06c20dcc151852f03aa0da428e81d708b2))) (q (q (ReplayFast.packedGroup 6 0x26c60b8816b136143de26886fa843f087c18d50f58422083c16150f387322c0c0ac8fe0a06f40dc1974b43862a2d0c11250f18472019c16050ef87522c82876c5471d612cd634d8b34a1d700ec01e831a84730b1c11c82c08623151c18850e99842304c1218c10a1cf000c06f4bb58a960e645da50e586fe0efa871c6fb16b313440d447378eda0e640e8854b1f4e1cdc53d8b591515438632e854921c13f865a18fe106292d0e18a85c5063108c65a1823113cd43860ac8eb0a1bf184431a50dd862e17045b450518df613440d2423185ae0b444e6422f846208bc828428b84d60a2a758c4f91d61436e2af8202a1b33afc1df50d78a8e1142753c3af1d4d2e865d08abca1ab0ebc1a44df784b237da07dc09b01f5434e1918720a19f14a428d84aca143428460b8d4d049e35d2864cecb077903fe06380fe8daf1b5c08146e58dca06b2817c53d219d37268648dc9205e3132864d0c9049e096c6db50d18a7a0e04867c13103bd433602c805d0581432e62b8dfd04823742864cc2b048630da863c00b003a057a1e4c3af079143160068234a187148405280909877091461d4cd199a2402450f50c1871e3b0285fc4890cce19545b650bd9ab20c9c6bc4c87990e095461a50bb9fb62cfc0fd50b98a02136285bc40918dd42d66208c570492321a654c16b195142ce16a822d186d42c66298c570d3e313a030c1ff00c23aca853c07f214e00d40f150af8a3e07fa856d0ab1492097c52d50ab948a2d5c1318b6aa1532d5c59b824b1489429e01980809e73016479c50a59e9e3c8a07dc6070dae03ea851d0a304ae092c69a50a3982608fc60850a1a14209341258c20a143354c1318c129fef0e3c7fb8ec09eff01647bf509f9c0a310412b8dc0a123016c0c55083875e0f127c1c2c71f060b02825c05d009d328e6518c4b01d2333a818c71b0dc5408e27881ac950f18345434cd185be039c66890232061411e0b381fe96071524581503f800608d27becf7d0b8608d403384d8a07311c4080503387420cf41de5031810e3052815c547207d408e4a680731451403e1c186a0a017295418d4ff58cba054c18d4fb18c1e0a82658c0c519613e56307829e99a30d346684f8b80b201840e14cd19f4e33427c2c72b1eeb3aac5904449889218ba75dc3a51641334666882df07063aec37683a106762a027b2c4c71ebf145c29384589eb31bb416e872d077d33467368cd09e87084c5b24e6d872e39b2668c2df19a20e0c4be833b1e860e847bd4f438c0e024c3078fbe9e833b6c3034eff8a2a411a777c5331d793b8634e827506f13b361cb821d0cb60c5a761c6110c613aee4ee8abd12f939b60a58cc689ef05ec27b4cd193f60b5c19d8d5a999701640414cc7817a078a661cb8d1d8132ee1f98d8899633b3437e4caf82ee40c25f6cead03e52fa627d84830f012f9e0498f0e979f14fc3514bc7875607d25e2ceaf0d4507560ea82e51d852f0629f838f1742077a5b9c0d916e52ef67088d2f064a39b25dac15521052ebe665906b1bd92ea606183ab15c92e960708cb297433b6c75b4b998c760aaa5cac14302aa007a5c8c5591e392e3676583be970f426c0ff4b7f8eca1cac5bdceab1e352526049860686e70db41af837304f124664a4817312312dde1b6835f062d2dce06b801e96df04fc00f4b6d85ce1912155c2ab14b92da618b8319108f01041124845908a211c2d24b6585ca007a5b0cdab04b23522348c65b0d212d761cb8ec31da60b9c2d24b598286007a5aac2c3167e0b1a5a6ccb1195e090c65d42799da609e41bc4b49818a1e6a5a1c2d705ba26ea59fc063009d2ce676583c0966b0b9c1bc4b3386f23b4c598c2750b492c361cb8b0c965f08741504b2d95223c72595c1ff1d66018406f4b279d5a0ee2592c05d04692c86062855903e92c7610d82a0961b0a7c582c2ff06f12c0e0ac81ea95ff0b5c3b24a478a92291a2fec2750bf92bee1d08ece95d31cd41de4ae58aae07d2570c3a503e92b561cd80bd05452b461d083bc8edb0e643b64ac782e6155c0f94ac182a612c241cc2df10712af629f908095770e841df4ab7867a0ee2551c58f0cd52a7e541862e952f17743354a8b87323a62543c397043a09c414f4a838c2e18642d241f7875207da09dc8bb205500b6016813a855f10841574a7d8706427a53dc0051e8517262e48f9483e3155c0f84a6d870e403a1f3c02f07cd181e1c7860694d3017c0eb4a678a76412a531c4211ebd29760178f8a8edb1524805405780ae1db23d7c3af0f5d1cde0e887368403074c1004a59872a079a52ac0451f61294e0228f40949f0ebc8474a479d3207a40468ef694870e3c29f86ed1d5e077c8118eb6947f14ec098838f03bd076e22884550a4e024c259812903b528e62a184770afd28c61bf82dd0771289629e90809187197425748bb816241a245cc0b31ed522d62a785390ad120e619d83c08f3707d445c81008003022c01480008f27155c0b681f28dc313a428546d58aba1ac42c246bd8cba40e2303c53f03c108ee031823a8897152c0f4443f887e112c29845f18aaa120484884c282771254179813a8b9f11ec6ea411d80b604740d7818a8a5f14bc2e78261049e330a2e7ccd1048e331a297cbe717d209245f6452b80c2063a28ecaef15f6101c57944bf9d7623a21b0c0130f350abe0d086e0855b) (ReplayFast.packedGroup 6 0x504657509d870e4272507c399172a3d0c18e493b9276283c2778938927713cc276893a9cdf0e047374c3f987e46e28f8cc69083632028f7c38d0d4147b61c581e0978b0e0c5e251eb8a023bc27fac34d1fe9225627384ed112939be86481e09bff04fc7374c3b987637fc1238c589877097461d51e9988a37bc1258e1ea3cf154c2a789b2a3cb38cc624840b1c75129e25390d6a34b154c46b5187874a1e4a669c6ed0c0e024c1cb82a306da290a651ca430c0e0db47544bc781862f1a64ac7730ad5323e0348ef097cb179c2d240f7992a03dc5f280f5191d324649184f313a92fae6698e4697bf328c5ef8beb01ea32427ddcfbb230d464677284d2a22b44548d28be501f232da86cd0d919a603e45f54e379c6e102c71f4c5f98be394462582631c49334e86c8cd29ce739cc8c851e387023c5a8c8cc69232232028f0cc4d188a102462351df8b1e3bc25efc0eb01de2f7a8eec5270a3212ba8edc38b03bd476616889cea3af0b5c16e89bca3ab284c2768a18a3a73c4c1e051c5841a47128e8cdc9060e2dac52290ad849e2cda855d0ad2155473e1b68b5485cb001c172814716852c0e1cc8b02a38730fc8e14d65982a359412d8d369f1b121c7c651cd80e606aa8e5cc151aca093c6a5465785ce195a73cc4231cf147260af831aa30f461c45e50ada15a09741308b84a38f0e040f04e739ce639fc2058e88a38b084414f5191881231c2739c417084639ca799d19105be3cca8e1ce251896095c6e351c1898e11527ddc4f309da22fa737c48b1f752576737895d05ae256a737c2dd05a2258a652c2850506329262fcc5f04ba097c6404c5f98be098473751bf9892092c6f945b98b7216f418b51bd8ebe1a828ddc8e511da0b3c47e51b99b8e37d41208c4aa36f19fc18e51b587323d0c18c8317041a2e5261fd1b5187e08f461751b584a6091c6dd51b38a9611428d8c3a11e2946be057801e9f1b0b947c651ad8b823f9a7ddc2e51f7546ae1d283bea3530db41af9104a34f295425951a5a22a03bc0798c1c9e67233416c91908caf195c799431394aa12b418984aa96670e5c5994b6f80762dba8d1ce831d1a105c63b519f806a2dbc0424c97806a0c725edc333077903de07780eb17b503b607b80ed233e325a8d0c1730521467e0748c1c81db03b40788bdaa33b017c8cdc0370105466637b81f281ef32dc64780f717c9445665991151ac10a462a9829103e52c1601b8cca860f0c1c582519783860c2c0e4518386da0d7c18e48e7847e34da46cc8d911cd3b4e7558f1c96cb3b4c5b28378a1b303bc0798c7691cf460c4db82db11cd236616f88d892ff0e0c86c900e889702cc22548cf919e25fc16b88cc919f0b3c16e88cea32b154c1d291938ad61bdc0fa519193060b6c469518f952207d28c6c3ab14dd462e16982d912fd0d4e2a983a506a5462603a90b291b30b4c16c88d8a30f13bc47f518589e601cc23a842e9f47153c260400d801a3e8a8c1c2d5059a23728c0cf61158d446e329911aa2ff0e944da4709859a45fa146c709051945fe13582b4a2b729548308f4908a9439e09c912722652f3e1c786ed1d5e181c5e7809322b526c617191628a57294c11485c108a1036e06d852a923326c448c4149816e05240f14c95992a30540748cb2800b0014873517d806e01fa06dc015001e036a8b6c235164a019c0e04ebf8a9605248b643bb87060cd45338ebf0775407632e901ca2f705fc02c81c8970f157c5c34cc78736331a0f7c16b03dd45e61278dfc92ef04bc4bb51778abe3d528bac00f02c5414682881f2a2e7085c69b511f85c6447a8b8c041053945be094821505e945b605c81e4a2d70cd44ef516987061a8a76fcedf22c1459e33386690c0919062f18640a2cb1d6c26142c982660b228a7c58f229d458e13583850d6d3e761ca8f9c95ab183c56a516187121a928afc33905f144d619a8b269d8344d4760511f870e447c899515d802a003c06f515b8bfe0a827ffc3a71ffd1bce1d382e30de545661c3812f224e29b2836c38722663b8c83651578c86122c17451558d4e409a338c6710cfa1912115cec11d6e04a41154977826625da8a9d1331db6299a8a8c343219229b2574d13915d1453e2c8861aa23f04e488f514d875e452e1c983ca8e470a0439042f785ee1c8a649c1391925452606281f0a28f17642d2422b8c8e3ac20f7c3a90e363aac19781ef045603041604b5996b21bba89cc38f2271451603780fca2870a7c01ec03d228316f4113513f8ca63cca89ec037044d44ee0978ff6a2731bb47578ec105e23ada836c13920d944de2ed8b3ea26b0bcc75b5133870e14f409c81dea2631cb45684ed9871e14fc3768eaf1db144be01a815c958f0ea45634ed98c0e3b64351512d8bae19aa895c6ed03bd44a60228fb2a24f1bbc38b82f4a24b003c0ae512380b2037a890c337067627fa88fcee305f14476003800f00fd446e32c85a49f8f0a8c14f803d1f8d1dbe3b78360a2330f7c1ec84aaa22f1484759511581e23052889c00302bd44467908b42a21f0c640208316a21b0b1c16180631e61442e00c800b017d44261f6815b1de5429e1d890a6a20f151c22c85270965429e85380d900b607ea882cb43006e0c52881cecb1461440619d833f127933fe19f8cfea1ff147c10150fd84ee029c59450fb87420ee287cca5508a9)) (q (ReplayFast.packedGroup 6 0x16402e82c100f6004c34e869b041a16942de821d16d60d2446c4055806e01ac1ba8363010a01541ec8595044a089c08b81d705461324644862b17922eac2038b9a899302141b1837109921a045808c8d07b22bc208bc36306e22e4c64584c90d022eac050cb9b080a2efa02ac037010602141ba852d06c60dc402a811701422e9c7409128814314b41ba80370106015408b8015010a01ac1b18371041a2e4c7b881bf14ca02847f0822094cb00dc042806b0a5a0dd40418055022e2e4c0df8091019e41ac5328af1080a2bd2532cb63170209145a2411783ae041c0484055806e02140c8808300d60dd41b1836b06e214a4106801f022e29945d381d7020e3844175919f024e06d48828239054645b4221805516ce2e0c1228b4680ab2eec5a08a75151e2e3c556820700aa0f4424980009777101c59e8b5b048a2de25d3c037010a01ac28d8529172644a435e84c697272e4c73b8ba7080a2eea73bc419080e2e8a5c9cb8f172610345cb4e1186ea0d8c11082270b820a8a532cf511ee2049a035c06b15e23844532919d06ea0d8c73b4e81894a132273bd01314a9384603585e31c222e6c71cc5e3041a171c5f28e299696091c5b54e1180d609841278e111df22cf2708c20d0b8e2f9459b4a65841a01ac52685c714672f9452085e314b619061248a4480d70f6c34e852d06ee148c28d820d1c22108c0358be50c8238a4034805f146629041968a649c533844211820d00d62f9420f841b1c52290434e83db0a46146c29683770c82299452b83ff065a28ca714c20d07b62f941ba852d06e214a401b919d010a08947148f511ee206fc093801f014202440838b45159a0c945c04e2996ce09245a344c99ee206fc18c406b9c22107c2118fc300d201ac02f8a331482295c19684c914c9386e1ed83750a5a0d8c1068a69010a0244151801f1bfe0882708c5e31601383610382eb010a06441e883750a5a0dc4294810702122a6453c809100aa007c8cf8117024e2acc0008f5109262f222f1c20d0b7a34c2264c69b0bc613225f2c69d0d360f6c5f24e0980823f5a6f1c40914b9377e1ba8363088a34ce22182a29a631a7434d83db228d1326264866a9a4b105c2118b8e995b2e0c2098b7c991b102457a4c8b9916103c20d8b8e99172e8c2048b92991332242048413172d32265d3841f171d32160d78f3e98eb1a7434d820d07b2171c2d24c6d97562e6c2058a5a988316ac2d48b9c986b01748cd474b8e963de2607c6ad06963e3a5f1c5471d7212ca5ded0e904b6093c69a4b3182622d64817479988f61e5630786328f230e942a98f168edf031423991948ec71cb439986ed1d5e1ca43a4c1651d6d18e62ae83af03fd173e0b58f1d0672438a266c7490976162c27a86510f321d8a201c5d70806000c027866f240a100c26680390cee011484f824b047e30d2267cde31d0e39dc20c8e8a899b100c90286750cde133401b84cf1df2377c12885ce899f100c26680370cea000c902866f099e34cc6ef45cf9caa39142038e38899f175c78044cd8bae100c00186750cde31b43c88f01099d100e2f785d70cde19d42e784cd0cda481431c8791099e3be4201876f1c120c94692476f884234c2267ce7708423a2a266c66f0cea175c33685ef240a173c31c84cd1d163f442018d30899b17bc33786750bae19b490285cf0c721e4421384cd08863a1c7278fd1048e3842266c5ef07de151c90286770cde1e54312843b099a097472244cd8bde175c8088f090cce1334267876e8f2b3a1c2018fd117791e463378c751fa219bc620920508060c94607463998da0f641f7848d190a103420a8c8d18fe1114221862517c6322462b8c8b050e16b42f986030f221e541288c35041a450411282eb072e1944151863916613216642825d1ca931b66368c8508163a02636c407082a31b22e7c6750cde173c6568da71bcf101c6c34de39bc63a042028e909bc70fc420692029bbf377c6f34d33847e09447148df49a5302cc22a4cad8bae19bc2008d928b9f17bc902866f07de173c6998d29195a3fa46f182511c3532b623d85470bae19bc30784570c660a8421b8cac9a5319bc7d58dd51f52383402d8d29064a4812699c5cf1a65386e3d48e449a67175c902866f1a6602d48258fe91bc6094470bc23f1bf9378e3d48de29a673eac6ea8e0d048a39122e7c66f0cea48142e78e55048a3edc70b4cada2823efc30d45cf881a32b42e74cc991b235aa656c66f00b63ea423d8d9c8b9f19dc2eb866f0b9e412c5de45cfa40a19bc2e7862508f6332c66483251a6611946564cc99c361194664520980b20202903c19b097613d2902c66f0cee35e2265c02b09963dca733ce67080e3982901ce7d080e3a1a900cd391a9a090460b51ffa18225b25c6cb8d1d2d34c669883251c2d38a670684071c11375e09484b09b97149c28c84aa8aff147c2bf4c638ac634f2618cc3118c638a41298dd698c7097412b8dca986330c463182512161444e2a384aa89b7124426d400f801e444a0eec1dd23fb1d442b34ddf9bc6101c6ef51fb8ea6159a5c3c3af170d47e60b583a905211d7e29f85650ebe3ada79bc5071e6d47de8608f6103e547d65368f610f2547ce10b8d3ca37317641fe505394ce193c8294e37870e077a657ce370846105c7184a7b83a229ea572c3a915c90f261ca83c88283) (ReplayFast.packedGroup 6 0xa9c0dc80a117562e6c52d85af15ce29a426582b08143178c5288fe90c4a02841558bb083730a9c57c81bb00a20b2c5d5830d03722ecc34f868917710c360288b7d00a209745af42cb854e178c5b582471df22d2a158cf87160d0abe13090ac854f0a9c57341b98d3617147ec81b8855700dc308805506ea148c1b58c351996020c5a08a8f0596016c15888e9040603144c742a795f206ec2ff82a7055600dc02f919d020e028470d91df04490aae153826104923be452042a780a22bd20ddc05100aa06ec5c78bad0b822d7c3158bab054e294401b822705d6097c5be83cd06162ecc0358aac854f18ac5d5824d84c22d7a0ddc20d07b6178c0dd8b9b179a17045f28b6b1696091c52d803700be4674706822683773be4573824915c506e6342824c80d716ac52e82ab0e76162c7c9405795322a241248a8480a3175c02b84df0692015434d806b03722e6c52d8051037617147ec90cf1566198415781a109260c340e386b9170a2f541258ee5169506ee1a481b9173601ac52d805700aa2f4c2488a630e721cfc7938f071ec6481c5ea8ad31dca38a20dcc06b037606e452641bb8692015c26f806b0d3642ac0dd85c51fb2093618690cf0cc106ee02b806b0b9a01540dd8a6104c22dd20ddc49107c501ae1a4806b1fb20f34580824d03762aa412f8aa6849b0d2403583cd14fd06ee02a834900ae2c042e682a680d70d24580805709be14a428d84ab006e01541ba836b0b9a31040358b9d049a3de456c81bb14ae2d441248b74837701ac0dd424d80aa1d1c39d83e7156a09340ddc1bb1715093651b830b0bd617040508ff080d731042e6805700aa1d2c03583f1049a2cec12f8b36849b09341248b5687e30fc455f824915850fc601b8fb880d7015c26f85290a3612ac7c0806b07e2124424a8b9f15560ca48258b790b1e28da1f8c4bb0a460fc426f852909a60154510406b8a460fc402b84df0a52146c2558f8109a600dc02a837506d61e1c52b8adb00d62b1252bc05d1f5e041c11c8b248f0f015c26f8f8106921a5202bc05715261d06575825f15cd06ee12f8b7480af015c587867906922f242e68bc914ae2e5c02a851b0a5200dc1e684ab17961d045588f6f061606ec8ba47418b561d022f5c037061606ec88e816287f3001c001818a837309845ad405794f229d457886850692015c0dc83f9091a3824585849715490fe61fc85d10bd51d063a08a5c8bd701541f1c5ab0bd61e2439d83e287f30d2402b81b91f921a142e883d300aa146c2948bd314b616cc31d87870e723c9c1fc84b7151a2a542598a370b1e17047ed8bcd1696081c35a85f317a2189c34f8bd6952b2504284807108fa23fa546c48d092e382455947878b66015452e8f0b156612347044057960201542e885ab0bd61e1c7938057157129d61a48bc914f229d452bca5704c22d9a53cca8d15f9132e2658a78951b2a34549c34916012a3654685ab0ba20d2402a85eb0f0e3c9c02b90ab1f922ae2546c34914ff2e6c5bc825f16b529d601b8b970b56174402a851b0a520f342558bcb0bd61e243c3873b1e4e378c02b8ab1159e0c2c6424a3780823f4a1a4c5ed0b7a015434e869b041a22442d240a186ea0d8c1a4406b892212e45104055814229d489484c700aa01ac0eb8f5d15ea28dc20a8afc94eb01540358a6595ea28dc2058af08baf14b428d8453053611420ebc3630a360dc4294865d15ba12ba050c0a11601045e6928a5108122932050c06b00aa2bd420b8a3680ab01ac1ba8363006e015408b9141044244a411385c101422eac6458c8903ae021c1a4c1090545075e02e805b15922d040df832516f9028608b9129006e450402a805b00ba01ac0508e110212021c5788409080e2f240df81d68143322c050411780aa0164035811700261a7434d820d0692322c5328ba3151e2eac2de85d70b49299602a806b022e0d2464580130d3a1a6c10680a10b7a12962f685a48693015402e811707c2295463a8a65010e129453f805900b629d41a44a7f968a10345a381bf15190d260438a7f152610342078a95160206fc33a85d5069129d62528055022e295463a8a65010e0f8402d845f159a11945e185d516020c9453a44a580d6015408b8a5518ea2994043805917462a3c2528bab0baf17542eb4a6586ea0d8c80945d788c22ec2221c45d1539045e035837506c6045c043810915ea110c2048af11a662952264cddf14a9110e035805500b2017402d8117010e042457a837500261a7434d8363041a29945698fe90b7a0a8c2d284430bae1754562840709921a345674a6595ea1a7434d820d14ca2d2c54285bd0b4a17542328b4e94cb1a7434d820d14ca2a642de85a50bae0cb45504a6595ea1a7434d820d160216f42d285d508ca2c1a08bc05500b60174009806b0d3a1a6c106811716822b242528bab0b7a16942eb832d176d129602a805b00d62b2402e8b41064a2df40df8a64822f015402d805d022e104c2048a7506662a34192836306e22b3c2528ac4951b0d8c1b88b47167a12960de84a494eb0d8c1b88a65037e06f45bc84a5894a0c62532c06b0a3614a46448cad098e0f34565411780aa016402d805d022e2c042eb85d5069a13261a48ad708ca29fa1a4c349150a0c94546434986922cec1948b52869311941928b8883af2b4c5a583251709045e1b5837500aa)))) (q (q (q (ReplayFast.packedGroup 6 0x15f61db83d90afa101c6ae457d87b6357a267c577099e0f6c20384191b11133e1ed83d9099e15dc2c5857d0016004c28e857707b60f647dc8f6f0d0619dc26c84b10b0e15ca2bec57d076e38c42068e328b170f6c1ec858b1cea1094738458b8826103473d457d87b60f64733840d1cbd15ee1d8908e8af3145474c45778af616540058577044e004c28e80850afa0d342bc80830b16041c3128fb70bc61ae61228d728bc738542328cc48b17002c009851d010a15dc2bc8595044e166c1a6858b080a39a402782451c1d162e2cd801307b2398c02782451c0d15f61ec8d7f0af610246cf457b87b6362a2bcc3db07b215e42bd8e3c8af3002c009851d01060f6c1ec8e3d0af2041c3128ccf08ca394a2bbc3db0aee362a2bdce51081238d22bbc57707b215f42bcce47080a38d22bbc5770af218ac2bd457987b2367c2048d7e8aef0f642bc85771b3d15e62bc86250af7004c2cd83db07b2162c20286df047a15ea2c5c59b002634f411e804f1c1d15e61ec85790afa18cc344858b080a34f41288e688b1737741288e628afb002c009851d08f6020a2bdc04f1c0d15e600580130a3a020c23d86308aef102412a8ddc8aeb0e4c7c74573912a2294271889a8a3b0f6428e8573082a101c60c45738a3a15cc1ed83d9084235ea2b9c3db183514761ed83d91afe362c2058c1e89970ec475944bb88ba36ba1f4c1bf11210f7e2a1909883af074440741bf87b60f640df402b87b60f64448802b037f06fc1ef81d70a3a2bcc20284ca87bf0f6c57a8409080a1e1c58041d787d206fc1ee83df0976075c2b985790a61075e1ed87450f0e075a25dc3dd07be15d42bd853087d306fc1ed8d930d72101c2658da6837f12ec1ed83d915e2361c6bd8aef081a178c6bf41098026002c042402b80560f641ed8d7b11221d2c3c38d81082635fc20b8c190026002c6ae808507b206fc12f8d6c805722443a5878700261e7420584070812365c6cf8c21108a35d401580930212181c25a86ed0dea33943b987b50a163adc178858a805722443ce84090e961e1c2038d9f081630844228d750026002c64c802b10ca12d47e5808119ca34140c8811907d21dcc285858b0fb2454c2be889a87d315dc89c871907d12196448879d08121d2c3c3847b1b2d0fa675785771d6e16cc1f448458026002c050479d91220f6c3a587871b1a364c20f8d8b07b61a2c6b7825f1abd1e1e1ed87871b1218b46c947878f0e002c20584070f3a369c61384030d1a36d46bc8f51065234323cec787080e1a1c3168d948f0f0f646c3862d1af91d2e44883db07b21ae439c86870e8a35ec2068d7e8e8b10642028d8a8e730f6c1ec87391af6103c6c04739880a106c6c646b987b60f646c384051b25168621190b68afb151c2cf859b0b2a0f742d083d90afa11643238ba10c1e21122bec3dd07b20f7c2a384b308b204a42ff857d21811906104820b0d6d17ae1c88c0e8997132c57b8af90bc6367225dc5eb09760f642ba857b15e22bbc76345eb87b235f22f1c5790ae63b1a2ebc6ef0eaa126a2e6c7730b5517161c883ca8b5715442b4458b8fb23344432457d9db62aba2bbc6ed1d5e430424b8eb6899715f4589857d0ae215dc58a8ec689933d0455744bb87b2361a249cc3b23d1110e29390d687e301747b743e7892e29741788718836b06d484843e39a7e358c1298c1e86ef0e5480143498aba160a186ccaf23c1075e0eb8d9f1b2a103c6c542b18562340425e8d90856312ec25c8d0a85570aac66f849119cd0aae24a84931b050a9e22f8cbe849b367c6b1825f1ae506e612a81b883af075c6cb84131b11075e212840d1b1906ee2a085808373041412c8e22820b39ac1288e4880ab44a432e84c680a3014402a8af880a313240284057871e3b3c557405580aa01448948a55098e04141ba83630372054c02b41b986c60dc432e8318820b014426380550b8e29541ba83630a520f3451b8f77037e015e809808680ab014402a8057020a38e40288c751756176c5af82471681041602b8055049a01448948057041a171c5f285e90561015e02880550b8e08345198a5080ab014463a85c707b21a7434d80550bb61d140288a5508da3e8202ac05118ea015402b8a55020a17543078bcc820b015c0288a5508ba183c5ec40558bd2014489482b100a9015e236805118ea17fc0dd81d700ae0a9c52881bb03ae015c52d8a45037206ec02b80510b8e0f6434e869b0e8a0c3202bc1d700a229542ff837506c60a8c63a83490556178402b8bab16be09245a040578556014452a85ff06ea0d8c151810518ea17840eb845f00ad0aae0288a550bfe0dd41b182a305560ddc082c051225201141ec83710a52083408242ab80a229542ff837506c60a8c1a482ab17610d260288a55016a4672155c5ff00a229541ba836305560a8a082c059020a0234798807f0f3a13dc5b781268557014452a80b5233a0aaa0ebc05114aa17fc1ba8363054606ec63a91290bc617541a484c7016a021c0a981d686ef117c221434994a20c3622e8a5e859728dc7bb42b180de0dd41bb836b215609848e841bb8bfe11b40288c750376178c153c5df0c6106ee0dd82a6855f11745b842a7960e117457a41bb80a231d42f085d5055e38a2028c05108da175a0dcc249148102860df808480ab1904520405180a2015457c81bb0bfe) (ReplayFast.packedGroup 6 0x224400e855d08a5007644881090a0613f41e2801d0026061c0df87eb10f621dc412816d07b21884564880c87b32244084801d0a06002c2a280b30ef506fe4488109037e150c229857115961a341ed801300160f640428719157e10742028c1a88a706fc3539054822f114c08b845e8b3701c40804595875a3b721e2c6ad0026166c1e28efd0b2a002c044834b044e22443e78f24889f02c414e43c5a04e167c459883b0fbe408440183c5089e11b429b8819109e4204528c09b0de21b6484b483b88f6113a404c38b205d0f7626f8109151d0f16810844f08da0f142cf88b307b6004c00583d90a6e200c82c854b152a1f7c2a68081112213cc2b38777109e1b641ee862b05b60c321eec3dd07b2116404990848f9f1a3408447a58026002c04045338f4a14cc1288255047a380a299caf5047e37da25ac6ad0791117e5328d9908ca32da229c11714ca117422f8cbc889f167c45981170b2a004c00588910212113c353901b0c6a200c3468225010a01dc23783db07b247945858d3c889f045c57c88910b3e22cc23785ff004a12d4448810909be167c45983c508a6113c763854d0a6e1f3a229c4b51122042426f859f11660f741ec84530a6615443e7c5650ee63abc3518aaf071a202225ac8910212152c1ca8a51096a20ec3e787de9077004c55a47cf8b3e22cc23a86a702120f6c1ec8ab90d1a47947c7883a896b22441ee83d9236629441ca854b0212167c45980131d3212d423783db07b22ae431487ce961f14dc239856a85070a241418e4a9617094462e4af98d5a18ca578c6ad1f390f161e2851c956b12d474c43c586c60dac1e2868b0795167e357859e9537103c2148c648b3f11dc2cf4a65822e0f6c6c48cb508c2363a2cfc1170b3e147241bc3db07b2299454d8ec68c43147400e800b0a0e140c0af459f8c6a08a63468088822f08a431088b30a8a07442cf8ec715e220dc3538585022e2242456c6ab0b0920de31083e987d222ca2cfc62111661474448857104522ad456543df8a7612040999052822f188445983db0026002c1ec862508fa020408b42298c4222cc28e850704521884459847707be183c40c83d907ba150c229910b15f20f641ee854308a6024c28e86070dd63aac4428803106e461c27e88ac84531884459847707be183c00585950c3e166c2cf861b20060e44114861d0026013c7924b078a06147257ec94902212be631088b30b3e166c7fe861a95ef36e46e1824718592bd66f682431c4d2bce346863695e318844598aef8a0e1472575c3950d4e400a547c88b09de1fc2451c6ad06ed21b659391868f9f39f4743840b18fd1d166e88de90492370239cc86d14ce228a36fc6df2139077627781dc8c43167c2cd87450e7211ec31286210c362b8c44887df0b2a0f6c009800b07b2020c18682db109e0e4c1388c0f044e0a7a39cc74515c61a9c80d87451122042439c80130016200c0428077157218743408c7b0d3e31f23a2c73907ba0f6456c8ab50a961d148d984530c3e393c7498255053634f23a2c7390c4e1d14448473987ba0f64236873923661f3c0158a8e8997035426547cf8f9e1a9c1ee846d07b21ce48d990d70b2a004c0058fbd1032228c35488850c6e406c4488803218e04243408225010a04c43468c3100ee1a7c5fe4ae38d52221256ec09302211ce630e8739112129461ee83d914a12a6e1ed83d91535045e08b8c6c95b70e2c14381e095b300ac40c4ad780a20dd41b1829e94a3152c5284ad38a924462567c53915412b368c38ead16312b2e39c83db07b235f46c484091b2d2b260988cd48f2314dc1c18790958b47f4899474587b21d146c34ab987b60f6455c907d08122b0e20b8c6695830e843c14abf87b60f646c48d7d0816307255cc3db07b239c42d08e84956b0f741ec86250c3a46ca372d02f02621b92559c77d15631cd43ce4aad8a6e2aae354900e95533c4c1de4a9b953628d20dcc4ef0ace1d44817410583720412553c7711d562b1a3bcc5390ef120ee16d82d510752a9609985ce9543159c3a8909c953b37ac72d823d1c392a6637b85668f9f11cc23787ce952b07442a58ec695270eac8fa4a8f88de203a546c33903592a2633b8636950b0cfc10b8a5a94ff3b4c3754a798cba14145604a75842e0b646e14a69a26640b424e4a61983630642048c2094bf193c6734a5b85c6456252bc3dd07b2152c23d8a518166114a526c64f1a892906282851c9467085c166822d1b6d23a62b9818a914b0e441a590829137152c83848959ade305c20b8d7490cb102c61048459b9a36fc1238c328fb30e247648a668f3b0e0c81947878dda17323a5c3af20c51d161ed8d930f0e10246d546df8ea2142a2c5d0a3240115f6353901a8aef1dcc7578a6683bb04c40ee451d82122242267c255047a384a084c4cf0a3a1ab480d81088ae70ebc7ef44cf910a133c35385770afa10342b986df0f0e162a36fc5770afa104c2b984cf07b218b46c0457d87b215cc1ed8d7a8ae7133c3538577080e107c20c83db0f0e3632267c577099e1b7c2b9857c8e3335b41db8d5c8dbf1c6436f45738a3a004c7b7800b1f72020c2bb83db07b21a0c33b847d096213642b94719883e101c1ed8d8c8dbf0f6c1ec8d81082635ea2bec57d0aee0f6c6c983d91bcd178e2ae85450b0515f62bb83db0afa35bc1ec84071ad9)) (q (ReplayFast.packedGroup 6 0x5c05f801b02ba1f9c3dc87e115b2324c3f9407f8f9a1abc03f855d147101fe00d8011168a06143e687c30012005c22d8395017e01fc3ea87bf01ba03da3eac7cd0d5e0224107820d0ab6401428b84d70cee3c9222dc7cd0d5e1f0c5a285970012004400d85a301022d2c28184fd0cc2058c1f787ed0316125c22d86391fda221c3df47c390221f323dfcb450f861ee43ea87be90230e4c3e8c60f23891f365a280090036204440e81631136002400d8b45103a058c2cb85a30cc2297c4088b570f721f443e6813303da2c8a52fc81116ae2d143e1904d0012006c0b1889a90232d142cb80090036168c0ae881d0cc22c2c4348a5f026604bc4084a5f99ce193c44f47bd8f861ef43e8812f14bd20765ab904d0fb51f36004801b168a2d7c281816309fa1f343e18b5b10391f36008859d1de2165c00483ef11361f4404087cd026611dc5834b5b8d5615745ad4b5fa0761efc5aec6ab0bc52d6e2a2905496af165c0048b4516a6140c1f7801b02c6168c33080e7002202043f68497110f01cc3ff4497841a30645f78f4b1846125c42e47ed8012006c0b185970b4619843f6885b110e04cc52f4b538d562d2a5a8c55d0022005c74a81ff0762037a585cb4516161fca5a7c683168d2d165a286a70a0e2d2e23b8586968b1aac5a24b47977a43a46a982411a812d16107820d1a92356411e8d6a96831bb475791391d8234e259ec33516772f3c8984b398c1e115a3eac7d50f7a14fc1d491f4966f16740088f0096670e944194b239066193c0c88011003606140b58cd8963f1bac7558b9096171f9c3f087e915a7193c5694b07960e2c2c67c841d19e92c2e205841119ed2c1e5fb8bf5080a2fe2580c07320452a0635b8a8095f30e1c8a84af595ea0ce419a87e895eb1f9c19e8856862f002400d8213041a0c5c18a865d02bd116e004801708b602fa577cf0109b1201e41e87e5025e201a473c8e715c52b9e14482871a6d293610b8a4c95c7083c1068adf9a72353411e8d5a91cf083c10688e71a952b663f0809b0fc92b4e19a911e95972b2c6048d1f033e335a565cacb17f206646794acb832a064c62e4739858e1ce41604ac9858e43d43d24a91952207ca55fc5530a7213cc5504ab98a761c9255ac55d107511ae2aa847107e611aa558cb7b0dd52aae590847319612a7e23a850a952b05b42748290951f0ec406a81fa950701cc0d64a6b8db604023a0c4e90ad1018675980610e8129a62a7884e94cb13a445a4a5788de0fcc2174a4b870641041df47538702026c7ac91ec8d871b0c533449d89c212042b38753093929261a681c484571bb4757822a948f12bc53584aa948b3aac2b74a41874a28ee87181f286531bb475790c11d8a1a8214cc53d027229a214ac29505320de2193c329064a37ea046cd19064e344201dc08d0076002a507ceb311670d6c0f4489194aa441a445c2dd16724202442c0651e0921ee6cd8cbf01e2309243bc45514a634f2427c5350ad1000686080010c0d20ee2a19054906f154c8cc85668017002c75a482580162e1a40cc00b2369203e0058a0e901b002c599480380163d0a3f8c00b16c91fae0058b6e8fbf002c5ca47cf8016446a27bc00b09ed1ede00591668e6f002c39b47a580162dca3bdc00b16b909e6005827886e7002c1b947418016291a39cc00b14951c660058a828d9b002c54f46058016426a0a8c00b02a116ae00586048b4b002c77b413b801604ea2b8c00b1e5914b600585a4803f002c00f4529820e332a28dc481094b14ec82942af855e15c43a043718e6a0bbe19a8ad0855f2c0458a82af0d0e2c542b883710cf6146c29484a50b7612ac2968b6716ea0bbc5228b5b09221084501452d80a214b452482511475129602884a5041e1b342d5852d14751b3610790a8894b002c34d869d094914b6028825304ba2c8a1b8c05106c60dc41b042af960215c458a805106c60dc415783618cf60c5a157cb1516020abc343805b0cf60d8c28d85290a5a16ec01c83ef06c212ba296c52d0a3618a43168450855f2c542b886cd0cde0aba366c68716290d860d78f4508960202177c05116ae2c7c1778b74855f002c294852309ae376c1b581ff00a21a741ba869b0c4618b42f785ed16aa412c2d28361002e039469d85ab055e2d7a310c975140a454c51145ab84a208f459d459fa2c61cb22b8cae70ae22c0412a805115bd15c63448b14855f0abc5b1451d88e63a6a1f4c34315990f761b6835f06290f160228a551f7e3eca147c217051d075e00580a3235d045e00580ab0f6d04264ec84ef124500ae8e5802b1842091c6a9402b84c20924609401d85be0f02009c2dd21c9002e0098a41001500662398f168027006400988b3078a2b8c56c40198a3a137c00988b3078a2b8c29b85ab0ee63abc39c8fa70015004e577800b878a00ac0058ae31165002e00e80130016006428d8523010220dc44840198032150c08440198a3a007400980190ae2157406e81168213007476381d10f4a2c1c41b86211116075c36687f080570fa4015859f09be0424407859f09be1c6456983dd0b3d1c66323859f09be04243f887190a6e2aac55887b48e330f14442459f878a2214401853708bf2acc2d544538a7216aa1edcf990ee50f661be8343077906fe1c18f46830f157c265401d94ae206400e88b3078a2b8c015401d8a86) (ReplayFast.packedGroup 6 0x351a200c69f1b690a9e5838d56808b01146b441079df2355a022c1071b522ccc6a380450bc20a9c65f80590802028612f80a08803041c2f08b331a8e171c02284c708020b2c786822688032ccc6a384c7091a10046c881071b52369420982a7197e178402c85c7008a12846d885a90d2a3ee411380851a160bac0c884cc880317840838da90802179c3cb45e18bc23092599c10704aa36a2153c5e1184a2ccc02e8ef9054d2cce0838da90f2f09246ab45e1820e09846d442a7809e36442f08464820f35a40838d910f5230947e88796820f041c65f82a71666366a153c107054d2cce312846588ca36ba083c10700b2018c61284bb9aae091c6b441078976351c02281071b4a35a47ad8d57048a091c5994b3b848a35da599cc25014302846bb41079ad212ec6a38107184a3d6c3cbc2471aad041e26f8045010a16f466584c7069a1ea46c881071b5e188c32e8692897735a425d8d9b04a6309401c852889772c1c6ab8d6904a630943d487970976364256ccad91aed2c1e11e8d6895b31a346d24aa98d0236c222ec62b1b59041e22e84651b36041c65f48b3864a35da24fc69308061a62220c1fd03f61454459443b87de110421d849f0a610b2e1e682ca9087210c84e4a79a2521152082c1051a7929ce1c08f148e970e04395872d1d561bb42b7819703bd0a0e1418ca08c1311ec694429588e629ca028c05105290fa61be83e88bfb0e443a545a78b4e3d9a2d0c41b0b410dce1b383728b7b16f489e422f8c1217f2103c207045d076e2a381da90970e1c760481586ca473a35ec5050d790c1e028830686eb0d3480e437386ea0dca402c27115a91f367fa8a5514f1187e55485688b2b1ac47ce44ff816a3ec218bc84b10220c5c4258211041a13fc8e28ea507361654428861f05aa1f1a30fc20d016a0a822cac7cd102a083440244ff8c1e212a18bc3171102212c107859515b2187c56b4317909613fc18b482f8c1e3a9218bc82f062e07642c08381041a183c1508093115e14e40f086ed160e1f6a57ac2551a91187e30f8b14905f20541cd8211041a02f414e47bd978a1cb218bc211041a113c40a8317070208343de8bcf0e5a2ccc1de4317841a084422783b515ea0ccc1cb831689ff13fc425480587022cf227fc2df0fb60844106844f09fe0e0440a44ff841a084422787bd1676201427f8b33179e20bc396885a96770834108844f041a0cec40a8b19179e1cb2227c39b089d1d161078745166e37f41218e58966f08f412a8e189647083c1068af7047a094c61c402180420572585c3a5226a2b1a583c7730a392bee2a88f1695b30eb40104a9d87022e3207fc47301fd29ce16880c70ef1299643984ed10dd22a619b833b10ad227e107820d1936327411f8c9e911b0b7c16d884090db138414847cd8f9a215a42fc6a911012176326864b0b19216e1c786a910d9210e376877314c91f363e68581102a218419d86a907022b4439687330e52151c115885b10be20ce27388b48f9b20cc40a87cd1086223442e48978e5a1e72446c3a107020cec1de85510ec521b619d83bc9087210c19a838115a20e041068b410e59210e8a9853907020734106833307422b4417180571cde1cac39082811676210a419c6a90f9b160440a886115a6225a2c0c58109fa1f342c047ff830a2cdc26c44ff8b0213fc3e6c55b146519ae81d8b50886301cc21845a3862e002400d8213041a140c3428a728b030cec2c083b50f9a0d34283859d0b4619ac6bb8d73002222a425c8ef11add16061da87cd102a16041cb83b50f9a1ffc454817110663fdc03b888c9067084c106812902620c7432e889e8b0320541c088a9153a160459987ff109620cc16c886c953b212c3ed8a5f8742440c55e4581876a1f342ae80090036083423c8543156a160434585030cfa4722526c5370a3928ce3558a38910f083c10688e71e4a1a246b54869866a214e1c18afb0d41213e85e8db4908b14dc193483d8aa63c7240ec2cf0771201e1c090c921a11ef6107821107621ef23f9c4ef109d0c9e39987290a390576804815c811b1fcc193808d1a250c9e19683271bd91fce71683271a311fb6107820d1ba21f9670b8e2e82bb212c0ae83ad10d2214c107820d14651f8610b82cd1ba11f562a98bc6878713cc8fc415d82ba0f0c3e1c009002202121e1cf3d202e0f0c80d445b841e083454e415d88b61ab480b8089072a0e440ae820f041a2d3c06e415d82ba406c403869f041a1f0a0aec6470012006c106901b02ba1f5441e869f1b651f56106869f19da0a1467847c39ad60a146a447bf841e08348e140dd81ba21123dec0d505811ee66dd82491bc91d16107820d0e89125e62182411bd9116e10780090022116c24b8d4b11ce09041a780851829125e1078009002208f41288253182635341a7808488b708341078f250012004469a8d431a6e091c3148c11203602120b1c20f041a35546b3823d1a890086108821307264714010837881bb35541208c2280ff1f345a28009003601fc06e85451f1241340b140dd8f9a01fc3e18b450b2e168c106845b0cc203743f387e5149a1fca22dc6af0a06407a06ec01b001205742cb85a30cc21fb42cb8009002201dc04283ef092d01fe3e187cd168a165c00480110036168c22d839502ba01fc281866101021fb41f7849701ba01cc3de40dd8012))) (q (q (ReplayFast.packedGroup 6 0xd8c010801b041e083403f85330022165c00486870cde19ec7fa831b10e602343df80dd09220fbc249408d86b60d8c010820f041a01fc2998011042206bc311808d0586028200dc35b06c60084107820d00fe14cc00886a70422006c454839d04f6188c18b82c31bda08b4428401b86b60d8c01088570422005c106844f1082085c107807f0a660044343904910fa22a46e988b914c9005e106807f002e006c3e3818507360e640b14185802e01fc00482130fa21284106807f00361f1c3e881639082223442b82171152370a0afc6292389005e03f801700221a9c13d8317110d005e004801702ba210405f87c710160b6c04d889e81430044353802d10a2004435382cd062d01fe008820f041a1a24792402d85b20c5a008c011003720440ae4011841e0834008801b005a01fc12282511b8101fe107820d1bb208f4702402d805a083c106801b0022057c03f87e9030a21bc0508077048a0944614407f8022006c016904902be084410687c7111a20bc03f415f841e08341db8ade805b004401682d9095100b600d83cd041e0834299886f0806213a00dc8810022083c10682df05b20c5c1e687db08fa125c79240118022239c016834d02c601fc1e6401191ce00b41078011041a006c7b78dc88037239c0cb815f0022006c33b868d0ffd068619d81a0832f239c199815f036201fc1a681970fee20b443c83830ab20ea41dc8ead1e39065e473815f036201fc1b7802d069a0ccc09481970b020e840ac838307721cac3978eab09a22b1c3f1882902e213940d441978b3a0044778882102e6065c68a41b191ce00b41078011041a3dbc1e690ca832f21bc1f98878830b002400880852092020a0afc1850fda0f340168185041e08342998009003615740cb8ffb02be11742f141a1867e1fa20cbc55d0a0e28e20c2c02d041e08340c28163079a01fc1a681970bc61a343e18dc8832f01fc184834d0b4619aa0c2c011005a06c42af816303420f320b1c20f002208347b790ca805b00b41e681630022006c03f8197069a06140c5855d034313f451c419780fe058c107801100360834299831b0d0228e42ae855b031d058e106820f1e4a083c0b1868d0cea02320b1c02d041e08340cb8cef1b8e37d4120823f1896058c712419799ba00b410681971a1e068433b820d041e36dc1968dce834308346e1831d063637341788400832f00b40cb831d041a0c6c0d082f3080301fc22d431d841e19b404641a1841e37e411f8e2a832f00b4107820d099a065c0d0868301b9068632382f3042608340d084010fce1aa418e83990b021fea200c34d0802116a0d0c4650fd1065e0cb81a11801133601681638012004404180850d0641241a6845b05e6058a22dc8570d522182016c20f001200441068cf11ba21d143f690cb0d0619dc346845b1cba395417984950b6a18ec328879f0d8202147dc81911a36046401644bb8c560a7a254c3cd062d12860a58b42892f0f34346858688cb0d3442b445d8012004400b807f0d021a3440c440b8732112a200c07f20e616021f8c37d16150f9e2ad84fd14650f963548790879b217c45742ab851234f2153c537202a299a083c2e30d6d03e62ae80ef88ee22b2050c20f041a2bdc591849680f3295402084b0809b00ac3448d6b184e091c6ac404b8a92169475840459df24642018c6350bee18da013c11900a61aca011cd69004636a40228d85004e108c61284091b22017c20f80311b4900be2bc81fe804f008c6d48027099a3092013c0231b52009c6a382551ad1009e01780271aae01740118da9008a00dc6b4825f014235dc6d283cd1f720fc415884b105561364510403184aa028401b8d46805f041c013c0231b5209246b440238046355c250804b1b4a1a340188c25009636947e48d0b009a33a408c80451b0a00bc0138d77032a0f9c554404d806230940258da51f92342c01185c71aad012e0118d57006230943d48d910ba616f41758027008a3614025805b1a163de43a386dd1eda171c674404b806230942de80370046355c042834d167635a2013c031184a01146c280271b4a101c3d48d90804f00c461280271a8e00dc0258d9100be17648f58084809700c461280271a8e00dc0228d85080a366c312852908c900c601184ba804f0a9c011c0231f6e30946b480ef226e32fa011c0311f6e30940228d85004e33a40178d69226e32fc02580230e861b4403c825d08422b62011c04d08ba3edc612802719d201146c285af004636943408db114ba102c7e88d90809b366c7db80f9009a16a207ccd9b184a03e46b4404d9f6e30943d18d0b009a01146c2841d0062009c674802f00f21b3c39d8a5d09b500c67db8c25004e33a40c987a31a15009e2ed802720963092013c4011b3601146c2806f004e10743d18d0b009a00c46a38fd51eb63f646bb80631b62066443d85b300f21b3c39d83e4806310046cd8257006235da232c465197d10062548da50d0236c43158dad0d0e1002254c4f5096e12a43d182b089eb17842f380451b0a1e8c68587970e7e3c1c34686831b4a36c4210819b092213d23cbc0451b0a1a343418da514c636c22f3c3f11849136e3418db0806301146c2841d00621e8c68586890d1a36d43418da50ac636c40cd84da8bc33edc2d4c5a91849171e7ea88b28b5335dc12e8d68899b09846b444a1960e) (ReplayFast.packedGroup 6 0x73c1db43cd900213cc44741e783ce004a0f9c34d0635079e0f388a109da223a0f3ca591106079c1bd814d0a6e137c1eb83d50d520f340e78553074a07cc39381670e562f6c0e243cd83ce0d6c1e6908f10690f3645584e7111d076644d80b30a963afc09e81d8822f052c6ff9069022e05fc03d81c286d711bc2b5408f8abe120c2a481d103fa3acc507805106d6023a0ddc47b021d00ee01d81fe81f30e8430f406182fa14040a58a488027004c45588170376438443580f91162018444186a9066a15441e6406194b220041e888350abe01821e8c0f9116214dc1eb83d5039e154c1dbc5130e023c720ddc8a10376193c43583d111061ab407c88b10a6e0eda1e8c3991f4e20041e8844b0fb90f4e245818102863cba1e8c0f911621aa442280f911621aa43ce43b781f222c41eb83d520b20d2c2f587dd0792215441a81cf0aa63a7c3ea41bb914203e4458853707a20f5c24c87570eaa1d343d88aad110606ec82c87dd01f222c41e883d3203620048c2888e837703e445885370d4e47bc751884c8027004c40b40e388d21102009c1bb01f2152c00988b920b202cc75e889b1d7e04f40ec80e31062155444c8863039e0eda071c12901c6208c354845c83b307a41ad846903f6283c0bd81d902b911a606880cd002d11761eb882b094a207a071c54f039e14dc22e84f4802706ec0fb854f00262964071853708d21f2422ec6a908b911a60e783d507ae14dc392877314b209442b3847510e1038e0098efb14b207dc2a7846906ae208c40d838301c50d5e0a6835688d305343e0835783ce3afc26a401383ee11a400987d30f823e9c3e284c10d4e1aa47ce87c88027004c45040e38a6e0f5c1ea86a905ba3e7c1ab8f14802707dc2a7854b1d463e9c75f80130a6e0f4424d83b70c9e2bb40718b0889370f441eb88591f1204a424d847323f5004e29b83d707aa1aa412884a11f3e1df441f83570e6a004a234c46903ed13de7ba877088d3073c2a7853708d113d643a83b710b1136e16e83a51f0a439226acf6b06ba029c0a0815d002e0d6c28284cf9f1607ea266c3b1014207ea260c53b094112a616e83f0876f0f441eb83d50a76193c1db41bb8376200222ec3d707aa073c7cf41bb82e206ea1e6c53707060f5c1ea861f06ae3e7a0ddc1f70376205c1e686a708ba3e7441a445d83ee0f4c1eb854f09861b143ba825111050f360fb83d307ae153c26186c50eea14dc2b442518a6e1aa42b441bb8a9e073c29b81ba83ef03e445841d98a42094200fc0d1003d01861ca83af00c103e61f388ab03b20f3407c83d5111e205c22e839508961f7406281f683b30f9c45584a90982155c0b981d90a7a07340dd44c183b2138c44744a981f207642608827095213943d387ee89830764271883509530f3407c81d907a60f543d784a90c710f3607c86af08da03e40ec83e70a8616142ae88ab106a0f3479b88008953059c06085f088d305cc0dd439d82e2130a0ecc1d901f303e444141d983b20e7440b84690f4e2002234c1cd111e0f9c45584eb200215342ae88350a7e05b40dd439d8f4e1fd41f38889099a0764409853f039a224c0b885550375076625488a10d5e29641ca854503b20f4c1ea85030b06161c22e8801111e153423684eb073a1d8436384690196400c42a44a987ce22aa107c6ab041d124623b8584879f430429f8f90863b151483741bb87ae0f4c18e401f819a007c44d402d805a005c1f684ac81f303e482480f9079e20040dd854308f241dc455888f095220d20ddc55d0a8611e479a81bb09be124440b44018d8a13020ddc50303750f3e826854508fa02cc44d86ab20f620ea07cc54301f22d4c27e8b5309be141c20087bb0f820f3c3eb4401911e11c4200449189222282266c4cd09e213ac44944cd8fea138c3fc44a989d60f3a200c835074a1002250c3d107ae299c3278f28892f1e8426a8669063d10060628400879f155c1ce83cf230d124e1c083431ef629b2248c3d107ae119629e81310bae434218ec31d0eba130a22ec8350b2a205a22dc54301f1113e2ae85450b0910061e983d50ab23c0c0fa43cd8aae073c1eb83d509ca2ae41e641f3839e0f5c1ea85130e0207ca1e6c75d07390ede8038766873b0f5c1e9816d09850dbe0388a8c86c7133c3dc43158142080a149cb0302b20e64879829306290d8628586db212d0d261d3822d05aa0aca18ec3d507ae1c9218bc4ef14ce12943d9850f0e521fca184cd6d1aea10246b7428380ca1e12128c1171f2e0242109cca5050508463078ee6841f141c1a4420d841a083c48681391281083e097813312e508364b389330262280a025c6450a2e40f2004c009009500ee004803a80c3002403041178012045a0ebc00903ad002e004800a8363002441241a1801234c20cbc009101d061600487ea82c700243ef415f80121f3a0aec00909ed054600487b681bb002439b40a180121e92046c0090e3101fe00486cc80a30024302402d80120542010c0090b55007e00485a48037002429640178012007a008c0510449002603f800900222b8c35681a0801301fc00886a7001200b44734009841e083403f85330022002400b815f02b9005e00d8009002e083c106807f0a6600441088857209221f443786290c5a0a7c420821708de34f200dc009041e083403f85330022084c1b0400986b6)) (q (ReplayFast.packedGroup 6 0x464a39dc3350c3d1cde2a8861e8e33145c7e246c78d8e005a380c61b0c5d1bde16f82d513d11b7606389e88daf29ac28543198cfa1a2c18c43dda0fa16845618e70853b0a741b691b707b91b5619e8335126d0eee1d083bb07b22bfc4f0419b9d2231fc0cd8d2e87770eec49b46d189e613bc51146618cc217b4347431587620c5218bc133062d17e62fc822e8d9f120c0af84410d9b0fac88946c78ae22ca228cc51901211b0677c8fe31db91afe244864485df0df4177417982fe05e235dc5370edd13de2a984f70ad51ad619e861e877724bc4a382d707751ace277861e8cdb157c1d88eb303fe06040504665866a193c42945e7845a0cba2f0c4830a8e1af20bcc179002d165e2808a4887371aa447e42c18dce0dba090c12105810dc629c876e85f301c41a281aa84331df41be837081f719942f380fa829b0e0c89c8b1881f728bc482814d01f614dc3548596829b03ec4828a1b134614dc29e83d081f7178407d890507360be40a6821905ba276a10cca1b139625bc29e9088829b0534517853d12f608641c18a4d0ee61df439a83a1077a44e45054219872e08621cdc5e101f62414336839b05ba05360a68a1a873703ec33689db02930ec4138839b029200bc26680a102ba430c759402f82ee04f4017466d8bc2241417cc2f9143919ae1c381e08ccf17fc7af45e18bc2199607d86518a0e2d4a2f0ca2f0bc224141d0865082930e6c0a446518d520e0c42283be896b0d3c25a4639872a171a314c3930b8f0d3c79545958b2a171a302c54b1dd63afc7c480a7027a057426645fb8a6e0f4628e82978dee43ba0a6c537076214f484a84730a3a1dcc75782971396421c8f7896f0c8e3e9c4fe8a67142a14140a68f6b0f02121c1e842979d5e1bb41d888050c1e07544b78bcf1db227f48608eb7052e0d748a981290c8e2854282910702823ddc1f583ed014212140468ef48be31bb465145e7a04203ea2f1cf612119178607d85d7a042287207dc94b007a0e0c0b489050bce178c2f885d713b60b7407d85e08be31a9c4ed847705ba113c4bd8a27157a026c03984710dad178e2f3803d0be2276c48282dd0bae43942f1872a8be3116c0b445e7807a24141c181691d4625ec5a984df0a06289c5158073068e1b922f1ceab0bc32c844d945d7874a26ca013c0732071004e00980268003004c00042078026081a2e9c0130d7d172e00986b28b8f004c3b4458d802616322dec0130d69165600986ba89ab004c33240fb9d561cac55b403d9296165450e81690d6200f423b85af031624144bd85eb01f61bac3788eab0db243bc48289ab1312026c238908481f714fc5368abd138501b61418634807b05a44bd818b120a14fc01e806d0b7a1be43768a6d157a28fc86089c313ae04a432e84950a06147c7bb403d88ee062c3588543007901b64c989ab13121354063807301f500f607083930c1e18cc31b81890baa186c1fe8237010e17ec2b6806d01da0a7c05d80a9007a131c7c680168b7b3c6c4fc45b58c6a17b45aa45b38a76193c8b045af8bd60e4c30782710422450c31b41d58762074c307839704e22a1c7df8b3515ae02ec04681d5159116ae09891f68b53021c60f45a59d3a181a2cac169120a165450e83b701c226cc06281890b4705ac653459582d2165450e426d8a7e29b20b4ca2f129605a4354826d1209144e1d08f1682d305a450e43c7814243f205ec0bd1f610cc63a88a4c85f30b5c4fc426f864e2bfa136cab3149905a60b48a2e84333b643b98a4c82d3252c0b4851315e22414239897b0bd6282c29b8551154213cc513416f89e627b20b4c5131296168c1c98905114a0ebc3568af1078e0ccc0098537114e27e44bd8a0b039a0e3c84e812f00e20b541d3822d05c61bac37886ef1fee4564390871b0e0a1c5c0b78169043209b4137833104ce0be435f85cb10b9168e3568f9d120a27e44bd829513b5144e2898a2e8b3b0cf459645838aa211cc3548537156615aa289c5830a6e144c29e89050b2f1dbc4d945838a2628722c0c6a9108a2bfa2bcc0c305ae2e9229ec6a91439144e51789b3120a14f4289454d85b645ca29ec94b114614f435690268a7b154c4ed897b14fe2af2296ced90ee5144e28989b28a5311cc27a4513929627e40c4890505aa030c0708ca889eb030c1d5807105aa1e6a26ac98905a2264a267d06b046a019c7a944c1845a0cec1698dec89430cd41718381039a0e84167826b1501126e2a2820e892b140c519418b8a8611dc36a41218242062a1ebc3a31e2d062e033818a87ab0234163407984423fcc03c43cf8a7e1bac3d58adb155d0ede358837683ef151c0eb83ed1da9004e1db801303ee14e40e683d707aa15441e78f9f09be126a1e7c1f70aa222841db801303ee14e40e683d707aa0f3c3938f9f0f56125475b449b80260e3c1db81f70a7207341eb83d50e4e0f3c37587710f5604a4303856b1d6e1a8c049846d0c8e17fc81544998d5a453222ec22d1c150ede353801303ee14e422e902110020edc24c834b10d62a148a6884c876f004c0fb8539106a154c1db4499a0ba117644186a903ed1106334866700350f3e00981cd07ae0f541e7403b875e157c01d857287a33afc05380b902ba133a1e6c55f00a2080a0f3c7bd07b1004e0fb8013102d02e605380b9002d004e00981e707990ede1eb83d5106a) (ReplayFast.packedGroup 6 0x3ddc32c865305960c0c07042cb89f2120c77983ed1eee196459481790386071434182cb1baa2d32196c97109f2151c24181d30abe17e4178817d148e24fc3238a6d1dc60cb211dc0a908e63a8c11d43b38a7213b4562423b940225c429f823b14324754376864f05321dcc2878566865b0b8c097915e85831bdc2cd429d826613bc160856681e710ac20f8c6681531aa402040458a7206e2020c58b076602a40208045072e183c2a38b15065a0a740798ed1088a120c27c8f9a865b0ecc1968044876702a402290bf076616a21b4d0ef134d0a7607083fb198102a62928045150e02a424190bf0cba13e404684a28153010405488fc843b13b447b40a98082011429281d520fe3a8c3078ad704e20a747df8a87072e42fc0468537045e443400d836506d217b4318847307de111c21e856b0ee61bb4054821d098a0c643a3812923fd02a60208525008a2a1c85f808d045e11cc220860f1f7e02a41388ea5053a09ec2b68179232e467426c456d927615b2292c525008a17842d4c04111fa010450991d508ea01d436e86f70dad162e02088fc8a4b01142c584830cba13e41968f770ed61b3407082af028e1b1c04385248b1701042c588fc8b4f03841fd8cb88b2f1fcc3a88a3e8b17183c020827b1276284c23a856d0d161a1c10e90a11e9a01d42e184c714c115b66ca8da10c4e18b46d18d9f0b4e1e3c3c485c900ea16a225fc0cb14dd0fee06280c713190ece5438303811a0a96307822f0c5e17b400d429d872e0a92020c041008a2a1c75186cf0a6e42fc046860f03aa08bc7df91a50036024c2f68fa108da15ac3b986ed238e232a020c6cf0082140414e80871182240403b8c26853b010436784f90d161a1c10e8f4d2142131c77c8747120108762808086808301141fd834d00820cec6bc405d8cb617bc34c4041808a0fec020834d1bfe42fc14e80e10d8e05fc2cb81c9055e017c02e83b3217219a43378a710a660874181880c8083183c1a68dff072e05f4849859722f6053c00b80a900810fee02286cf07f603842b684830cba3ddc366876b028e0abc04386c70a4a330461388b700ee12fa292c3b31efa1c642c583030a4a19bc8504525a17e01a42928f0d0bda203238cc689005515b61fd86cf0a6e03847dd8cb9116e47e446b43fb808a1b3c19683fb1f76369a1fdcfbb010e3df460f8d510496093c6b986891b3d037e3d0848902fa136438c860f069a037c34986970cb617b4784801b000608bc1f786250ad9037e0be84d90e321e8414e84890c1e37fc3ab858f07f60fbc36380df01523d7a3abc34d063e1d5c78f83651d990a761cb821b0176053c14e47578c1e006c780822f0006189c3cb40f39ad62c4c54386331b3a185c30c80f30ef60afc66046cd8cbe1b32034c48309a601a47aa44a38c1e444c1178fbf003611142f68630865b157c0e984f90cba120c7bb854722261dac15784a30bf20cb2367c5370a3a1df439a88388d770ea439f45318a7204d21ddc3a115f104d610c851c808b3a8c0228537026a23dc47788c508de15442b587730dda44cc47c8387077504d675180450a621aec31085370d9e154436f82ef074a09ec395872d1d561bb42b781f5238e3a5c029808b026a04ac237809d0f96172c36946df88de2352367c0450a62188475186cf0e5a0bba367c6210d761bb484e855f03a611bc3ab88bd090605f42a386c18bf20bc235dc46f118d188623788f08a63011447a85370aa20bce10c856a808b0bcc75180450c4228044b88a4d071214c2310c6bb12b20e0c52685318ee60eee2a3822a85e711cc751804505e6140436f85010a6e1dbc3c042f39d46011417983bb0a6e1884276876f135d0eee16f8d62865b10e4192c05105e313e41269176808b011424184f90abe074c17883b11d661b0426985470bf20932178c4f90906157c0e982af0a8e17e4298843916560d6c1b3824d22ee01441f680bb22e212b2126c4f90cd21b3a11dca19140244cc4b8404588e608ec751804505e61404307855f049a09c41d8866d1d6602ec36080870542131c31087470bda18945aa424d89be142c3be87350a020eea022cea3008a0bcc178853704990bc60be860f0abe0ec478f84971e220c9405d8314849b0e8437b838315f5011611d8ea3008a24ec6d3862d06a20932022c161008a369c3b48cea858713b44a340458c1e157c31382f104e20ec433681ff058602ec02283259eca0a82178c5370a3a1df439a83ba84773a8c1798ea3047614043b0868b0daa35c211dcea30ece424c2bd8ea30c4205f417884ed0a1634ac3be87350f0a0cb411d832485e3183c178476782c21d9c67087698ed2083224bc17d0abe125a3cbc3ef0ad91d860b08d9d0ec233aa3c8c7730efa1cd40a646df942624fc500897109e61b7a179ca191402454c4b842f18c4211d429b8a0913ea25e416b83a3153a25fc17882f31cde34f404991c08ebb1d744814785866600723c0c9af133a0c5c48d476989da13cc4a3476782c2338c6ca876188ea08323aec8cb22a623d23abc8c711fe454c47847478e8e1d5c20488648eaf36342118c1a8e8f35ec6c0841718310c2644a803906111b1e36380a9002d0ab615688c9117e04bc47943259c1e0c94734432d9a561364747832d1df2383a3a2cc5d1c02091c711474381960d4a020c2a3054201042b8473f8aa6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c737402d8a8e00b23c7c3af0d5a1e3a40bc47b22b5204e13f86b68447088c8a790611fde18ba408c173206e2b92407c5ff17cd203600f808e84c703cc131480b86ba049a079c80b01e61f5a405c419084a109c635441398f2468c2098c6e84c747c463b40ad815a2c7210dc2a10546086c1b3827302ba07fc0fd851f01a21f9c1314801a12637fc234418582ba145c28a81ff03fa0d940688469030a049a3ffc34114e91fde0eb87f68ff708b44fd450d8a1a130a371c6e30a1a45923fcca5320c211623fbc45508ae0fb421c80168feb139459847ef892e424a3f6c36d05ce1ce23cfc2710f3d1fae1a087d88f3f0ec43cf47e980f6005a3f3c13f029e005a105c33514190826104820b0e4115562aa90748fc7021c8c447df8bde02320f1c55f03c51f762ae90008f870e8416f87c28c1b17bc30686368fb70e8c16987c28533193c14c4329871e0ca23e1c33b07710b1616283fc8b3f0e8c19a82e30b3e1f0a3ebce7b1d1a108463c42c5910a177c77c82c482330e240834001823200023e9c16d0f811f4619c87c18f8229b23e7c33d01511f2e2a882508f9301c416a86d68b2b14dc8b443f587ea0fdc2ca4781a0621e023e3c277002d1f161a1837d07711f0e1bf83a310391f060978b588f7f0b8c2f347bd82e203ea38ec3f3133d0a3613582e3070a085c2f382cd051a1c723a0c2cd02e2343a164c64f05911ad62a78740862b153c27486b482af04a40ab81450352059c18a45e7874e179a3ddc0cb23191ee62d283d88b2316444c547b789d2187a3d7c37f06fa271a3d2c98b0a4a265a35ac3a10d691e862b3877509a21e822f3c33f0bcd1e860b887808f3f03543cbd0f1151d1e3e06a8a8f20060d7c87847898a3e19123c2c9e9134e16761d58a94879f1cac1e790e487b70e942ce419d870214e42a983a5033a15a430f83db05211e06038833f03551d2e3a586ea8ed713cc3b4c6a914251d9e03a8c2a8ec71aa449f428f85b60a3a3b0c6a912e11d5e35489ce8e973aac41e423384660b12316c0cf01a6005a0d1c6a9134d06761c081a30c5a2c64375819d14891d261c1859c83473a5c1c0862d03462c62373c5530dcd1c261d3822d0e111d1627989748e3332442d34701859a45ca373c4ef15491b3e27985668d8f0b346b546b989e627ba334c91309e6263a32fc91b09e626b2329c60d165d087e32f815b043d0b2e16584f309de27aa161c6d10586250a2e0cf1b12b10f6e0ca83da81d711d407545af8d5a16ba008c5c1002118b629c874a893b153c24e462789c229a2149c36d05250f7e27283de8bf3010407d422b871e08aa24ec535093917c61d28a908bb70e3c3b145c995ae2c322d4c3a110b5169e29c85668b4b0e8c1d28996815314dc05444d98a720e0430f4461867a1362103c207056b0ad423082b28b3715442b3459186fe40ca2c5c397088d162619984468a4b0e8c16790e489b30e0456841e380a207fa047c5490abe023c0558a0e82ab13cc50940e38abe0f4c07180ab013e11a402881fc81c7157c1e9815501c6014423484d882ab0e640aa81e28a3347644f444d99d660d9c28c8a0e831b0e240c644d7871e078221ec6730d161362054c3830c3d010602080a9087a409a054c0412042149427c80a909ae021c1238571918215b627989008a5f1dcc223ceaf088d1496292843d20360102292c0412012010421e914b075e02a48d28fbb1182235c4818aa511e9097e835825e897712ec47642a5854a00aa26bc4f91ef9096e12d8dd089773c6c46b42479ac635441238c1e888f40a42f8425fa18a097a218c261048e38621b4c26104a637a2078cccf01e2312a1b1c237206a176c317432d8dce4732186c53723f10c0e6a886b91ac50a968be8f2483bb14e40ee429f8a2a3d5a131c36d024e15c212fd03f079908a612f82631891089e28586db01f903ae27984308103120c10680eb0101083601c8035095903ae02d805f204902a6020843d204e02a421e8041045202a428084f9087a0da4020839301120d2c14f85990b1e03ac81a82a481d7163c2cc808706060a942ef83fb00e244a4113820d061a001405d80eb0a5d08360b0820d13de0b545f940eb81d60cb2121c3631b8e37d41218e508153010421e80a90111037e06280c7132d02a6020834f069610f41c980870a4a17bc2f6867701be0f2c05480e106ce450425d911481bf0e4c0e9855f075e037c22384d68a4b0d2c1c9829f0cd21a3c30785891f8d0a7e307862f0c36164413a82a3053e02ec113423b8e8a46fc12e823a898b367c6a882491ac5128e6fe8e5904863742244c44102be1a4a223cfcf09a510f63568040883f1bb475787710e910fee03890e886d30104356808900821ab4813860f198e2b5405e8a3704ea3f542c78700865b2f841248bdc8607250c03a90b3125d0b2e49484ed124d08ee1228c3c81bf12248ab8ee1003502a60018f4f15dd0106054839b008102a6054823b01be13e42f08a13010e24fc2798075183d037e11d90bf0152154423980410d4e28647518971071e011449f834d0a02017406f830323aa169a06fc5010d4e0d3402e83970c1e075436e80df08821bdc13a8ea90b4908ee05484730a6e01043538a01071208ec24184f91d4625c40e6832d134e03145098abf127e0da417183a90df21bfc1ac86ed04d2181c86080930252) (ReplayFast.packedGroup 6 0x70604f8970830b22940258169030a0b8402083970bf20d2435381c11432138447e853905aa0b0403a8a1286930e5c47e834d0a7214bc28e42e1830a23f414a89ce837311bc2738564830b22947d3897082d3012c0c28169114a102c4b84169830a012c0b486a70bfa06e2160c473018e29ac2cd41b9809624fc025818502d20e6c4b881b901f613a429b86dd08e6166c3bb86d9058106e629b839b0082438428c8a190dba13bc2cd87770db206e20b4c8a5127e22942b088fd12e20b840b485f921c2146450c84ef0dba11cc36b807314250b8647e84e90dba11cc3e441b9804e284a01dc54b1f1200ec0f4418580960b841a486a70bfa24fc35385fd030a1d5c1c786a70bfa11ec0dc839188de284a0dcc5510d4e14e41c8853d03e606e450c41f38abe074c0f9869d086e0c421c8c5510a7213a42b387730eee1bb43a68a3f23da077c50c80930252197450983f317c60f8403b842e86930b840258391114a0d22216c547045628421a4c5510b2e286432e815508f6151c1c785510a7215a43b887730eee3bb43768eaf04561d3430390c10d46287404981290bfe284c22b910708de0fcc21983e1085a119c2f48ec285c3012c1708349114a0e6a1a4c3490723229449f4349818e11cc14a82e10d4e15441a485a709d213cc2fc89d486931ddc36c85fd05810b861a485510a72230447e85970722240c2a3834b05c211562b6856885c31dc43b9871b0456290c07d82e102e2179a1a4c539052a11cc063851d0ee21dcc3bb870d0db20d2445282c08693074c491893f0c1e0ebc66985c904d20d22229c4e9063313844a340a589d2139c4a1404b814a012c4f040a58d52029418c81d9009625ac02582d30aa214e41d191e306eb11bc50243198d520c6402580a507460dd44b5893714163a8c2a784e90a6e0e0c4e382cf1e290dd61d1896b126e203429b83830aa2282436a86b286331aa4025831906ea0e0429c83a30aa224dc50586b509d21dcc3bb861f0dda3abc3a681e11d2e2ab42ca80930252067c32385ff220e28141f08a568633012c18c83758aa224dc2cb8a08863314e42a38483126e13e41948896819b02d430791c109fd02de3768eaf016d012e02580a506320dd405580cc824f1f341cb81c0819b0d341c0853900a211ec3e686a908aa114c3b986ed03c23a5c04981290222045406680d100fa005c401815d1686049c1ad90ae88ab115427089f488ab27c427689ec86330294025831906eb102c4b2431980960dd41d086a90702115418c845288ab05bc49584e7124d05be274816e82473e340a381231eed0dd6354804b08aa114c1ba8129100e0b2a22ac3a107020c663be873506310dd61d083811d2e1bb43968319877a0cf449742f188de289a145c46f2345086e1bf82cf0515012e354804a830b0e5c056c60f08f6404c3cc863704ea025e2f6861a8097025c052804b00a302d41cb860f0435012e04b83a3014a02b475189110096160c4bd404b867a29f42ff90bf016a0e5c809865306da09d413984410036012c2ef8050815b025c1d18185014901462af8397054602b41b3805083e7157c32e84f905e2120c126868f03063c242694185816a0e5c307847b2026115477f80ad0ca60db41b3827504e60f84025861b0bba177c2ea863700a20dd40c281f3128e252c270833b103d07ce18c81f286eb11a4087909104050c6627785970a1e11920f9c5831455061632e8487028e0c647bb4051879a014426e848b08d1012e05a847b0c1e1e647d085ed0cde19ec025801a812f1aa404b40ab8a02070a04bc0a5012e07cc04fcebd20d202ac04f818483e7029404b83a303e615444b0837505a61eda1bac4df0386276c137c4e713a9070e400814f038507ce052809707060e8c16785250e5a1bb40f985510a6e081e78b846f12e907ce29c8a9d238e04a4049897f1496191c2ff81f308f643e20e1c80102fa01f40e14097814a102c1c18097023725841d182cf122214dc2a887451e29025e1c180971246025c2a883a319221f3a04bc3a3059e09ac2928a9d0e56046c29283a3059e2a7429c872d0dda471c04b80290e561c3413581cd12fe292c2a887210b5a18f430082071e2d046e0e6811b0e4102de56d8594814b02dc13789e10d520dd41a680a50b0317e41cb834d12ca111c3b9883313dd0dd635488ed06ea03ec2a789bd1f4e259484584e713dd0dd629b8061074226f43a98964816f02dc2c08537076a0e6c1c185f90a9e0e8c1698f1503fb139c48041c1869a141432e83750d261a64173912c816f160441285f8814b052c8348a8b016e029428a815d03fa448c0e0482587460b5c23987828b03160435483b523760e8c29b83830aa23c5c411c46f12011d3e2cd874f08d520760948cc6900f197487647b78a7229ca2cdc4730b35160e2a783a107061aa429b833d0f6d09be137892f0d5214dc3ce87330e521474476426f903a160c354853704de23022c1c5610d5214dc3ce87330e521ad40b4872d067a0e842c1851d1196201c4818547045520862798a9e8b07158435485370f3a1ccc39486b502d20e8419e90e10b063eec40fc5510151207636a83830d522b4439987290d5214dc28e88f4903711ec05a860f14f213fa13ec1cf07522b1c37c86ed0d6e09f4303481988f6044a391c47b01660442249c53f0925015e29f83cf00ae)) (q (ReplayFast.packedGroup 6 0x80404380fb05d6014c1d8802b0046098434590bb0b1e089422983e284c300ac1b48f4d1f822cfa011c02b1df20ec40e9800307f2013c0fd81ff0b1e179415b852300460ac4130868b060e0f8a100c2eb00a6157c10083b1217e177c1528ef9009e0abc2c7808705d6014c1d8855f03fe08041528ee500463acc15b81d50bd6074c130868b060e0f8c49d8fbb05be3592130c2eb1e9a29544238747060a172413085cd17dd098612e82611ae9177e2f785ed0c460dcc5aa42bb8762074c06b80d905761fc212ac0d91ad60ec40e98dab054a095415b83071a91143e340831a89bb0ec487881fa86d30ec475981fb0abe43c41af850e84b7096c1b48c8684b7396412d8c56886300dc64b43cda16a10c48bc8e58830703541d890db030606041e681d709b907062678b6906da0b9c54b82c682c70e6406b80d902c607022eec36d06be16e22e9c36d06be443a2dcc5b916d117366108c2300d630622e4cd671aba2e6466e45c1867624e22cecbdf118116363ba84d102e206a22c4c0d701b208940cb42398f8e08e2119c619046516061b68fe08ae7358412a8d968a5f0e2c29c81de8a1f0fe4888812186da048226ec2771651134e241910887a70ec41e98bb5014243f41e644cf8b262a8a18cd1a70635042628f815b07da12ca029d009099e1aa4066816f0212133c26983190a9e014c3b6841f872e0e0c563817312221be42c485f080a705bc0668109099e134c18c876d0a6e1ff4491805312210c6618c841e89a7042400284cf019a153c0b784d309ce245a269c3a3067602a2267c93f021303340b78005099e1aa426984e902111366284869289a7133c25b818902e2134c4d0876d0cba2554684869f1a0e267c3078983052a11bc469847b1a05134e0b8853709d2153c269856708de267a269c48109d2153c3b8875b0e3a130a267c583134e14dc2ce4499958e2452245d05901f5118e089811100f6075a22bc5531e3611bc54c40cda0120332223c6330c6a10062f6802084a3151c11585cc80a71aa41c08553074614941e7872d0bb63aac37680530add055626c833304a103360b78447019a2874354815482cb11bc36741558a6e0eac06582f10e7d0336223816f019a1a9c1d5848b01963c6c3ab86fd0e26046e13582cd20bd042678d8eab0ee214dc2a983910acd03362008155088e05bc08485e1019a14dc1c185531e362dfc37c8eab059e1bb4757877112c205944ec410988ae10040aa816f088e0eac00284630212201c094811b153a0b3c648411b8706046a22bc155088e05bc20fc5370e85100620f90e102aa111c0b78109080223645bf41098a6e1d0c5bf82cf0211107e87080cc82ab05bc223849902aa178450c841f019b17e423d80cc883f154c78d89cf12e21be4755838d083d055649f815508ad12660b790e10a6e28643dd84ed1425122e1cb80ad0bf1115e29b87ba888f00140d1816f000a111c4d182d3074614dc1c185511e2e11bc4d54447800a111c403812921c217844d3865f0aa214dc2b487730dda3a5c4ac40cd819a17e2223c00502de269c223845708f6122c4d7872b1d5615442ed85c0891703343d244578a6e010422b44478816111a234c47b0199111e4d385370082233c3b287330e5215444d788d7088e26b2232c0590109118e1cb85f9202602d423d827308bb044480c811482cb0594350445791ae2564750898a82df278408bc16f2042045a223c4ed08ea159a096c4e1090204b432483f50ba63e8c331858c886705cc41b411782de088c08b89e9086622ec1a68965072e111c39685a8886739b42c04251872e14bc128411782de1f3422b816f13d2117408b89f513f20e9429b8432822f140408b89f50aa625942ed85a888bb115c4f485370ede23b222bc005132d10ce27091a08803140408b405383ea0006029800103bd0b2e3f381ca82df27848048005080205bc354892484471aa44f4416f8d5226342a9853702d620f41d486f90dda0b2c4b191f7147e04a44f2880702de088a165c98d075205ac29b876d0596088e1118836880324bc0028433080226344a8866907420cf42a884d888031004219c55308660e943a444338a6e47e427989e2880326342c1879d13261ccc39490e10aa21fcc4c8434988de20da0dfc537037d088e23789e282d31d44846404b88de15ac1158772800b001402588a513c1012e002804b13d10016002816906921004353914d044602244e384cf059a11ec7928d610d1a158c6b14401869212641a481690d5a1b1c4e34145803e05140fd90910219078e02181e285d3190c1744005800a40841a4c16900962802195c11d1e723d4a0dac3f31d050016025816914021264025816914020cac26781b511ea271c14a8349000a08845a34005800e000c00288e91ea50d263568fef0d1a3e7461f890909e6259a0dacf7f223a3d4c2b981b4865705a40258f3d14010b8633a913f0a110ace23986208383200c5a141858c0e2abc049866682d3012c0b4818521aa070417086a7072202ac50e80510f9a286427089cf04d60e9c29c81cd212a15943b8870d0aaa0b34116870908c60aca170c0ab03820b8402889ce85c30e2c0e6847b024e2864509846f04d628742708481074e4254509832b07e6437c384871108021c3c38886b70d8a0b82195ca1d14260fcc2f683fd046e1172170c32b0985) (ReplayFast.packedGroup 6 0x2fe13890128147012c0058041031202fc005804b0bf2028c0d18769010e05b403b8bfe817f028c353804b05d6409c029404585d60114029404b85d6014c05f85eb0ec603dc05f804b014a252a025c0bf001604143b685370a8e246c48889430aa6012a082c2c301ef0bac02985eb017e1d8c05f853705d6014c2f5800b1236073c2a983a90ad20a443b98eaf127e248c1c181bf015216541918812801f003c6b140bf85d6014c05180bf09e617ac3b440dd8d52286205fc0a3017e0bac029800b0bd63e9409481a30aa60ea40b5833f147502fe17580530bd6028c29b80bf0aa6037407b8104821311d400e41058a7a05b43b483a9069103de40387610eae04a43b485390a5e11bc8fe40dd85d6014c05180bf0bd61d5c35485eb0ec228643a58808817f002c17580530bd6068c051c0bf01460e0c06e855307b50376005865e817f028c00880bf0eda24ea05fc011014613a4279800b133e20f437c893b085a25b2057c3471599028e1868011001614dc22f89a6812311ec223406b92b2235c840898a809b0e8439b402384ee033c21c80a30121003e6a884c5048e08f47f48d3e801b0af415c8f830225002e175805303aa003417580530046002c0268a8e8017002c353800d05d6014c01185eb0ec60a2c2a8847b0eda1d8406a865d0762050c0078239046601ac10180bf015e111a05fc65d02860e3c29c8593044a0c6c09481df0dda1dcc0b28768815f197454b802104aa1a4a035c121043e43c2022c5eb0ec5008e00586a7001a0bac02985eb07361d8c3ab81f30aa211cc07d84e9003a1db43b0401d82d2169a006c2eb00a6002c00680d507621e5c2b086a7081611ec0c3801d151e0fe479080232305007632d8655011a111a006c2eb00a6003406c80dd0016003406080110ec61d5c1cd855108e61d841c78779008a0b7450c401185d617ac029400d80161a9c1758053076217142b08011001a0e641e98bb521fa1d5c1cd82db003a008c0cb8233214e305469b90bb00cf09046a540239f6a08942678022803b152c1cc865b0caa0c3c0358683011a11240f5401180161a9c175805307621584006839907a603ec00881c109b1004632d8655011a0b1c1b985ed010e0802006c00b0d4e0bac02983b10b8a07ec759839b0abe0fe400680bf1e4603da005c2eb00a60754005400f8a8e090a005c2eb00a6003c2a3865d0762074c005801101aa0a2c23d82a5056e01347c682030472147c291823300ce12bc00e86cd06023da41b9913f0ce619dc0578635089a0ae40878d3b166e128a033c68b0cf21a3431b8657004101360e983b10cba035414582a508f60adc8789183023a206200ec5472226372c08484508023002c007854705d6014c32e83b103a6004400e80a11f1a121c0a3812303f212cc345868d055e0fac21d843f0c6d00762a383ed02b61cf425983f9215d00461758053076207ec1758053001e1974005801d07623ebc00881230472019c026401185d6014c007865d001600747d783b121e209dc1b681d30d161a3408281592306004431782b90799041605f8d6b1b560ac457a401d8a8e0fb40ad873d0039002e1758053001e151c2f5865d0762002c06a828b08f6058c101851f04b61b341898b77058e3e0c04682e7227e04140cd920508060cfc2e0419b833611bc4a1419b98be13a41784105820a188c90284030336170212dc2eb00a61584007800b01aa0ec432e814302c63e3411c82330406147c23d828b04aa182c83380210fda2ddc33882e11f06096a12ac521053e129c805416385d6014c007800b0762197406a8143051643c41af85dd05ca08e484880672141042624280208017151c32e83b1001605645da829302c60c6c8788a5504c1002e2a3865d07620bfc0058f8d03fe0424266400b8a8e0ec41fc800d04aa02fc1b6835f16ee2d0c86e8a550016445c22c42ff89f2134c33642bba2561dca15bc54705fe0c2c0088a55088612ca158c2ff0616004444842a58a8e0fb40ad83f904c343fc259421f86be09820a1c54707da056c10f85d3028612cc2428738851713e4269818284c32da42dc84cf0d21095626e80a10487121c0a3831882870fb40ad90eb220d02be3398a8880471424347401d87620fe40fd400f803a102c23d82eb00a603540ea83b10046003c0358f8306da0d7c2188fb9151d003e0578085001e46a486640af88f602bc08840f188223a22035c65b0caa19fc341808d0c69008e1758053003a035440c401d810e00742b080230abe01ac07d402385d6014c00e802307623acc0ff82550f460132035c50908a6369a011c01d010e35e46b5825d184d0076011839905d6014c0ea801d0bde17b434486230cf620545b4401d85d6014c01183d301f60984199868b0cfe021c00e845305d6014c1e982af058a01ac078828b120101ae5da839903aa162415d860b0c610076175805307a603ec22982eb00a60f4c162846d01f62ed42a5839903aa17ac28587750efa134439a801d120239cc52a844507de090c035858f167d01ae0f5859d0252163200ecbb50a960bac00e8143127e111403881ad1ce63204641806b18d103c686c80f117d5050e1cc81eb17be050c050426185d6014c01183d301f608041cc90a684031584284845318bd008e175805303aa0ec401185ed0d12188c33d85dd16a9008e175805303aa))) (q (q (ReplayFast.packedGroup 6 0x5ec0bb815d0366075c1f687f9008d05f624187ee805b132c54780230a3e05ec0bb802c82d30b74560415b832e056c0be800502d227644fa853707120b442a88473096a0f5c50c419782d2065c481417d82b600be75f802f02ee0f1c0ae402f876213340ff813d005e147c4054169832e056c2a58169149e424c0be908f0af614048ae835b03d202e48bd8065087a33220b4c04b01f6154427081af02d2154407d84e1000a12042a582a7094a11cc0948f8911f905a630288fd02d228020d7c0fb09c2154429a81af054e11cc41141af80961ebc47a89c705ba46c20cbc1d902b5006616b801882b706bc0ad8197211227620cbc15b032e240a0d7c97902b7065c0ad81bd009606bc37687730c4e454c5008a4f141506f60ad8197009606bc376872d05de06ee02588f52112271a0d7d13311ea28944e3415b837606bc0028535032e15444b88a4f02b61b0a0ddc1af037600141be83b50a6a065c2a888cb12ba00620ddc3a312c906de23988ca835f14d42bd8551032e056c2b487731d5e012c533896a80af0cd402b4197832e06bc0db9021000a28640e689f50b3e27620dbc19712f106be0cb804b00fa03542a889790a722824089810b08da024c2b5819b8ea219aa0cbc123032e454c0024197a042065c4bd8971211e0e7c09180050a6a06bc4ad82d3033506be09180050a6a2594167819b8c9e25fa0cbc123000a063e2bb862682d311cc153415b89c203ea0acc2db119504de270851a824701f454780d502f605dc0eb81ba8117008c23180d303ae413c00b404b8a6e0594091808b05d6011402580cd000a045c09b87cd09c2056209bc54f026e15a20acc4e7135104de3be87350a4a269a091c08b05d6012c002898a811701140458eef02b6059417580450116052c02580cd022e04dc273812311360562091cff516060854049812314250566270890317523aac395852502b1022e29b82eb0096045c066815b02ca05a426f8045069a12dc0028191031e054c32e877f038a016c045418f82d213840ac8979070605642928ecb000105a61d591a082b70bac02580cd022e01143e683ab096e056a0b2d021008904de175804b0f76045a091c52514ee086a053c5e31751000629b83a50aa60f3c5228eab039e07d41048000809701143e6804a8117048c0c7404b808a022c0a5889b0096029c09b816502d214dc28e88d682d30e841da877d0e6a3ccc87241658096029c4c541378096029c0228105a042269a053c0450116052c44d808b008a3bbc08280a701f6059409b4105808a40840824165874a2b1c0b98eab05221cac270813f120505661d4817310da2862082c15902ca0ea40824165843a23e2082c04501163bbc0824159808a40840ac88fc826f14dc05380fb02ca0e948d0876f026d056e0b9815b0521059602290210a6e0592053c0450116052c6ff834d0a020e645da854b168607ac1b2836d014e02e40bc90cd038d05961e888dc82c71dbc472415b93b213844ed408b8096056c4c5815b12c2056c4ec82eb008a064429b815b02c6022c27689d482c7011483289ce826f238427688de81170e941c78553039e15a41a982910ee61bb4757864103be078400086a10d4604dc04585ad091e004c55c878d086a180a0adc04b02b625640b1853702ca1f2c1c587730efa1bb4757873523da1a8c1438aba82cb0114832815b0096269a0adc1630a6e01140e785530ad21dc43b98eab1d5e05941c686a320ca056c4b8416582c614dc0229065069a0e2c2a985690ee61bb475786a315b63d1c8f682810ee23aac0e783a9158e0a443908a1d06461404712415b874a3d1c054815b0add058e0b1804b135e13b44d6416382c625e40b184ed12e9058e2a981cf0a6e05940b483a5079e3aac2b781f5079e0e2c17580450322227400086ed0dea1cb43da90e502c60ef20b4c5eb143105962a984ed0bb605941d282d921c905962f58a1282c72abc0adc27f21a505662a982970ad1053e56380fa828f14dc0a1c76f12e104fe16e83a121c904862a8908a820b11cc27b40d982e617c2041c6472379012e022804b00fa0d34547817b02ee0ec406a80830396053c11c4083808a012c03e834d151e0ec406a81b321e20d7c041407d951e05ec0bb80d5076201f411c4083a1e21604085404f81ae0364165404b808a3e9c022804f020a012c1d8908f069a051c32d80831fce35e46a48259047e36ac7db8d58820b04fc0a781af0999020e02283b1211e03ec1a6804f00961f34323867b0cb63f9c0418d731b3e096469f408389ce0412025c04f008a0ec4847804b0aa2137c0db8de10a6e07ec2b480d90efa1cd402281bd069a020c582831b024219f43408b610611013e02283b100960d342a88537009e072c0e4813f029e05ec0508238809f137c2b4877d0e6a04840a186871af2309c12582570bda17bc6ac8d491fba013a0a1cf4d2142295477c8746824304840a1410589c204120a3c31b006e08947da84cf0d29050e46385a911ed048641c8a12820b23fc4b98ba113a103de1148e4904ba31e205fcdf918a6093c72b404ba0ca0116005804b072e0bac05f80528017002c05180448017002c02585f9014603dc3b689470c4e1dc47558ac7123503de051804b05d6014c00585f9072e17ac07b891b0a9e107a07bc49912163b6437c40a380960bac02980a3072e) (ReplayFast.packedGroup 6 0x2de06a8722806706f4022847b096e04dc06a84cb0226044428a85210066024c05a8923122214ac29c8d3b016e13243968285127e1b541e04137837a153c4888539032e02942b4411d8d5a1e3c0e5410d88960d6c44d8129016612dc0de813703ae07ec08e810c83af007c4a341cb925e1f8449141c98196463a0dfc1bd1235065e497893f032e2442068c0d11ea6016c08941bd837e000423d81bc838305bc8a989f4837f11a400041bd8a8e02d4307881b1e1e149c35e41af874205520cbc3a302ab0e1c3b98ae90ef9054e4ce81530a9e03320a9c9a7133a16940aa40558c1e13fc0a38469016a11ec7de8f0f00aa054c28291dc831b183c27f8147016a3efa0bec4e7032d058e1d4881082b7151c3fb414f870e439a0a6d1d70a31034e00180d282370e9c08d40f389be03ca0a3c81b102d04fe29d82c8819f0e94067403b872a00ea09ec16f13bd04ae13d800081470644051405385d6014a066c2eb0199049609282e8822f0bac08b410b8a6a0a72072c4f90911034e00381f6816f0e2c3768eaf23da2b9c3514057870e015a03dc2171411015e29a81390045000681080008047154c15d8568800301ec4e7800100f6012c011805711fa29343b98eaf0ee23aac4d38a010a6e299c8f78a190c8e2fa40a7407b80f6293405b407b8ee23aac05b807b00463aec025877d0e6a034a05bc05711ca01ee03d84db00ae02dc07d8001009623d429b80e512062fa4323886881cb14dc02580570cca23d205bc07b00ae0e9429b890108de139c219407b80ae01ec29b82dd06fe022e2a884730a2501ee011804b0aa2234429b86df05e5015e0008023009622e444d813d00f6154429b8057130626fc4e48a670f561ecc75587291e3615ac4db846d0115015e00088b900f6008c2a8844b06be0dec44d813d02523afc059804b08f6015c40b80c10c5a280405b8a190c9e299c3d587b11d561c5c0fa8355042e0bea05bc7011319005e225835f113604f475f80b30c5a005a03dc00108960d7c44d813d1d7e02cc45c854b004602dc1d28537002e0304316873f08da045403d904501c9005e594801700f6042a05bc023000222e4225835f113604f475f80b3009611ec02b862d231616944ce87eb135d015e59487e9021900060008057016e04ac060853907221aea09aca1922a62802095c0570046154405b8539009626644c181bd070e11ec4cf846f0ad61dcc3768eaf23da1a8c42580930bfe21da067c3ab13d102de4b880578002030409580b70aa60e940fa8eab079e04ac05b8553000203041d281f51d561cac1b8805700960bbc46d40b780ae04ac29c8023016e23341938135016f015c0958539004602dc39687330dda1ca484085510dbe15aa05bc02300ae012c177813f11a1015e095800100ae154c06083a503ea1be429c8eab0e56465405b814d009611bc4e040b7874a0e042a980c103ea3aac39583bf016e1be202bc0230256033c0c6815b0a8e015c0d740cf8256000429c80230aa2033c09a87330e5215ac2378984826b008c02580d385de2602067c0d3019e04d401185510a720bbc39987290ad2137c39686ed238e024c74b812908f6012c0ad85471dae294c1f68017090e0b6410b834114ea12bc33f8dd0816f14e405b413580460632095c00102fa03042a983a503ea3aac395804b05de25aa000c0230256000409a88fd2112273a09ac8c5028e2552000c023025606fc29c800102c6012c4c08135119900060df81c10256012c0e4819100020dc42a985390f22208c2b54001891a154c1c08539056615ac3a8800083930dc4025875c838306fc84480230256235a0dfc961037e136c09588ca837f008c4ac41bd93064224469415d93d205ec509412b825606f44e7847b004641fc1c885390ad61dcc376815c837b04ac4b841bb842e25aa0dcc96512ea06d629b817a835f1e944d9822b0e59015e2a8898b132e26b42738056831b012c4ce412b831a06bc29c855308f604ac37687730ad61cb4025846f05de28120d9c46f197506be0c689750a6e154c025896b04320daa0cbc46f0369063623d8023009615440be853902561bb439687730ad611bc177899a82fb008c02589530aa2255c237853705e505ee1d580cb08de1cfa06cc33501b105a6025896a82bb2b748f6415ba2a626ba095c53915ba471a024cf5f1de5011e27d84830762125c78f402382b60124011804701f502660dd896a8093056c1ab815d08e640840bd85390a9e05742b587770e9a1dcc75786ed0ee207340b4815b0a8e012c282818d09ae077c049809501322abc35083290bfe16b423f8f5f0e4e0f842fa86030f1a271c095864b109227542e583f509ce0124217417b92c205a68108168810714dc2a784e7093e020c2b2416982ba11cc0ae854f210e05a44b8415da042008c02588cb11ea05740bbc833120105763be873505de23f202bc3a300ad011e27d817c805b061c5054023805a0764025815b00460014023850502fa175c4bd84a113b5015e16787b6808f153c0ad804b004600140168047204207342a7853705c60e9c02b89cf22c61dcc0dc8a1280af0e9c0e6854f066a167c13780a8808f012c0ad8023000a0e2429b81d912c20e9c8108971059e081a016c04b02b6008c002838903b225944de82e3039a40844f483a100ad008e2a384cb151e01f4011802d0a42)) (q (ReplayFast.packedGroup 6 0x2b44c5806b04d61bca056c4830a8e0e1c29c81cd0a02081c00683ab0faa1be437f86ed0cd638dc049812905c612b41ac83ed04d2038459481790389029e0538965014e02b429c82070d4e0e4c8a5860f06ce27bc15181090126066a056c0a7132e081c4de91812119029e10380a712b22ea475587710a6e04244ba40a7840e1a9c29c80a70726452c30783670546024c33586eb0dda3aac3b987d5021226b2053c207014e02b44c5410989ce166a053c54f014e26b42738108840f084c006839b0d4e081c10f82190406089401d854b079203ec7c48333025205c43df903103510896103821f0432080c006839b075e232c29b817d01f6157c82387d0840f081c7558771043e0864101821b0aa214dc2b3420389e6080a10fc00d0afa0e6a10ec00d1205086e2378202843300344604213801a23b2103c00d0975080e0068900840311cc0ffc4e90a9e2b3a0fdc5e321dd07e61c382eb042a44a46eb81d683ef13a416a807103ed076e171817103b507de29b82c083cb1a7c14741db8f02179a0e5c4e70e9d06fe1be834105be0ee20a7cb1b022d034e1d481730a6e20da048c37d21f501ee7a48ff103c901761d78fe4801f24444a18091128d003602e9021008a003440d800f138d004641e899c801f0174008902108f601140a3800d029e158c3538089066641644b58539126e003c0e591da801f004402e902120b201140a3800d037e1a9c40d8089001e24dc4b5847b025204c403d84f901a63f341f141bf808a24dc4b581bf1a7e04c427c8a08829f35840fc8d3c801b003402e9021008a00440a3847b20b2053c1a2909d025e072e37784d1008a076c0b084f9039607dc2b18d6103f315cc129823d0bda30748258d4e83ef06b403783e2839701140e541db99b6338466e82530ac606b20e5cd3d0ac606fe69f8cdb09f205820a7c01100ba4084022881b08f6248c1718337042e053c69e89470ac606fa006c05d204211ec022814720b21a9c40d81371a7a158c0448d371a7e003c0ed868d075a003431a40cd870a085c1a282fc802301748108011129641644bd8045141642743758eab03ee004402e9021129641644bd80451416072c40d85370f1e03320e5c01100ba40844a5905912f642743758eab039607de8f38f1d1365072e15486a700220174810894b008a206c23d80d1011208d40a3800f0e0213cc4e940cd950a26e2048c46f076501760e581b3008a004429e81cb036642fc06686a70a020d3402e808d0121075e8938e3683970bac0e541bf89f234fa0ddc1bf0df103363548011019a075a0cbc389022d058e1a287d2822f0b3410b826b074e0b8c19b87070d3e0bda056c33702c5005e1c980ac8023045c8108011103611ec00b81f7022e065c3c7817d0a7213a44ce816d07520dd441b417d8a7213a40dd401783ee005c08b81970f1e25640b684e9107a0ea437d86c502fa25d20fbc1172042065c3c7891b096e062449b82e302e6005c4888387028e248c10b827d1a1d076e4b082cd12c9065e0ed81172042005c25b8189028e07cc0cb816d09d2153c41e83a9067e1bec51d84d10e3e06ac03b8a0502da1efc0978964832f13a429b8197037626720f9c91b126e0cdc0b1892e83b7045c81086a701a200140448235028e076c274800e83b7248c007821718c5003e007868d1e49058e17180cb045a058a0cbc94f12a625443a08217129d045e08b8045032e06ce3548a00832f153c00b8761022e1d8c2748197159d045e35484b70d4e075c09380dd09c21da40eb847b002e1d840ed81a30a7212dc22b8117058a06ca0e5c81b039507c6270814483bf139c3b441db88f6075c175800501aa01f408941d7903628040e5c757032e11ec0a391f2837705c43e8414589020a6200bc017037641643b184e908f612dc3b48145021a068c067816d0f261bec362817c837f26c44f4417d8a9e11bc1f9850d106d051600b81bb00a6416423d84b70ac214243b484b70d4e05140be41bb8d52408423d8fa71d46051c5008757042e34f40cbc46f0ed105161fe90110b32163c3304017828a1a9c1bb80170ec505a60518a00828b1aa427480b70d4e0ddc0d1816d0a6e0ea41c88836826f06ec4b0411d86860e8c0544033806604740a280a3026e41640b48a00826f00cc08e814509d2153c29b85690ee63abc37687711d56028c23d84b712d626742cb838f0c0e3adc55781f11036282404986470bfe03044e381db021e0a2409b416989d2153c29b85690ee23aac05191871339051608e8005006614dc274854f0ad21dcc37680d508f62bf408e8005016e1e7c0b4413794a634ea08ec38900660f7c29b82eb09d211ec2a784b70ad21dcc3be8eaf0e6a1a8c2ff81370166416408e8197100a06fc4e78391028906fe40283e90b21065e274854f0ad21df439a87b90f0905161098876823b11ec0de80b7021a04741ec83a313e904de1c48537006613a42a785690ee63abc35185ff08f604dc3568da715e6022209bc0331086160c4b8411da0b211ec0de8a19021b112c1ad889b01660512019c1bd008a24dc0de803320b2043408e8911014a2a9c45a411d80661e3c0df410d837a14dc086892f0756029425f410d837a246c01981bd008a206c0a3811c806706f40228033126d03662738932806706f449f803306fa06f42a780d9123500ce23d810d0065) (ReplayFast.packedGroup 6 0x1e6040847300f10206008800d014e1d5c04085f8814f01e4008800f03660034005808101f6178406e80a709da1da2053c011001e06cc006800b0bc2037429a83a90a020d342a9801d0ace20dc3b0877702ce0e642a5814b0db2071c0f5806f01260b6c081408181a601fe00881de80f30044006839a8023059400786a700f215f449b80110102074c0028af112d611cc2a880a7138e15d4108807f0126077450440a7801e15f449b8011010201e42398af112d62944846401180f2003c2be8937001a07b42a980a7138e17e400884e902da281437d8eab08ea01cc26887710b4e069c40e896a814f07b403c800f0afa24dc35380a702de004437c86ed211a0ddc4b540a78aa6003c2be893700f213d423980788103003c4ce4079801e003447a406b86861cd436590570f89011e1c282eb00f6085c0a7400f808e003c06e806b0ec613bc29a800d0736166c3ba84d10ec604cc006839b0ed20ce4580406b808e003c06e806b0ed201e4040802f03450206006839b0ed213b429a82970b3501e6006839b08ea1d842a883b2801f011c00686a72042003c7ce8079010217e42a582eb072a029c3538f9d022e14dc23985510da2042c03884730b361ddc3ba86d909a20dbc09481eb012603f484b80c5130d0206035800f100a1a9c810800f1f3a0e54023807905d6152c05380cd0a6e039203cc00d0432087437388d6801f4084023800d00f202042fc82eb02c20034043800f026e1544488807112f204cc0858bf108da456a007c537015a1bbc2688551001e1b44097836e8103153c03c9021008e003c23981ff021625e203cc047001a232c10e82e3066e41b2023c00d008e1524084839b00f21d8c3b4807309e6047c07d848309f204942af8081183d04963b1876909e600341cd80730346031460f8cb9041a482208fc10900f21d8c3b484f3001a0e6c039854f07e60ce40b880eb0dc606aa03cc04700d6201408487570a0a00341cd82eb00f2153208bc00d010e248c4a1821705b61d9a084c06b15d6011a075c4e9065a0422072c47309d2153c3d040cd896e0624491891b042e0b6c0b98d0e808f003402385f9019a0e6c3b0853701ca08043b140e58a0a00341cd806b0bf20104307876908e60b1427383f3021238f43b987770dda1d343358e37012603d4094842f07c20122066d15500d501fe1c983ad04e2084430785470b5e02ec2228ad71f8e0de4092811f0965011e006807f07361d8429b8757211a1bb43b980470ec61dac2cd404780fe01ac00680cd01f61d841cd8757211a1bac755804721de068a066c07f0ec200341cd8757211a1bb43b98537037501fe175800d019a03ec03f80e51196244427c813700f2021c0388c2f185613cc16d895e81cb03940b186f10dda1b643b980eb0aa211cc38c40eb81ca026c239909708e642144a140e584321544101821b159d01fe00680fb00d61a9c27d83ad0b8e0d3c1af807f0bde17b4072861716a901fe34c86970c7e19640a8807e819b40840358117019a24444ba84e90a9e14dc00681b70ace1ddc3a687710eb63bb425b86a707e603ac16285e902fa18442338511073905f6175862f12c204dc0ac90611b89033629c8163019a08044a14117801a232c0be88c080d701ac08b8222837704243b4411780d6081c37b806b001a045c2fc8537040e1da427380750581045e03581170445024619a8090822f01ac3ab806b022e1d8c10382d10a6e01ac1038769033701cc27982c0822f1aa40358537040e0b4408b800d0336269c1ab80dd08e6193c0dd809323aa05e20ddc54b03d23c641ad8129211e127407d419b840e01ac0e780cf03761f5208bc20700d61d5c14a8760819b1d44084406b8336045c4de806b0a960e5410382eb001a029c10b80cd00763e2425a8eeb125e01c41958c10819b066c08b899705d601ac1ca854b014e081c0068217038a033449741c5840e0b6c03586a720b63bac1cf80931555066e751806a822f01ac3538f9d022d05e607f86db0b35045e175806b072a152c05382070afa045c491898b0aa614a208bc2070afa003410b80cd070a246c0e78116819b01c40438c10814f3d247f881ea80d703344b2806b001a029c07d80cd0bf2081c5278911075e0bac09b834505aa01c412f82e3074e08b4132817903361c0a0bcca3d1f5a2c5a066c06b001a029c07d8a4f0bf2081c0b186ef09a203344f7892f025e01cc2798a8c819b293c0b186ef09a21bac1c381cd019a04bc14a8c9113aa0ce454140cd82f2248a053c0a712ca15f4053891109d2076c10340a7814e15f40be892e814f15f410386a7014e183c1b1800d010e05f48c48942814f0a540be892280d7081c006806b014e17e40e28965040e058c37886ef0e161c5c49789bd025e026c0f280cc838b0bac0e2891112b204dc2a982d509ea11b48ad8d36838b058c37586f10dde3aac36c84d10faa246c097807105aa0dbc2b181030136262a0b1c5392102427449140a7814e265c4b28539125e13a40b140a7840e029c488895909d205b45d490f705f1029e1758539014e2a4c0f940a782fa246a035c207001a0d3c05380fb0bf201ac4cb896503f626f2035c20700d625640e783ab0faa0b8c37c819ba2c62582035c20700d60e1c29c81cd015a1bac75587d5131605e61358ffe815b420489989d880d70e1c29c81cd001a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c29b802701f6157c27c82af0622007c21b872d049a3abc0348009201d009e29b837d00160c52008c011000e1544005800d06fa0d0c0c885370cbe03e2007c005000e20140068053016e0d0c0058027062e003c4ec40278016009a029c011000e002c18b89ae8077035c87e400f85ba003a013c3171205007e00590328023001c0058553001a0df41ed400d800a228c1c4800b000e0c5c29b854b0322001450c800d11fa0ce4008803d149a1dc43b987751d563abc26890ef0d42269c323855f1d62284c27981568023001c19c8005001a23f429b817101d6284a006c537001602dc4d383c31425001e0068045000e001400589370a6e0e24008880512460b740454011801a0044041891a802b20e44d340118136001e0058007037a4164002893f0022252c0c3891b002a248c4a1846f05b20f9200ac805000900460058033000f00344604005803e00540088191000e014c00282eb0016029c4fc896500f2017427c812f0a8e120c5e08647148d007e008801520b2014c01d80fb09d2152c77480931d46001c00588ed137a11cc1b04015802a00440038053000a002c4f489650a720eea00ac01f0022001c0298005001627a44fc8343002a203429b85f911da14740a691d2803f002c0198011000e014c00289e911da0df41a184730dc21dcc3be87150e6a0f641e08355029a02f48b78cc68023001c008892f0033002c00081bd0bf100460038011204224ba008c0110016014c0198007000a27a44b2853111d900460038019002224ba00cc00700a60014005818f13e900560038053000a002c18b89f48013191c004400780a60014005801f000e039c00a81f70bf20064198909c8033002c52689610eee031c16886d9004e25d200ac00700a614dc00f800b002a00ec7518eeb0916024c2748473018e05e411382d100e6275200ac00701ce014c00283890a6e007c00a85f9029a006429b819b142500560038053000a0e2429b801f0016153c27486b5023a1dc43b9877710fe1b747768eaf0db21d3423986a10d46284c325864d00e6066c1f9846b230a03f47b986130101001e02980050712002c00f853705d6023c067807f018200cc23d881b01a2034c84e86ed0dea1dcc3da86a30bfe056c00a800703621544178856a81a703444bd896100ba059c0c0815b0bfe0a32060c53700161544465909d0dda1dcc22a407f8016014c002819105d60584060807e819f023c02980050016007c29b80cf07462be42a887450239033e29b800b0aa225c484e86ed07223252047c053000a0e2429b801f0016023c01d90591d46122c47286b504d61dc43568b111ffd023e00f819100a60014067808f001623f42a8856d0239033e0058053000a007c18b85370322240c50c83a303ce112c44d8a7b0bfe00cc1ad860903c628aa060c133025e25e2047c80d08f6043200fc00b003e023c48880cf118203042fc908912450306047801f1222033c460800b0a9e030449180a521150306047801f1222030406788c1127e1ab4307894306c61f8a067c053000a002c8a989470a8e14dc01980cd92961544115877306d6250a060c08f00a60014005801f1222454c4a3854707460554060894b014a22d2060c053000a0e24175800b04561cb436a83bc811f40840298005003e023c1d180c1071214dc00c40c1801606f400085f9119605540bb408f80a6001400581bd000217e40c7854f02560e2429b801f12e223f443f8a19039a14142a386dd0a3a1dcc75783290d421a8c23f864b0c9a1c942fa8a130c06072c040c78d0c2a16f200fc053000a002c29b83890102004406080cd0066007c047894a819b14dc00c88c08183002c49f8ea320b23bac49188c101260b4428e86db01fd020e578893e8103014c002800b001a251c0c78a6712961ed401d8735127e14947518922803315441d1800b0031014e04189970106002c04081bd00a6246c4ce85510a6e03044ac909d0dda1dcc32f85688183020c2a8800b010206f4029899d123641644d3865f023902b600580328107020c0b7800b010206f44978537071202b44b2812f0d72008a056c083001605bc04081bd125e154c82c80cf13d20d0c35c80a8810714dc0058081037a014c04180c1015a034a041c00b010203040dc800b0a6e06f402980cd0106034e0bd8a0481070eac2a9800b0712020a066d05900160572060c537001606f40bd8942815b2ac484e408386860722040c0830102265a041c081015a020c02989590016235c48d899d213a1bb43b988211359020e00580010bf202b404088d712b20e3c06089af0a0a03344d3834f0d5a020c4d640cd8b4a0b5c3c184751359030600580010bf2020431384e1031e1dcc0a9899d069e162a056c0ad0102030448d8ea313160b4429b819b1359030604080c1002226ba060c00b000217e405680810c4e1df439a8aff020902b604088d6814f05bc0058965108624ba041c4750105020604088ed0137002c2fd40818aa602043ea8eab0ee2002c5874081801606d4480407f8d5a33aa03cc00b03822592027c5390a6a25e2008c00b002100762a884e1090204b41fb81750985004677d8000801f21141e0400d80163a8c000400b8022003c0d9800d00160d3403c81a3000a0ec41cd81d5005e1d5c3b08551211a026c23986f1003a1b6426f807f01f63c7c0609145009d) (ReplayFast.packedGroup 6 0x30600087fa817b000448c40b98002448205bc00122fd02b600091008153000449040a7800226ea052c0011329028e000892c814300044a2409b8002285a04cc00113e502560008a2c811f000450d408b80022692041c0011279020600089c480ff000449a40798002281a034c00113fd0196000894c80c70004487405d8002273202cc00112f9015e000896880ab00044fb40538002279a027c00113f5006e34d869d00350136000897d141a2b4c516404b8f5235ba023c5451515008e0009049141a01540a3802313b901160008a0c80470b648b9401f8002241c008c00501f6140400f8001143e001407d8501003e001407d85011d460114849908f0af645741ad80230a9607a405c917b00b2004403186771e923722022cea3000245fc01d8015146201063958eab004d00ee000820a80671564570402f84c603cc01787d7083a39fa017c4291cf1009e0008026805b00044e6821713fd008e01180010461009e87789b48047000447d88e3059e23aa00fc55b063900660008a28802305fc03290b8800b0004002907319a200040029073120d00163288001141a001431c8010802b00044ee40118002001400580090022005401789b4802b000425489dc80230004004800b000a05244da82df07e1001e00089b4800b001c839800513c24084003854520e60014500820f000e001483988f50af22672007c00119a1001e7d380068017000450f400780022834002c005093600044fd8001000a001c1ab8a2c800f000400380091d46152c16b83a305d6082c4ee80470fb1001e0008005096a287a002c651000226d4002850516a6003a002c0050016003c283857901c227d44f780df000d003e0008005074a002c00782eb1d763aac3958ea3137645ac518400f800a15e4005c6510013000448340058ca20012003c4e3197100168108001134a23ec00089e70756030c0e783891d46273413581070df22b92000c001000e001400581d50095001e0008045001606f4002804b20ca0e5c0038ed90df21cb4004801511ad00260008045158e0062003c5370002011400581bd000a419400388cb02862562000c005000200443c7800f071e0014000800b0022003423d80330a7206f40048937133a282c4e385530b2e28242a38a0509e611bc2b480230ebe1dcc09486470dda3abc39e8607155e294c155401d8042006c2f78630802300040028011001600cc004802c8023002c000800f037a00240058a01126e06744ce400d816a0842000c0010012001c00580988003004400080090bf2003c01d800d01b1004600080070012002c47a896b140224dc29c851d0efa1cd42304001800a002c0008629001e14e4002800b0002010400c800911ea28041b8899d08e614743b887730eee1bb4757874d238e3a5c0498029012a04a43078ed11d6e0d743238011141205048838a05058a0f841f684e707e610bc05080e901ea3332008c00b1d5e2abc75b85ad0eb600244338539039a00642aa85f50039003e003800912d500362fc84e900750026006800b001e002426f80110a8e00cc0de8005003e13cc84e812f144e1bac5e084831d56191c75884ab0086060c41e865e803f002c2a380330a7206f4066401180221b440044011801600340079153037a251a007c009000e1d14006800b037a001c488400d801a0024005800f002202942fc908919210046004800d0ae1003e0038745122100360058001000a18a4007800d0a72002400c84e7000a002c000827109be00442a38a1306e226b41d8851d0ee61bb47578329030a121c24283ed07d602841ea4011801e003429c8009003213840058a19035e1472007c00903fa0062006c0090032139c00389748013002c006800f0012001c002800b12b2061c008400d8a720034004800f001606f4002891b0066061c4a54011806625ea007c553001600240de8007001e14e41c38057004615a40978773128e02b42a3822b1295003e005830d122100363c3909c80130024026800b001a004429c803b001e094407d4011809a001c005891111960ce400885f901f6258427c86ad02b23952008c537000e05c40758974801b0024026800b0712004429c804f0bf203ec006848309f21b5401385470652222c396801f1245013e0058843116a06bc49f4011800e0e244888971068614dc008404d809a14e40058019116a1dcc3768e371d5e44e44258eb70c8e0bb428281f91a7d013600c854f0016000400380050a6e15a43be873505de18a44b8403b800a002c02685f8804f14e400583bb1181003e005854f108623048458922801300ec004803b00160064027800f026900260048551004d013e01d80050016000400c804d872614b445a403b800e002c4bc8317031e006448840278bf20064003800b0a7215a43b986ed213a38dc89982ad2116247a008c00b0099003e1be8007009e002c2a783a10e750026005884300110036003800b12e223f409089ce801307c44a34007800e028c004800f001a001405b800701460024008899d074a0044004800701460644005899d0daa154c0544011801a41640048169000d00360038005100a0024051800b11ea271c2a88473001a28043d782dd0a6e144a006caf10012001c051899d0012001c051800d001f13cc502400d800e002c1864009800a001c008803b016e003c006837d03a2)) (q (ReplayFast.packedGroup 6 0x1b200dc0e7010e006c46c8477222a1aac06380ef01b6021c88a8599167e1aac076835105ce1954010807914aa0b7c16d83fb12390086346867700c6191200dc08708ee445407780ed00360d4435583e700420a0c06d401b8d56006a06dcd6f1ae2048460b401b88ee1e5401085d5010e4454076860d029201cc06d8a350035036e07383e701f604ac039808708ee445407780db02e2300c3468c0a80370afc00d414985be24fa077c0ed05be24fc043814901da039c0a584fd01f601cc077855d031205c45ff40c7888e1f7c06340ef8a8603ba0a5cb530291036e1f3845b01b503f619f80fc818f031c31a80cd0119021e07380ed010d052607480ac828b365c09a8d7c828304a418140ed8ca203a681082df0015019e0a28ef901da03a40338d3681d31a2434190b0800b001409680e91889001662480051c6503b60a2862b0bb219dc3448141189231540748c45029211342db81a10bfe00942ec80ec828316dc0d085ff004a176409680051c9a38cc226814b01db03b40a6831f02810536031855b087d03b614180ed021e24120a5c4b7097a323c68b4149896e12f46478c00828b052431581448293052409181451a6e081462785b10cee1a0c62a8c530972174431d862518a217cc26a4149828a18ac72086891c8a1a0c34f8e42828b051462481231c750516088812d188d050e62b812d1c9d0506076810f0011000e00183ee822737844428112827f020405440f3871e1a943d587b31d561b2451f8b91135d006e30b801a81ab035403b86e480470d3c079800900160d3401141399bea37c40818dee826f085c02240f3869e039c0058191069a03cc01d8044800b108400241358846001203ac075000904ce20e80048263106c002412d884e0012095c4eb000904a62718004824b105c0024123882a0012090c41100090476207800482231034002410788120012081c40700090406202800481eb10a4002409f884a001200bc38703ad0036006801680c3027c03040f3876a007a008c0e7002103c62dd87ac8037006c3bd40e988320012072c07f0ffe02a2053c2d905a6029a06ac4f1000901ce039800481673fb405988c101aa11c400240d59fda02cc4608af112361514357900501f606240b983b708ee03140708caa818f01e47f1863481871194088402f805e0012057c5bf0f5902461f9800480ef01dc002408380ae041c041408581e2001203ec0cd07dd016e091818701aa2a3c1fc8819151e016c03e808480f303cc002406b8a8e14fc1c786ed1d5e0ca40f08aaf0a4e203a00cc6ab01e9001600283e70031011e1a88c168043183c06b4005804225d402380050eda2812002c019004225d40238503000a2d744d64005800a250c513806b14260fa4353801901ea011a035c0051286289c0b68557003200844ba83890a8a3e2409483a906720b8c56390510df21bec38a871f05ea09041974047800a250c5138a2309ca01e45098383008e2814099864f027e0d0c3ac86e90d9601ac0d6825305f9011e5138005128600844ba8a2300f2284c1cc838309ca00642a28171067a011c4d68e99025206a4268872f15a21a9c23b844e808f0cf40b880190aae011c5204079944e00144a1802112ea139400c854515e23e244d681290aae173c8068a04804300144a18a27003201e45098021140a0d2c07289ad02da0472010c0190d5e14fc13686eb0dde3aac3aa813f14461f744d68a9313de00848a4890080f300144a18a2700f224041c78091144605c419e87f48123006428180e9012101e60028943144e006403c86a708fa02bc55a89ac815f14fc00c83a50aae05b406191f523ee288c50281290a82140c03188c280f30e3c00c86ab156a02bc4d64005800a116c00c400580f2284c5138019209200642838005120225d4048c9ad0122006435585431472148475d86f90dda181c55e809316722752048c477003101e63d3801880c7145c2bf4057868e0d1403440018002018c03f813901410006000807900ad010602483a503da0b7c02087c48093003c022403b8012003c02c80652042002c01d83a1009a297c28280150122013c08181bf01261cb4376860f21820a8409483c500910246004800b05ae024439886d90032031c23880750201047e8998edb0b6504760c48cfe822f102c086c00f001103ae06280c7014902060758080820b0ea40e7872104d207ba06ccc1501b23372081c00900b20e0c3e18ecb0c0d03fe357802081e303fc08180f1020a31c2010c089075a0f2c1ae847d207619e434686850c6a18dc30c883b0f120082085c01b04f104261108f49006e0452030c00500c203ea03cc13100f1041e1a0807e820b040c2078c80820703fc0788425081a31ca078c429084e03c207fc413234610ac20a8e8481fb0cec19b893081e703cc1ee85a1153503e61d28383198503ce1ee80f3083a101463940f398d6104473a40eb81d600544b080f316a6137c27e8503131205144c340f38d5603cc07ac503169503ce4b0812f05d606440b080f513a205ac19c8cd5031241e407940f5963e44ca079c8e100e63fda075c45b002903a62ae8494806b00d48928f6e81cb1abc2fe40df8ab61ac406ec5430921036688e912e81af11dc31b40d386720b8c3278ede819f0e4c7ca40cd8b7616fc31b40478252011a061c55702da16aa000c00112ed) (ReplayFast.packedGroup 6 0x3f9c8d68f3a802f003c004801d004611ec0058fe90f5234dc00b86870fc9005e00780091a6e008c1c1801901e222e402c806b01d90016010800f001211ec0158017005a014c002868914aa08ec8e1812d00ad00b60178a551b9100ae010800f001211ec00e850100561a1c345802d01ee388a016c00f001200b4626811d0226311a016c00f0012048407a81131c7d00ae7278c5701ea048472c91b91c89009e058813b02290086020800a803b002c00e800f00120b641698015031a013a00ec00b003a0cf4032401d8706006c5938011000e2e44032401b8022013200cc0ff047e04e200bcff90031004600888a50042007400b800f0012016c34685ed046e006a010c01d004e008200ec01d0a0a005a013c8a50021008600b8021004e1a2c007800908f6016c0568d5b1ae235d4124811d1a9a170c6b74027801e002423d805b0c6e35ac30780908043003c004847b00b61a9c31a8637206a3c9401580370536030a00ec0170022003c004801d0042016407180610a11006e056801b1a9900760078009002e016c2f6823700224024346801c8043004480480210016003c0048011015611ec0f6811300f2007c03e86a7005900860089009015a0e3c03280d50129005e00888a5002d007e01c803e802f002c00b801b001e002400f8059071e0ccc02d804f05a61f6c39687310dda1c143038093004241ac6a54021801e002423d805b021e01bc59282671bea027c6f94017802e003c004805b08f60064007800900223a9c02d801d8016130402740198b862c940424017801e002402d80111d4e3fe400c80ad0386005c0a0800f00120044753805b1ff202b42f68021004e19bc311800b003a130404c401d88f61f3432b822f0039009e6ac82451ad5008635381270129006e007800900b6030200cc01b003235ca00dc00f001211ec6b84019822204b40258c16802f003c004805b011e130402a40118022003c40d80088023003c004847b00b60044048810900d10046810800f001211ec084805b01a208d400f86ad01120ccc09f8011027a3c941668f090d1a03ba008c01f00b2003c004853f00b61c0410b8a5b0145003e007801701d2004400c4017802e40840134019802e40840078019002e039c036808d00760e4c3569003007a008400d403d803201b40248059002e00ec13686eb1d560e4c35683cb073e2c8201dc019001e01b401382db0101009e00c806d011a003c073801b80e2036200cc01715e2006407580e701c24084036801b00a2445485285a28037005c578801901d6039c07080211965006645180178016003c1d0801b01720e0c1dc872b1d56005c0f68026802f012400d83a101ce001c00f80470075004600c806d009204bc29f82e30672005c02e806d009209b437784d1067204bc0e980e7007a00442a3807300ce069407d81670abe120c360403d8c1e01b4024826d0dde134429f833905c604bc00b821520da1bac1c781cd01ce0ed406782a100ce09a4139827104ea02ec01e8fff064a0262033c073025606b2029c1431ca900fe01f811480a3408423d810d0ab200240e781ed08da0ea4028807316421be4376806700a609a413880eb0f36046416a813c80cf005423d800900a201cc1d4855908da0b6c5a44051875211ec08685590012073c236807f018a43bc1c482e30df21bb435b826900a602a402880750f35014e307839315aa0a8c4a4805880a30b6c004404d875202dc045404780b2124c024404185a6013a016cfa700b207341d0847b07060d340168007002a016c1e7804f0e1a0b3c1358d5b1ac21c8419082b4805b01440034011821a0114008800b012a2b4c00cc01f00b100460868011009a002a008c00b0012004400380090082006200fc45b022e116c578801f010600b47518053008d015e61b8d371b9208fc621868d00ce312a016c45b003e00b45788350805b152c751807b15e2116c004801b003e356c69b805701ca00b200fcaf103b2007a034c05d1a6d014e02d80a700a5017609b801480a72bc402d811700ba014c1668069005a34dc7f7807b1fe63eb47f58549017e193c04d408d811a016207fce1f1c42040c71240ef9ac635840888d5e81db1cb48d540df983204c461040dd97f604745fb40d781ba035c099813118c103767308c5d026a39aa06bcc5901ea3992063c1331b0102d669681331a4502ce346850e814b2fb455d4097828a3072002c0051c6a391c0998c4a80f301e404b8d810202363204bc131023a35ea048c0a700a60b3402e408d825e0122043c6770d0617bc35f808c80f336246be81071b2d01b603680650032246c2ae80dc80db1aac032401980da0064032406d928e01942ac83e7129612040b98ac70df61b1409480910985018e032806d125e018c48d80cb00f2248c06f894b15ca1bf4389811a80db01e449180650166244429f80631236156404388c121020314036408781fe019203cc07900c6246a03cc0790c1e3b9c049806501fe230405989110ab20314303806d8dd63aac03640798c1e01942a1806300f211e405a878b08b901e6031891b0ab224bc3078065072602cc48888c1178e1be4376860701260a8c13a84770d621e5404b80d680db0ea40fa406383160192023c3511ab5008616a80a4803703bc04380ed01ce006c03a810d008d006e0438477222a006c7f186ab07ce))) (q (q (ReplayFast.packedGroup 4 0x150c000400b8a0e0002004c5030001001e23b8000800b1aac000c0052012003c00486ad028e00340008015008a1c040274001800200148108062800300140038001001e002423d86ad0c6e18cc044900306ba021a003c1910022001405e85eb0d5a0ddc0228059067201dc89d4001801e002423d8005204200040368011031202f4356837700b214fc2f5804506721f0489d82c5025a048c6934001801e002423d80050d5a0ddc02c85eb204217fc00580010d0618d40188619000d00060058333001e002423d8005075a1ab42ff80250002004c2da863506da0d7c2f785ed0cee44fc085401380160ccc00084f9001e002423d80050d5a0ddc2f590210bee18743478441019a12c401a802e800300142f590210d5a0ddc000805921821bac2ff86f50f6a004c022853f071e0eb400882e301a604144d7401380fe16cc050400b9e7a0012003c53f0022191c0af80f30142047c03f4005801e0024002818d0016007419d801505b2008c6ad40058022001c0078009001600740e78005009e032c06082d306762ebc1a68045032e206c00a40058ab2073c007800908f6002c1c1801d00360084002827b004e016429f80f9014a46ac395872d1d5608243768033238e032401480130da60272002c021001e002423d801d000a008c59280170a66) (ReplayFast.packedGroup 3 0x1e200bc0d70332037c60e4005800e000c00484c71e7a002c00280f11eba02cc07e80da800b00040058003000a00e4021801700d90016002800900f9005e00b80191596064c0cf81211a39006600b802115960654606811d180d005e00c801719f6048467e40178032005c07a8cf88003004c00580010311009e1ff8078802b005405a813501ea3482012c09701ea031a011cc21023a306a010cc5d18b60474630401d9ada04046b7401b9b7a18d2001c01300123c141fe858f0005006606e8bf8802f049408e8bf8802b302460281311819004600280108003116c000401389fa0002008c5870001003e2c28000801b)) (q (ReplayFast.packedGroup 2 0x8c09080f51b190006005800100d9005605786368003001c002868b0d1a18dc00080092086001c009801f0f7a340a007c097004a037a006c00700f1001600380150d0e004c8dc86750d0200340028f3d0016003c28f829f08022db407e801d1ae1005600280190016009c03680170029006600280131bc2) (ReplayFast.packedGroup 1 0xe00440098001000e0014346868b0006003c02f801a80070014346800d0003001c002868b0d1a002400a80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26939 : (runProg 6 (evenMask 217) (s26939,get4 s26939 0) p26939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h39 h62 h63 h80 h88 h91 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s26939 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4119 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),(R (R Z5607 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6767 u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u62 Z2743 62),Z7580,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4550 u63 63) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1105,(R (R Z6110 u16 16) u80 80),Z1105,Z1105⟩,⟨(R u45 Z2084 45),Z6863,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3092 124),Z7753,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4867 u63 63) u100 100) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1336,(R (R Z6328 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u124 Z2278 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3467⟩,⟨⟨Z551,Z5209,Z551,Z551⟩,⟨(R u29 Z1503 29),Z6504,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2483 u80 80),(R (R Z7447 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4210,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z930 u84 84),(R Z5768 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1833,(R (R Z6787 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u120 Z2869 120),(R Z7634 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z276,(R (R Z4671 u63 63) u127 127),Z276,Z276⟩,⟨(R Z1144 u88 88),Z6164,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2170,(R Z6974 u88 88),Z2170,Z2170⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u65 Z446 65),Z4961,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1362 27),Z6358,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2319 109),Z7354,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3589⟩,⟨⟨Z580,Z5261,Z580,Z580⟩,⟨(R u29 (R u27 Z1554 27) 29),Z6570,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u113 Z2518 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4326,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),Z5980,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u102 Z1961 102),Z6817,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2933 113),(R Z7655 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R (R Z4750 u63 63) u127 127),Z300,Z300⟩,⟨(R Z1195 u88 88),(R Z6246 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2210,(R (R Z7081 u16 16) u80 80),Z2210,Z2210⟩,Z3328⟩,⟨⟨Z489,(R Z5014 u100 100),Z489,Z489⟩,⟨(R u20 Z1424 20),Z6416,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2356 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3639⟩,⟨⟨(R Z612 u80 80),(R Z5433 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1631 u16 16),Z6614,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2555 113),Z7500,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4450,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1008 20),Z6020,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u39 Z1987 39),Z6833,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2997 u126 126),Z7689,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z350 u103 103),Z4806,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1254,(R (R Z6298 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2243,(R (R Z7194 u16 16) u80 80),Z2243,Z2243⟩,Z3420⟩,⟨⟨Z508,(R (R Z5101 u63 63) u127 127),Z508,Z508⟩,⟨(R u93 Z1487 93),(R Z6462 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2435,Z2435⟩,Z3721⟩,⟨⟨(R Z695 u16 16),(R (R Z5520 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,Z6725,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z7532,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5637 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,Z6771,Z1821,Z1821⟩,⟨(R u102 Z2770 102),Z7596,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4563 u100 100),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1114,(R Z6124 u88 88),Z1114,Z1114⟩,⟨(R u109 Z2121 109),Z6877,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3096 124),Z7776,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z392,Z4908,Z392,Z392⟩,⟨Z1345,(R (R Z6337 u16 16) u80 80),Z1345,Z1345⟩,⟨(R Z2290 u100 100),(R (R Z7304 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3528⟩,⟨⟨(R Z561 u91 91),Z5216,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6520,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2487 u80 80),(R (R Z7453 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4226,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R (R (R Z5782 u63 63) u100 100) u127 127),Z934,Z934⟩,⟨Z1837,Z6793,Z1837,Z1837⟩,⟨(R u120 Z2877 120),(R Z7638 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4690 u63 63) u127 127),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1148,Z6192,Z1148,Z1148⟩,⟨Z2180,(R Z7056 u88 88),Z2180,Z2180⟩,(R u62 Z3280 62)⟩,⟨⟨Z459,Z4972,Z459,Z459⟩,⟨(R u27 Z1370 27),Z6368,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u109 Z2323 109),Z7369,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3613⟩,⟨⟨(R Z588 u16 16),(R Z5270 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z6578,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u49 Z2524 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z4365 u63 63) u127 127),Z88,Z88⟩,⟨(R u20 Z996 20),Z5988,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u102 Z1966 102),(R Z6821 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u62 Z2952 62),(R Z7661 u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u39 Z315 39),Z4761,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1199 u88 88),Z6260,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2223,Z7106,Z2223,Z2223⟩,Z3337⟩,⟨⟨Z496,Z5042,Z496,Z496⟩,⟨Z1451,Z6426,Z1451,Z1451⟩,⟨(R u109 Z2362 109),(R (R Z7410 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3647⟩,⟨⟨(R Z616 u80 80),Z5457,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1655 u80 80),Z6632,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),(R Z7506 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4466 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,Z6030,Z1042,Z1042⟩,⟨(R u39 Z1999 39),Z6841,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z3033 124),Z7705,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z354,(R Z4816 u100 100),Z354,Z354⟩,⟨(R Z1304 u91 91),(R (R Z6306 u16 16) u80 80),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2249,(R (R Z7200 u16 16) u80 80),Z2249,Z2249⟩,Z3439⟩,⟨⟨(R u27 Z515 27),Z5122,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u93 Z1491 93),(R Z6470 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2458 u16 16),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3735⟩,⟨⟨(R Z721 u80 80),(R (R Z5541 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1737 u38 38),(R Z6736 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2628,Z7556,Z2628,Z2628⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5711 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,(R (R Z6779 u16 16) u80 80),Z1825,Z1825⟩,⟨Z2787,Z7611,Z2787,Z2787⟩⟩,⟨⟨Z244,(R (R (R Z4588 u63 63) u100 100) u127 127),Z244,Z244⟩,⟨Z1121,Z6138,Z1121,Z1121⟩,⟨Z2150,Z6894,Z2150,Z2150⟩,⟨(R u124 Z3100 124),Z7802,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4920 u63 63) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1351,(R (R Z6345 u16 16) u80 80),Z1351,Z1351⟩,⟨(R u45 Z2306 45),(R Z7320 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3539⟩,⟨⟨Z565,Z5228,Z565,Z565⟩,⟨(R u93 Z1527 93),Z6538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4235,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z5966,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1843,Z6801,Z1843,Z1843⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7643 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z287,(R (R Z4707 u63 63) u127 127),Z287,Z287⟩,⟨Z1167,Z6208,Z1167,Z1167⟩,⟨Z2186,(R (R Z7069 u16 16) u80 80),Z2186,Z2186⟩,(R u120 Z3310 120)⟩,⟨⟨Z472,Z4980,Z472,Z472⟩,⟨(R u27 Z1382 27),Z6394,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2328 109),Z7382,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3617⟩,⟨⟨Z594,Z5298,Z594,Z594⟩,⟨(R u93 Z1593 93),Z6588,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4378,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1000 20),Z5996,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u102 Z1971 102),(R Z6825 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2970 u60 60),(R Z7667 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z331,Z4771,Z331,Z331⟩,⟨Z1204,Z6270,Z1204,Z1204⟩,⟨Z2235,(R Z7112 u88 88),Z2235,Z2235⟩,Z3359⟩,⟨⟨Z500,Z5059,Z500,Z500⟩,⟨(R (R Z1460 u84 84) u91 91),Z6440,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7416 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3684⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5466 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6660,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7511 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4022⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4515 u100 100),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1070 93),(R Z6054 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2037 39),Z6849,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3084 124),Z7733,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z360,(R Z4828 u100 100),Z360,Z360⟩,⟨Z1323,(R (R Z6312 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2257,(R Z7237 u88 88),Z2257,Z2257⟩,Z3455⟩,⟨⟨(R u27 Z522 27),(R (R Z5147 u63 63) u127 127),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1495 93),(R Z6480 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2466,(R (R Z7436 u16 16) u80 80),Z2466,Z2466⟩,Z3758⟩,⟨⟨(R Z746 u16 16),Z5566,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,Z6750,Z1765,Z1765⟩,⟨Z2681,(R Z7569 u88 88),Z2681,Z2681⟩,(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4188 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z897 20),(R (R Z5737 u63 63) u127 127),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1829,(R (R Z6783 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u120 Z2820 120),Z7622,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z258,Z4655,Z258,Z258⟩,⟨Z1139,Z6148,Z1139,Z1139⟩,⟨Z2157,(R (R Z6940 u16 16) u80 80),Z2157,Z2157⟩,(R u124 Z3104 124)⟩,⟨⟨(R u1 Z408 1),Z4932,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z6350,Z1356,Z1356⟩,⟨(R u109 Z2315 109),(R Z7341 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3570⟩,⟨⟨Z573,Z5236,Z573,Z573⟩,⟨(R u93 Z1532 93),Z6546,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4314,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z5974,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6807,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2893,(R Z7651 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u102 Z291 102),Z4737,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1187,(R (R Z6236 u16 16) u80 80),Z1187,Z1187⟩,⟨Z2197,(R (R Z7075 u16 16) u80 80),Z2197,Z2197⟩,Z3324⟩,⟨⟨Z478,(R Z5002 u100 100),Z478,Z478⟩,⟨(R u27 Z1416 27),Z6406,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2333 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3632⟩,⟨⟨Z601,Z5425,Z601,Z601⟩,⟨(R Z1627 u16 16),Z6600,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),Z7490,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4427,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),Z6006,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u102 Z1975 102),Z6829,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z2986 124),(R Z7677 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z343,Z4799,Z343,Z343⟩,⟨(R u20 Z1212 20),Z6284,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2239,Z7185,Z2239,Z2239⟩,Z3395⟩,⟨⟨Z504,(R (R Z5072 u63 63) u127 127),Z504,Z504⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6454 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7422 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3715⟩,⟨⟨Z671,(R (R Z5493 u63 63) u127 127),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6676,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z7521,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4032⟩⟩,⟨⟨⟨Z163,Z4530,Z163,Z163⟩,⟨(R u93 Z1083 93),Z6080,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z2071 102),Z6857,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z3088 124),Z7741,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z372,Z4852,Z372,Z372⟩,⟨Z1330,(R (R Z6320 u16 16) u80 80),Z1330,Z1330⟩,⟨(R u124 Z2271 124),Z7257,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3462⟩,⟨⟨Z542,(R (R Z5177 u63 63) u127 127),Z542,Z542⟩,⟨(R u93 Z1499 93),Z6496,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2473,(R (R Z7443 u16 16) u80 80),Z2473,Z2473⟩,Z3762⟩,⟨⟨Z768,(R (R Z5576 u63 63) u127 127),Z768,Z768⟩,⟨Z1789,Z6756,Z1789,Z1789⟩,⟨(R u113 Z2719 113),(R Z7575 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4120 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z776,(R Z5610 u100 100),Z776,Z776⟩,⟨(R Z1817 u103 103),Z6768,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2757 u38 38) u56 56),Z7582,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4551 u63 63) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1107,Z6118,Z1107,Z1107⟩,⟨(R u109 Z2110 109),Z6866,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3093 124),Z7769,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4888 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1341,(R (R Z6330 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u124 Z2280 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3509⟩,⟨⟨Z556,Z5211,Z556,Z556⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6508,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2484 u80 80),(R (R Z7450 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z931 u84 84),(R (R (R Z5773 u63 63) u100 100) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1834,(R (R Z6790 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u120 Z2871 120),(R Z7635 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4672 u63 63) u127 127),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1145 u88 88),(R (R Z6174 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2171,(R Z6975 u88 88),Z2171,Z2171⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u65 Z447 65),(R (R Z4965 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1363 27),Z6360,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2320 109),Z7356,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3591⟩,⟨⟨Z581,Z5262,Z581,Z581⟩,⟨(R u29 Z1555 29),Z6572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4342,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z993 20),(R Z5982 u88 88),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u102 Z1962 102),(R Z6818 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2939 113),(R Z7657 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z308,Z4755,Z308,Z308⟩,⟨(R Z1196 u88 88),(R Z6248 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2211,(R Z7095 u88 88),Z2211,Z2211⟩,Z3331⟩,⟨⟨Z491,(R (R (R Z5020 u63 63) u100 100) u127 127),Z491,Z491⟩,⟨Z1425,Z6418,Z1425,Z1425⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3641⟩,⟨⟨(R Z613 u80 80),Z5437,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1645,Z6616,Z1645,Z1645⟩,⟨(R u113 Z2556 113),(R Z7501 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4451,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1009 20),Z6022,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u39 Z1993 39),Z6834,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u27 Z3019 27),Z7690,(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨(R Z351 u103 103),Z4808,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z6300 u16 16) u80 80),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2244,(R (R Z7195 u16 16) u80 80),Z2244,Z2244⟩,Z3432⟩,⟨⟨Z509,Z5104,Z509,Z509⟩,⟨(R u93 Z1488 93),(R Z6464 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2452,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2452,Z2452⟩,Z3726⟩,⟨⟨(R Z718 u80 80),(R Z5532 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1733 u38 38),Z6730,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2615 113),Z7538,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5642 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,Z6772,Z1822,Z1822⟩,⟨(R u120 (R u102 Z2772 102) 120),Z7597,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4564 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1116,Z6126,Z1116,Z1116⟩,⟨(R u109 Z2122 109),Z6880,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3097 124),Z7781,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4910,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,(R (R Z6340 u16 16) u80 80),Z1347,Z1347⟩,⟨(R u45 Z2297 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3531⟩,⟨⟨(R Z562 u91 91),(R (R Z5221 u63 63) u127 127),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1508 29),Z6524,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4227,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z5842 u63 63) u127 127),Z936,Z936⟩,⟨Z1838,(R Z6794 u88 88),Z1838,Z1838⟩,⟨(R u120 Z2878 120),(R Z7640 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z284,(R (R Z4691 u63 63) u127 127),Z284,Z284⟩,⟨Z1154,Z6196,Z1154,Z1154⟩,⟨Z2183,Z7060,Z2183,Z2183⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z465,Z4973,Z465,Z465⟩,⟨(R u27 Z1376 27),Z6374,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u109 Z2324 109),Z7370,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3614⟩,⟨⟨(R Z590 u16 16),(R Z5271 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1567 29),Z6580,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R (R Z7478 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4366 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z997 20),Z5990,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u102 Z1967 102),(R Z6822 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u62 Z2953 62),(R Z7662 u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4767 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1200,Z6262,Z1200,Z1200⟩,⟨Z2224,(R Z7107 u88 88),Z2224,Z2224⟩,Z3339⟩,⟨⟨Z497,(R (R Z5046 u63 63) u127 127),Z497,Z497⟩,⟨(R u124 Z1452 124),Z6428,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3649⟩,⟨⟨(R Z617 u80 80),Z5458,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6644,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z7507 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z4009 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4467 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2002 39),Z6842,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z3051 u91 91) u127 127),Z7706,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z356,Z4821,Z356,Z356⟩,⟨Z1307,(R (R Z6308 u16 16) u80 80),Z1307,Z1307⟩,⟨Z2251,(R (R Z7201 u16 16) u80 80),Z2251,Z2251⟩,Z3451⟩,⟨⟨(R u27 Z518 27),(R (R Z5126 u63 63) u127 127),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1492 93),(R Z6472 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2459 u16 16),(R (R (R Z7433 u16 16) u80 80) u88 88),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3737⟩,⟨⟨Z722,(R Z5544 u100 100),Z722,Z722⟩,⟨(R u102 Z1755 102),Z6741,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7565,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4163,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,(R (R Z6780 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u39 Z2803 39),Z7612,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z247,Z4651,Z247,Z247⟩,⟨Z1127,Z6140,Z1127,Z1127⟩,⟨Z2151,(R (R Z6902 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3101 124),Z7807,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4923,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1353,(R (R Z6346 u16 16) u80 80),Z1353,Z1353⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7332 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3540⟩,⟨⟨Z567,Z5229,Z567,Z567⟩,⟨(R u93 Z1528 93),Z6540,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4250 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z981,Z5968,Z981,Z981⟩,⟨Z1871,Z6803,Z1871,Z1871⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7644 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4708 u63 63) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1169,Z6212,Z1169,Z1169⟩,⟨Z2187,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2187,Z2187⟩,Z3317⟩,⟨⟨Z475,(R Z4981 u100 100),Z475,Z475⟩,⟨Z1413,Z6398,Z1413,Z1413⟩,⟨Z2329,Z7394,Z2329,Z2329⟩,Z3618⟩,⟨⟨Z595,(R (R Z5302 u63 63) u127 127),Z595,Z595⟩,⟨(R (R Z1604 u91 91) u127 127),Z6592,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2530 49),(R (R Z7487 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4418 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1001 20),Z5998,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u102 Z1972 102),(R Z6826 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2975 124),(R Z7669 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z332,Z4773,Z332,Z332⟩,⟨(R u20 Z1206 20),Z6272,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2236,Z7145,Z2236,Z2236⟩,Z3372⟩,⟨⟨Z501,Z5060,Z501,Z501⟩,⟨(R u29 Z1470 29),Z6444,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5467 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6664,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z7515,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4023⟩⟩,⟨⟨⟨Z159,Z4526,Z159,Z159⟩,⟨(R u93 Z1076 93),Z6062,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2039 39),Z6850,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3085 124),Z7734,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z363,Z4831,Z363,Z363⟩,⟨Z1327,(R (R Z6314 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2260,Z7240,Z2260,Z2260⟩,Z3456⟩,⟨⟨(R u27 Z531 27),(R Z5150 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1496 93),(R Z6482 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2467,(R (R Z7437 u16 16) u80 80),Z2467,Z2467⟩,Z3759⟩,⟨⟨(R Z747 u16 16),Z5567,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u39 Z1770 39),(R Z6752 u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2682 49),(R Z7570 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4195,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5738,Z926,Z926⟩,⟨Z1830,(R (R Z6784 u16 16) u80 80),Z1830,Z1830⟩,⟨(R (R Z2839 u103 103) u127 127),Z7629,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z261,Z4656,Z261,Z261⟩,⟨Z1140,Z6154,Z1140,Z1140⟩,⟨Z2158,(R Z6947 u88 88),Z2158,Z2158⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z4936 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,(R Z6353 u88 88),Z1357,Z1357⟩,⟨(R u109 Z2316 109),(R Z7342 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3572⟩,⟨⟨Z574,(R Z5237 u100 100),Z574,Z574⟩,⟨(R u93 Z1534 93),Z6548,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u91 91),Z5976,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u102 Z1951 102),Z6808,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2895 49),(R Z7652 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4738,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1190,Z6238,Z1190,Z1190⟩,⟨Z2198,(R (R Z7076 u16 16) u80 80),Z2198,Z2198⟩,Z3325⟩,⟨⟨Z483,Z5005,Z483,Z483⟩,⟨(R u27 (R u20 Z1418 20) 27),Z6408,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3633⟩,⟨⟨Z605,Z5426,Z605,Z605⟩,⟨Z1628,Z6604,Z1628,Z1628⟩,⟨(R u113 Z2551 113),Z7494,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4430 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),Z6008,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u102 Z1976 102),Z6830,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u124 Z2987 124),(R Z7686 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z347,Z4800,Z347,Z347⟩,⟨(R u20 Z1213 20),Z6288,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2240,(R (R Z7188 u16 16) u80 80),Z2240,Z2240⟩,Z3399⟩,⟨⟨Z505,Z5088,Z505,Z505⟩,⟨(R u93 Z1484 93),(R Z6456 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3716⟩,⟨⟨(R Z692 u16 16),(R (R Z5498 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6716 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z7522,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z172,Z4532,Z172,Z172⟩,⟨Z1095,Z6082,Z1095,Z1095⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6858,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u124 Z3089 124),Z7742,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4854,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1332,(R (R Z6322 u16 16) u80 80),Z1332,Z1332⟩,⟨Z2272,Z7259,Z2272,Z2272⟩,Z3463⟩,⟨⟨Z543,(R (R Z5182 u63 63) u127 127),Z543,Z543⟩,⟨Z1500,Z6498,Z1500,Z1500⟩,⟨Z2475,(R (R Z7444 u16 16) u80 80),Z2475,Z2475⟩,Z3763⟩,⟨⟨(R Z771 u80 80),(R (R Z5580 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1811,Z6758,Z1811,Z1811⟩,⟨(R u113 Z2720 113),(R Z7576 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4122,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z6769,Z1819,Z1819⟩,⟨(R u120 (R u102 Z2763 102) 120),Z7587,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4552 u63 63) u127 127),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1108,Z6120,Z1108,Z1108⟩,⟨(R u109 Z2115 109),Z6868,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3094 124),Z7770,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z380,(R (R Z4893 u63 63) u127 127),Z380,Z380⟩,⟨Z1342,(R (R Z6334 u16 16) u80 80),Z1342,Z1342⟩,⟨(R u124 Z2284 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3512⟩,⟨⟨(R Z559 u91 91),(R Z5212 u100 100),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1505 29),Z6512,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),(R (R Z7451 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z932 u84 84),(R Z5774 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1835,(R (R Z6791 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u120 Z2872 120),(R Z7636 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z281,Z4676,Z281,Z281⟩,⟨Z1146,(R (R Z6176 u16 16) u80 80),Z1146,Z1146⟩,⟨Z2176,Z7011,Z2176,Z2176⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u65 Z452 65),Z4968,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u27 Z1368 27),Z6362,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2321 109),Z7361,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3593⟩,⟨⟨(R Z586 u16 16),Z5263,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1556 29),Z6574,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z994 20),(R Z5984 u88 88),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u102 Z1963 102),(R Z6819 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2942,(R Z7659 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u39 Z309 39),Z4757,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1197 u88 88),Z6256,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2217,Z7100,Z2217,Z2217⟩,Z3333⟩,⟨⟨Z492,Z5037,Z492,Z492⟩,⟨(R u20 Z1427 20),Z6420,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2359 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3642⟩,⟨⟨(R Z614 u80 80),Z5438,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6622,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z7503 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4452,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1010 20),Z6024,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u39 Z1996 39),Z6839,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7691,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4812 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2246,(R (R Z7196 u16 16) u80 80),Z2246,Z2246⟩,Z3433⟩,⟨⟨Z511,(R (R Z5114 u63 63) u127 127),Z511,Z511⟩,⟨(R u93 Z1489 93),(R Z6466 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2456,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2456,Z2456⟩,Z3729⟩,⟨⟨(R Z719 u80 80),Z5535,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1735 u38 38),(R (R Z6733 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2616 113),Z7546,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,Z6773,Z1823,Z1823⟩,⟨(R u120 Z2773 120),Z7604,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4586 u63 63) u100 100) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1117,Z6128,Z1117,Z1117⟩,⟨Z2136,Z6882,Z2136,Z2136⟩,⟨(R u124 Z3098 124),Z7797,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4911 u100 100),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1348,(R (R Z6342 u16 16) u80 80),Z1348,Z1348⟩,⟨(R u45 Z2298 45),(R (R Z7306 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3536⟩,⟨⟨(R Z563 u91 91),Z5224,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6534,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2505 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4230,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 (R u20 Z941 20) 27),(R (R Z5846 u63 63) u127 127),(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1839,Z6795,Z1839,Z1839⟩,⟨(R u120 Z2883 120),(R Z7641 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z285,(R (R Z4692 u63 63) u127 127),Z285,Z285⟩,⟨Z1155,Z6200,Z1155,Z1155⟩,⟨Z2184,Z7067,Z2184,Z2184⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z466,Z4974,Z466,Z466⟩,⟨(R u27 Z1380 27),Z6378,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u109 Z2325 109),Z7371,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3615⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1581 93),Z6584,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4367 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z998 20),Z5992,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u102 Z1969 102),(R Z6823 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u62 Z2964 62),(R Z7665 u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z328,Z4769,Z328,Z328⟩,⟨(R u20 Z1202 20),Z6264,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2229,(R Z7109 u88 88),Z2229,Z2229⟩,Z3351⟩,⟨⟨Z498,(R (R Z5050 u63 63) u127 127),Z498,Z498⟩,⟨(R u124 Z1455 124),Z6434,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2382,(R (R Z7412 u16 16) u80 80),Z2382,Z2382⟩,Z3656⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5459,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6656,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z7509 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4010 u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z4468 u63 63) u127 127),Z139,Z139⟩,⟨(R u29 Z1056 29),Z6046,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2030,Z6847,Z2030,Z2030⟩,⟨(R u124 Z3080 124),Z7711,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z357,(R (R Z4825 u63 63) u127 127),Z357,Z357⟩,⟨Z1317,(R (R Z6309 u16 16) u80 80),Z1317,Z1317⟩,⟨Z2253,Z7214,Z2253,Z2253⟩,Z3452⟩,⟨⟨Z519,(R Z5138 u100 100),Z519,Z519⟩,⟨(R u93 Z1493 93),(R Z6474 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2460 u16 16),(R (R Z7434 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3741⟩,⟨⟨Z724,(R Z5545 u100 100),Z724,Z724⟩,⟨(R u102 Z1756 102),Z6742,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7567 u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,(R Z4082 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4186 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5732,Z883,Z883⟩,⟨Z1827,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1827,Z1827⟩,⟨(R u39 Z2806 39),Z7614,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z249,Z4652,Z249,Z249⟩,⟨Z1128,Z6144,Z1128,Z1128⟩,⟨Z2152,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2152,Z2152⟩,(R u124 Z3102 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4926,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1354,(R (R Z6348 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R Z7334 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3564⟩,⟨⟨Z568,Z5230,Z568,Z568⟩,⟨(R u93 Z1529 93),Z6542,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4251 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z5970 u16 16) u80 80),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6805,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7645 u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u102 Z289 102),Z4733,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1170,Z6224,Z1170,Z1170⟩,⟨Z2188,(R (R Z7073 u16 16) u80 80),Z2188,Z2188⟩,Z3318⟩,⟨⟨Z476,Z4986,Z476,Z476⟩,⟨(R u27 Z1414 27),(R Z6402 u88 88),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2330 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩,⟨⟨Z599,(R (R Z5306 u63 63) u127 127),Z599,Z599⟩,⟨Z1606,Z6594,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R (R Z7488 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4419 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1002 20),Z6002,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u102 Z1973 102),(R Z6827 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z2976 124),(R Z7672 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z334,(R Z4774 u100 100),Z334,Z334⟩,⟨(R u20 Z1207 20),Z6278,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2237,(R (R Z7173 u16 16) u80 80),Z2237,Z2237⟩,Z3375⟩,⟨⟨Z502,Z5062,Z502,Z502⟩,⟨(R u29 Z1473 29),(R Z6450 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7420 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6668,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z7516,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4026⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4527,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1077 93),Z6068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,Z6855,Z2048,Z2048⟩,⟨(R u124 Z3086 124),Z7735,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z365,(R (R Z4837 u63 63) u127 127),Z365,Z365⟩,⟨Z1328,(R (R Z6316 u16 16) u80 80),Z1328,Z1328⟩,⟨(R Z2266 u60 60),Z7248,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3458⟩,⟨⟨(R u27 Z532 27),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u93 Z1497 93),(R Z6484 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2469,(R (R Z7438 u16 16) u80 80),Z2469,Z2469⟩,Z3760⟩,⟨⟨(R Z748 u16 16),(R (R Z5571 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u39 Z1782 39),Z6754,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2687 49),(R Z7571 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4202,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R (R Z5742 u63 63) u127 127),Z927,Z927⟩,⟨Z1831,(R (R Z6785 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u120 Z2867 120),Z7631,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4669 u63 63) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1142 u88 88),Z6156,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2159,(R Z6959 u88 88),Z2159,Z2159⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z434 65),Z4955,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,(R Z6354 u88 88),Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z7344,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3574⟩,⟨⟨Z575,(R (R Z5246 u63 63) u127 127),Z575,Z575⟩,⟨(R Z1552 u126 126),Z6560,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2514 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4318,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z990 20),Z5977,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1954 102),Z6810,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2902 49),(R Z7653 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4741 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1193,Z6242,Z1193,Z1193⟩,⟨Z2199,(R (R Z7078 u16 16) u80 80),Z2199,Z2199⟩,Z3326⟩,⟨⟨Z486,Z5007,Z486,Z486⟩,⟨(R u27 Z1419 27),Z6412,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2336 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3635⟩,⟨⟨Z606,(R (R Z5430 u63 63) u127 127),Z606,Z606⟩,⟨(R Z1629 u16 16),Z6606,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2552 113),Z7495,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4442,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1006 20),Z6014,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u39 Z1983 39),Z6831,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2988 124),(R Z7687 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4802,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1215,(R (R Z6294 u16 16) u80 80),Z1215,Z1215⟩,⟨Z2241,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2241,Z2241⟩,Z3413⟩,⟨⟨Z506,Z5091,Z506,Z506⟩,⟨(R u93 Z1485 93),(R Z6458 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3718⟩,⟨⟨(R Z693 u16 16),(R (R Z5502 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6718,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z7524,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,Z4534,Z178,Z178⟩,⟨Z1098,Z6106,Z1098,Z1098⟩,⟨(R u120 Z2076 120),Z6860,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3090 124),Z7747,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4858 u63 63) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1333,(R (R Z6324 u16 16) u80 80),Z1333,Z1333⟩,⟨(R u124 Z2274 124),Z7266,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3464⟩,⟨⟨Z545,(R (R Z5186 u63 63) u127 127),Z545,Z545⟩,⟨(R u29 Z1501 29),Z6500,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2478,(R (R Z7445 u16 16) u80 80),Z2478,Z2478⟩,Z3764⟩,⟨⟨(R Z772 u80 80),Z5602,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6761,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2731,(R Z7577 u88 88),Z2731,Z2731⟩,(R (R Z4117 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5633,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,Z6770,Z1820,Z1820⟩,⟨(R u120 Z2764 120),Z7590,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4562 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1111,(R Z6122 u88 88),Z1111,Z1111⟩,⟨(R u109 Z2116 109),Z6873,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3095 124),Z7775,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z386,(R (R Z4897 u63 63) u127 127),Z386,Z386⟩,⟨Z1344,(R (R Z6336 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u124 Z2287 124),(R (R Z7302 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3527⟩,⟨⟨Z560,Z5215,Z560,Z560⟩,⟨(R u29 Z1506 29),Z6518,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2486 u80 80),(R (R Z7452 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4215 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z933 u84 84),(R (R (R Z5778 u63 63) u100 100) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1836,(R (R Z6792 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u120 Z2874 120),(R Z7637 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4689 u63 63) u127 127),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1147 u88 88),(R Z6188 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2177,(R (R Z7053 u16 16) u80 80),Z2177,Z2177⟩,Z3264⟩,⟨⟨Z455,(R Z4969 u100 100),Z455,Z455⟩,⟨(R u27 Z1369 27),Z6366,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u109 Z2322 109),Z7362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3595⟩,⟨⟨(R Z587 u16 16),(R (R Z5267 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z6576,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u49 Z2523 49),(R (R Z7473 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3866⟩⟩,⟨⟨⟨Z87,Z4352,Z87,Z87⟩,⟨(R u20 Z995 20),Z5986,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u102 Z1965 102),(R Z6820 u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2946,(R Z7660 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u39 Z310 39),(R Z4758 u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1198 u88 88),Z6258,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2220,Z7101,Z2220,Z2220⟩,Z3335⟩,⟨⟨Z495,(R (R Z5041 u63 63) u127 127),Z495,Z495⟩,⟨(R u20 Z1430 20),Z6424,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3644⟩,⟨⟨Z615,(R (R Z5442 u63 63) u127 127),Z615,Z615⟩,⟨(R Z1654 u88 88),Z6630,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),(R Z7505 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4465 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1014 20),Z6026,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u39 Z1998 39),Z6840,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z3028 124),Z7697,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z353,Z4815,Z353,Z353⟩,⟨(R u93 Z1287 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,(R (R Z7199 u16 16) u80 80),Z2247,Z2247⟩,Z3434⟩,⟨⟨Z512,(R Z5117 u100 100),Z512,Z512⟩,⟨(R u93 Z1490 93),(R Z6468 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3733⟩,⟨⟨(R Z720 u80 80),Z5537,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1736,Z6735,Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z7551,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4152 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5710 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,Z6778,Z1824,Z1824⟩,⟨(R u120 (R u102 Z2776 102) 120),Z7605,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1118,Z6136,Z1118,Z1118⟩,⟨Z2146,(R (R Z6886 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u124 Z3099 124),Z7801,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4916,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,(R (R Z6344 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u45 Z2302 45),(R Z7308 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3538⟩,⟨⟨(R Z564 u91 91),(R Z5225 u100 100),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6536,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2506 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4234,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z953 27),(R (R Z5856 u63 63) u127 127),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1840,Z6799,Z1840,Z1840⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7642 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4706 u63 63) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1158,Z6202,Z1158,Z1158⟩,⟨Z2185,(R (R Z7068 u16 16) u80 80),Z2185,Z2185⟩,(R u124 Z3309 124)⟩,⟨⟨Z471,(R (R Z4978 u63 63) u127 127),Z471,Z471⟩,⟨(R u27 Z1381 27),Z6382,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2326 109),Z7376,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3616⟩,⟨⟨Z593,(R (R Z5297 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1582 93),Z6586,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4368 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z999 20),Z5994,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u102 Z1970 102),(R Z6824 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u62 Z2965 62),(R Z7666 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z329,Z4770,Z329,Z329⟩,⟨Z1203,Z6268,Z1203,Z1203⟩,⟨Z2232,(R Z7111 u88 88),Z2232,Z2232⟩,Z3352⟩,⟨⟨Z499,Z5058,Z499,Z499⟩,⟨(R u124 Z1458 124),Z6436,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2383 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3680⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5463 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6658,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R Z7510 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4514 u100 100),Z141,Z141⟩,⟨(R u29 Z1057 29),Z6050,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z2035 39),Z6848,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3083 124),Z7712,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z359,Z4827,Z359,Z359⟩,⟨Z1322,(R (R Z6310 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2255,(R Z7231 u88 88),Z2255,Z2255⟩,Z3454⟩,⟨⟨(R u27 Z520 27),Z5142,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u93 Z1494 93),(R Z6478 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2461 u16 16),(R (R Z7435 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3756⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5550 u63 63) u100 100) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1762 u100 100),(R (R Z6749 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z7568 u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,(R Z4083 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4187 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z894 20),Z5733,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1828,(R (R Z6782 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u120 Z2817 120),Z7617,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z255,Z4654,Z255,Z255⟩,⟨Z1138,Z6146,Z1138,Z1138⟩,⟨Z2156,(R (R Z6938 u16 16) u80 80),Z2156,Z2156⟩,(R u124 Z3103 124)⟩,⟨⟨Z406,(R Z4927 u100 100),Z406,Z406⟩,⟨Z1355,Z6349,Z1355,Z1355⟩,⟨(R u109 Z2314 109),(R Z7335 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3566⟩,⟨⟨Z569,(R (R Z5234 u63 63) u127 127),Z569,Z569⟩,⟨(R u93 Z1531 93),Z6544,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4252 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R (R Z5972 u16 16) u80 80),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6806 u88 88),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7646 u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z290,Z4734,Z290,Z290⟩,⟨Z1186,(R (R Z6234 u16 16) u80 80),Z1186,Z1186⟩,⟨Z2189,(R (R Z7074 u16 16) u80 80),Z2189,Z2189⟩,Z3323⟩,⟨⟨Z477,(R (R Z4990 u63 63) u127 127),Z477,Z477⟩,⟨(R u27 (R u20 Z1415 20) 27),(R Z6404 u88 88),(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3620⟩,⟨⟨Z600,Z5420,Z600,Z600⟩,⟨Z1624,Z6596,Z1624,Z1624⟩,⟨(R u113 Z2549 113),(R Z7489 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4426,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1003 20),Z6004,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u102 Z1974 102),(R Z6828 u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2982,(R Z7675 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z340,(R (R Z4783 u63 63) u127 127),Z340,Z340⟩,⟨Z1209,Z6280,Z1209,Z1209⟩,⟨Z2238,Z7180,Z2238,Z2238⟩,Z3393⟩,⟨⟨Z503,(R Z5063 u100 100),Z503,Z503⟩,⟨(R u29 Z1475 29),(R Z6452 u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3712⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5488,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6672,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z7517,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4027⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4528,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1082 93),Z6070,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6856,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u124 Z3087 124),Z7740,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z366,(R Z4849 u100 100),Z366,Z366⟩,⟨Z1329,(R (R Z6318 u16 16) u80 80),Z1329,Z1329⟩,⟨(R Z2268 u60 60),Z7249,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3460⟩,⟨⟨Z539,Z5173,Z539,Z539⟩,⟨(R u93 Z1498 93),(R Z6486 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2472,(R (R Z7442 u16 16) u80 80),Z2472,Z2472⟩,Z3761⟩,⟨⟨Z750,Z5572,Z750,Z750⟩,⟨(R u39 Z1783 39),Z6755,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2708 113),(R Z7572 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4203,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z929,(R (R Z5746 u63 63) u127 127),Z929,Z929⟩,⟨Z1832,(R (R Z6786 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u120 Z2868 120),(R Z7633 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z275,(R (R Z4670 u63 63) u127 127),Z275,Z275⟩,⟨(R Z1143 u88 88),Z6162,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2164,(R Z6971 u88 88),Z2164,Z2164⟩,(R u62 Z3169 62)⟩,⟨⟨(R u65 Z440 65),Z4959,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,(R Z6356 u88 88),Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z7345,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3575⟩,⟨⟨Z579,(R Z5258 u100 100),Z579,Z579⟩,⟨Z1553,Z6564,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4319,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z991 20),Z5978,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u102 Z1956 102),Z6811,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2921 113),(R Z7654 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z294,Z4744,Z294,Z294⟩,⟨Z1194,Z6244,Z1194,Z1194⟩,⟨Z2209,(R (R Z7080 u16 16) u80 80),Z2209,Z2209⟩,Z3327⟩,⟨⟨Z488,(R (R Z5011 u63 63) u127 127),Z488,Z488⟩,⟨(R u27 (R u20 Z1421 20) 27),Z6414,(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7404 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3637⟩,⟨⟨Z611,Z5432,Z611,Z611⟩,⟨(R Z1630 u16 16),Z6608,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2554 113),Z7498,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4446,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1007 20),Z6016,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u39 Z1984 39),Z6832,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2992,Z7688,Z2992,Z2992⟩⟩,⟨⟨(R Z349 u103 103),(R Z4803 u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1218 20),(R (R Z6296 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2242,(R (R Z7192 u16 16) u80 80),Z2242,Z2242⟩,Z3417⟩,⟨⟨Z507,(R Z5092 u100 100),Z507,Z507⟩,⟨(R u93 Z1486 93),(R Z6460 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3719⟩,⟨⟨(R Z694 u16 16),Z5516,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6724,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),Z7530,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4549 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1099,Z6108,Z1099,Z1099⟩,⟨Z2083,Z6862,Z2083,Z2083⟩,⟨(R u124 Z3091 124),Z7748,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4861 u100 100),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1335,(R (R Z6326 u16 16) u80 80),Z1335,Z1335⟩,⟨Z2275,(R (R Z7296 u16 16) u80 80),Z2275,Z2275⟩,Z3465⟩,⟨⟨Z547,Z5208,Z547,Z547⟩,⟨(R u29 Z1502 29),Z6502,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2482,(R (R Z7446 u16 16) u80 80),Z2482,Z2482⟩,Z3765⟩,⟨⟨(R Z773 u80 80),Z5603,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6764 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2734,Z7578,Z2734,Z2734⟩,(R (R Z4118 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26939 ok26939)
