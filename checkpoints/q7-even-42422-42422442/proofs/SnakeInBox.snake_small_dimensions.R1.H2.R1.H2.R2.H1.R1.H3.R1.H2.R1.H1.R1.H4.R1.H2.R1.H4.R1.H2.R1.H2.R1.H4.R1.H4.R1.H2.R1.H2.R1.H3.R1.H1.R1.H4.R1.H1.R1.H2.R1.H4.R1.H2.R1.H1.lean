import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s41055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 891820486613844036) (lf 90117)) (node (lf 11611234443) (lf 864791194952532022) (lf 1044953871946678310) (lf 11611234443)) (node (lf 128106595147913) (lf 1135006070465789992) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032745) (lf 9150485886046581620800) (lf 8121032745) (lf 8121032745))) (node (node (lf 4899020805) (lf 3293523) (lf 138005219836022) (lf 4899020805)) (node (lf 64324987297813) (lf 1117004870861127756) (lf 64324987297813) (lf 64324987297813)) (node (lf 100948774286038799349235726) (lf 7084360466799689891884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017630382) (lf 139646433132622) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10134659219) (lf 3473791) (lf 972885281047347212) (lf 10134659219)) (node (lf 11585104751533025017898) (lf 819741997224230942) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123159866687688) (lf 7084369475098456277038) (lf 123159866687688) (lf 123159866687688)) (node (lf 113039213253971786519461942) (lf 747682759690207244) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1288081174635470862) (lf 139648916504616) (lf 8781397859094644441110) (lf 1288081174635470862)) (node (lf 1597507) (lf 9371810767442782191646) (lf 1597507) (lf 1597507)) (node (lf 876611) (lf 9371810779537410097204) (lf 876611) (lf 876611)) (node (lf 16980353213) (lf 936833944711200790) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1107993270875504708) (lf 1335443)) (node (lf 130304812884109) (lf 900825483422728227) (lf 135254427238518) (lf 130304812884109)) (node (lf 8560262142083443753096) (lf 1008911876090232872) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 963875879145603136) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167489035) (lf 3375457) (lf 1108016360619688046) (lf 5167489035)) (node (lf 134702322458773) (lf 138551552344142) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 9371765739143089799212) (lf 15101206733) (lf 15101206733)) (node (lf 7986896979) (lf 9371954913417183887446) (lf 7986896979) (lf 7986896979))) (node (node (lf 10000416900) (lf 864780749256523806) (lf 972867688995258382) (lf 10000416900)) (node (lf 9224227824150015983770) (lf 7527046288075924013086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 9150449847353957941294) (lf 1826971) (lf 1826971)) (node (lf 140204310192311) (lf 1098963530625744908) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400995) (lf 963864889196724268) (lf 7231871364596804927524) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1134993975838097438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1008905279020630068) (lf 1925283) (lf 1925283)) (node (lf 17114800321) (lf 1130512369127571492) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 1098987171132375110) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 1008911876090232867) (lf 972891882009526342) (lf 91277957943849737030778894)) (node (lf 44535388872717) (lf 1135019264605519912) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429645) (lf 1008916274136858696) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43433863536651) (lf 3359083) (lf 891813890416492552) (lf 43433863536651)) (node (lf 135802102669491) (lf 139646433132579) (lf 135802102669491) (lf 135802102669491)) (node (lf 1531270608053633044) (lf 918828887621337132) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 112434676557187077582389300) (lf 738675560167014408) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 100615985488019) (lf 1008913529518686238) (lf 8559964871516177481748) (lf 100615985488019)) (node (lf 16980091061) (lf 8264925058224903012382) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 1008901980485697582) (lf 6376054863) (lf 6376054863)) (node (lf 16712130777) (lf 1044920335231418382) (lf 16712130777) (lf 16712130777))) (node (node (lf 8412526040113556504708) (lf 918841538044854318) (lf 972885282657959972) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 9372080983420424912926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 9150449851752004452406) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 891803996086911014) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 1130537660848177232) (lf 2617434119)) (node (lf 368681) (lf 109956397858883) (lf 1108013066178445416) (lf 368681)) (node (lf 8707854109071898132676) (lf 1144031961552699432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960527) (lf 963882476215369804) (lf 7449960527) (lf 7449960527))) (node (node (lf 783713206178758790) (lf 3424633) (lf 1062968268442927112) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 1135030262339436640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 9298122878036193493036) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511283) (lf 1130531058946473992) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 18790662152) (lf 98966985670696) (lf 972885281584218132) (lf 18790662152)) (node (lf 12953575583) (lf 7379517371482252951582) (lf 12953575583) (lf 12953575583)) (node (lf 23623114832) (lf 9372062977818008420398) (lf 23623114832) (lf 23623114832)) (node (lf 1024123) (lf 118757658886164) (lf 1024123) (lf 1024123))) (node (node (lf 2751782949) (lf 98966985932852) (lf 1062968270321975332) (lf 2751782949)) (node (lf 44535120453641) (lf 900815587817930792) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 1008906378532257846) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 108864000450630) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 118760410406980) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 100066497560630) (lf 1062957276547874884) (lf 15771984011)) (node (lf 128107668906181) (lf 918834384642424872) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 918839882737614912) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490004101) (lf 3424597) (lf 1130534363923857512) (lf 13490004101)) (node (lf 11363716799950764670996) (lf 5637783619) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 44535523156041) (lf 7896017206044386557996) (lf 44535523156041) (lf 44535523156041)) (node (lf 909421) (lf 1117015860944044110) (lf 909421) (lf 909421))) (node (node (lf 14161207443) (lf 13086916643) (lf 8707800028486463782924) (lf 14161207443)) (node (lf 1548443) (lf 86866653413406) (lf 1548443) (lf 1548443)) (node (lf 136354476007624) (lf 819750795330633774) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775538391) (lf 882790748511567884) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8191210140077751713934) (lf 878300894926897196) (lf 1044936278686892054) (lf 8191210140077751713934)) (node (lf 680003) (lf 9150485867354883948574) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 918833285265195060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 1062934734277804054) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3359023) (lf 1130517868967493702) (lf 872488965)) (node (lf 1062952877763674252) (lf 918839888039215168) (lf 1071986466035187820) (lf 1062952877763674252)) (node (lf 5167996939) (lf 918844280247222312) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 1144019866924777536) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 972858892499451912) (lf 9887797121270128132100)) (node (lf 9002839869819446395028) (lf 117658683621460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 864785692092792876) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 9372063005305799114848) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 900827138461597726) (lf 9002749776382260445198) (lf 1237015)) (node (lf 532541) (lf 8264916051025648255006) (lf 532541) (lf 532541)) (node (lf 2056395) (lf 900815588220796974) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968232630) (lf 698140415144149006) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88253503491431971867082756) (lf 1008913530458210348) (lf 8560036937906308562980) (lf 88253503491431971867082756)) (node (lf 1026932878649893058) (lf 1116979577060229150) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 9371909858729212428340) (lf 1876069) (lf 1876069)) (node (lf 16980385985) (lf 1044925283906158628) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 1107994368239648838) (lf 11074183301)) (node (lf 855780147877691534) (lf 1116998271643877440) (lf 1071975471858434118) (lf 855780147877691534)) (node (lf 12248998395249496195084) (lf 123151745400872) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307900154029) (lf 1117002666804412488) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863667727) (lf 3457393) (lf 1062950676256882696) (lf 43433863667727)) (node (lf 101717107859607) (lf 1008923970718318659) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 9298077842039919706156) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641320629) (lf 101165472743432) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118208171532423) (lf 1134996726899245086) (lf 7674584206371291693076) (lf 118208171532423)) (node (lf 4362592311) (lf 6715425577628246376478) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 963865983540953134) (lf 6375989279) (lf 6375989279)) (node (lf 136905775325369) (lf 1130534357884059662) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88858040197222780681601030) (lf 1008913530592428078) (lf 972886382169604132) (lf 88858040197222780681601030)) (node (lf 118210990497927) (lf 900814488306286632) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 8265042165009354391606) (lf 15906676901) (lf 15906676901)) (node (lf 3416479) (lf 118758397141030) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 127557845344360) (lf 10134560903)) (node (lf 1466419) (lf 963880277192015907) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1144052852273938472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 1144026463994544204) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171593) (lf 3219847) (lf 6051171644292049518604) (lf 1171593)) (node (lf 136902151184567) (lf 1144037459110920259) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976533143) (lf 9371954890327439704108) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827109511255) (lf 1130534357481406472) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1269899) (lf 107215269134376) (lf 1071975468502990868) (lf 1269899)) (node (lf 17114325175) (lf 8264961087021922041886) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 819754093462863924) (lf 15101305041) (lf 15101305041)) (node (lf 2072827) (lf 1062934734143586324) (lf 2072827) (lf 2072827))) (node (node (lf 7046766631) (lf 1008905279020367907) (lf 9003056033251550101540) (lf 7046766631)) (node (lf 57729259970569) (lf 963865983540641832) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 9298122883533751631926) (lf 15638257863) (lf 15638257863)) (node (lf 3211535) (lf 14497022107) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1044942873944719428) (lf 1335429)) (node (lf 7315234853) (lf 1008913531129298998) (lf 118761215950928) (lf 7315234853)) (node (lf 119311039013001) (lf 1008906378532012072) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108541542600) (lf 9298077853035035983936) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5033271307) (lf 3424599) (lf 1130538761970434152) (lf 5033271307)) (node (lf 134702322573477) (lf 117653516173379) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223439) (lf 7084369473998944649260) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 1144052852273938510) (lf 7315726417) (lf 7315726417))) (node (node (lf 5704425491) (lf 89620801191966) (lf 6051207674188580175886) (lf 5704425491)) (node (lf 1564827) (lf 1116979577059868702) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 9297978763947629002798) (lf 1827037) (lf 1827037)) (node (lf 136905775440087) (lf 1130517865075179532) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15033958558) (lf 900827139401121836) (lf 972891878788300822) (lf 15033958558)) (node (lf 1728707) (lf 8265060166213724373022) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 9298077846437966217268) (lf 1876163) (lf 1876163)) (node (lf 17114783967) (lf 1107970730551590934) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1044943975603830854) (lf 1409392645)) (node (lf 3154468903) (lf 105558351306816) (lf 8560181070686570725444) (lf 3154468903)) (node (lf 13758980235) (lf 1008916274136809512) (lf 13758980235) (lf 13758980235)) (node (lf 8389501035) (lf 9371909865326282195008) (lf 8389501035) (lf 8389501035))) (node (node (lf 11610988677) (lf 3195235) (lf 972867688592605192) (lf 11610988677)) (node (lf 65425170161703) (lf 123151745450051) (lf 65425170161703) (lf 65425170161703)) (node (lf 16309215443) (lf 9298023798844391161900) (lf 16309215443) (lf 16309215443)) (node (lf 66528306159701) (lf 90170356359204) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2080563207) (lf 86866653634590) (lf 972886380693209102) (lf 2080563207)) (node (lf 8389107765) (lf 6641611579735509680158) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 918829986730311726) (lf 16980386013) (lf 16980386013)) (node (lf 2039929) (lf 101165472792590) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499013) (lf 1144021519279570988) (lf 936849888569327652) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 9150548917749667250206) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852630117) (lf 9298276004821570879540) (lf 7852630117) (lf 7852630117)) (node (lf 1144052860462039232) (lf 1071946881670430756) (lf 1144052860462039232) (lf 1144052860462039232)))) (node (node (node (lf 1105927) (lf 3195205) (lf 138003206504528) (lf 1105927)) (node (lf 1071961176664227982) (lf 1135012667535679552) (lf 1098997070293794896) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 117653516222504) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 9298167929425630068808) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593105864873598982) (lf 3277173) (lf 972885280778911752) (lf 9961593105864873598982)) (node (lf 135801968418983) (lf 1135024764781297750) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672326) (lf 1008900880974069804) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664461493) (lf 891797947497889800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963857191810515078) (lf 1144001175226966046) (lf 882806691967041556) (lf 963857191810515078)) (node (lf 4228309039) (lf 810734799580200990) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1144009971320127534) (lf 17114587351) (lf 17114587351)) (node (lf 136905641238745) (lf 747682760227078164) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100617059360903) (lf 1144009971319816227) (lf 9002902910864219226148) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 963864884028997672) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041038983332) (lf 8265060179407863906358) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 1062940781927301158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 138004548747372) (lf 11208351879)) (node (lf 12282405043) (lf 1135017065582231619) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 7527055302971760164908) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438291535) (lf 9298167931624653324364) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026907785) (lf 3441021) (lf 828752500785184780) (lf 14026907785)) (node (lf 136352328261814) (lf 1144050655733727352) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571222) (lf 7084360467899201519662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440148023) (lf 1130538755527983112) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 19059408916) (lf 112161125400616) (lf 7305649325995941199894) (lf 19059408916)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 1843417) (lf 9297978767246163886132) (lf 1843417) (lf 1843417)) (node (lf 2072701) (lf 1130537656821645332) (lf 2072701) (lf 2072701))) (node (node (lf 57727112224777) (lf 1116991674574110772) (lf 1044936279760633894) (lf 57727112224777)) (node (lf 119310502125765) (lf 819754091852234792) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 9371954895824997842998) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 129754721378412) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1071964473856475204) (lf 1335431)) (node (lf 130303739125925) (lf 1135014320695902262) (lf 1098992670636671056) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 918839882200645672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 1008911876090347584) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3440987) (lf 1130537662727225452) (lf 13624500363)) (node (lf 101716973625493) (lf 136347495546947) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 819749695819005996) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 1117015860944044116) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5704687637) (lf 878297595452440606) (lf 828752500919402510) (lf 5704687637)) (node (lf 2056371) (lf 6641602572536254922782) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 864786791201767470) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 1062934733606715404) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 94568939372588) (lf 1062968269382451222) (lf 352291)) (node (lf 46734412128261) (lf 86867056377886) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1008905279020580916) (lf 1892547) (lf 1892547)) (node (lf 17114833145) (lf 138001058660388) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 1130533262130511942) (lf 4630814725)) (node (lf 25841409253391) (lf 105558753960000) (lf 9076734940747651481668) (lf 25841409253391)) (node (lf 59928551710789) (lf 112155823800360) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 9298276011418640646208) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 3178857) (lf 7674593206973476683784) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 136352529055828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135158341) (lf 7896107278036934131756) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 1130481580922486792) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 107212987596830) (lf 1062968268845580302) (lf 5838921751)) (node (lf 12953559221) (lf 7527055295275178770462) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 9298077843139431333934) (lf 6510338135) (lf 6510338135)) (node (lf 206716307144808) (lf 1130512367651176462) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 810742502000967812) (lf 900815587817930787) (lf 1071957877390688292) (lf 810742502000967812)) (node (lf 56630687948871) (lf 9298167906335885885470) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 864791189248278582) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 101166211096614) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 1130533262801600592) (lf 4764803079)) (node (lf 385069) (lf 1144021520621748288) (lf 8781713142954398154832) (lf 385069)) (node (lf 130306155323533) (lf 139646433132584) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1008918473160114252) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745222791) (lf 3277175) (lf 8560181037701221892104) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 1144031961552699459) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 963864884029325356) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117027414004498612) (lf 118757658787848) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1543675913) (lf 107213926793256) (lf 1062950677062189076) (lf 1543675913)) (node (lf 8523341871) (lf 9150395795362336374814) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818512) (lf 9150593962542034059310) (lf 193520556818512) (lf 193520556818512)) (node (lf 16712016057) (lf 891797948303196180) (lf 16712016057) (lf 16712016057))) (node (node (lf 1035927981531652258) (lf 864790095440904244) (lf 8781587017975575740452) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 1144008871808172072) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1008906378532208694) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 1098969578946330662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 134154915111028) (lf 13356032135)) (node (lf 16308953267) (lf 112163272900684) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556239) (lf 9150368781461153497132) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654017663206) (lf 117653516222542) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1543675923) (lf 3359103) (lf 8560027917512914272268) (lf 1543675923)) (node (lf 499755) (lf 1144052856904466556) (lf 499755) (lf 499755)) (node (lf 123709622509769) (lf 7896017207143898185774) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162455) (lf 1130484879725854732) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 34636696838159) (lf 123156241842216) (lf 8707601875600417259542) (lf 34636696838159)) (node (lf 12953559225) (lf 7896071241543333707806) (lf 12953559225) (lf 12953559225)) (node (lf 827427) (lf 864790090139303988) (lf 827427) (lf 827427)) (node (lf 16980549869) (lf 138001058545686) (lf 16980549869) (lf 16980549869))) (node (node (lf 3154468875) (lf 1144013269854748707) (lf 972886382303821862) (lf 3154468875)) (node (lf 128107132035271) (lf 98961684070440) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 900825483825446976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 138005085356148) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 1130512371275055172) (lf 548869)) (node (lf 15772000427) (lf 878307492667850806) (lf 1071975469710950438) (lf 15772000427)) (node (lf 119311039013061) (lf 1144013269854748712) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047028777) (lf 9298059838636526469184) (lf 7047028777) (lf 7047028777))) (node (node (lf 4899282953) (lf 3342675) (lf 1062977065811017832) (lf 4899282953)) (node (lf 11363464594523139899412) (lf 1135019267223158860) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 100949364644900102929465358) (lf 7527082324569524437036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983726) (lf 1008923970718318670) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 3506559) (lf 972886380558991372) (lf 12013707411)) (node (lf 1564861) (lf 864777994169024542) (lf 1564861) (lf 1564861)) (node (lf 136354476007638) (lf 7379517380278345973806) (lf 136354476007638) (lf 136354476007638)) (node (lf 113039213253971785714155574) (lf 1130494775330652172) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10551960982613777367054) (lf 783720896249823267) (lf 9076545764274534137878) (lf 10551960982613777367054)) (node (lf 565315) (lf 900806792127774750) (lf 565315) (lf 565315)) (node (lf 942147) (lf 7527172400960118521908) (lf 942147) (lf 942147)) (node (lf 9335178535360133824700) (lf 1130517865746268182) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3506473) (lf 1107993268728021060) (lf 1597587)) (node (lf 846771849111306380) (lf 900825483422752832) (lf 1062977067757174888) (lf 846771849111306380)) (node (lf 1663051) (lf 1116998268757737512) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1008911876090396736) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020005381) (lf 3408225) (lf 1130538762373087342) (lf 3020005381)) (node (lf 6936804533563976614036) (lf 139646433083459) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 7379562415175108132908) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 9372062999808240975958) (lf 16577896691) (lf 16577896691))) (node (node (lf 12080816274) (lf 864777994370547742) (lf 8560027918612425900046) (lf 12080816274)) (node (lf 1548349) (lf 774706002561171486) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 9298023799943902789678) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 1130537656284774412) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1466531) (lf 963877534184423468) (lf 7305658340891777351716) (lf 1466531)) (node (lf 125907840344261) (lf 1144001175227056158) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1135006070466052148) (lf 1990851) (lf 1990851)) (node (lf 17114603713) (lf 936838892849070116) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 1098987168984891462) (lf 10000375941)) (node (lf 131403384971431) (lf 1008911880586788928) (lf 8560226107782356140102) (lf 131403384971431)) (node (lf 59928820162573) (lf 1144026463994478632) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1135017065582280776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750407) (lf 3506539) (lf 936849886690279432) (lf 25840603750407)) (node (lf 105015777091751) (lf 139648916504660) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531287650685304852) (lf 7896125292435443646508) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 112434528969722038816768052) (lf 1130493675550572552) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118208171532435) (lf 1116982328389730334) (lf 6125057704176870785044) (lf 118208171532435)) (node (lf 16980091053) (lf 9150368773764572102686) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1116988373153202222) (lf 8523604055) (lf 8523604055)) (node (lf 16712130745) (lf 1130531059349127182) (lf 16712130745) (lf 16712130745))) (node (node (lf 1368103) (lf 95662746484771) (lf 8560172045895129923620) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 783720896249823272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 9298023804341949300790) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 1130512369261789222) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 1107999867945271376) (lf 4764917767)) (node (lf 532525) (lf 109964249645128) (lf 1071986468182671468) (lf 532525)) (node (lf 8117504253868195217548) (lf 1117015860944044072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 1008918473160163404) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597722761) (lf 3449251) (lf 1071975467697684488) (lf 9597722761)) (node (lf 9076653868811560468630) (lf 1135030259721961539) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 9371909854331165917228) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440377431) (lf 1062934733338279944) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 18790645768) (lf 100059182333987) (lf 972891878654083092) (lf 18790645768)) (node (lf 17114341567) (lf 7527091324072197799966) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 9372080992216517935150) (lf 15101321425) (lf 15101321425)) (node (lf 1040507) (lf 138003206012948) (lf 1040507) (lf 1040507))) (node (node (lf 22542605918217) (lf 98961684193332) (lf 1098997067341004836) (lf 22542605918217)) (node (lf 57729259986953) (lf 918829986595848232) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1135007169977679926) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 138001998348358) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 118760410144836) (lf 1106053)) (node (lf 8633859947400709554314) (lf 100061195821110) (lf 1098986073566904388) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 100060793061416) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899593) (lf 7896125303430559924288) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 109960357789828) (lf 3539285) (lf 1099005862830047336) (lf 109960357789828)) (node (lf 101716973740197) (lf 13086916686) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 8264952087519248678956) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944145) (lf 1135030259721961550) (lf 7449944145) (lf 7449944145))) (node (node (lf 7748434236364146507923) (lf 117660831105059) (lf 1044953870201847820) (lf 7748434236364146507923)) (node (lf 2056381) (lf 86867056066590) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 7896026214343152943150) (lf 778323) (lf 778323)) (node (lf 136905775538359) (lf 891797947766325260) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1581215) (lf 864785697394393132) (lf 1062950677196406806) (lf 1581215)) (node (lf 1614019) (lf 918821190637289502) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 918833285667848244) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 1071941933532561430) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 118760544624710) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 918841539252813888) (lf 1099008063799459948) (lf 8707709974640019669132)) (node (lf 7181295691) (lf 109956397858856) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 8265105220901695832128) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 3514795) (lf 828744803935240200) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 117653516222531) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933395) (lf 7896071249239915102252) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056519836713138) (lf 9372081019704308629600) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563219) (lf 918821190502735902) (lf 9076536752677232869390) (lf 2080563219)) (node (lf 8389140541) (lf 9150359766565317345310) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 8265042160611307880494) (lf 1663131) (lf 1663131)) (node (lf 9150697582724241866934) (lf 738675560569667598) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274378863047984037892) (lf 1116987276527599660) (lf 8707610890496253411364) (lf 88255274378863047984037892)) (node (lf 918844288368394372) (lf 1134993975838146590) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852597349) (lf 9150593965840568942644) (lf 7852597349) (lf 7852597349)) (node (lf 16711950529) (lf 1130531060825522212) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 1130538759688732742) (lf 13221666949)) (node (lf 1071961176664260774) (lf 1116998268757762112) (lf 1044953874765250640) (lf 1071961176664260774)) (node (lf 12249124497688531386380) (lf 136347495546920) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127590605) (lf 1135017065582329928) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 1071957875511640072) (lf 9961448981879698046982)) (node (lf 135802102669479) (lf 1008923977362178134) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 9371864818334892130348) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 138001058430984) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 1134993975838007326) (lf 972867689397911572) (lf 118209782210711)) (node (lf 4362592303) (lf 7084360459103108497438) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 1008901980485746734) (lf 8523603999) (lf 8523603999)) (node (lf 16712114409) (lf 1107970730014720014) (lf 16712114409) (lf 16712114409))) (node (node (lf 88859811084653856798556166) (lf 1116999921649516590) (lf 8560181053094384680996) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 918828887084204072) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 918834384776822838) (lf 16443547845) (lf 16443547845)) (node (lf 3449251) (lf 138003206160422) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 138004280311912) (lf 11208302727)) (node (lf 3691421747) (lf 1008916274136809507) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 6641611587432091074604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449731119) (lf 9150548943038434689100) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026924169) (lf 3375485) (lf 828743704692031500) (lf 14026924169)) (node (lf 136902151184565) (lf 1144037463741677664) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116066455) (lf 9298276000423524368428) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511223) (lf 1098963530357309448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 4093812749) (lf 109955994943523) (lf 9003056024455457079316) (lf 4093812749)) (node (lf 12819226783) (lf 9150404802561591132190) (lf 12819226783) (lf 12819226783)) (node (lf 1843421) (lf 819754093865517108) (lf 1843421) (lf 1843421)) (node (lf 2089211) (lf 1130533258775068692) (lf 2089211) (lf 2089211))) (node (node (lf 57727112241161) (lf 1008905283517022260) (lf 9076843009546522525732) (lf 57727112241161)) (node (lf 57729796874249) (lf 1008901980485435432) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 9371909859828724056118) (lf 15638257831) (lf 15638257831)) (node (lf 3244303) (lf 16846094520) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1130531062973005892) (lf 1597573)) (node (lf 7315234829) (lf 1116992774085738550) (lf 1044949475108126800) (lf 7315234829)) (node (lf 128107132035209) (lf 1135007169977434152) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 9371864829330008408128) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5033287691) (lf 3539287) (lf 1071986464089030764) (lf 5033287691)) (node (lf 103916265447589) (lf 117660831105102) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 7379517379178834346028) (lf 53331750395977) (lf 53331750395977)) (node (lf 893033) (lf 1117010363385823316) (lf 893033) (lf 893033))) (node (node (lf 172037) (lf 107212987236382) (lf 6124994650483552600078) (lf 172037)) (node (lf 2056383) (lf 1134993975837786142) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 9371765740242601426990) (lf 1810643) (lf 1810643)) (node (lf 136905775440055) (lf 118757658820620) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1335331) (lf 918828887084204067) (lf 8560226081394077073430) (lf 1335331)) (node (lf 1613893) (lf 9150503881753393463326) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 9371864822732938641460) (lf 1876131) (lf 1876131)) (node (lf 17114718431) (lf 747687708499165220) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 1044943973456347206) (lf 2483134469)) (node (lf 3154436111) (lf 107215269249088) (lf 972891881875308612) (lf 3154436111)) (node (lf 15772246155) (lf 1117002666804314152) (lf 15772246155) (lf 15772246155)) (node (lf 7315742797) (lf 9150593972437638709312) (lf 7315742797) (lf 7315742797))) (node (node (lf 13758472325) (lf 3260771) (lf 8560027915313891016712) (lf 13758472325)) (node (lf 65424633159703) (lf 123158389325908) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 9371810775139363586092) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415253) (lf 130852286586990) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691241495) (lf 107212987547678) (lf 972891878251429902) (lf 3691241495)) (node (lf 499757) (lf 6715398556030482104350) (lf 499757) (lf 499757)) (node (lf 16980353229) (lf 918829987132964910) (lf 16980353229) (lf 16980353229)) (node (lf 66528440393833) (lf 138001058480142) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125906229502117) (lf 864786790262095907) (lf 118759605174308) (lf 125906229502117)) (node (lf 1630279) (lf 9298122870339612098590) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9372080995515052818484) (lf 7315693637) (lf 7315693637)) (node (lf 139654889996480) (lf 1130534359360454692) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1044949473161969744) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 1135014321366990912) (lf 1108004269548552272) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 123151745450024) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 9371954905720602493000) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671480971) (lf 3309941) (lf 8560172030501967134728) (lf 10671480971)) (node (lf 105015642742935) (lf 1135024762163740739) (lf 105015642742935) (lf 105015642742935)) (node (lf 12617996332616565440534) (lf 1116987273641574444) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135043461982863588) (lf 1130512367248523272) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 963870386419851410) (lf 1144021518340046878) (lf 936849887495585812) (lf 963870386419851410)) (node (lf 4228309023) (lf 810734799982854174) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 9150548926545760272430) (lf 14967038111) (lf 14967038111)) (node (lf 136905641238713) (lf 101165472841748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005875364007) (lf 1144021519413788718) (lf 972891879727824932) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1008900880973791272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 9298077847537477845046) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 1130533259983028262) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 130856380489838) (lf 13355835527)) (node (lf 12148170899) (lf 1135017070347386952) (lf 12148170899) (lf 12148170899)) (node (lf 52232238784527) (lf 783720898397323308) (lf 52232238784527) (lf 52232238784527)) (node (lf 69826438094895) (lf 9371954907919625748556) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1712269) (lf 3473789) (lf 7305649320498383061004) (lf 1712269)) (node (lf 136352328261812) (lf 1144050653250650179) (lf 136352328261812) (lf 136352328261812)) (node (lf 9076770979996205891734) (lf 7527082325669036064814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260759) (lf 698136016963354636) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 19059408908) (lf 112163272884264) (lf 7674584207470803320854) (lf 19059408908)) (node (lf 175926223028284) (lf 7527136360068471586846) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843409) (lf 9371765743541136310324) (lf 1843409) (lf 1843409)) (node (lf 1711436586065756268) (lf 738675561106538518) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7046766601) (lf 1135006070465789987) (lf 1062950678270148646) (lf 7046766601)) (node (lf 128106595147973) (lf 864790088797028392) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 9298276005921082507318) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 138004548485228) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1130534361507938372) (lf 1597575)) (node (lf 103915460010125) (lf 1144014371850010678) (lf 127557845844072) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 105558351282216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1116998268757852224) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 1108015261108060268) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 136352529055822) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396644407632502292552) (lf 7896026213243641315372) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1990771) (lf 1135030259721961556) (lf 1990771) (lf 1990771))) (node (node (lf 3556941829) (lf 810737553727979550) (lf 7231862345302922264590) (lf 3556941829)) (node (lf 1400987) (lf 6715389548831227346974) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 864786791604420654) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 1130533258238197772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 417827) (lf 107213927071788) (lf 1071975468637208598) (lf 417827)) (node (lf 97926090784102505085681668) (lf 963857187447881758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 1116991671688085556) (lf 1892515) (lf 1892515)) (node (lf 17114833121) (lf 882795697320525860) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 1071965573368102982) (lf 9463472261)) (node (lf 34637770711055) (lf 107215269298240) (lf 1044953873959944260) (lf 34637770711055)) (node (lf 42336231399437) (lf 963882476215304232) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 9372062987713613070400) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 3211625) (lf 972868788104249352) (lf 1171471)) (node (lf 11437512780695877238806) (lf 138549404860500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 64327135158293) (lf 8265042159511796252716) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 698139315229851656) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650327059) (lf 963859941058854942) (lf 6124994653782087483412) (lf 30238650327059)) (node (lf 12953559213) (lf 783713201815928862) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 9371864819434403758126) (lf 6510338127) (lf 6510338127)) (node (lf 16712130805) (lf 936833944174329870) (lf 16712130805) (lf 16712130805))) (node (node (lf 1026919682631049378) (lf 900815593925050414) (lf 1098979475154960420) (lf 1026919682631049378)) (node (lf 47834057990151) (lf 9371954882630858309662) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 864791189650931766) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 138001058676774) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1071971070926241872) (lf 1543626759)) (node (lf 385065) (lf 918844280247222307) (lf 1062977069904658536) (lf 385065)) (node (lf 130306960629957) (lf 1008923970718318632) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 1117004865827618892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11745353871) (lf 3309943) (lf 972891877848776712) (lf 11745353871)) (node (lf 9076653869361651925158) (lf 1144031966183538774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 1008900880974118956) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980596) (lf 118756383612936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 153933104447496) (lf 95660598951971) (lf 1071957876316946452) (lf 153933104447496)) (node (lf 8523341855) (lf 9297969747952281223198) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818512) (lf 9298167915131978907694) (lf 193520556818512) (lf 193520556818512)) (node (lf 16711884985) (lf 1130512368053829652) (lf 16711884985) (lf 16711884985))) (node (node (lf 1035923583015338118) (lf 878307492533633076) (lf 9002947946860493013028) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 810743593928343592) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1116992771199713334) (lf 7449927751) (lf 7449927751)) (node (lf 3260681) (lf 1107976778201088038) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 138005085618292) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 112163272949836) (lf 16308920467) (lf 16308920467)) (node (lf 52232104501263) (lf 9297942734051098345516) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144045712696983726) (lf 123151745450062) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3422724115) (lf 3383707) (lf 9076536751577721241612) (lf 3422724115)) (node (lf 1007677) (lf 774706000279437342) (lf 1007677) (lf 1007677)) (node (lf 136903762043081) (lf 8264952088618760306734) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975031351) (lf 698140415009931276) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1288063580368977934) (lf 123158389325864) (lf 9076536757075279380502) (lf 1288063580368977934)) (node (lf 12953559225) (lf 8265006123018195828766) (lf 12953559225) (lf 12953559225)) (node (lf 942183) (lf 7896071253637961613364) (lf 942183) (lf 942183)) (node (lf 16980549853) (lf 882790749182656534) (lf 16980549853) (lf 16980549853))) (node (node (lf 7181033515) (lf 1144013272338382900) (lf 972891879862042662) (lf 7181033515)) (node (lf 114912455614601) (lf 963869282075574312) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 900825484228100160) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 135252279517302) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 936856485035114564) (lf 90119)) (node (lf 11745452171) (lf 100060793061411) (lf 118760410644548) (lf 11745452171)) (node (lf 128107132035269) (lf 864791188308672552) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 9371846814931498893376) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9740205152082650513412) (lf 3375445) (lf 1130533264412213352) (lf 9740205152082650513412)) (node (lf 11363716799950764785700) (lf 1135019269370642508) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 100949364644900102929432590) (lf 810742496161595436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976937) (lf 1135024762163740750) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161191059) (lf 3539327) (lf 8707754992490189996044) (lf 14161191059)) (node (lf 1548467) (lf 900806791724859422) (lf 1548467) (lf 1548467)) (node (lf 136354006221000) (lf 7527091332868290822190) (lf 136354006221000) (lf 136354006221000)) (node (lf 113039213249465437307715638) (lf 101165472776204) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10671546511) (lf 783720904101576748) (lf 936849887629803542) (lf 10671546511)) (node (lf 581699) (lf 900806792530427934) (lf 581699) (lf 581699)) (node (lf 942115) (lf 8265042163909842763828) (lf 942115) (lf 942115)) (node (lf 2089087) (lf 1044920335768289302) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 936857584546742342) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 900827140743299136) (lf 1071984267011932264) (lf 1062952877763674276)) (node (lf 5302231115) (lf 1135012667535654952) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1116998268757901376) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167489029) (lf 3440993) (lf 5534689829625983565832) (lf 5167489029)) (node (lf 9002857885867424759972) (lf 139651063988302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 7527136367765052981292) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 9372081014206750490710) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966046916740) (lf 878307491057238046) (lf 8707601871202370748430) (lf 98966046916740)) (node (lf 4362575925) (lf 774706002963824670) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 9371810776238875213870) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363734) (lf 1107970729880502284) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1351717) (lf 1008900880973791267) (lf 7674593222366639472676) (lf 1351717)) (node (lf 112713432342661) (lf 963857187447930910) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1144013269855010868) (lf 1990819) (lf 1990819)) (node (lf 16980582625) (lf 1130517866685792292) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 1130537660177088582) (lf 11074117765)) (node (lf 131404458746023) (lf 1008911876090257472) (lf 1044953874094161990) (lf 131404458746023)) (node (lf 59928551661581) (lf 5637783592) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 963880277192114248) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789794823) (lf 3285391) (lf 118759604944904) (lf 43432789794823)) (node (lf 105015777091735) (lf 139646433132611) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531287650685190164) (lf 8265060173910305767468) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 112434676543674628493180980) (lf 747682759421771784) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 118209782145171) (lf 1116979577060089886) (lf 828752501322055700) (lf 118209782145171)) (node (lf 1135012671898681516) (lf 9297942726354516951070) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054815) (lf 1135002771931119662) (lf 6376054815) (lf 6376054815)) (node (lf 136905775456473) (lf 1062934733740933134) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30239724216359) (lf 107214061289518) (lf 9076680879959936892964) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 819749693805658152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 9371810780636921724982) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 936839992360697894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 1130538760359821392) (lf 4765048839)) (node (lf 532521) (lf 109956800512067) (lf 8781713156148537688168) (lf 532521)) (node (lf 8707800064226900869260) (lf 1135030259721961512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 1117004865827668044) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171597) (lf 3539321) (lf 1098997065461956616) (lf 1171597)) (node (lf 106115288719541) (lf 1135030264486920288) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 9150593961442522431532) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440377399) (lf 1130533257969762312) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1302683) (lf 100066497314856) (lf 9002947938064399990804) (lf 1302683)) (node (lf 12819292335) (lf 819741999237611550) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 7084369478396991160372) (lf 1843423) (lf 1843423)) (node (lf 1007731) (lf 1044920335634071572) (lf 1007731) (lf 1007731))) (node (node (lf 57727112241189) (lf 107214463991860) (lf 1108004266595762212) (lf 57727112241189)) (node (lf 57729796874309) (lf 95662746484776) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1144014369366638646) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 114361558589520) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 138003206406212) (lf 1138821)) (node (lf 1417261) (lf 963870386754863158) (lf 118760544862278) (lf 1417261)) (node (lf 128106595131529) (lf 100061195714600) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 8265060184905422045248) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1006739467) (lf 3359063) (lf 1130537662458789992) (lf 1006739467)) (node (lf 134702591025331) (lf 117653516173347) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465229) (lf 9297969755648862617644) (lf 5436465229) (lf 5436465229)) (node (lf 909417) (lf 1144037459110920270) (lf 909417) (lf 909417))) (node (node (lf 1220629) (lf 136350381572163) (lf 1062968268711362572) (lf 1220629)) (node (lf 1564851) (lf 963857187447570462) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 8264961095818015064110) (lf 778315) (lf 778315)) (node (lf 140204444672215) (lf 1130512367516958732) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843359) (lf 878307491996762156) (lf 1071957876451164182) (lf 1843359)) (node (lf 1630403) (lf 918821191039942686) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 7896125296833490157620) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 1130534358420930582) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 118760544362566) (lf 2483101701)) (node (lf 1062952877763625100) (lf 105558351282211) (lf 7674737355146901635140) (lf 1062952877763625100)) (node (lf 99740291179273090748661770) (lf 109956800512040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 9150548936441364922432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472331) (lf 3539297) (lf 828752500516749320) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 117660831105108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718232147) (lf 8265006130714777223212) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 85221278965768) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 918841536971112478) (lf 7674593210272011567118) (lf 3691175955)) (node (lf 4094074925) (lf 9297933719155262193694) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 9298059828740921819182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957162926262) (lf 747682759824424974) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88255274414891845003001860) (lf 1135014320024813612) (lf 882806693040783396) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 1144001175227105310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 9298167918430513791028) (lf 7047258181) (lf 7047258181)) (node (lf 139654890193120) (lf 1062939682415673380) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 118761215713360) (lf 13221798021)) (node (lf 1071952929991475342) (lf 1116999922857476160) (lf 1062968273274765392) (lf 1071952929991475342)) (node (lf 114912724082885) (lf 138546787237928) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 9371909869724328706120) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593097067773902854) (lf 3178869) (lf 7305793433487435923464) (lf 9961593097067773902854)) (node (lf 135802102669463) (lf 1117010366271782998) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907527) (lf 94563637772332) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104933028021) (lf 882790748243132424) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782145159) (lf 1135014319085289502) (lf 828753600833699860) (lf 118209782145159)) (node (lf 4362592287) (lf 7379508364282998194206) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1116988373153251374) (lf 15101321431) (lf 15101321431)) (node (lf 16712114393) (lf 698140415546802196) (lf 16712114393) (lf 16712114393))) (node (node (lf 88859811120682653817520134) (lf 1135002774548742190) (lf 8707755005684329529380) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 94563234840616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 918834385179476022) (lf 16443547813) (lf 16443547813)) (node (lf 3482023) (lf 1044926383417786406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 129756868862060) (lf 13355786375)) (node (lf 3691405331) (lf 1008916280780783688) (lf 3691405331) (lf 3691405331)) (node (lf 44535523139599) (lf 6715398563727063498796) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438324303) (lf 9298122895628379537484) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1712271) (lf 3391869) (lf 6051207673089068548108) (lf 1712271)) (node (lf 105565532897460) (lf 1135043456478969976) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 9372062976718496792620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440279127) (lf 1130537656016338952) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 156134677839884) (lf 109964249595944) (lf 6125057705276382412822) (lf 156134677839884)) (node (lf 17114325167) (lf 9297978755151535980574) (lf 17114325167) (lf 17114325167)) (node (lf 15101272273) (lf 7896026217641687826484) (lf 15101272273) (lf 15101272273)) (node (lf 2056435) (lf 1071941933398343700) (lf 2056435) (lf 2056435))) (node (node (lf 2751766537) (lf 1008905279020490804) (lf 936849888703545382) (lf 2751766537)) (node (lf 12101532530700077023300) (lf 1135002771930857512) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577847527) (lf 9150593966940080570422) (lf 16577847527) (lf 16577847527)) (node (lf 3391763) (lf 127555698122856) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1062957274601717828) (lf 1138823)) (node (lf 59926403915789) (lf 1135007172595253302) (lf 1062963873617641552) (lf 59926403915789)) (node (lf 128107668906121) (lf 1144014369366392872) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355080093896) (lf 105558754050112) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9597722763) (lf 3359067) (lf 1130534364192292972) (lf 9597722763)) (node (lf 103916265447573) (lf 123151745400899) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 7527091331768779194412) (lf 5436448841) (lf 5436448841)) (node (lf 893009) (lf 1135024762163740756) (lf 893009) (lf 893009))) (node (node (lf 434197) (lf 774708756708950046) (lf 8781325797102559870990) (lf 434197)) (node (lf 1466539) (lf 1144001175226744862) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 7379562416274619760686) (lf 1810635) (lf 1810635)) (node (lf 136905775308983) (lf 1044920335097200652) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 303139) (lf 918828892922937388) (lf 8781587010278994346006) (lf 303139)) (node (lf 46734412161093) (lf 9298077834343338311710) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 98961684283444) (lf 1925351) (lf 1925351)) (node (lf 17114718399) (lf 1130494776941264932) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 1130531063107223622) (lf 4630618117)) (node (lf 7449468967) (lf 105558753935395) (lf 8560226106682844512324) (lf 7449468967)) (node (lf 1053954476615417994) (lf 1135017065582231592) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 9298167925027583557696) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758734477) (lf 3309923) (lf 8707601867903835865096) (lf 13758734477)) (node (lf 11437260579116744491030) (lf 136350381572180) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16309182611) (lf 7527172396562072010796) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867109) (lf 698134917183275016) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838725143) (lf 89620801552414) (lf 8781587005880947834894) (lf 5838725143)) (node (lf 8389107757) (lf 7084333437505344225310) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295948) (lf 8265060175009817395246) (lf 138553499295948) (lf 138553499295948)) (node (lf 206716307161204) (lf 882790748645785614) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 125905692565637) (lf 864786796906020910) (lf 1044936279626416164) (lf 125905692565637)) (node (lf 47834058006599) (lf 9371909846634584522782) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 7379562420672666271798) (lf 7315693605) (lf 7315693605)) (node (lf 139654621561024) (lf 1098968479434702884) (lf 139654621561024) (lf 139654621561024)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1130531063778312272) (lf 1543577607)) (node (lf 3154485289) (lf 1144019869408149568) (lf 8707908152260916215888) (lf 3154485289)) (node (lf 114912724033677) (lf 136347495596072) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 112155823816780) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222795) (lf 3211639) (lf 7674737322161552801800) (lf 11745222795)) (node (lf 135802505322663) (lf 1135024766928781398) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672278) (lf 1135001672419491884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513076) (lf 936833943771676680) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 963870385950048390) (lf 94568939094056) (lf 118759605043220) (lf 963870385950048390)) (node (lf 8523341879) (lf 7896017198347805163550) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 9298122879135705120814) (lf 17114587295) (lf 17114587295)) (node (lf 136905641107641) (lf 138001058529300) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 127005875298439) (lf 819754099167117364) (lf 8560226089090658467876) (lf 127005875298439)) (node (lf 1035945575395639430) (lf 1116987273641295912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 9371864823832450269238) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 1071947981182058534) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 130856380227694) (lf 11208417415)) (node (lf 16308936883) (lf 1144024269602144328) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806735) (lf 783720898799976492) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485231) (lf 9372062994310682837068) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1712265) (lf 3506557) (lf 7674584201973245181964) (lf 1712265)) (node (lf 516157) (lf 1144052854756982908) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 810743595673223214) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260727) (lf 1130481581190922252) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 156134677839884) (lf 13086867496) (lf 972867689532129302) (lf 156134677839884)) (node (lf 12953575609) (lf 864777995108745246) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 7527136372163099492404) (lf 843877) (lf 843877)) (node (lf 1711436586065756220) (lf 747682760361295894) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10920940888539839889416) (lf 1135006073083625524) (lf 1071957877524906022) (lf 10920940888539839889416)) (node (lf 110514274869385) (lf 900818886352863272) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 9372080996614564446262) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 130854233006190) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 1098986071620747332) (lf 1204363)) (node (lf 130304812884133) (lf 1144014369366499382) (lf 129756869099628) (lf 130304812884133)) (node (lf 8560262138234951729288) (lf 105558753935400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 1135012667535769664) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3490139) (lf 1099009161364930670) (lf 1155085)) (node (lf 134702591025301) (lf 138549404860494) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 8264961094718503436332) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 1144037459110920276) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704687637) (lf 819744752982736926) (lf 7305649321597894688782) (lf 5704687637)) (node (lf 2056363) (lf 7084324430306089467934) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 7896071250339426730030) (lf 1827019) (lf 1827019)) (node (lf 140204310323415) (lf 1071941932861472780) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 94568939421740) (lf 8781695096670051434518) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1008893184392675358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1135006070466002996) (lf 1990891) (lf 1990891)) (node (lf 17114833089) (lf 891802896575283236) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 1071965571220619334) (lf 10000343173)) (node (lf 61026049777679) (lf 963875879145463872) (lf 1062968272469459012) (lf 61026049777679)) (node (lf 59928551710733) (lf 1008918473160097832) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389500973) (lf 9372081002112122585152) (lf 8389500973) (lf 8389500973))) (node (node (lf 25840603750411) (lf 3309929) (lf 8560036922513145774088) (lf 25840603750411)) (node (lf 11437512784544503480342) (lf 138546787287107) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 64327135043605) (lf 9298059827641410191404) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300565) (lf 698140414741495816) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 47830836371475) (lf 1008895937332641822) (lf 828744804740546580) (lf 47830836371475)) (node (lf 16980123837) (lf 783713202218582046) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 95663149400110) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554745) (lf 1130517865209397262) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1026915284114751620) (lf 900815587818102830) (lf 7305793448880598712356) (lf 1026915284114751620)) (node (lf 56630151012359) (lf 9298275992726942973982) (lf 56630151012359) (lf 56630151012359)) (node (lf 15906709733) (lf 7896071254737473241142) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 882796796832153638) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 1130534362313244752) (lf 2617368583)) (node (lf 532527) (lf 918844288233209928) (lf 1071984269159415912) (lf 532527)) (node (lf 121509793800333) (lf 1117010363385823272) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1135019264605536332) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 3375481) (lf 8560226073697495678984) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 1117015860944044099) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 1135001672419541036) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982748852) (lf 138003205914632) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 153933104447496) (lf 95668450738216) (lf 1098979474081218580) (lf 153933104447496)) (node (lf 12953575607) (lf 9371756724247253647390) (lf 12953575607) (lf 12953575607)) (node (lf 23623114846) (lf 9371954891426951331886) (lf 23623114846) (lf 23623114846)) (node (lf 136904835801273) (lf 936833944576983060) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1035927981061849222) (lf 918841538447507508) (lf 9076734923155465437220) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 819750793317302312) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1135007169977630774) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 107764488822852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3244369) (lf 135254427000950) (lf 1122313)) (node (lf 1482805) (lf 1008918477656555596) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 9371729710346070769708) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 136347495596110) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5570207763) (lf 3408255) (lf 1044936278015803404) (lf 5570207763)) (node (lf 516147) (lf 783713199668396062) (lf 516147) (lf 516147)) (node (lf 136904298930377) (lf 9297969756748374245422) (lf 136904298930377) (lf 136904298930377)) (node (lf 65427854778423) (lf 738675560435449868) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1288081172555022350) (lf 138549404860456) (lf 828753600967917590) (lf 1288081172555022350)) (node (lf 1581245) (lf 9150449838557864919070) (lf 1581245) (lf 1581245)) (node (lf 843843) (lf 8265006135112823734324) (lf 843843) (lf 843843)) (node (lf 16980484317) (lf 891797948437413910) (lf 16980484317) (lf 16980484317))) (node (node (lf 90068884478223274941366282) (lf 1144013269854871604) (lf 8560226090190170095654) (lf 90068884478223274941366282)) (node (lf 128107668906183) (lf 1008905279020367912) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500754985) (lf 7896107289032050409536) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440925) (lf 138005219573878) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548875) (lf 3408159) (lf 1130517868833275972) (lf 548875)) (node (lf 15772016811) (lf 107214598160438) (lf 1044942878038360132) (lf 15772016811)) (node (lf 114912455598217) (lf 900819985864507432) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 918839882334961728) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13490004103) (lf 3391829) (lf 1071984265065775208) (lf 13490004103)) (node (lf 11363716799950764785684) (lf 1144026468625399884) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1712209) (lf 810742496564248620) (lf 1712209) (lf 1712209)) (node (lf 7449976913) (lf 1144031961552699470) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013723795) (lf 13086867491) (lf 972891878117212172) (lf 12013723795)) (node (lf 1548459) (lf 918821190502776862) (lf 1548459) (lf 1548459)) (node (lf 1117015867454570696) (lf 819750794927980590) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672243) (lf 138001058463756) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122608365592727) (lf 878297596391964716) (lf 118759605059606) (lf 122608365592727)) (node (lf 614467) (lf 8265042151815214858270) (lf 614467) (lf 614467)) (node (lf 548899) (lf 9298059832039456702516) (lf 548899) (lf 548899)) (node (lf 14093884496544902529118) (lf 1130531059885998102) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3309867) (lf 936857582399258694) (lf 1089541)) (node (lf 1062944631225090188) (lf 918839882200645667) (lf 1099005864776204392) (lf 1062944631225090188)) (node (lf 7181279307) (lf 1144019866924613672) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 1135012667535818816) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 3473761) (lf 828743704423596040) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 117653516222499) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 864785691690139692) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 9298276029010826690656) (lf 16443662515) (lf 16443662515))) (node (node (lf 12080816260) (lf 900806791725080606) (lf 8781388847497343172622) (lf 12080816260)) (node (lf 4362575917) (lf 7895981169550786134046) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 7527172397661583638574) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363702) (lf 698139315632504846) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 29140078370853) (lf 1008900885470511148) (lf 972868789983297572) (lf 29140078370853)) (node (lf 125907840311429) (lf 1008893184392724510) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 9298122882434240004148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16980582593) (lf 118758262923300) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 1107994370387132486) (lf 13221601413)) (node (lf 131403384938639) (lf 1008913531800387648) (lf 1062968272603676742) (lf 131403384938639)) (node (lf 12249124497688531386436) (lf 117653516173352) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127639725) (lf 1008916274136907848) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863536647) (lf 3408241) (lf 1044936277747367944) (lf 43433863536647)) (node (lf 135802505339063) (lf 139651063988308) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 9150503889449974857772) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 1130494775062216712) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 100615985488007) (lf 1134993975837745182) (lf 7305649324896429572116) (lf 100615985488007)) (node (lf 1564735) (lf 9371729702649489375262) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 1144009971320078382) (lf 8523604047) (lf 8523604047)) (node (lf 136905775456441) (lf 1071941932995690510) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 56628540203047) (lf 107214061338670) (lf 7674737337554715590692) (lf 56628540203047)) (node (lf 127008023060679) (lf 864785690750451752) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 900819986669961270) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 1130517866820010022) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 127557845606504) (lf 9597689991)) (node (lf 1369129474180087848) (lf 109964249694280) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8707854109071898132620) (lf 1144037459110920232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 1135019264605585484) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026924173) (lf 3187075) (lf 1108004264716713992) (lf 14026924173)) (node (lf 136901614297269) (lf 1144037459110920227) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068487) (lf 9298167914032467279916) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511271) (lf 1071941932593037320) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1269907) (lf 105564055535656) (lf 1044953870738718740) (lf 1269907)) (node (lf 12819292319) (lf 7896026205547059920926) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 7527091336166825705524) (lf 15101305049) (lf 15101305049)) (node (lf 1007723) (lf 1130531059751780372) (lf 1007723) (lf 1007723))) (node (node (lf 2751782921) (lf 963869287243235380) (lf 8781695104366632828964) (lf 2751782921)) (node (lf 44535120437257) (lf 95663149137960) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 8265105215404137693238) (lf 16577798375) (lf 16577798375)) (node (lf 3162383) (lf 138002669437008) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1044942876092203076) (lf 1204357)) (node (lf 3020201997) (lf 1008906378532118582) (lf 1044943977549987910) (lf 3020201997)) (node (lf 128107668971721) (lf 963870381587218472) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093924) (lf 9150503900445091135552) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2885787659) (lf 3408215) (lf 1108013062084804712) (lf 2885787659)) (node (lf 99517816152213) (lf 117658683621454) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 9371756731943835041836) (lf 5436465225) (lf 5436465225)) (node (lf 909393) (lf 1144050653250650190) (lf 909393) (lf 909393))) (node (node (lf 172051) (lf 139651063988259) (lf 6051198666989325418510) (lf 172051)) (node (lf 1564843) (lf 1008893184392364062) (lf 1564843) (lf 1564843)) (node (lf 1558312547588390986) (lf 9150404811357684154414) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 140204444672183) (lf 936833944040112140) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1843393) (lf 900814488306286627) (lf 1107986673470193686) (lf 1843393)) (node (lf 1663171) (lf 7896125284738862252062) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 8265060178308352278580) (lf 1990885) (lf 1990885)) (node (lf 17114783983) (lf 1098963531296833558) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 138003206422598) (lf 4630585349)) (node (lf 1433647) (lf 105564055650368) (lf 972886384317087812) (lf 1433647)) (node (lf 15772262603) (lf 963880277192015912) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 9298122889031309770816) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 3162467) (lf 7674584199774221926408) (lf 112711552835723)) (node (lf 1499191) (lf 123156241842260) (lf 1499191) (lf 1499191)) (node (lf 102158438002440724053245970) (lf 9150449846254446313516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 85221547401228) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838659603) (lf 89620801503262) (lf 972885281181564942) (lf 5838659603)) (node (lf 499765) (lf 9371720695450234617886) (lf 499765) (lf 499765)) (node (lf 15101305037) (lf 9371846805035894243374) (lf 15101305037) (lf 15101305037)) (node (lf 9372058511608756486326) (lf 1130494775464869902) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044026257412) (lf 1144008874291871788) (lf 891813892295540772) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 8265105202209998159902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 9371954894725486215220) (lf 7047258149) (lf 7047258149)) (node (lf 139654890193088) (lf 1130533259848810532) (lf 139654890193088) (lf 139654890193088)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 118761215451216) (lf 7231862348606289805445)) (node (lf 1071961176664260750) (lf 1135012670153392192) (lf 1071975472529522768) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 139646433083432) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 9150593976835685220424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961593105863866925062) (lf 3228021) (lf 7674728314962298044424) (lf 9961593105863866925062)) (node (lf 100617327796375) (lf 1117010368419266646) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 963864884029276204) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205941) (lf 1130511267736879112) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 819742003734659206) (lf 1144003926154002462) (lf 9002758786880050085908) (lf 819742003734659206)) (node (lf 8523358271) (lf 7527082316872943042590) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1135002771931168814) (lf 17114603743) (lf 17114603743)) (node (lf 16712114361) (lf 738675560972320788) (lf 16712114361) (lf 16712114361))) (node (node (lf 88859811120685952352403462) (lf 1135014320159031342) (lf 8781541981979301953572) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 94563637493800) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 7896125297933001785398) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 1130531060959739942) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 129756868599916) (lf 10134610055)) (node (lf 92487031301390908245950482) (lf 1117002666804314179) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806791) (lf 7084333445201925619756) (lf 61028331806791) (lf 61028331806791)) (node (lf 61030076637231) (lf 9371909871923351961676) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1155209) (lf 3416479) (lf 6125057699778824273932) (lf 1155209)) (node (lf 136351858475188) (lf 1135043453861691459) (lf 136351858475188) (lf 136351858475188)) (node (lf 8191327264458147414166) (lf 9372080991117006307372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440279095) (lf 1107970729612066824) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 19059081228) (lf 112155286634531) (lf 7231862349700968775702) (lf 19059081228)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 15101272273) (lf 8264961099116549947444) (lf 15101272273) (lf 15101272273)) (node (lf 2056427) (lf 1098963531162615828) (lf 2056427) (lf 2056427))) (node (node (lf 7046766629) (lf 1008913530995081268) (lf 118759605190694) (lf 7046766629)) (node (lf 114912455614661) (lf 1144009971319816232) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 9298167919530025418806) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 138004280049768) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1130533261996294212) (lf 1204359)) (node (lf 95119232770189) (lf 1135007169977540662) (lf 1071971072872398928) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 900825483422728232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355080077512) (lf 963875879145553984) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11476787339) (lf 3391835) (lf 1099008061853302892) (lf 11476787339)) (node (lf 134702859493557) (lf 123158389325902) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 819749695416352812) (lf 6510223437) (lf 6510223437)) (node (lf 860241) (lf 1144031961552699476) (lf 860241) (lf 860241))) (node (node (lf 696341) (lf 878296495940796446) (lf 6125057700878335901710) (lf 696341)) (node (lf 1466523) (lf 6420241643651337650206) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 7527136368864564609070) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 1130531059214909452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 918841537910636588) (lf 1044953870872936470) (lf 319523)) (node (lf 55531042086981) (lf 9371864810638310735902) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 963869282075787316) (lf 1990887) (lf 1990887)) (node (lf 9408965512754617893054) (lf 101166076878884) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 1062958374113345606) (lf 4630683653)) (node (lf 7449468943) (lf 105564055699520) (lf 9002947964452679057476) (lf 7449468943)) (node (lf 1679437) (lf 1144024264971190312) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 9371954901322555981888) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552835717) (lf 3342691) (lf 828753600028393480) (lf 112711552835717)) (node (lf 11437512784544503578662) (lf 136347495596099) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1089988771729391762) (lf 900814488709169196) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 698136016694919176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691175943) (lf 86867056287774) (lf 1044953870336065550) (lf 3691175943)) (node (lf 1024061) (lf 7379481342685233922078) (lf 1024061) (lf 1024061)) (node (lf 1826911) (lf 9150503890549486485550) (lf 1826911) (lf 1826911)) (node (lf 206716307161192) (lf 891797947900542990) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 125906229436549) (lf 878307492130979886) (lf 1062950678135930916) (lf 125906229436549)) (node (lf 56630151028807) (lf 9150593953745941037086) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852564549) (lf 7527136373262611120182) (lf 7852564549) (lf 7852564549)) (node (lf 138555109933248) (lf 1107975678689460260) (lf 138555109933248) (lf 138555109933248)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 1062963871671484496) (lf 2617319431)) (node (lf 4362461229) (lf 1144019866924638272) (lf 8781695128555888640080) (lf 4362461229)) (node (lf 130306960662733) (lf 138546787287080) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 963882476215320652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671480967) (lf 3252619) (lf 972886380290555912) (lf 10671480967)) (node (lf 135801968320663) (lf 1144031964036055126) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248573974) (lf 1144008871808450604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982863540) (lf 1130517864806744072) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 963870386419851398) (lf 94562496643112) (lf 1044936278552674324) (lf 963870386419851398)) (node (lf 4228243487) (lf 8264952079822667284510) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 9371909855430677545006) (lf 1843297) (lf 1843297)) (node (lf 16712016089) (lf 882790749048438804) (lf 16712016089) (lf 16712016089))) (node (node (lf 819750800901554310) (lf 864790088797028387) (lf 8707800041680603316260) (lf 819750800901554310)) (node (lf 1646665) (lf 1135001672419213352) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 100061195911222) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 1130534359494672422) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 138004682965102) (lf 13355901063)) (node (lf 12282388627) (lf 112161125417036) (lf 12282388627) (lf 12282388627)) (node (lf 43435743043599) (lf 8264925065921484406828) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773452463) (lf 9372081008709192351820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114358739894408) (lf 3539325) (lf 972867688861040652) (lf 114358739894408)) (node (lf 499763) (lf 1144052852273938499) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 810743596075876398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65428660084791) (lf 698139315498287116) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1302559) (lf 123151745089571) (lf 8560027923010472411158) (lf 1302559)) (node (lf 1581247) (lf 864777995511398430) (lf 1581247) (lf 1581247)) (node (lf 827459) (lf 864790089736650804) (lf 827459) (lf 827459)) (node (lf 1711436586065690684) (lf 101165472858134) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1400875) (lf 1135006070465912884) (lf 972885282792177702) (lf 1400875)) (node (lf 119311039013063) (lf 918833285130780712) (lf 119311039013063) (lf 119311039013063)) (node (lf 15503777959) (lf 7527172407557188288576) (lf 15503777959) (lf 15503777959)) (node (lf 3522841) (lf 138004682702958) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 1098986069473263684) (lf 1597579)) (node (lf 130303739076749) (lf 1144021519950659638) (lf 130856380727406) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 963875879145439272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 109412288176133265261412394) (lf 1144019866924728384) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3020005387) (lf 3318163) (lf 1130537662861443182) (lf 3020005387)) (node (lf 103915996881045) (lf 138546787237955) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 9297978762848117375020) (lf 14027432137) (lf 14027432137)) (node (lf 7852679251) (lf 1144052852273938516) (lf 7852679251) (lf 7852679251))) (node (node (lf 98966046916740) (lf 878301993499017246) (lf 7674584203072756809742) (lf 98966046916740)) (node (lf 2056347) (lf 7379472335485979164702) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 8265006131814288850990) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 1130534357749841932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368227) (lf 107213927120940) (lf 828753601907441700) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1116979577060179998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1144013269854961716) (lf 1925315) (lf 1925315)) (node (lf 17114800353) (lf 891802894427799588) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 1130534361642156102) (lf 11074084997)) (node (lf 61027123585039) (lf 963877535526600768) (lf 1071975471724216388) (lf 61027123585039)) (node (lf 59928820162629) (lf 1117004865827602472) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 918844280381472840) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789794827) (lf 3342697) (lf 8707610875103090622472) (lf 43432789794827)) (node (lf 101717107957927) (lf 138551552344148) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531287650685304900) (lf 918828887218683948) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 68727329169461) (lf 1130485978969063432) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 1008893184392585246) (lf 972859992816402452) (lf 47832447049751)) (node (lf 12685058221) (lf 7895990176750040891422) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 963865983540903982) (lf 6510338079) (lf 6510338079)) (node (lf 16712130793) (lf 118757658837006) (lf 16712130793) (lf 16712130793))) (node (node (lf 1026919682161262724) (lf 918829992434565166) (lf 7674728330355460833316) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 9372062969021915398174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 8265006136212335362102) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 1130511269750145062) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 1098992668690514000) (lf 4764852231)) (node (lf 4362444841) (lf 109956397858851) (lf 1099005866923688040) (lf 4362444841)) (node (lf 130305886822541) (lf 1135024762163740712) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735147) (lf 1144026463994495052) (lf 8523735147) (lf 8523735147))) (node (node (lf 96217938911367) (lf 3408249) (lf 1044953869933412360) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 1117015865977405536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1144008871808499756) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 1044920334828765192) (lf 2023543) (lf 2023543))) (node (node (lf 18790662164) (lf 107214061027368) (lf 7674728321559367811092) (lf 18790662164)) (node (lf 12953575599) (lf 7084369466302363254814) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 9298276001523035996206) (lf 193520556818512) (lf 193520556818512)) (node (lf 9187586568371679461560) (lf 1130517865612050452) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8486322024707295297670) (lf 98961281417251) (lf 1044953871812460580) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 864786790262095912) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 1144014369366589494) (lf 7986798663) (lf 7986798663)) (node (lf 3326217) (lf 138001864130628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899020807) (lf 3277139) (lf 135254426738806) (lf 4899020807)) (node (lf 64324987412501) (lf 1008918479804039244) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929465414) (lf 6715425585324827770924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017663150) (lf 138546787287118) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10109185075051545919507) (lf 3441023) (lf 1062950676525318156) (lf 10109185075051545919507)) (node (lf 1007679) (lf 810734797835272222) (lf 1007679) (lf 1007679)) (node (lf 1117015867454570696) (lf 9371756733043346669614) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113039213253971786519593046) (lf 1130493675819008012) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1288081174635470870) (lf 138551552344104) (lf 8707610882799672016918) (lf 1288081174635470870)) (node (lf 1581241) (lf 9298023791147809767454) (lf 1581241) (lf 1581241)) (node (lf 843811) (lf 9298023803242437673012) (lf 843811) (lf 843811)) (node (lf 16980484285) (lf 1130512368188047382) (lf 16980484285) (lf 16980484285))) (node (node (lf 11745468587) (lf 1144021519816441908) (lf 8781587019075087368230) (lf 11745468587)) (node (lf 119310502125705) (lf 1116991671687872552) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032777) (lf 8265042170506912530496) (lf 8121032777) (lf 8121032777)) (node (lf 3473693) (lf 891820488761327684) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p41055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f74474883f113e22c4431881f078607340e586f7045e162430c861b27ab47649e9c5e50cf94f162f1819700b21d149e887dd278a227c157881f03994f4604293cf804e00bc8df838b0b824f3620483aea78b179c9e253cb8466072a395c3850e564dec26391d90bb60f0a9e4c385032e178c0e683c3055e131c39553c7845e03829e2c5e3032e0e143eb87df0fba23a441f889f1162218c40f83c30396131c117872b0b3a1a6c33e85890c3647629e1c04326754f06005801702414efe2b88502a77b1cc427093bb8ae2141a9dcc39f276f4b3c42d53b5853a04929d9c89f103d4ec628e846089b717b43c784db26f54ebe017839c89b7167434144d989b6136429653ad846a072a27ac6550b3a1b4a279c4f30a3613d29d5c07925e14ea635185cb0b4d4e9e2e59354a5170e2c94553a5856601829d1c3d707e2181c2d691bea74300b401490f4a73f177c26783c2a73b227c3ee42e180d2022a16fc2df061a0b829cdc5bf0ea2184a9ccc5bf0ea6184a9cbc05b011a0022030c19700c14e56117867ea727065c11981cb01964e4640e87eb91ae1faa9c7c4df07a54e36007800b029d4e2e005815080c3176403081cca7131a8c39e872a879b0e341e642ad80e60f42154c2ad060a0aa2966d27b02fd235603c92cc8dff13741e646dd8b121bfc45888e911a90c9e20285c10c19055e0ab8d7f066a32020abc32b064a0c9c646415382ae005c0a946d7833a01140dc465b8dba163c36b46598cb6163432c5387893a14bc23553858bae181a9c1c36505b14e060808150842b171c95e41ab832a00cc10a81aa8f630404092472d8ed61da43d847298e52165c39641df8bea077a9bfc35f25c94df61c5852f076123fe15c88ff106f238c41b537b8bda1e3c39353798e4e1c9416b84eea6ef0b34277537583420804012535d80b24d729b9c0190b4d4dc62f183c1870a0f029b7c38500ca0f0a468c8c511a14db61388320a6d70c2418d8222a6d3012c0905367833e17c42d353658d021f529b1c5f100d6076a9b0c0851027204c9afc8e90fad20ae46b882aa6bb0e141e0935b810a216447387d491f323e447d8884a6b30fac1ef8ed2a6af07fc124488991c622229aac38b081601041d746a98b4e1db4354852ca6a70e140cb881910b2073437883c2a6a31024306534f8bca183a476c195258a06ba3e4c8ed0f924d36451855ca6970d2c1b948e186520dca3e5c7cb11c14d261c1839ca68f239c42c53458a3214ac2315343832a06aa9a0c2490cf91a963b686a4a67f0e0c2d683e507394cf63f288148d4b1a94296533b8202048299cc353026605fa99bc3570192060299ac7630dd21e1a321c3350c861dda999c8a911562122998c4d511222022091c123001e049a997c19d007e173414d81bea65b012c1d547bf80121efc3de43d580ee0f52995c55f0f164ca693c88a0a64f22943f9c8e30fe50f561c684eb0be60f52992c36d0f2d4c8e2e083a8a643170c308531f833e0b240ee531d8b5e06aa963c38d258d4c6e2df860ea63309e4190531784e20b6a98ac04b02494c4e08081548f2f1dac3cb5307871a4c1a988c38b033a013401248d387e64c0a3e2c7c511a54c3e7a48f470a594c362e7804d07594c2e44f8854a61323a4409530789be0fdc1e7530587f24c0e2f492fea58f137c1fb83d2813705a404d4805a58e2012980c38d079d4bfe1c683d0a5fb17bc97dc5f704954be60cf92f8a5e30e3497846a78522173435386daa5f307742f585f708394bde29f854919a14b9e9738804a513197412744818902202e3e6880a8fa71f4c40247738ec21dca43bd28910ed4bd63108678a5e71dac0ef85f10bea1e5a978c5f707a14bbe2fa81dca5db067c0ef52eb820e053a974c101029d21ce43992e791f62282972c1ff049d4b8e29d848125c31f4c43952df871a0f5296ed2c90abd4b6e1c685f707a94b660cf85f703bd4b5e297849d08c54b5642987e591ae1f92969c8fb10e54b462978462a59f23a442852cd8bee0772446c8fb11194b2e3fd88a28f9b1f3443b47d38fa622842af52c9a50a228a963c8fb11d522463e58890a58b215444f8816a58714cc23452c186764a9a95fc83111c61ff295ec6210ca94aee41888e311e14ae62f686788c2f07fc12546158c2a162c30b52b78b2e167433c52b58b16163433c52b38f9e23d2958c09d0c5e4a9a957c5ed0e4d23263e688c8a52b0ccc94a52ada4f223aa955c7630a8e199c3c352a1865e4a82954c1a103460c82952c7630a8e0d3c33392a506e54a9e0ff8228a54b49cc3c552a38ed20d0c32887828eeb1d843ba52a18ec21ae43ba529fa51e0dca412c8430ff723bc3fd47bb8f7620940fe529d867e088a417c8ef105d4a6e1c783910a594a6625484d4a52f0a2c94852958c7a1dda949c271252307fc19f8320a51f4a14421528d8fa6223426a528b8b960eba425c8110d03239c40c467f8cfe165434047d18fa2212a457c7bb115e1622944c8cb12014a1e1b6835f0f5d20a647d8828a50b23bc476527f8ec649fa941c841250323ec402527f8a92199c1ad878b24fb060493dc903101b22ac406527991f623e293bc09d045149d619f8224a4e723e447d8840900314ec29f8b9e8f9f1f3c4005271892214ec2af526f865205c2936c53f069a05fa935c42f08c149a624884971cb5499e316831b0a59) (q (ReplayFast.packedGroup 6 0x46fc9e083f125fd509e02b8055234a45cc46ac2c911a950762ec93ca90b301cc96f4127a3a642bc2bc81f3238e0f8c09391b10e921d548ee91db286222f444f87dd284e01641c2874923ba15e41f181f30eaa476ca1888b911ce21649cf91730bae0f0c26388bd113e1f7440c8101284a46fc025812505ce50ac0aa91a500de4efe9e5911e824f42bc8e380590af20f8c2eb838503e6049c8d291b1277e131c1e18861113e207ca0e93daa86316ac3999384824f15e40cf91b1024e45cc03a82c903ba17c4996c68d23b1049e2bc91c70bae0e1485783e300b24efc26383c310c2227c45e91b1033e07cc2fd815922924cb420d804b2782049c14e91db0b564e1439991dd0e5717d4395542f8af21a4c34691d723b250b6310878f0cf150ae2bc85d5070a0f8c02c83c3273e131c8b9807502aa0404a13d427229150a6025933aa84f01642bc83e303e600ac04253bda77a4772a12c02f0af207cc45e9421913e1f7404253a180f24b6a996c5792776508401793a1237e0e2c996845f28471a4c8eb54218af2471c2eb838507c6131c1e1885911ce1f540f98084a83f15e42ea93a30e661a4c34691db23ae4764a06c5c50c42139e3bc865289c7139c27153e99042162441f88b6a71f01dc9c7532b8bd20f461c683d089d70e3403b84eb07a50f461eb83d0a3ab14f49954579a3aa4fa42bc53e78b6e12f436145798af2474a3f3c8e70fcd15e62bc83d710714f460ac9172a79f00f40454185830a054241cc5710a11178647d8839060115e68ea8579279e01cc88f806d215e01e48d280510036474c1fe85e903ce4f443ee889f103e4f2c2f086ff23b94f262f493c8a79f15e48ea91c723624f3c9f391d300d64694033911f046601442f18197082a50340e7941d855e50661bf82f0a7ab4d548df47bd81f200c43de53cfa3aa15e48e39419234a178c85793d5279d506e19f82aaa7ab01bc88f805103ce4f2c40c88e70faa4f5404253cb832e079c9e553cfa15e45cc8e993cf2832471c8d2805103ce02142f183850fbe1f7441f889f10c6207c1e1813927b55066857807522e6002c00b815902424522a0bc5bd27e150562ed847d078119be2ce867c8af315e485791d50cde504e1c685e908020f42a08c19f11a919be8ea93e90cdd4ee619d82228d371c54279466fa38e15e485791d5236250449dc917323a64f648d2808b0bc601940cb869b01d20abc88f82330cde073a9dcd3b9282310548e953b980c60e140458011004e010401e803b237e452487a80f901d2447c3de91a50bd607743099399059616a48ed91dd097a4ee49cf469b8d364e323dec5e300ca065c1c2808d04664e5c3e387c30f7a20fc44f88e910c6207c3f483c3039e04fc065540f87160ebaa06c5e300ca19baa05c3c12813033ca03c7eb10b950162c6867ca807179c30754018a46147427653ff862a09229fec0e9223d4fee1838248a79b0e2c02393cca7f313841668152a7ef0b3417853ef8c2a170420c538f8bd20e341fe938ea7db16642cd8024a7c30e14159939f27b64ece9d98860a7af0e342de804707e64f3622f83aca79317049f744e389c614b2337c385279a20822bcd1d50cde4fa42bc93e10b521c0e2f5860e8af34fa438185790bd24f9216ac7790f5d0b4616882d5064115e62bc8575238e01649e485eb0bca46948ec91d3279e02143ee889f103e4eb29e4d1c72792474c02c8703279e02149eb93ed23494f5e8ee80590aee4f3c04287df107e218c9cf93d722e54fce2b887b6a793471c9e491d2a7db15e42ba87dd113e207c0e5822f27e54f2602c85a9279e02143ef87dd107e227c431881f27da46949e486a323b616dc9a891be8e07475c2d991bf07164fdc2f48702a7ef471c8eb85b3237e15dc2ba91d300b24f3c20480850fbe4f3641f88630786131c282466fa3aa4f3433753f587e618429e6d3e9279a4f942f593e0916323a4458858891b7177c1c2939f099e2184382889f11b521560cf81dc8f8b1f1442a53cda3a64f748e391d723624f349f0c1e723494f3602c8385033e17ac98f81dd03b645cc16582c323ba4e7c42d88e910a2474c1c293cf02b245249f091bf0b824f329f0cfa51f460e7421b844521ea010c09381212526007405c466fa3aa4f8433753f3846a4fac8ec53f18c42195a9f7c3f30c194fb60cf91b10e570b2c0ee466fa3aa1cac8d293e90cdd4fae310867c8cdf471c33793d5a79e474a34dc18b05e119be2f1819700b20e14042935d0fae1f7c3ee88e9107e227c4588863103e0f0c9ed81cb045e1a6c8ee86f70b12186433793d48d37178c0cb81cb045e0e1434d472ba3aa1cac9f4d1b127cf1d748e9472ba3aa17ac39593e58b7a183a9e6c38b27991a6e2f393c90b3a1a6c2c4866f0cfa4762989c4e126254f8e35187790da51cae8ea872b27c34f748e953df8ff6201a9afc20706411c0e1f983d08e034d7c428457b8e0615ec38053dd8bd20e341fe83d08e57475c8ea91c70e56474a9e6c04b27994f6e0cb85e303994f662f5931ea78b1e3c8ec472b80b24f3c04287df107e218c1c293c5234a1cac8ee939f22e617ac9ebd31f23611cae02c93cf010a1f7c41f93c5234a218c3a2872b059646c2395c5eb0e564f5c2ed91d90f1e4ada9ebc3850786131c394878f0d1247629e2c059279e02149e291dd0bc6065c1c287d70fbe) (ReplayFast.packedGroup 6 0x4f8244fc385273d22760ca931c8c871d84321489b8a864cd244cc5c126a106be0ca81ae835306540d441ad832a06b21cdc38307350e861c183a0839f065c0e741c9832e07221e1c3850785072e0cb81ca8f1b1d8c3c647898ec61e223c3c7630f0d225e3b09294877f0e141df43c5870a0f123bbc7610eed1e2e3b1878a909b1cec46a480f909a203a401c84d10051fde42687f6907722ac41d4879915622a2438c8ab10f120fe45588708feb22ac3fa47c7907e1f1a3efc83f0fbd209e44f88268f83227c3e047c3913e1f0a430c89f10c121be465886e90cf232c433486591c62192418c8e3106120b6477882c860323bc18040ff91de03fa436c8ef10d9220e47d888290d323ec434483391f620ca3f6c8c50fd9225646288d890fb235c43e47e391d21f8a216c8e708591ee647387b88c3f230c30f48839182187a2c4c8b70b11220645a858890ff22cc2c4450f9132143a435c89b0a1d21a644a850e90772274287482d912e143a257c883095d209e44084ae8fdb21fc257442d90d210b23e0c86b08590c0641d830084df20b413741fd904e07f207fc7ed01fd00263e080088f731ee400447c38f8600223e3c7c7001113d63bc85c509e9474e2ce8654a38f178c0328471078146fe02f9414a36301949ed42ad871a0ab20d5c5b5035546960329370a2e7152499b514980ee4c1a88fc38b264543d603b92c69f4b17ac990410b82ce042a355c76d0d55082e0d0820a83b7067c0ed41d9833e076221ac38f086907060ce81c0837f06740df41bb833a06ea0dec19d0379075e0cf81d687570e2c1d543b187160ec2316c76f0c590f4e1c683d2896f0e4425b41b9833a06e20c4c16503111e0e3b487829f470cdc3ba43ad87160eb21d4c38b0751214603a92ee89d717cc275483d80ea4f623bfc07925b118161c5930c8b5314cc951457980be019488b429d88aa0eb2116c315061e0b6a030c29d238e018402f822c879f1f9c427429d824e0a741ff91d2853b0e34093829d00d20f3c26f91d2845b507c88f4227844e0c1c116429d824e45cc14e805b27f9136e1fa92fe89b3143c180883d11390ebe2f992fe853b0a748e9439d80820fd404542ef80da4bfa14ec12700c215e499683ff00da07762f792fe80c3049c2bc91c7075e01840ee83d707b6474c8df93a723b61ccc9de41dda3a601841d791b1262645242d48579238e175c1c28127053a477439991db274e46fc01b81dd234a07a4346935323b2239c427839d0d2610dca0691d6851b188432941dd80c20ebc8d893132292049c2bc873323b64e9c8df80370b5201a439891c7070a3e947d1819f09b60b2442d82f105de075c0ee88e906ea0dec14685970b32162c2ca85f110a20c848ec839d040a4f8c21b86d3086a1dec26c429da36201841d787310af2138416687290d1a4f12030c3af0e6215e48e385d7070a049c8b9829d229203e48d891d30efe0f6c30291bf274e476c39991dd286646940cb80e901de447c87a8031272e1f0c44f881f00c14f369db83c08eff45cc8e991b1279a1dfa14ec3af0e620a741eb883923a50a768b9829d234a4f368e3857903d24f84a1791dc853b0ebc8d88731024e50cc14e91dc875f0ebc8e948198b8e4f321d7c579024e471c40c83db237e01041c583d7075e171ca114819824e16a49f981970af2471c2eb81e9270a22e44738819039608cc9fe529386ca4a4aa12c10702a920f6455883ca6c701ac0cf93630be2090c1229424a7e746c48e9877fa34a1d6c093806b033e15e47d28fa30d261a348eb91d926c617c4121824503ba0afc190837b0efe4fca26dc12728664774035819f0af2471c2eb838507864e7c2639173059207740eb85f127c64762030c57900c20abc26d543380d61caaa17c68d23b217b4a174821907e20829dac78f0e514c4e093803d0af201a408093b523b61ccc8ee82cd262550ae01e933aa84f10c4233542583ba4f5615f83208b53049c2bc85a90b5a4f5226dc197039608bc11a84db23b1507e0748126a15f17b485753e3845e054c0bb80db223e505423e885d0fd603429e8c55126494bbe0cf82d725dd4efe3a68502a7770b2c3a482f0a75f067c16585f503b11cae0cf872aa75b1d6c9dd46ff8be61bfa9d1c8a3110f23bc44346a58d4a14b408484b6873f0e0c1cf41cd832e07329c4c341064142be3c7872483bf01d40cf82d703bd23562e293e28fbb067c46a4127a3a6049c3ad91b086f3065c9d64127824e0e348e990af0af20de41eb83e9237e1f7426f917302b2452402583af0b1622fe9e092fe8fbb474c1bc83d727750de609391d3215e1f748a4837909be4f421bcd0af23a6049c3ee914923624e24015857903e605648b993bb06f2477445f8084a713015ca13819f234922fe3eb88bf0fbd0de603b85f327ee0b341bc82ef02aa4e2408382aa917f23a441f8851117e4eba3eec12723a642bc2bc81f323621f7426e84df23ba45cc2ea8055053a30cc9df93a2853b15e439991db053a0dfc17947dda3a646c409390af0af207cc3ee917300ee04040aa82af05920b348d291dd032e176402b81cd10362084474883f10a222fc28293af8af207cc1f8941f237e10dc1c185ad275d1f762bc8055274246943ee85ef26591f762bc81f328561f7404253bfa84a0fc48df47dd8af217643ee889f103e21649df542b805e))) (q (ReplayFast.packedGroup 6 0x17487d40cd87ae10041fa80ef00da1a5c119805d019a470c87c90fb811a00d422080cf0fd24b3c3f19349015215d413091d6a1db155c0c850e9a56a4d3a857c17711b6073a534c5e527c929861b4832092d74adc39748c58ff649ba411c5c707611fd6034938088db17bc96f43c580ba4a8a1dfc743276905ae351873b215d04be297846081f718843bc8654819b11d496f85ef23cd018e03080fb02d6033403588d9025e444488e80630116009c020803b007a446c874910f08820efc89185eb08da4e6c88c9129286616dc25e912b07424edc44f43bf80c6450c267912b0e564462097c0cd00d62364030812f077e11c498691c8877f018407d816b019a01ac46c812f0116009c020803b0bd6076c11783bf007a30ac1e2846d27361fd43ae86130a0e16f40c78227196e097c6fc47f580b608bc03091ad21e24de48a291bb011a12f406783cf073511b62f591c1236650cc9cc914b23ca478c26784bd1c890f1602d91bd21e6451c8d7808d078a4e6406791d10fd212f42db92cf07410efe8b8916f21da11c402f808d0882095623680ce825f033403588d902d603ec030812f00b6022c0138041007600f412a8471077e4eb434b91de877f46d487891172359095602d91cb237a43cc8a3838303ea110404680f9109e214c3f387b90fca29a44b580a9026a095406541f5806a4bca097c06b11b2022c020803b21f5033646280cd2232476489040cd918a17ec0b580fb00fa0184530838508e2017c99a916d185603bc877808d03ea208c3fa9397019a1fa43f5885d07820efc2bf812f0f7e00c40b15397811a017c2388135077e21743f5825b019d4cd603080fb02d629842389397273e471c43188210bc6017c0999334a74f16dc1cf5397a38e21743f5805f08e208cc067808d26a303bc8764a61918a29848d793378eb21852462c061118a4d42474c139078523160b580fb00c23e7c47480ef266e11c48e591a321e64e5c2ec808d185e04d4462533791d230ac9cb92ef00b64ea48e3939f10c604cc41093358466073a977c697235147ae04691d6a2ef023446248e9a2e211c48bb4505985e04d458243d38466072a0b5c16b11d201841e9850523b31d7430a450582d644621e9d335224601b41e9868b224d05ae474930d02d601ac46c806125de010404540098012033a1e2c437088246f402085c1075905ae0b5930d11d105ae7cf88e901f601840b5805b274e4ea499b93b301de47649cb808d046607a423880cf0fd621741e284cf23d61d2428253b3a752018407d816b00b603bc8ec808d091e475a9d4c5d90bc6472a9d3d1a307be46a28ecd0f907be43ca8ebc23323b123a603088e923ae4482474c8e900824e46035808aa3af018447480fb23663e7c8eb91750b82016c07790f7011a4dc48e48471234e47942f18233099e033ca0383c4a6e3179c3a38612a63b1d5c30a52d9899e47928bbd16d00ba45c48bb81e925b1476e69f813f1a0d473e8da81e9233d47162ba934880131fac0045143806a175c97993b70785445e01a92f30bae4f3287dd0ed22ee45c48b785d708e2017c01a93cd25e523a6474806d11ae47041f291de9f4311d423891ce9f3f01b49804a6180da235a52fc555031111ce218809a84733e747d0852c82d745dc1ef917081f7018403482e1001e009c020803b007a03ec0b5815102aa05dc157823908e643a488d910f08823e7c2bc911714c2178c8ed85e521f644649cc91290b6e4d24427868114bd43ee0e6811710364b3c1cd4f9f907a4462530c579222e4c748d285e310c6208452fc25b039d11ce238805f273e11cc42885eb03b608bc06887e90fd64b3c42e83c10aea177c8e290fb09b311049a4447380be11c487791a127260234066846d8fd21fac967885d269215d41e0423985c2003c034815101f6235c0c68238847716f430842398a0247220b5c06901f6235c170804100c24c3447440fb85c2003c0348061272205440aa82af14be03ec164911908e246ba07dc177007a00ec020802700c203ec891911d21d2446c88b92f3109e1a040f491b081f711c4236847323963e7c87991bd228e468c046838325e6065c02e884f0f721f9c07e80fb019605ac11c823b09b1297e030935100d20b84007815502a205dc9c88061008200ec9b8803d004e297c5308c2b22860b248d790f1235a45148da805f274d450e9cb805f273e43bc8d0914323524e9e04692f3021e1ee4427539f80be471c42e87eb046603429cbd1cb03d2468a9b8c06926e14e4e877844123414e460349300a6f346b422090f0a6e34c04977d2ef23960f948de535390820dca9a8c69722454cfe02e82330bb2072a1e9c5ef07a54cde8da83df235d4cd689183df22394cb634b868f23cd4c8e0c78506a63b4694989d3b323614c362b893078eae141a979c441267d4bbe1ef83d923854b662f1823311f723ec8d252c78b8e0eb2951d1c70bc608cc47d5295a56e42ba933d285112d47762f292f4a3b711c42379126a3b3033c9c881caa3af47241ef91de91f7218c41081ca91df17c40ed48e9a3920f648e048e78d2e472a471c7571131236e157815291b317dc1e948d78bd20f4a352d29b0d4923562fa93789197019c97f48c580ba4e4a461c06311b523060cf92f2916f1dbc933429d87160a7245ac053283922ce02b93ca91570e2c9d448a980ca) (q (ReplayFast.packedGroup 6 0xe2ca818213132e11140de8f9aaa0b1a4c8075503837a3bf2a80c68d1e39261e0b38169130e261401254ff84223bf2a7ec13502f953ee2fb807927b553e614d81baa9ef029c0b954f58916029c0b99459089553ce1a482b506e620dc42254f18ede189c29654ef8342067c12454ed8286052401254eb8a7a1d8c41654e9840a093aa73c38b071e1182a72c6cb0da2169aa71c53d28c24ca42ae46b18dca1ac439a54e18a7214f471854df8b2e162c36c54dd884210642f492dea8c30d54a3054dba5961572a6cd2cb0abd535e1e38416a9ab148c28e84f0a9a70604a68d2e70ab948d691a90dd07ba490a41dc7611075533e93c94a884a312a4261424d84a20c3c12654cd895221a241dc83b0eed532e116824a8383170c0e054c986be092aa63c5f503b15316259810aa96752cc47854c38cd253061ad854b0f1552fe300873885130cb40d38288a9030434a40528981764a22a5ec07503ad52ee2e481ba850b09ac14254b9837617342e48782a8c314f4a3054b7a4f2522295dc6bf2575112e212844aa96b153c3cb54b39112130a9c1c1d12705521e2a19486a9630d3c3c454898a8e5222a57c8f728d152b619886bf0ee923e625486e9098623e43c454a38162528aa55c1ff06da093aa54c54906b65222a53c60124355296334878aa94702ac01254a18a3a119aa4fc463293b171ca07483b907623d2a31c54b28c5526e2918466a93318ec21294978eee20fe41f8446a5770cc495d8774a92b20dc40454938be20762a48c071049d523e93c878aa91b074406c8248a917200c44554898cce1e2aa43c6e90f11521611185c9037d520e19b862f0eed520635682a6856f071415b547f884a120aa3ec071004951ee05a8228a8f3202c241496b8bda25aaa3bc35b24fa1e2243bc87708fd51d6339878aa8e704540b852bba5760a1a315c78b10ee120a04cc229013218ac21a5471862a0892a37c6b70ee951b6286844aa8d7151ca3154698d6e3e8aa33c6fb0f11519609c82b8a8c70d54a30c6eb0f11517e06d824ea8bb4ad48a3545b8bd607620add45102b5516643787fe907f20fc47a54578b9a06eaa2ac8f10f961ce2a29c4350a5923ce479886f089551463fd87f0a89f088ca26c2030ca5512e02481b8a89304a436f82dca88f0ba430a54458b8606eaa21c077260151062dd91aea87f170ca1ec03f03794fd62e093f4a87716fca1154398bc6072a9c4c6d90da609c49c4535ba6b60f0aa1bd361235d0f3e03883ce830b01bc0c25435827246c2a17c02d26c24f12a11c5e50e96183aa10c07303b9507e14c8122a83b04545fb53a7897a4e9aa0ad421103d0a762e78403053909560388254a82702340e4940d819604ec3df54078faa1a0445a466f8b2e19ba9fec04b281d4fce02281bca75b173c9d653e3903e0f5ca10537980924de29f0c5bf0ea64d3a9edc5cf009a44a298fc075263d0a8602485cd054206fa9ecc04707554f36398856d0a054f2e2e583b0a78b16bc8d753bf8b9e01341d853bd84160c829dbc59d0b1a1b629dac02900a602129d9c4df07e223629d6c04d281d4ea621b9348a73f0fbc14e53978532047a435c5ad0bb90a76023829c8bbb0e7c9a484a9089621bc43543798bba0de29c9c56f0a114de62e19351853206fa99ac5dd11654cb62df874b0c194c3603b9302a5e710dc977c5bb269147662f491d889b316ec26c51e58bb600a48f2462d885e18b296cc27105b94b561cf92a390ae1f7c04251eb8b82503a8f4c08526ca072a8f3c5db23cb11bc9ae51e38eba103c30a51d987f20ab28e8c5e90eba0ff430951cb8eba183a8e1c5f703b546f63dc87e1015146ee02e91eaa35f00cc1079342a35b17340df51a384e20d9416e51a18b164bfa8bac03f011545c62c581bca2df0cfc953516d816a11928a5c03f00d644aa8a3c5e50c21450e2e181bca25717ac2e1912990aa076c0df92930379449e2e781bea24b0c3c11451238b9e06f2890c06d282543e601f81b88a2b4c240d6446b8bb207ac0e5446588ca145423550af8f1e4a5247dc5e300ca08d423788fa879f091c2f892ec84ab091c47740d1a5b245d2031c06301a103360bb819080c703341e7806b01de17ac0ed822f00c6103420a83d700c242bc238805f238243dc0468441006a0952857c3cf00c617ec85748e78aba20b445143cf80c2018c1eb80cd00d6239c890840b0d2e470c02f8471265a17c42b880ef03b643e4117808d006a110406783cf269216dc9df91e8a243446c8ef511d80be46fc11b9408a2371a5c030511984e20a8a877c5f503b5239e03090ef11cd445e10385a6a223165432950ef819a01ac96d437b852e0dec17950afa15e472c20a91c8a15f0ffc20091de819b0334068c0610d2e1a543479123224a449c53487592231033603183d700c20334238805f01a2469c20a840b2352175c1e0885b10ba1f8c3f580ef234243bc9c9808d006a02a412c80ce81a3033402f806307ae01848e388631042178c11981cf08e221743f580d10266033402f806307ae01848e388631042178c119847110ba1fac067808d215e4d4287dc12b0f7d42be85780d0819b018c03080cd234610049774fa18b66023401a821301524b549a440cd80c2018c87d80cd1f42239c8d78695239a443e3ac8a68a1f7018403180cd11ce10348de83d721f603bc87950fb8466) (ReplayFast.packedGroup 6 0x403c0d5804d1f5154ae02c8385004e0234349952b201e01340258fa91eca06540f681ab102b2054408552b87ba3e82a82d5050d2640c2a82c5ef25fe0f5c1f7950501da54aaa82cfa12a0954ae3498f40aa53015c2ec9508aa4f0f5c1f5942120610c9e00286950d26414a002c213116e261c0138309063608a42958519062e549c0d281950b6a07b48d788112a520c9c2338005070a0164a1b83dd07c2401482f804b05563d741408c830142205608787b8800b54a42f2807d004e00141eb80f7284254f2002c1ed0b6a46bc40b939d102a1f941099437276a001405484432a223cec81283f328410c9ea9381ed0b6a46bc40b939d116e261c013816902ca4c141939437276a016402b8f372a563f02193d5290bca0f5ca9e83dd2a7e402419387591fd154fe28c85e50a5654fc3ae889908d215b4252553f91c63f72a9ec51906121e0c0f685b5235e205c9858213004e0c6c114904120561d5c2958519113211a47ff84450742331c35b8cc8aa5307b42da91af102a1f942f28213004e54a40548005286e0f5c996553ba0560f84826552983da16d401384432a5254ec1eb840507e650dc02c9024aa7710dc88f5529888a16d42f29511265a07b41eb83f9286e01647ff4f6f8a3214ac23483090f0654a46418cc919821afc08e8f6eaa5311147ee52a3a5464d22a93d529042601f445b8309063608a4a93950d2876179429583090a321e0c5eb86950c7601845e58469093e170430855278426261c184831b045214ac0b3851902d24c4402485c308d2549ca7c87832a76079c7de8f511fb2111425e8cc0aa772f2c31d8bd6aa4f084c7dc8fdd03ce549aa9cc16902ca54ae12380e0aa5322dc2f28309063608a40b3816904aa2154a9493110b8651143078fa505ce0f5c7988fdd1f4311147d0552984aa01f47cb80f723c63e9a4abc3170a4e1caca9c48b7930e00440098309063608a429585210622146418b8527116e255c12595292a5607b40f986891f62421c7fa85c30bd61cac2d39539a9f21aaaa95c31b0622255c12786892a5554de074824eaa6b12f41408c86aa5703a477355298636261c18482292a561a24a94552daa5a01340208ec0aa5b3b3401f8f9aaa5314ac28c8f1d1dce084c0209528aa570c6c18889570496093c4c380272a5a54ac2da86930d121a548438f1d20b617ac8ec903b00b250dc1ee907311c64062a96c31b061208a429581670a3205a4988846902d2059c98886892a5954ce7ab81591ef63f74a98c2c9271954be207939aaa5b3c7480c82132a4d54ae3448fb0aa2f059c0b281591f2e3dcc164814e92af261c184831b0452545c3448956aa4b14fca694f4f80963d3aa89c0ed1d6d3bee77b81591df5255ea7f852b0a323c747d889571dce01042349019088a2f2c0f781e12a25255e0ca8f1d004e14ac28c816503da06ac4ab8bc315f6205440b87e52a4a3db4025952988d24064a93c4451795549678e952501da3d1c04680c3021e1f0aa92cf1d0a561464233905b088614ac29085190a4e05a40b28c71164202a405e952381c24c3aa8bc98706120c6c114852b02ce14640b49311007e11a434490191e3a3b9c22282132a2d548608a8c82aa2f2f2c0f381f32a273f5484395038bd6076a4c3c309063608a49f08986a8471a34841499981da093a4c3c99906120c6c1148167062205a4a1194ff132a261c127824b033e00941c5951707163c647d690150882415c075950303da3b8a4c3d4ff02ce05a44c39513212608d47e8819f004a16640ed5513930e05a40b280e102ce05a4a8f819f004a0e2ca8954ffaa4253fc78c542393320c2418d82290a56059c188851902d211a41c58025033e092ca8e951f130e5484a118f18aa43083c1098facaa3f547c11b82331fa9547e29585210a32149c7968235261d54760b4816501c1546e7de82331e69508e7808ef31dfa08cc1088986a7c3059c0b493e09333508c184831b0452059c0b489990422084c9f08efcaa331a54787534186360c449a0550982d20594070822f23d14f860de819d0b2200924ccc309063608a49f094232a121464295846913322654a8bc0ed2a2154561a68372932b059c0b48995132e0092a88d511088610fc78455119e1e111480249998636059c188816902ca09244c39513004a266448a95111329544e0b2899b132e245ca88c0c91e6a1114779550986120c6c11493e102ce05a41c59311004a54244aa950faa161034a86d50d03c207b4762550d9f26079c760550baa1607bc0f48f92aa173ea40f08fccaa130c2418d822902d2059c1c580250b264f842958519075a119c0b48167071600942d0859b06360c4433e80ed0491508e184831b04524f840b381691e323f44a118025033a3eb410781e112a9508e184831b04524f847e88f1902d205941c5838d202a40dc01a85e300ca54247d6820f0b7607849a19423102154262c881bca8471a041e981cb278e3d129f0c52b02ce14640b4819f004a0e2c2c8846927c23c64a1181bd1f59508e1c590150b2217c410789970882415ca1190832a0607b430884131dc5540e1078958a84707bc4ac53e18a3214ac1c584692a0608444cb942327c2541e3498f14a7c31464295838b08d208444cb9423061218ec4d6878327c23c12a11c2110b220e2c1848519088a1a4c807863b135a508c3c155038b22)))) (q (q (ReplayFast.packedGroup 6 0x131c39884feaa4314ac28c816902ce446c9888463000a1724273802903e60e34aa086210ca6550ca9087d7259e54a434b9005274e1de482f5545845e5472aa1c6972099550634b953d8d1a416a88dc4e703e654f4a9a911b278a1a34a978817273a1a5ca90905aaa7f508407b553d805207cc0b481650bae01649ae942f00c247942388fb11e56542407082471f2554d60f9852b0a4214642938239285e1a3402b805320763f0412a8f36aa5f07cca17868d00ae014c8398fc92a723cfaa96cf571fa33f440ac8f7aaa53059c0b4819d262200940248f5d03ea3d5aa90c029276a021402b80551fa23dd4a9c8f2889cf139ca8cc68d1dcd511e0768ed48af7023423e911c89cf3b64002862109ce07a47628ec90be2215412a872b263e0abc75b8eef1d7a016c07b88e31da2133c44f885f0cf222543c286010af5139e00294471d9a3b6475a94230c4205a40b288e31da2175ca888eef09ce54840708eb700be5462a90d51900ca017c76282471d6d54660b38165113e0f0c75e9513898e0542273c0350b5a216c43092cf261222f49a494ff286210dc7608eeb0b92139aa88c5ed285953fe0f793c4a88f001418d8167061205a498882230d1a3b9c31085c70cae114ca11c6971da94fb61d280249f5b00142e4819d0c42059c18b852702d2415c20e80250bde169ca1686ab0e9e3eb29cdc45327e13c960f98f251f6e50bc346805700a642847ed95391e954e669cc85f10bda3f6a9ccd0a10bea3f5284dc05907853fee7fa942d1ff5425e0b380490241424e3109366a10703d420b505787160e3420e50378b8e0eb280ac45307513f460b3816509be05427d6c77906360c2427a865b1f1306c41114f6f82ce04827b4c5c708060eb622983ac9e8b15c41bf81909e43118c32b4f19881a503a756c16702d24fb24c9c49f0c21261e12580e091971de432c48b78eae22662de840f0c1910b63ab860c8353059c0b28150800b261c184831b045214ac28c80051e3206a42349015085a3b8c01f94ff1132022481b88b71e8a03ac82b844107b232d245bc0f5206e415c1ec8471196d22660028987085a3b8c44c808903b922660029093284600144c3842d1dc600fc7d681a9202a3c6445b80272656226245bc31b062207840f78fd1210617ac0ed84011196093a44cd441102e4c2c26c80f520ad10b60028309063608a44c381a9202a3c64013842d1f5a012444c908303e60fa445b89930d1a424a4c9d51d048e54a47e848b7800a0c2418d8229130e06a480a80271e3210b47d680491132420c1f481f30b5a3d1402993b50fae1f549ce906d259e1a049a388bd03ea4cfc82b8fd10d1a424c45b86070e6215b447190370786131c28148e387ee077245bc5d50bae426c81b84dd07ee236244cd015085a3eb445b889907ae0f749819036916f170c0f381bb1fa23fc42f5953f10a9226680a842d1f5a170c7b488990fae4b3c9d3909729f23fc244cc159010a41b47c48059271e40da216c1ed2882205c9ce8899210610b481b805907ba021244cc1ed2882205c9ce83e9276a02143468f4500ae424ca8e82471fa110b60f69441102e4c2c9ce932b276a13647a291d920ad06a678c8027009a010402594ff1f5a3b8c7b481ed085a06a483681591f122264841889d10221a040b38165271a05447f882af09be0b2481b91b11fa1226601381591f1205949c7903700b202141f09057271a3fc42b79447032106a678c81ed0fae4c249a181a9278a16e413e90831fe2425c3a9906d29be2262216c0411dc601347d681ed004e10b43eb9309278a420c204906c885b0f5c042805920da0fc481b4005930e0c2418d8229116e001421689930a32010401e852b08d2238c1098ead088a330408b8f609d5b01048044993800a10b476c4815811a02a2216c309063608a44c388b7000a3c8421684ab8d2a3b52216c00506120c6c1148987116e3c8475688e30426009c295851902ca121c40a8393070616cc222846913262c842b780ed198a3adc29f855b011a3e8445080a907ae1f843f281dd10a63b441d093990f7212ac434861d08ee10b240ac309063608a44c388b7000a3c8447180272a5a3b340ca804b08063aec7b7840303ba3b441c2939901da3adc0468814a733017ca894f6f8b6a069410981ab035e54340f782811d9217c476f93991dd5205640a8eba9e43238c2958519008211a47b7952d01ea010401e8f57042654445e581ef01123c848074f6f8a3214ac0208469007a00fc10984452a0e3dbc34a8f5c9edf111428c852b08d20c2418b841103ba32d47ac83db1eca17949cd82ab23c63dbaa83c11719813c8601f803d1e4217949cd4f2186120c5c155952091c73ad4020803f007a53fc3498f150bca238c78984152735238e77b8efd1e120c2418b8f21055654d2002c0052a0e00144718f0b260a5462471c005116e261c3498f150bca5504a9783dd1e12238c789552f804e1a4c78a8059010a1f5c96793092a5e3bf42da953caa5f009c0b38169262201247848ef70b664d249d395111e2654bc79055419e2a0c2418d822903ce07b47808efd1e0a21542e181bb2a7f0b9c307553da9fe4d0c77e552b80b205a40b280e1048e3c04a82c1e7064f178ca844005916e261c0138005064e541402c952b0d263d04a8e822f048e3f340f385e30396542440d83dd2612) (q (ReplayFast.packedGroup 6 0x2fbc5f28667261d257e8f180ed063606a4188824f02d2059c184882b04464c44465819d000a16f498281db2a3e257c01281b10092544c0f3805717b602145f387d5023a1a047b693351e4d544e7808fd51f8215ec796495faa3e257c4e281e71faa3f0423e8f2ca7e30dcc9999270a60b0fe430851e382d2059c184831b1056088c98880050b7a0f5c8f188c30bd218428f1c309063620ac111800507ae05a40b393110b7a478c30885e91fc20f747ee49999d5a10b24c9c24b2a39232e014802f1e1120ae0d4831b062226649f888cb2a3a06a400289931056127ca8195132a3e4c12a89c1e72a1a1854a2282eb1f714c1600289931056232c24f9305263a230c5f053f1919605942508190919700142de86570b2a099c46593f106120c5c46582a5000a264c0b481670b7a195c2cf85a12a260092a90c1ed1f2d232e4658004aa27048c0274eeb80a622cc40f939d260a230c04249938b7a114c20283a8905706a400285bd1d6a20ac32c86550b2a264a75dd33d015120ae7668ee70b7a0c6c188882b12ae3b1412582351d9253e49bc8eeb1d7612f463a826117cd4fc61848317288a4f8402482a692af0c2418b85eb0c1e51149f088550d9a012417382a690573b9c2de895710553eb676491e31db1255e76085d30bd617a4762950d1da208d403294411096072a415cec904cf1d6430741a9800a18840d4882b04cd230e81583dd201122de01680291df920ae2de93f10caa179433c849f0f3218323ecc1ed2881099e00281a92236139c78a8edf201e00a413387d91f5251042dd8817273a20aca1b93b500ae3d04a9c8fcc90570f5c1ee81dd20611f6676f85c91f5a17249f882670fb220ac02995391e8120ae2e493f1086e188432a82672236403c04287d7259e4d242db877921151f667e6849f00ae077404290310faa03b42f185858d0222cc7a042678c42079c0f68fcd1f523fb40cf85f10b924f844ab80130b4d06a600284e706360c2410682230b923eb445b95211e2a419c014816902ce4c4480788e32062016413385d31d5a17c40248fcd1eca079c0ac80851f0a1f540d49347098e426a133c8e3206201641c180290c42099c84787d903ce3f347f6825503b6215498f8f41045e0abc7c2808d113e216c42e87eb0cf2032c3c2812b118616143df47d98bbe01640b38165010a1f549a3889f2136544c7c2426791c640c4a9787d904ce0dc43c7856d0f691f660f38fcd0e563fb2133c059005202149f587d9045e20ac133552f8e923fb2a94c5e50cf1548600283090636088ca9085e5000a188433c85e5000a0c2418d82230b9218843cc89930ca554862f285c90c420594306849f0ca619e43cd95198f3a06429e6c73f0c1d4d6e3838678916f139c0028edf116e3b6297dc15105b922de2f288b69f5b05a40b3931107ae07747d68edf0bca18343ab8ed89f5b0f5c7d683dd206240ac80ac5e508593eb61eb900f0bca18343ab900889cf001418d8167061205a42738fad202a4bec988822322354bee1eb81dd25f60fa41f193c6a5f73b441ed8ecca02b3eb427383d7202a3b541ef953f1da140562738fad07ae0fac1f1953f20493ed67da83e907d640127daced507ca3b327d6cfad09ce54641f5953c9f5b139c1eb80052a320fa43468d2f20313c967ff8d2f8b8e405227fc31b062205a40b280e125f60ab2273c16702d2139c0f984ff1e4a4c447da80291f5a34bc82085d700b202143ea939d268e22f484d935b098e1a3480c85ad279a181a697cfad09fe4d6c1c6848706361484188816902ca0fdc37f92ff0f2e17dc12580e12a3e15bc6948d2f1a562cdc3b1866706b647529adc68d20e543d602980551e7e43d479450418d1a40ea7d6c4ff02d2059c792931126b64f1c2738fb5005200142e481f31f5a238c82085d30be23f0402b9509010a501c79b50418b5a1884014867d285a411c2ea95210fae4e7496788bd2692181c21b87330ca61de4820552180524ed40428f3700ae091c7e04fad9e4a4d6c0b48167262217ec81581dd1f5a3fa29e3d00911c63ffa9adc0050c42139c27f8f251f6a00a40b48167262217240f985d700b202143eb87d50fb24e743f19347105622f484d84c726b64024a9085ab203a05a40b2856d0e9a1de432a86530f6e083421b8371102a099c9e38f34aa43175c0b381650c0e1cc48579021113e05447bd535b89ce13fc7928fb503e600a42eb8059010a1f549a3909b098e4e7445e87d7259e0ecc0b48167262217ec2d693490c0e10dc9e6841d0ae612927dac16902ce4c440f980050c5e3c4c784802f0d1a3c744718fb51e16175c02c935a9f6b00bc24388e31f6a3c2a792c4ff090e139c0f980050c5e0c6c18482230d1a3c947898efd1e3a00b44718f0b0bae016404287d5268e426c7da939b9e12446e2e3939a9f6b01642eb8eaf03e64d7404285410fae54ac9678ef308ee21aa792c68d06120c6c11184ff09ce07cc0028029223654d42eb8059285e02147d38fb10faa4e749a388bd2136131ca9084031f3616b4303873109ea42bc7da87331e4954860b3816502a214147b9511b83e614ac29085190a4e446c4718fb1285e014c076930ea23754bc7d344ff89fe1a5c78744ff89ce07cc2fd816702d200a488d93112a42106c34b904d204a40142eb80590b5a15c404287d5273a4d1c45e909b270a) (ReplayFast.packedGroup 6 0x405481d439b8352001427383d1013e16f40b3816907363c2c24d81e703da3c0477e8f0510af4c4484e44d988de3c7224dc05902ce05a424d8efd2622232c78480850fae4b3c9a4868f0aea3c749ae84712a563bca24dc059000a16f418d8309034a00b411180850fae1f54967934725de3c243478f1d0c42505c32a8a5b1e02471c2f195091de50e6e0d488d3073607b4184831b034a088c0b3816912aa2f2c4ac8bc927da4d121cdc8d30352139c1e8809f000a14ac18d81670612148428c852702d20e6c111823909365434a90819f107a1cac7b984f71f6e133c4d18cc32a2e00947a793448937016401485bd23ca02147d887d50c42505c9a38655268a296c8e8439b91a606a427383d1013e14ac0b3851902d24c44231839b02d2059c0ce849b179625cc0128049036250747ac449b83ce13647e0439b8a5606a428c816902ce4c4423188d30052139c1e8809f00b2215c42d885d10c64b3c3f1887d0fbe205404281e7093611bc7a8839b022e425c7934f51a0323eb479a4f2782223d4412a8f26893705a40b3819d02ca126c65f8b8b14f214fc012855d0362534c4518d8905ea1feca3948578a5606a428c816902ce4c4423188d309ce0f4404f885700093eb612a8fbc90af01640b48167262200a47d6885725e23f6c8d283c1238a3ef27edc46f08e2443c295831b0a420c4428c852702d20594125952290af4de402c88570fbe02140f392f102ce05947a881591eea3f249fc81511fb6131c2ef909aa5e305a40b393110b7a42762f58fa50c1e1d7420c4fad80b200a484e81e71f724bc442987e5102a3cc412a8faca5e305a40b393111fba05949a485752136425c2638f5302a205647bb509d82d2059c9888fdd033a02145e589730fae0094967804903620e6c7a9811d17ed234e01481a9000a139c1e8809f0b7a14ac0b3851902d2083410788d30fae1f54967934725e24c44231941702d2059c988868f203204447fa93a729f24272978c52b0a42146429382391f2e01648e8883d0e563dcc44f8fb6a3a30164a868f93238e178ca848f2a94b70e2c2f28167062e149c0b4819f26ce00941d292f10c19234e0d484e707a2027c469805900ae01547e08f7d107a3f82469c02904c2021226ccfe1107a4de47be81591eb104467d88ff526f23db204fc52b02ce14640b481651e2a3b7c829903100520f841c2805909b2234c1078fa9033a4c44231841b201e296c52e809f004a01247b281110fae02140f381591f9a4c147f64111a59e1efc088839a91a73c5476f9053206213641f0852b02ce14640b488d31f5206749888463083632d452e8025009206c47b281151b05234e26c805907c200a40b4816503da47940429437210e1f5c2ba87e3102a3d04a8480e1048e3f3226cc05907c200a40b381690882403c9888fa903da50dc2ba848d26b90f4627383d111a63b7c26c816902ce0e340cf802500963d940ac8f852766419a26cc4e70352234c8298edf1e2a05a40b3838d07a2067c0128027201e13647d480491eca1f643ee8fec8fb305647c244d987ce13643ec48d387a206a400288d30b7a0e3431093670bee14ac28c83170a4e50449fa8a690e16118c35586c70ca5235e0cf936491a700142de83d10352148429388d32a5e1f748e8872b09e2537446b5535a0120f9c826552f83523f947d6c68f1fe913fe111865887a313fc1e885e91f5a0ff476c551d8d1e3b9a9b2c5bd062e149c3108a690b4e1d4c3a386aa89ff00141e885bd09fe079c7dc91d11f9113fe1e885e909fe3eb41fe8f12a65702149b2837889ff0f4499584fea8833f141f38fbca66b416c1f390189f5b08ec00244ff83520f442f480050b7a0e34295831b0612146418b852709fe118c7d686210cae194c111819d0b4e29a4978c6c70e7e1aaa7d6c0291f5a015c04287d50d020de49ee90729f5b3eb40b48167071a0674012804923c73d440ac8f75271e3f227d6c0291f5a3f147de8f932882136696284d89f5b00a402b80850fae1f54984868106f23ec4a20901890573f147de8f930882083c65a44ff91a60f461d981a909ce059c0b48f151dbe414c7e6802903ce015c347908707a2403c9888fa901ee549ca1b85752a110f4602b81e7005211041f380850fae1f549678681269215d445981cb2a8a3d020d4c4e7035220ac78a90871dbe00a47d692f123c63f340f3805706f2206c40f9309273a02141eb84ff1e820f44756804b0092403c3ec8fa8a3c70e340b38169033e17dc012804b0092403c7d481ed2882205c9ce91e307a30f449da52f19f5a139c4158edf1e2a06a4843831b02ce0c241888169266a13fc1278f41046e5474978931104463ea41078bc2a5e3139c4158edf1f5a0c6c0d48311266a13fc127951d1e2a3d048438f65201e54bc9788fccaa5f0e0c04680530052065c1bc881b20ce1efc8a480f91f0954760f391c31f994cd61fb90669f5b139c4158fad20614c16a988f849f5b139c4158edf0352421c78a8fad201e0f742bd91e381da3d027d6c0050b8e114c8338403075120ae4158fac92bf103c98e482b86120c6c4158223000a16f40d4831101da093c8f1895f081e3e94308951f0bd22f84775c1e72a25257e8f180ed063606a4188824f02d2059c184882b04464c44465852b0a421464293895f0ba617ac2f485e72a3e544c3cb81e71dd6))) (q (ReplayFast.packedGroup 6 0xc6c0b3830902d2403c2208857071a009401f803d04463ea47b2820f2a0d215e7a0882b201e059c0b4903107b211c453c88d31c7d139e2f8862109cd205e0d484d90be20014310852b0a32027c0cf882b08c61a5c78a84e78b7a261a26cc81709b2416c346905289b3027c0d4831b0622136401f8ead09cd136604f81a9102e215c2958519033e20ac231800506360c24111899509b217dc04492fe89b314ac28c846309b232fc5e689a308823bf40f78f149347403c0f78f9a89b313644d18441011232d41ec83e52061268e7ff846f203126560b38169004a16442cf865690af08344ca88570801265601f93e090af067c415832710ae0f944c9cf15041e3ea242bc19f0a42149c42b81f50bee264c1078f970fba1cac96f92ff07fe13c24c9c6971e29261608e81ac90af059c0b483b310ae3bf478a84d903de25d461588d38112009242bc20f0d1e3ec240bc09f03520c6c18885eb09cf54dc0ed44019e1e0f461078060864f234c78441a987a206a20fac52b0a4214642938f0b041e08e20d4c3090636139c11181a9013e0014188824913260c9ca8f84012a16136c107857929fe205c985885703ea546a42bc041073515e67a082331f99136e7c982331e55100631093d2864f264c188831b049215e418484e70446027c193859b130a083c0538f9d137e136c9a243278352264c188831b049215e418484e70446027c29581670a3205a4415846308020c9c1eb802510ae542c5e1820f1f360f947d448578a56148428c852710ae4c0c4d1482b82ce05a41c58041004910060d4899306220c6c12485790612139c111809f0a56059c29085190a4e05a42318327004a2654a85882b0802268e4d18fc09057542c29585210a32149c981882b1347078411c499581122f824c9c311063609242bc84e70352027c7858f011de63bf40f08233071a059c0b4885712ba009242bc52b0a320104231808917ca2f842448be28af3139c0d4831b06220f4412485791e023bcc77e81e108e208cc5f2457986220c6c1e882490a56215c18484e7044606a404f80050a32264c4e08463134611044ca8579041e022465a45799f2615e479585e308e20234119940a932b059c0b48025132a296c53b49c186220c6c124899302ce05a40208ead004a16844e0867d2a3d296e10784711e5527064dd950f12b9264e1ec89a30082264a4d1cf9b1e6a3ef41078471046631ca4c9c3d72939256618d83111325234e1078f9a90af167c184831b09ce088c00285910a5614641c58f2089cf06a404f80050a560c6c0b383110a3205a40ce9311007e118c7568025064e0f4412484e710ae4faca8f48579382271422084711e69139e7808ef308e208cc4e243d181d2027a193c38d013e3c2c7ff844101d20e347e0831b0622092479b8233138106a604f816702d206a4812838d064e067401f8024864f3f14787809f06360c24188822300c2083c0f080e904923cec1198bc283533f1404f816702d206a419381e903c2414c0308fe5033a4c4401f9379265e00948028f5d20be12f44e3823301d23cea193cf0f013e0c9c002439b82ce05a44aa895900490c9e2f1806502d205940708f3b011a0f4c8eb881b08fa4c2482d86210cfa17947569053007e4f1403041a986360c440748248813f0c6c188816902ca06a419388d303520e6c76a83d11e1e139c04f831b0612268c1118061041e409442b85210a4e3f9441e872b09ee3e0483184cf17a1268e0d484e707a2027c1cd8ed5204a268c42b85eb064e416c2ed8059000a16f40b381692622401442a83dd010a1f549a3909b098e296c75a904d0e8a183a75ac16706220c5c0b292fa94b720f43958f81113e418a42bc1ed00c23f949bc883d1eba05647c0432783520e6c76a800509ce0f4404f85bd02ce05a419381e703da3f1403088571fc90c9e52d80050c42139c0d483d1013e179433e839b1daa409402c89a306360c4475a8249064e3f1275ac0050c42139c0d483d1013e179433e824701ed296e0d483d107363b54273809f000a0f5c24d953a90fb079c2f1935c892b3ffc02c846f08e2406479a86210bca19f412395051f790e6e1cd887d1346123424a44d989b23c2a4d1c16702d222dc98888ca892b21f41e884951e160f840d484e7013e268c2ed8f1d2a5603da4d1d35d03ce07b47808efd1e0a4de441e8efa892b139c0d483d1013e0e6c2208495086e00142de868f203218842f289878cf2194c3cc8a68892b21f401481a9073610dc27383d1013e001418d8167061205a49888223282e1a3c24a8fb1207607b402c935d0aea50da43ec39b086e139c0d483d1013e001418d8167061205a475a84411d9a4c4411194172a390e6e00284e703520f4404f852b02ce14640b4839b10fa3b0498884632a3a17940ce85bd130e188433c8653062e149c2488779285a1e6c3558a7f0b4d261e768816902ce4c4476683d91c7e10643ab8a6890fb0e6c75a83d11da2139c0d4809f000a0c6c18485210a4e0694107822310fa5434764819f0bd620f43958ebd09ee3bbc26789a326ca333c2378ee690fb0e6c184831b034a088c75a820f07a23b4443e8ee708de2f32469c98701ed21f6184831b034a088c00284e703520f4404f85bd0bca505c9a2861108123b6224dc5bd20290e6e00284e703520f4404f85bd07360f5c1f0953b0d1e) (q (ReplayFast.packedGroup 6 0x1f414c8ff102ca03dc11c832703ea3cdc40b8bc2864f0f8c1ee90671ed2403a11cc2990f7a22dc193852b0a4201f407b936b013e014428c8527010a1f549a38bcd17c63ee45f2823897c72f0c5f084a3093e0ccc5f594f517c53ee604f8051116e02143eb93090cd6096444e908697cb3cac8df8fb0979b2f3412c8be4932711f49ae432780fa1ef407b8ff126d6446c32e829913262f0c19981f5064e098c1ee8bdf17c2063c24f8beb17c653d45f24993890e4dac0b2825d04b22bec5e38357031e2f4c0b28afb0a7e1484293855f11424a0493c933902fe53045e28129026a2f645e8872109ed1ef604f807d00e603dc04f80790f7a0c44039831b0492014400582991fe226549cb89931f9a3e4c7808fb91f794e5e1f790369327027c0288993210e3ec478e90191f730fa4a174993916e4dac04f805106f2207c9ce80851f7208f45e1832707d2264a988cfcd0d1a3f5296ec3ef13813ee67a083e91e693bae03980f682773cec7c08f0f1f8a1f64014808d046604ea3ecc085276a0eb23dec09f00163fc42e481bd037e0c44039831b00f2092403b807d0532148418b81650f7a1f64a8f8afd01ee152477592dd17da191c7dc83cb0be62fa4171879717ba3e445f752dd890e0a6419b91db0ae62faa8edd2dd0eed3ee614c84870766006400d8ff1062e149c2d386530d9615cc35584a517d61b7c2af83c911422fa44468be709521342775c65109422fb45f5833724e24b243bb49c188a618123ecc311013e01cc18d8079049226547f847bd9fe2027c1888073063601e412482990f7a2654a8f47bd8622027c039831b00f209245f242999fe207660ec87bd1dd61724798809f00163a4c0df8299138201d40f987d91ec93bae0f981ed1f511ef60ec87bd080e3b7c79881ef1d813a4e0f98fec83b33a4c0ec85e70b7a183c3a28fe89d2707642f38fdc83b307643de91db1e62101c04f807500ee01bc7dc8e9301063baa0ecd1db1e621ef420381d90bd63ee47a281d9062217ac29085e50f2e4c448ed85bd1e62027c00581bf0f7a101c7dc829b0bd2450c30a837f0f6a1ebc2d493bf0ae61062988d1db1e621ef420385eb0eb23ee20eccfdd0b7a476c798809f001606fc00d87bd080e067418d8311062e149c16e93e51f7201c40ec824f0c42169c36486aa9f73079c7dc4f31808a3cc28edc7bd2a1a17ac8ed8fdd1d91476e3de950d2a4217ac7eec5bd04cd1cae18d8311275e52443954f8f8e420b8a7bbc7c527cd3cc62e4821f03791ef63de806903511ef63de803d1edd3ab604381a88f7b3e3c2de8ead2622476c07a84150116019c035806d01de4d547a98fe51e623ee47f08f051fba0f643de8f76a3b73ab47f44f8f9f1e3ab47f64f8f9d5a3e3c0f48fb89f1f01ac0d44f4d81c6027a75ad1db16753ab618d83111d5a06a4005806700d601b403482491eea3ca47be81e903c208cc7c28f731d264de49978f8b1d6a3d347c7847d1ef64d9625e8d3ca6c31d1ca01532385e61de41554ead9d5a4c46005803b013d4c2e0b381690b3e16840124ead9d5a03d4094852106220c5c29381a900ce01ac036950b0b7a4c2c20a875d26e20b8c27b932305e14c2e09485210a4e13bc7e481e100c506a607a80ef03513ab607a85c9037e3ab40de52fb8bda19f275ac40d29393ab610f809f05323ab404393369d5b027c036806b00ce0c4418d82491d5a3ad2978c059005e02149ae87d70faa11ec23b92cf268e177484d413b82761f528f2c0f3013d41b60b38169033e01e401243bf85960efa7f8cff120da3d160b28f44a3af16ec01c91d1a6c24d0a0e4c0750592075a09dc1970fce1a040e581c9019615f409d87b8a387036404f510f8a96060284ec3e12a4d417e02493e0a02b01c40704fdba0b60de47e24fb7866e1dda7c8c13f0df63e427d6d28306e53e5e1f490089ea330ac5f080c916093d3e7a083df1e6d3c9e77d847508e240ea790c07923853bee29585210a32149c79d930f08de3cda771c47117c93ab67568fc103d240c275acf4103d23cb2756ceb520a611c47564eb583d21a5c7e24ead8af23d9452dc1171a7927060f381f31f9926fe40188f70eed22662a5946324f64ce2255c3e123c9101e2038eb7113203b42558ee29133270404f84071d6e01cc0388ec500de0c6c1888a5b1dce092c11a868f137e3b542f3873f11323b6252dc9c1013e101c52d8eb69d27006400d85e526c9296e2f28a5a94ef16f48a34a5b8c42036433e49c1880e3adc76f8697288d26fe75e8ec51da2148418883170a4e3bbc17184f7099e0acc68549a38c1a17a42908527079a1cfc3ab84f0932b17bc9f549878c0a20ae2298228902f2bec0648bcc89cf10ec43444d9817603da203ced9017603dc0b2856f03220dfc76444018e1a13b21d6c167005622dc9cb8ef68737171c02084070759027e0d480f5013d06a604f80050a5614640d4819f1056118c26c88170736139c829439b813e06a40cf882b102e401426c85f1000a059c290852702d221541cd85c9007e06fc012838d204a3f94395931f265e0a6417390631f0213dc82f8f5d099e1ccc25e8e928737205c0d4809f033e20ac802852b0a32118c18d83090446100403081ef07362f2c04488d397920e545e7485787be0f947ff48178d2e00140d4852b0a32027c0cf882b08c613642738255102e) (ReplayFast.packedGroup 6 0x2143eb92cf2612204c1cf47e38eca403c01782991fe205a481880590fc63ea410f8045017210dc22c808520a61f5c967934901ca15d47a0882388e24d723f1c0590eca403c3de80431eca16ec02c802f05323fc40b280850fae1f547f692cf26124d1c9d381ad2116419c13e85c50eaa1b64351908f113e4c123dec765201e16ec017829902d202148eb87d7041a4b3c9d480b88ecb3fc42eec5c7008e1f8a26dc13d00fa3fc40b485dd0d2e136c013802f005a205c3b280b911b6087c09344db8d2e177409e8ff109b622d43de8963116a0e341d9906d008e4f1c80247bd827a177426d838d104641b402380430f79236e2e3939e916b3fc414c800b00a201e403988b5272e02147de94071e69136e34b85dd027a0a647f8831b062205a446d88e3001601440398249116a11644ca80b9041a087c04291d709b623a245ac8b51f89238e46d86970bba04f47f888e312c726147e2805712c5261618d8311132a039c12449638bb2258a45acf3b282a22d24b1c2991fe20c6c18889952a120922471c8db10471a5c09e829911c6547c4118053010a23a63ea868108d64c42471c0bb1045236e09e85dd071a41b402180790d2e236c7ae868d1eda238c7b048db8532177409e85ad0d2e236c3eb92cf26120e7c03c838d20da01142d6881291b717dc03c808500a6236ca9c88238d1a208a46dc05321ea3cea411c52b0a421464293930f01ce416a409c9852a2d1ef60b295328ecb3cc47cd45dd827a1ef42ee8027005e00b434b8ff102d2205c05c821f1045177634b876505323fc44098059010a1f5c96785dd086e0c9c40b45dd8532016404287d726124b3c7f8809d02d202e4106821f113a1774411c8231f35204e14c8ff102d2409422c80e701723cdc106821f00a63e740428813113921ae02980e51e6d1f8e22f83b08ecb3fc431080b1016601140218047013a0a640b287650fae021402c805700aa3f047be95311fc11d9614c8ff126121d947ab8f9b0b5e06b432b82810b8a40723b2d309259e0a642d6839f0bba3d644c28f9c8bbb16b41c1829900b2175c042935d0faa4d1c1e185dd0eca1d9c7588195115d1ef609e87e32082027414c8ff102d201642eb935d010a1f5c3ea92cf26124d1c1e1868d1d6621ac2ee90190f7a117c44e88bd841a02e22eec5410b5a1a5c2ee934890d73acc2a0809d008e011480c8fb10b5a4bbc34b85dd884a177240bc45908be40123f1cff1004e00bc016868d0f7b05a480c87bd1f611f660b48f351e561ef622f83bf843e02e21d6c0570016009ca84413d813e04f403883ad26220a6404f813d00e20eb47f887bd102e0efc3ec80292a011f6604f8051053202143ea868108d608d48398f451fe90efe04f80511e2a3f34843802926550eb609e80ed1fe2188404f813d00de01c43de8299077e470c1d690311f9a3e1445492fb211d0eb63de813d077e027c028800b05321f6440f939d075a02123ecc2990f7a04f41df91c31fe2188404f806f00e24bec3ec8fc11efa4e9482347d9813e04f4037807105321a5c7e28f811152418a1dfd09d20a60f8c81243ad80520eb478241f591d246c209ec7bd027a07d41df9030847308e423dc3170a4e1de435543bf9e6e0a647858ff1077e4ed43ea8681267e3f043eb87e3005202342e4809f0032002c00d83170a4e1f6482043bf87d640941eb83e913823ffa0facff1027a17243de809f00a2002c14c81f507c6175c46d847b005202149ae87d70faa4e743f19347117a21ac1df868d1e8d0efe03a8f290cba1a5c1df486b813e01d47f885c90032002c00d83170a4e0234238847d077e3e2c3ecc6210be24d9c33c81bf037a083405484370ca653943c786aa877f175c02883c3098e070c7f8889f27321f641df886b20e650b483e43bfa0b6418c1df8fe490d7070c9cc800b1fe23da480c942d20411f660e193991fe21724005801b05320c5c29385ad270a1cc47fd81bf05361f64355909321411f66857872a88f7175c1f182991fe23abc77987d90fae1f54967934707820f0c23b847b08e23c4c7878f69119621ac78447d98fb23c1246dc3e3013e002c14c8ff111b6232c0148ef31e020f147878f691e25236e03e809f00f6175c1f180510532059404287d50d024d1c1e184c712c6236c7964be39e962f362f6823892c70f8c04f8051053202143ea9347273a22f434087d7259e0c4418d8249001646fc4b148db91b646c24b1c5d705320f8c9ae84711fe24cfca898fc50c4219f49cc94311fb23f243bc8f690ca63ef421b83278b5a4d220fac09f00a2002c14c8ff11e2a3d040148327010a1f5434081f51f0a01d47e685e3116507d67a08f15013e1ef403e812903ea01ea11cc6210f1e19ea0facff100160c9c2bd90870be201447f88029053202143ea9347113e50b4847413d8f7a027c02882991fe20c6c188816526d622dc40b80850fae1f54984934703ea0e1411c822f04920744127807512c63ea478a8f411f0a0654a1b820f011a1efc2ba8afb027a0f0a4b1c385013e014414c88b7010a1f543f3934726d6175c1e18bcd1e563bf47b9808d019604f409f89630f712f3604f80510b5e0a642eb8ff1285e1a5c7578ef325e24e6c78741f5a06207d444e8f9c902f027c005881707c60c9e19383e120a5205e1eb903107d60fa4792902484734dac3de809f0016))))) (q (q (q (ReplayFast.packedGroup 6 0xa6404f8051010a1f5c3ea87e70d020e0c18d83111e6e15fc046903b049e0de411b8fc1019601d44ad90fb1ef9014e14c8ff102d2116407380b91e6e087c02980b71f39044600083bf204a04441df80011fe2015409d84db1e623e742f5819f004e16f414c86210aea3ffc1c5845f0b4e0eb4329457590d602da26dc13b1fe23cc41df80011f82015c09d8ff100aa0a647ce802d010a1f543408379207618842f280e5268102de01680850fae4b3c0b491d7016e4bba1dfc13b01ca0e34013906d077e015c0298f2c877f0c441c6802720da0c6c124816902ce136c012819d261604ec02a8ff127ae17a414c867d077d136e09d80551fe24f5c1c6802720da0a6418d831100a201cc12484951e620efa24ac5e927d50efe1df868f200a3f6c0179414877f05a47d89019005a475c042820d0fae02e496792f2827701f404f8eeb0532009c000809f02760efc028801900363fc402a85bd00fa3c2c01480850faa1a0407b80711f820de481d86210bca125209dc05100364094836807700e604ec7f243bf813e01f41df8eeb013e000402a8ff10e0e04421dfd3450002009c02a8ff107e615fc088c68f2075000602a8111005200ac00088b71dee4de478240019fe201540138111024e00b401780010b7a0a641df80611f360e2c22f80e50fb20f14238911d1f263ec40cf85eb0c42125633c865308f6169a1dfcf311fe1049e016802f02d208e44658f9b08b20efa088c059004e015414c8ff102d2044409384950472116407380b9041a087c04287d5268e2f948eb8f35237e406224ac127022201641d9802705323fc479880e5010a1f549a38be5092a3bec79391bf20b5125602c8299010a1f5c9678ff102d24d7426d85db041a02e421b845f25de4062093c1111fe201542de8621024e194c05a8654824f01542f28ff10c42044402c80270b7a01f414c831b062205a41d686c7010a1f5c967867d01ca09249b3872b0172255c21b8459092a4bbc9a48f2b024e15d4411449587160a647f885bd0c42179436383b3200a12544ba472b9fe20444106821f0ca203cc1c583b300aa01f43958f2b024e11c45318a790832125c2b88a968e57016414c80850fae4c241d98ff12686475c2ba9005092a4d72363c01b26e50eb62f283ac88f71e3c23d41119fe2015401381110aff027c00c85bd0bca006c31085a7062e149c534857f0d561b2436381bf26d619522bfc0190b7a179400d862126b6169a0fac08d281904460fa8059053202143ea86810fae027c1c280550a56148428c85270e561d9403a87bd0aea15fc2ed8f1d261e3e2ca1b808d0f7e03e408847bd8a56148428c852726ba1ef4987847120b6103c83947bd88de11f479d840f1e7d1cae02c80850faa1a0404f80710e561ef423783791f8a103c7e447bd80b202143ea9347013e01c43de83c300de1a047ea94351f151ef62ed85e31fa907d602c8299010a1f54340809f00aa01f47f887070f7a03dc038806f1fb6479c9a3868100b23f547c585e303e91ef67f88055013e1c1c02c8299010a1f5434085bd01da1d942f586108ecb0ecca89951f28711cae43e935d0bb63f52383c019003616f431085e50b4e183433c83170a4e1c1c99686aa880b4d2496293428473101481b40b7886e22f2013c00b00aa0c6c18880270bd602dc11c824f03b5136e3eb87d526124d1c1e085750bb64d0c7d84239801604f6072809e816f015401385eb0016027c0098ff10b7a188405b9366804f08e409e800b013e00440098ff100aa16f414c84db0016027c0238fbd1f820f740138fd512b2176c4c98f2c847304f4005809f008e015414c8ff10386015c11c88c30e562564a8f87650faa1a041bc81cb0bc640ea3b2c02701091cae005809f0022004c2de84da847304f4005809f0022004c7f880550b7a0a640d6895f0472136e31085e50b4e02de05b83ada85a11ea11cc1c3004e002c4ac82391e6e3cec47d8f468473015c0e180850faa1a049a383791fb6471c81d41ad87ae4c7209ec00b013e01547f883ad035a4f742f48043008e002c09e80472a6a015c022802705323fc404287d70faa4b3c340837904724d247d39073086e475c10694168473011414c8ff10aea16ec0e58fb1045e004400985bd0c42169c11c80b78ca602dc32a413d827a3d5a1d6c055075a136c7f48527001617a40098ff10a4220f446b872b09e24b6a2c2c00b2605136e00593dc875b0154005809f0086478a0d6c5e907f208ea09ecfd12011015603e8ff1027a01541eb8819035a0f8c1f583e91f6a3e5c40b8fff075a002c021952c875b0e3414c8ff102d241b405c8fbd01ce083410f85d91e6a3e6c459802d109622720d6c055027a3fc41eb8819201e0f9c079905280ab04f414c84db0eca403c01780551f9a06b481887bd0bc6015c04283ad0b0a1f523dec4db00aa3f3402b813d1fe21ef47988fa8835b136c02a8fcd00ae04f43b2900f005e0a647f88169035a002c03987bd1e8202147d487d70faa087c967868101720f4c409c437238906b61c684db027a059c0b481ad1f521f8e0ce8045004906b609e805509b63f3414c80570eca403c01780850fae4c2496785bb0f7a0e7c0d6804302323d9202ac4db027a05943f1838d20da204c7f680552609204e26d813d0eca403c3f1838d20da01147d485bb00863d9403c802f0532) (q (ReplayFast.packedGroup 6 0x3c4e1a68fad09b53c3e94181809e1718841124f09867e0c5414782229183077c460807108b13c162c59404879f0f3c460807503113c0609c815e9dfb0e8c4e04efb862a0c1c18d8eb69def0c5418382a481bb03740124ef3883e114c20e4de79bce04d45b44eef84ea1aaa775cf77102526a615282a7009206f24d3c9a71352169a662c63d19893b9e38693d09dc709cc0124edf867e4a4495482750b4d3b4635682aa92c71c7c4b14ecd84963abc1274ec5885e10c41054ec186da1dac38f87191d6d3af602384209d6f4aa488b83209d670d341a48b689d6301148a14ead86963ab2757c07110a93ab61a48d0c9a0709d41904be586424aa410185a693330cfc4cc4be380ea230253bcfad2671297e00e81549383108420b806d25bd26f603581d6937707fc19f8001252e088a04bc0970415268e0d88226933308944cac28b0641264e2aa836f0f2d261636188d110fd25d633b85a692c71c642d3495f840618b24adc349253d25663e8837292af0d340c048e98cea18b2471c367064104fe09f854502fd236e291846091b318ec3bb48d783fe49d2465c5a7117a074c16d422b862a08aa359c6b3116122f638587130b4d22de13482a6916b1d8c8ea48b3866653d2454c359294904ee2d5813a913f122c22548838a8a53f243ec54b28ed21ae197947286f71d3c1bd43d380ba0f4a3b3c7671105209e1c488268fdb0e243f644af871212ba137c19b04dd187e3b3861e83fb06640fe47bb83321eea3e0c3870f81215e19994f68dff152c37f457f86aa15fa425c33702e5208e01c92ee902f0194a1c4813806e4e9a3f3c1e9267d1f8e1c6906c8fb3013489147bd80f223623aec35b250249e43ae4765a9524ca4938475d8a961bfc0bf86df025213c23a2c4970abd1cae1b9882529ed1c1e197855d259651ca37fc35b0f11184e19b87fb250a05c4a408fa28bab045c2c2c33702e115fe2a194668af314f42ae45758a721572282d33102fd136e2a2813502fd126e29f87630abe4754450865d25024dfc05d8180892b15749948788812b092c127809528f9120619f9471054911ee195946e8097012ca4e446b899220b222cc36f14bd101e227845b0a590af62e2909285770af417e82ba880b1524240817c87f3015c23543c580960ec21dfc5f510a90eb62f387450c250e6e0b381690fc508e631081f58bde19e20d6c56d0f5904ee2ea87330c0d049e00592fe8197114c329405380de0382000c0cb0002014c76c40cb8196019c7a640cb80a6032c0d4806d024e0e4c07a8110824f0c4418d8ff100a606a4035824900da0a648158f3f20123f241cd82331dc64132088d02b20120f6482640cb80a60a640d4831b0a420c44293816500da021c0358069049213bc5f085051eea08cc79440558b760442029c05500a601b40d440b7816a194a02ac00100a601541fe8edf07ee508a02ac001080e03940008ff100a6015476f80cb1daa4e3c75e838d06360c4418b8eb709363b9c1278475046e4c0c37f80791dde0b8c05b8ec480ab00042038ff1103201540798fb480ab000420380531fe2015476f80e50b0a3adc20380f31daa0e3418d831120da3b14124823314ee3b9c23a8d2880ab000420380f32845014e0008055080e03cc02a80012846014a02ac1a901ea014c02a82991fe20c6c188816500d6019c124813b204a3cdc7a8812710ad04ee14c805301ea0c44035831b00ce0924290852b00d23fc428c852702763cec7968f2907be23ec4548be3261d04ee14c805500a603d4188806b0636019c12481651ea23fc41ed83df200a049e2e3935480a7014c0008edf01ea014c81880011dbe0a6418d831120a606a40358067024e3d3c12485791dc501567568054824f01ac0338fcd078a3d02088c039080901560298001080e015400080cb81e6101a02acff10bba106a029c00100aa1054204840f1fe20a6406580530c4217949a08001082a039420340cb8002015420a8ff10b7a3b242f591ca80ab3fc42de80550bd610b202acff109363fc414c831b0a420c4418b85270496032c00580510222019c034951f047618542f3875d0f2e0b6c27b80548223000414c8ff102d2101c7738ec510320de476680531036116498480b9041a087c76080390b764d0a065c29900023fc404f8819019600ec4af805281973fc42de899880ab059457e8bef17d23e445ee40539da23b547738ecd1d8a0f6447d402780e203da000cff1004e000402980550196230c11c953a819700040d6805480a701540008053013e01dc7f885bd0bd20f5c4d1405381ca3fc41c6802720da015418d83110492125400083d700aa4c341c6802720da547c188831b049200041eb8ff110320c5c07994412a6a4cd437f82e300a60f9c79a8f7b204211d405bc2b31a0d014e7a28fe48003009c7f880550b7a0a6418d8167062205a4088812700020e342f4906d07f24764124860d132a547c4dd802500a201dc079831106360924a8f89b9137a0c5c04287d70faa1a043f3805306f23c047968f7503ea1d6416c8d0280a714ac29085190a4e3c747ea930f28263e2a000cff100aa009c0888127047200042de82991ffe014c04f801b0032014404287d70faa4b3c34080b700e23f041bc903b0c42179433c85a70cfa11ec11786531026072a05bc0011fe20154013811104723ffc0298f0b024e) (ReplayFast.packedGroup 6 0x9ac19781151f26502c141554186b604ccaa05547866e1fec942884b0eee0274a8e5545826a478c26d52bf8d764afaaa1c8a9255a2362aa0d35d1f2554fe9568776a7374fe444b4de7a736379aa9ec5bd257954e62e686d4aa3f54e4a8f8dacaa731ae4a9c52ed80ea4bb2a9dc1a3004200640a882e2a8fb04cca3e50dd83ca4372998c355266151061b29440aa731adc6d051c586aa152c09991c502fd54de1928286aa6b52b473d553386561ddaa98c4b302160c6429646a98be61aa27cbcf930dd6202441b8f96aa5f0d4c1ad8df09f2f09ac7cb51c386b6470ca43552da57a188433d4cc5998a39c431f8ce6998b18ec662552b86860c82a93c2230c42548e2e48652a57f0cbc95f942caa431c3c3cb551f8d763a6aa8ec62f044d546e19781152a2f50344355513a562210aa87cb0f28730d7c19d9438aa170d3ca7c53a786b64e9aa84c27905b53d3e1a78f4e896b12d435548ff86aa4cc437d813911fd53ce13594f2aa0f4a0493c8f44aa0b0c94a5b53318a864cc2a80c33111b153f6a1692b3295953e6836886a9fa353dc7e88d5ca57f047495f54f78cd2199c6a0467b8b1619eaa3bc13928ed53d647e94d38ff621aaa5bc34f06e552be1a4834f1be1529609a815ea94319741294f7786d23ddaa4ac5e90b4d52463358482a90312a4260509d86ce4272988c315262151f61a9883325020ad40bd81c3017609228ecd1d90ff950bea17886aa8ef0d5437d88ff0afd51d62e49448a8e707441245471859e0922a33c277064151960ff92a728c7089402294518b8606faa24c03f037d510694092791e960c547a2543983fe4ac447e88071e8950de2e18226a86b1a1c3bb54318c5e1192a17c80311ee4a82757c5eb1d5d50b6197811d02e14aee08e92baa5630cdc3fd928525613d161ad8f44a8471fe4435541d8c5e089209fc353027d4ac642592b10eed505e1aa9488a82b1fec0b85413809a449aa06c7fd10620a0aa05c8311011501e2df86d4a57f4afc14354059f464fe647a87cf10d54fd6114822527e701148d653ed83de07b486353e7808a010c15153e1869e52224bac67512e94f762f88678a7af0d048e38782a7a74cec9a253d1854e012415253c78a960d6c0bf510f86b6443a575caeb0cce2a5a9e2c04108c94ed69a2803f05454ece7a58840a753165c30753a786e64a0c7c9539f878e107a9cec5c30b7e0aa29cdc13902662eba9ccc65d017609329cbc14727054e3e2e286549e9f3d3c3c553118f1e4c429b9c1a1033e092a9b5c1d1270601bc126535f8aa21e5a9aed49505694d6ea60835b0a9649f29a2c2a323aa06f29a0cc9d19d22264672533fa56a06f27d4cfa91f254cd62e48654a6631bec3c646c984e21b3c36488caa6571dbc9af531184860b6a985c5bd0c1e4c162ca8654a11f423c12652f3828e050401252f1a59a4bbe03a8248a5b7199c6684d038eda340a966c24f04924b162f88854908b43d44224f2b82523caa94bc6af115d4a263789464a3cf12cc29651e3901247663f9815e9f370d9c7cd4a7d94fa29fc01240ff84da03fa8ebd1d527e60a8a7a5c54b06b64a0493c8f4aa3ab0a8c2e682a6a3970d9c16d48e384e2238a282c5450a09471e15285c91351471687a8808a387240c40684daa37f172495e5123a912334288ec5530311446e38782dca22f4a3c7d150fb822e131287ac7f302b9428608b8fd8a13b154c0a58188a11f17d4393508b8f9e240a843c35706b22eea83ec12902bd41ce2aa929a9fc317947f0506d904a0dca831d45102c518ae2a3862aa0a70ca4823c11702e14106033806b04910a4618a8291044926663b4833f1332089428c829b0f053fee19f828b1ff540de08b8250a0630ec49df8047044540ae2cc859f0cf10efe03583bea04b07cc0f391f0a04312c438486c91ddd14162548504a03b264c3a187b69d930d6c2a592cd29813a4e7498ec8a0330d54a5b500f87b643527ffcfff18cd3f161ad8fc4a01309c416c4fff961e318c44c8c109f030cdc7c04f41866e3d027fdc21906413fd693c857e9fdb1b4c1524fe980d2053a7f2d34f0c1e3f862f387969fb70c541114fd9866e05c440194ae896f12dc2964fd586b2521a7e8c66b1d19056e19b815b02e10a3e14783209f9b23d43e785d49f9309c438782da9f8b07fc1248617017619747d4910e890306cc2404fc180d643ba7dec24f049217c47dcc06b10a93ed62f2867a8c0f0f5c3034fb1807a0aa27d4d27b29813d661b68f589f4f150c4544f9d86d64a427cdc71502960b727cbc13305713e4e2a593389f23110c3bb4f8ba98e1dfc0eb807509e53db61388f3725261db47b64f8586920dca7c0c1711f463b460868ed0879f15541b783ce9efb09cc08082a29ef70cac3ba4f778e421e5a7bad48917393dce36f86fe9edb09c494983650ede232a7b2c7d9055108ae19f822b05453d8633b93249eb319dc33a8ede91830db433b824b0bea264a1e7c8c1079e264a7abc77905513d462a394749e9f25644824f4da82213ca7a5c6ff289205fa7a3c1a31dc53d16a609289221d3d063bb92b310953cfe28894a09e771dbc10183209e6f0cfc0d986cf05493cb60b382732521037e19b8f2d02e1037606f80dc9e6b13842814f2da5663e8a795c0bb08b13ca634e87331dd53c9e03a81da9e4b14d42964f1d8da60a9a78ac5492671))) (q (ReplayFast.packedGroup 6 0xa7614e87d88d8740d42ecd01307b241522d6c3d722e91626806902f07b24142156c31d061606e40df85c9045108f611e9495055a404c1e5d49525ba1f62003c6c3119a233c45787e5000e02a2156c23d07ae4eb41568fbf00f20774a9c42ad838658aa11ec38d0ede0c74294876d063e147c18985170ed60c640ce83832c6216b41f482ad2b461aa42d385d30bde1624028807700e601b41e58ebf05c6094c75c8ec71de23ba4159823d032e342c6838d13039e19b437993e88b1358c41f4819d055a568c1eb83e522ea3b1c3b6876f071a169c2f7851f0a2e14a418f86a91de23b5c76e83130632452475f82e305663ba4763831d0626092c0f49632855b58c41f483d70b9a17242c585ad07060c4c18c82ad2342014403b807900da3afc7638edd1dca3bb475c85d91ed23ba430d823d0b123bc43a482d92c2916260cb869d0566162441081ceac635254b188ee107ae01b48ba5495833a170ca4a563187ce0f5c18e831320aa41ac7f78749212245247c3963128223f3c1598f692112092c0f39633846a2f72b18c74906260c649d582e2ac2b1db43b585f32c29568e3b7876d071a568a3a4c76d0ed61d24b1856258eda1da4b1240cb8ede1da434b86931dae032c77256318be61374392562f8d1a4172b16c697200d58ae7b495398d1a406a14ec04d063a0c2c14e47558eda1da414d87552a7158a63b6876905361d3ca9c56278d2e4172b12c29b2a71588e3b5867e8fbf218c3ef95e8ac431a3c844472d86fe1cb27b4c76f063a0c4c3b585ef28420924341429d853a3da411452ddac0e17bc84492dd1e2e087c3449084a5bb581c2f79089063a0c2c04e822925ba1a3c82a561f8ae64142a4ac76f0eda0e34a4a561d805200ac77c561b888a4d22b0cc76f2c2f1dac0fa561589ba1cbab09c3e307d2400ab08d06b07c63b727bcc2b31ef1583e3b4876b0ae21eb2b06cedd205e0f74806560bac160f7c1f29002ac1740a41ed9006ac1311d468356078ede1db40ce838b0b9e169ab02c76f0ed61a340fa8ff6ac071a3484a5601a06a404c1ee8ee0abff4eb424e93bea1ef084487b55fd892e57ee31d91daa70b16b41ed9384a8e30c54a3855f98af24ccc7c255f7822e476482355cf869e573aafac669116957ce19a863d23b53d663b58f58aa9b14fcaa655f186764ac2aacc3652ab157be08b85852bdb4b2c2ba48ed8b7623b29f9c29b27e5207619f92911e7619f21e9c3d3102a1f9440e55eb885e119a78cc0411e3157a602b81e701094dbe2f1936eabcf505447e55e5a50a3edaaf1c53d2aa252c2994c53f0abe4ca437f55e1a19207b48db55df81de1192476c8ed0741577603581daabb702d411354d9a9b205baaecc13306a6556aa18c8a30ff64a144258fb7013a50c29efc58527be05faaebc86b27be136aaeac26b28ed574e195834f2ba325642af55cf865615e44acc95911595736366959aab970dccaa48848ab9317a41e6462d8c8a18b2ae3c32506e551e60649478a96752b435f94b2ab8b0cbc0b8418386b6060a7e4c35909293d461738fc891d3081c47444b586b23d4213dc27b09690c2618d80010c5e0c241145373805a018224dc35b093502569b9809490770cac41d48f98a8623e2ae1c3551a0156c619495b0a3fb07bc0f091fcab834ce460a44818b7e1202adfc71509d956f61ac8918a91f14f4a47855cab770d3c1a583491a2556e686883e521bd56de19981728ba30d1c19041b7836e1742adac53d0a7e2c52ad9c857192156c68368172ab5f14f429f8539176956b63fd85d4ab574acc32155a9869a136aad3c075270156963fd884b013a0cfc11483150c2549de309884b062a49da470c34d11c14b9e973855eab4717dc2d3485190a213b20f8c1f103c647f2ad0c1f3241f481c1ee920eab3f06cc2e85583ab024344ac190deaaf355e486f81e9217556761998170ab370d043c15551aaa2240aa47d48f1141566618683030549565e0828120ab2b07840f690b8ab0f0674ac3559388360e2c1d185a6ab230d3c45a558f87d248ca471c16511c51cae199872aab1b3b2c0f98feeab17184c4515589865205caac0d58124760f74922558783420892ac2d58121a2560e1ed90d6ab030f8c1f4922eaaff18bc00051098422083c884557da18a07cc90d557b8b7e170c152557983ce07cc90055778dd61bec7165575822e057a148c33f052155ce1a094e50f05125629e8494a04b4094ab981e9216d55ce81290c6aae314cc230556f8e9e0aaa3e9c3572ab505f629f87d302f955b69f380b8aad702cc01255698b9250f25f2c33f17c9559e258871709e155963fd8856aac7490492583e321b555861b48796aabf171c1d4555d861a0c0c155550986d21c64a8452e7a5ce05faaadc53f29a205fa787c34d1e1d55664b18796932b0a4c4ca4a618ed609c453050b1aab242c40f281f1217542c685881eb234d55668ef90df03c64802aabc315060e0aaaaaac06f00e24022aa9d28126713b8e9548ee30641554643c855ea40708dc1199202aa9f165c2c586d29fdb06740d185a50b263fb2aa6c55f25ce060215bc351056d552e15386a31e3b475478e554990f21582268c53909a1297e00a8a5e9e8b49e494081ff06ca3d12a06c35709b547163ec94bb0dae11928a2c12322890a0e1358115050655040f191c4a8170474a06942c8507) (q (ReplayFast.packedGroup 6 0x4de43ac93f31ebe418425e8813157e24241e98ab8919f1dbc2f2876b0cf11d563b7876b0eaa54a40d6874912da233c47cc6952109233e0d6874912da1d5437a831d06161dac46a88cf013a08a447c803f267d23e6348829c91ab1dbc18e83130ed619e433f85f10491233e37a8255119e23540f980e31d8d23560f486f4919f07a478146838be21a0a3aac68f035a1d244b6869521291d4e13e8f288e5b15bc7834727835a1d243b787690e5a404c2e187270e5a404c0d690070ede1dac343952920351cb60d6962c8e4f194c80b46f5835a1bd43a4876f0ed21c9ca9190168e4f06b437a8695200d1bd60d68749070a019c3b7876d0ed21dac0ce8727006e1d542d986f50b861cb421f8c29188225cc4b78c432692169c42785d30c1217942f38c3f0d0e18c485186e1115d1cb637a85c30eaa1c9c0d6874900ce0674396876d0ed21b4c3a98fe68e5b1dbc3b6876920c21cb425e88cf0c76315a37ac7550e4e06b43a487690dea173446a869120c212f462b863b1871235682a908d087e12f461c46f58eaa16cc3938037035a1d241c280670ede1db43b4876b033a235482a843f188225cc4b78c43269218c42d3884f0d0e174c3409089115e4d9c2f68fcf21221bd48d848d58d261d560d687490ede1da43aa88cdaa4641623aac1ad0e921d5446685cd0ede1da43299070919b1c9c3aa81ad0e920ecc03388fb11aa12f46168419082e25b446647558e4e06b43a488f90d2e23ec46a85b7097a25b484288cd0ea925b63b787692a4523ee2208117187123e63b687690b9a1d3436948d5a1323cc4791475580ce1d547988ee500b200bc96a48cf988225cc61c85a70d6e182461f472d8ed230b461a86b720a21d5c61947278e5a1c9ca0f81ad1fcd1cf601a961a8e5b1c9c39e872c919b170c033876f0eda067446685a70bd617947e988fb212923364b6841520e11d562e1876f0ed2194c78d473d888210fca0f8f071e623fca396c727035a1d2461c941f0e4e1cb40d687490ed231040338c290e7a1adc61f84fb09fa30ecaf78c3c8e7b1c9c1508ff88e5b06b43a4876918821dac621897300ce30a41d9876f0eda147c18983190a4a067420b85c326f2169c2f586090bce0b6c61f84ed18121adc61d835511f11c9e0d687491ebe1c9c7aa8c391ec61da462087551ee21adc3ad8c3e8e4f10fc2208f6b1e623be214ec1f31dc906b60d68feb035a0a742b6823d0e823ff211ec7690ed61eb20d6c1ad04791af63ad872c8d671db43b585f505961c9a11ec29d047a0ecc033876d0a3e1dac292906b201a42042eb86b320f61d0c35e8f630ade162c39293770e4d1af61d9876d0a4a1dac28f88d51f960194409884f0d024d1c8d2936f098e4a543949077055e19ac0e746b38e7a589214ec3ad053906b63ad81ac875b1da43b5837f0ae61eca14ec29d0d660eb411e848700ce03d47f5856d0ed61da4ac68c37186a30c429e88b505ea1a4c8ed46b3847a1acc0d6875b1fde1acc0d6875b075a1af43b7876b27ba3fda35ec6b3035a1d6c3988411075a3f7c35e96231fed1af61178fbb1d960fe40f5868111724e12359c3ad047a0ecc033876b20d6403483b841d007e3fac997907b0d3a1ccc95a856f037e3d8c13e8eea8adf01249a843ad8d1a0a7611e906b053a06b63b4876b03590a763ad8fee847b170c11e8059053a103c24f89870ade18241d6874b20f50eb63b5876f0cf241dc0ce876d0b4e176c1c280670ed20eb4333865f07822a84545890710b61af4359456f853a1dac25187690f590f4e94b884e875b1da43b58a8715f218ec838429d81da03cc2e1914706260c741278067053a3c7c77a823708fa34a214ec5c3228e0c4c18e824f047a019c294830b0a3e145c29283ad0452450c0059503053a4c3c80d8fa121290eb601485c3228e0c4c18e824f00ce1dbc294851f0a2e1da429289870c224cd47d284370ba6083414e8fd7261e079c1e9429d8af63cbc0f3823517c108f607a823c81e30c7418580f0847b08f430a840f1db908f63ab8edc80cf0f5c11e8067053a15bc302960d119a0eb446749878ede1da432948cf919e0f841ee9006919f3b5c1ec8ece919b019c1eb856f0c0a08f414e960d1da6400c1f383ad205115be14e8067047a0f5c9d6960d0e920eb62b787690ed60eb23a4c5290a2e118c7988460875b1d5c3d6429d875a019c11e96011dc240d41f09611053a41522ecd6131da60f6c76743ad847a019c2d683d7063a0c2c1d6960d0fb2181405a89868b5b4d6476b83e320510eb611e806726b20eb41f183db1d9e0a7476b43ad847a019c9ac8ed320520fa414e900281e303c411440678b5a019c11e80f500d201ac00d83d70ede0c743b683130632067412488cd0b12582c2ec90291e723f0c7bf90350466170c1d685a705c6412c2f282b32c1240fa2ecc5ad047a03d4466960b00d201ac033801b0ede1db40ce85d90b861d242d348cd81ea16b411e85cf2c0e0c4c18e806700d60924034876b0cfe1d24814868f207d1d26189831d04921dac33f83d70e9223347c1868f1f192336189831d04921dac33f88cd1f8e1a3c7eb48cd8a3e1dac33f83130312233479e868f1e9123363b5867f0a3e0c4c18c852504662334844905d0bce11c417184f71d692336119851f0a4a11f459d81350d1e3f9c69f905526e213da3a4c3df2c5d) (ReplayFast.packedGroup 6 0x261c8508a8092db2b7c8508ab29057121c1c5838d082e16642c8860f1056121c1c5838d082e25b44b789878a5e1af24b7c96f100623dc34a8fb692df175453d848d151525b624387710b3e1644011801b00260e2c00f896d0ca629f43a9863b0eb248224b6c59f0b3216442d1838b1566175447dc80311ee3edc44b862f22da269a467c5650ad64a6a415c487071620ac2ae88a30ff64a143f1884b1f6e0274466c62f08ca22ae2ea8a7a905714dc1c8838d102613b4243838b082e16642c893cc902714ec29c8a928fc70cdc3fd92851f22212a3eec491092e29e23aaca8109162a6a39ed27115151c0639e8a6d0e021cf45368755114649c45314755890e0cdc1c587fb250a212c7db809d1f2218bc2328a5c8ea7110421f8f408ea34acc7db47498ff64a142c284bd1f451cf65338337031e06345128929069a41b42ea472d8d5a043406f47278ed6153c94d4701866e158437ac8a30ff61b8e8238a668d7b0e3c1c594e708c618bc354c09d1e811a4601d8ebc87a303d407783d1220d19ee16193d48c0b1884312824e89bf162c2ca865689571cfc3064455822e2fe2209c06b279d00b602c802d23a10fee97c83652a0506ae1078033088606ac99e881487a7125c2488e3e879702d43ec43798c4219ec329429d853a318c3018e4e853b18042ff8c30832f17cc45540eb809a019c3f194fa80cf065c03380eb20a106b638884ec81d703ac3ec93bf08aa0c74185882a832f03ac0cb84032759065e18f80671fcd03c619b929f1f6d019e34b8066819707a47dd406780ce03ac0cb840d2c4203a446a406781d6173c06580f10ade0de434b83cb01d6581c2e98067206a3d6c2f285eb005640fc0d68fc281e33b2c06580eb2c0e03c42fb8fe281e3032c0788ff31e623f8c07596070ba6019c2f7829d1fee06b47dd40cb8766121c0759607019617ac1e9841f27590f4e1bc80eb2c0e032c3b7838b0eda173c9b385eb063e563434b80f1210a422479884ab1e2d0de607580cb2c0e17ac34b8ee0863f15c435e40cb81d6581c2e7831f01961a3c77085e51dd10c7e07880eb0d2e1a3c18f908920ee10249d6431f81d6581c2e980670ed617948428fcf1e623c5c0149395063d0c9e2ab87ac853b03ac2e780290e5a5872133c7d9016a18120cbd3ad01d503c6075862f0fb20c74185822901d61f6405a93be81d7065c14e941100f217dca4a80f100fa03ac24383130632099c9d592df0842137c26e8f8705ba0564a0f8f66853b0a740cb949501e203ac033869120263f3c01785b3087e0f4c9a442ad8d2e421214ec29d032e525484282678d2e03aa0d6c235063d065e078807d01d6121c3a481ad00ce400c0cb903508360ab481c8f311e1a110413342ad835a400c0cb903501d6121c078807d08361d24033843f04cf07cc614419781e206b4801807d01d6121c3a480670ede1db40ce85c3053a40e421f8687207e17942d38a5d269e1d5c20c40f1835a03c4a4a80eb090e1d2434a896d207103c607881ad01d640d414e8691207103c6078819704ce0a743b7961721290a7607584870e9225b2133c68b01d5065e078838d01d6121c3a480670ede0c743b68313033a42148098ee11e62172478b95a30b4e11047e785ef2112092c11a8d2707fe41aa078c06701e2065c80980e91e8603bc7d08f16832f1a4407540f181d61a4477040eb835a0ab4075862f06f2065c0789035064e3b82078d4951da603c4a1f419786f20ab407581ad00ce0a748019035070616cc2e183fb26f258a47ad90451026213c13385d30bca179c2f5903f20963f0c30d869d032e22ba14ed49506f23fbc156837908265254b0c908900ce0c74189829d1f9e092c11a8be107ee41aa209d49500fa56340f3829d1f9d0fee0d68fe286f30ab434980ea864f00fc03683fb01150a7628f85250bee504403c87dd05964bfc96f83f709e103ae0d6829d200640e42098ed32ad208347988f0d006a0de481a806712da10dc19388530fca20540758f3888273cc4786803506f240d4033876f0ed61a3481f896d27ba10dc7e1832707a71c04af443798b92019c4c383d31da60de47e1849f1f490de63b7876b03ce015caf487d50d020de4a94903e87a7104c30a87591fc50a76033876f0eda06741c69495053a404c8428f310b923c5cad185a7006a3f3c2e985ef211208d418f80f51dc10c7e0f3805723d10a763b7876b03ea067418f83d32b4617249d583fb05390f4e0f481f301ea3b1a18fc38d00ce1dbc294831f0a3e145c0ce83d32c061a342e486a92c0a428cb14813b213d0f4e45c8681071a1dbc294831f0a3e145c0ce868d212a1724ad186a91fae428c9d28f8d229241da156c76f0ed21d2446681ad2052525439e41ad835a1bd4393875507a6415437190610ea2019c79885c903e607a476b8fe71f8e00fca19856f055a41943a98f5e8ea31d540d6905907a61cf634990548dc707cc76b932f1fcd0f4e0d687490b86261c2e187550e4e1bd40d6874900ce1dbc18e876d0626067482c88cf20ba176c30d83d30b4e179c2f590651f8e1b8c788824b046a079c76b8fe701c64cbc9bc8f3d20c23d7c23e93648dc7065c2d983850ed6111439e884f268e22bc9b7869d0dc61bcc82890610ea239d21e9c01322861d540d69059119e417430d85db0e4e16cc1c28067063a0c2c3b482291fce)))) (q (q (ReplayFast.packedGroup 6 0x19e43f240938b2216641eb838b071a561486f860d0e621d4424390e521ae3b6c40a85890b3e0e4441584370956439c27684f30a6e15442a981290cf2438c57580931516199c56340938d3a177c2db84b90702024c48786dd0cc22a92049c3810cce197c2ac890712662204450928110d2060c04987c089570e2c1c6958521be0f5c2c88599095520ae1eb84a4902b0e2c86844018aa210022c4c38b071a58342c487510a1b0e3c1c8850c8fcb199c8714751871a0e2c3a890d121ae0f6486d4751871a0e2c3a883e107ce48ba3a8c38d071648cc1ee92408b130e341c588c31db115a629f835325cd158e1c683912b7d11be993815e877b29d4531892908e211bc9ad41118a5e539a01bc3bd006e15c41c6838b0ac6233c2b981108ac70e341c585730b1114362b485630a59120e75d91ae88d30fa480744398c5e22aa216c0ef220100de1de83d70036004c0458037077a11a41eb85990b220e341c5842d21b6433c86a83db087110b61eb85990b220e3424183d907ca435c21690d889070f5c2cc8591071a0e2c86890cd07be10b48694469806e0ef41eb85990b220e341c5848308d2228c2b083e707c20fac917842d246111a61de838b0ff64a14234884b1f6e02743178465010625ca241c3bd010625ea234c3bd07ae16642c8838d07161f8c286922d07c648cc21cc42d246900de21c803715650e863a88584812356ac42b4037877a0f5c25280370122228c9428fb70c5e10e407987fb112e03d41de83d7071e0e2c23485111516267c1d0886b13ca14249428fb70c5e56948b782eb138e097451d43a187ae16642c8838d07160e44917958524760ed4306873f09da2ab2048c4870ac100de21c8487006e499c4518a790abd00de21c84870ac2228445192d30ff64a14286858510963e8c7db80370b6e0e8442987e50d1202a440a8091151614ec241474986b60d4c1a68a59140628ac4ed89b70ed64a4c42b898c860306640cd83008873121c21c87018ea6158221cc4390e011cf641f8fb68e0303d41de85910b320f5c1c6838b0c2225ec301826521a6291c1bf920e887353f424383370b3e16642c885a30e92228c2b089ef01e6411c40188f71f6e225c31789a722de25ec12d89c8877b1c0439e83bd097615ac5598749118e10e44158ab30046004c090811722c520ae3b8859f0b220e34011801b0026007c24f80f501da29f454b865320ae18ec92385fb227211f434c4439897615ac5598701066e008c00d8013003e10e424f8a7d1f9a236221cc4bb0ad62acc08b84bb0ad62acc1de87010ec20e341c58fd90b0a2b7c3fc880309f623dc5658fb7095225b431788690eae10e420d95df14fd15ae2b8873d0ad6587c4158573209922ae7e68fb69057159494d4755867213f613882e50c2510061c68391080112ee39e856109fa12ec380838b11461fec942884b1f6e027431786bd893e119227ec3bd09fa228c286c7fb250a212c2228fb689fb1cf42b044bb8e7a15841de88a30e9229ea22bc0bb11050ef61de84570e7a23342868ab2877b0ef424f870088af1af422b873d0e0213f425d855f0ea756b445146bd8e7a14dc27e855f11461fec2ea838f071614dc39e851109fa157c45192851f6e18bc3fd884b013a11a4286c50d14f513f61de873d119a20ac38043bd88ae1cf4380833707160ef427e9232877b1cf41c584570e020ef435e8511097650c42af44bb871a0e4429c853b0a7a2a4c3a98aa4877b0e3439e838b245a40148038457119a1dc43b083810a6a4a6c29b855f1142228c3fd92850b0a212c7d18fb7006216c445580a10c6a10f443480fd0d3e1d5425d8827095e2a2c4848881077a1f1a3aac4c924721d04919475389f6100222bc73d119a0cdc3aa845710961fec40188a311ee157c29d8a9b28de2a2a22bc09d08ae1cf446687550ee216442d1838b11f6297454086d30ea62a2a540c73d119a1d5422b809d11f629741c583370a76157c45192851f6e51bc55c4a5d87162a0454d84650a7618bc4c3c55f25923eda47dc73d119a14343aa44578e7a23343aa870108ae261c04e849f0a1a1cf43b8853511f5261e39e88cd0eaa212c4b7c7fb11461582286c3372bfa236431d850d107d115e39e87710b3e16443178fb70ca61eb447a84570ed621e42af85370a7e14ec94d8165126523ee1c7838b08d22a0447d8939aa9223d247dc33728de29ea466c5730716401c80288ce8eab1cf4380875510572a5c19b80230036004c00f849f293229f23aacadf0ee216442d1838b15661b4c3a9c6b7246d1cf6380833710561d4c39e84fd0eaa23344b78986919b0cdc415873d09fa23ec55944fd89f613f456588cd15651d563f1873d10561d5447d8ab3155a24e40c78a3a9273201cad4818d127125b62a08a9691f720ac39e8755066e428456788cd8952411c08b88138ffa2224260475589f225b239ec82b0e7a10dc24587e31146204c27d875521422a2a39ec82b119a228c39e881309f62972466c48707161fec425809d250a23347db47538ea6121c47d898715661cf445192851f6e0e2c3fd884b013a2ae6317846514f529e629d8a8a930f121c4c38a7a91f71d4c380882b090e0cdc2cf85990b22168c1c58749114625bc52e84fb102629fc47d904694db03bc20d4a5d92de428456f855d0a762a6a409c8130ab925be415848709fa) (q (ReplayFast.packedGroup 6 0x92225dc79d097510462cf85990cf9039e8158a750b46214c2cf859901ce276c0c5867d03fe03cc3db877d0f0208a2073c59f0b3229cc33e902b093e19843ce902b0ed629d4415859f0b3229cc33e836d0b46127c52980930ab6228c330834312fe07fc3fd822f081e104457c80bb048e039c1118591002606fc13e8ffb204a244c3a4952495f340ac3b5859f0b3219f41b6834303fe164400d8013049244a4079822292ff07fc2cc85910036004c114822501ce44a412446618b3e16443298af90cc209944bf4af983fe0cec079822894e729d481585a310a6142404944bb897629ca4bfc03712fd1c9e298872694ff16642c8801b0026027c894822294eb15c404947e580ce0892371c35b291d17662ec96008127167c2cc867915f204442d180930fca276c3308a3f0a7e1b8a3f2c1110b46024c57c817514ea14ec371c11114fe168a049caf90dc6024c73a849f12161f9273ac1110b46214c3718111094a16642c886e301ea183c82b4e3f8666084c0b94af99c7e1b8c049803715f2127c5394e3f82221b8c8158af90a6a1dac00d879323ca4a6a57cc79d2055298e01b8af8944b14f429f89528dc704442d185990b220e341c5902b10a638fc81580930dc6289401b879d14e51b8e04981110b46298c93888a30ff6024c19486e29c7f183c20b4c3f85ea411a459c63f116530e6299865495b7125c45a485395b6062c42987990cc1214e3cc8a7510a649c2614c32b11b12bae1948f8495cb0c947c24adf865257da56dc7a121d92b5619795f6959f29d48b989cf806e273a565c03715a92ae63a08992955b0e341c58aad246a0f6c559c3e3219d2ab61c6838b245a11a49214a9ba08e045c8314a97826a556a4a0c3d712812a4eab288a29503122c2af49db82ca276a53fc55d10a7228c3fd885324dd29f62ad8a79a596411a37aca7914c614ec19486f50ab929e62ab894094eb00dc55049dd83de484a4c4c9dd10ae262252ecf3508b1294e29d853f126529362ad8a47a59621aa51fc03712992846135951a93df14fc099933910124a043f988a102be156c08b88c309162a2a479c48d084a23ca4f2c0672251276e3b59072939350b4a4584c292f7020c0b149418a12024a484d5a9026a478a463c6df25b1112e246844a8b47168c523826512f518767db92ad2981168e2d188c70b321644011801312f60dfc30e8adf0c1e180408f91568b4725ec30e8023002604842d182e50316166400d88551422231c0118941029e04cc89d913f03d2079c2849141082a42922d1c8c70046006c2d18a11031625040a781332279168e4638f53071645447aa83390b22004c2d1827106ba24249c48f1d05464d1410b8219121643ac8ac844514fd269e9479514932f0c94789499186da185a4b9c6f1231d25b619c890892d31b34494c341054d243e1388369223518763d3861c92170e3c1c58651016a4b0a412c82502e1242613882e5054d241e1958f8491f70ca49a548ed84e20b94467c35d05b123363008736918f045c55948c3822e29ea429c037022e2afa3c4c4911541158e1ac948e8ab300dc55f4447869e1252200c3691ea10ef608b94d882eb0444523803714a614cc515849714760ef45268a33084a14ec2ac88a1114622943fd87cb080205d4a5f896882eb12e443482fb02ea1df48374401806e294c1de8111148e14cc51584970a2228cc29d8559114249e41c8838d080228fc27686df25562964451886d084a16642c8838b088e1e3c91f86850c1e48ea200c03714a614cc5158111148e125c519842514760e2c29c84a90ab21df43bd88a111461fec43482fb20de41e48058175888a12f40ba43bd8222291c01b8a530a6628ac24b8a3b077a28fc29c84a90ab2228c3cc8a5929d6109451943bd8222291c01b8a530a6628ac24b8511071a0e4420084ed0ac6296436f8a030a7a0d54aa88788822304443d283bc8ad70cbca8543bd907e0ef2088c111077a16642c8879f0c1d14367f8929a82230444049850d0b3e166433c856b150a2a8457c848d0cce417482d88ce907f16442cc860e8223024c28681110b22167c32a838b0a5e0e3c05a84628a1b167c2c8850d0942194a286c01b107e4794286483f80ce0c74185818f094608943f2ca2504c626421dec38d07160ef4841841c877b024c1de882b0a1a1da43f2482b8036479240ac54d09d90ef604983bd14ea1e6c3f2c56b14e50ef6531859f0b321e143338679077a233c82e869721110ef61c6816520b60ef481d47c18c7618f44cb475183de078490046dd8a9a13ba330c03714a5197e1af93568c3b00dc572458981d244ca266c0ef2205024e04983d70036004c04544ab81de089a1c0c20f2219024e1c08092876f4e8c260409381260e341c5920d07ba48121c0c38b071a024cac083d70b2216643ac860c830700e4476409387ae16641c6838b0126561499690de81270e3486b809303060ed45454183a1ca205425e83d70b2216641c5838d2b0a437c306809321ae0ed43a884870b121cfc87384cf099a2a5c2ac90f51149024e40a858907160e341eb85990b22561486b90e521be16dc306809315962ab425c8183152614ec1db87850b122b2c48587310ea2121c1c5838d2b0a437c76d83810e7e15643d0879921ce22844518a3f15aa1a7436e8869250a0cac30e877683072b6c2cf85991526) (ReplayFast.packedGroup 6 0x17141fc9061027704ec828875b0d65038e0718067063a14a418585170ed2118c27f40e381c62352461c78111861a4c34a90548d6741943598fc6863f0c7c83548c3855a4162454c2131dfd214e5828c3717c20e3461547dd83c207b476347818ed21dac3ac837f0f5d1dee08b816e8deb00141b281ff04e24a4c796816906124f9c012955528e519861b1935e8b470c5418382a28b3301343ec916f224d159e00280ad2ad514d686090c707be430a22ac11508a912e600285c92125124e002839b013d1186007938a88870014a84897487a710dc24983d2887f11842219107087e4402221c443088a48ca230d24d221a110491e438f81b606421c6c4b524f645ca1c5c6e9296105d64209514822315e4049d33302f900de46288a28047036c1b592e4803725642ae4013865229e2002c111071e024c2d188530f6e168c1c78853012600dc0118013024206444ed877b0efa14cc00d8561114a1fcc0ba86f5000a03b422c81292ae900162d188530ac222943e5800513261b7c1c58a5d14fd0e2e1c6838b01b603a420d85fb0e6e09744e541758b46024c429856111461fec4ed800513260e2c51981751456045c823853b14ba109417d80ed11ce459425c915e8037121c00d4037871e024c51d8329006e2afc3cd85a30322276c3c0877d0a662a2c53d92711166228c456899f0ff61f440b9934b013a4a9c4e3438f8222024c2d1838f1476296429e855d1142228c93c87fb115226dc230859113191186049800503fe1184492849b86d6517a230c53d0aba228404995d91e8a280a1c7c5a308c214f41a7855d1142228c93c87fb29120e3a230c59924de1fec2b3934c871f414c545417d865252da00dc7dd121614cc1c789db0035024e049818f0b46062c29a8a250abe228493c846102fa00dc531894d1152126c4e7417d8126063c2d1818b0a6a28942af88a125a649e423080050ed2242c0be8953125a22a448c937f017626c4499417d8126063c2d1818b0a6a28942af88a124f24a040be8661115245cc552417d8126063c2d1818b0a6a28942af88a30ff622849408461067600141af937f03fe22d424d80bb02fa060499c886b02520bd450f89ff02e2245c168815901d2511a330d27913a6230c3304535831e168c0c585350a7e1e7451f453583161e7451f879d0126063c2d1855f11424a041b180052bb227bc05d89c50aa21e5c390853493df1184002937f159d27164418aca812711840c785a30fba242c04949b18cce51fa4d6c35d122d266e1729316928314f4454491f86b257d245ac35f0c2d20fe09985688ab35544a304535806e286225dc10d02e111860c785a30976118442989410a6a156401b879d135915660c785a30976121c01b85590f3a2a822acc3330a7629f229ac99f14ce127c53d88b3151511860c784bb08c2127c29a8a670ab21e9c4a04535831e168c25d84870ace156c45187fb114249e482382f50666266ca4489b088c3062c0c785a30976121c2b088a111464a0493c87fb0a6a14f441f88b514e60d6c37f817f0dbe04a4230891785ca4b6245ac8b506aa0d6c48f48b5a91224cc4f78a06907f063c2d184bb090e0d1c1af88c31169195e1ad84da8b3f473c0f781e123e112ee25d8037135a1e7425d89b11336063c2d184bb0eca062c48b44bb89760e3c0c785a3013a062c529850d8666536c0b9438f871e0e2c231850d08c9164619990468acf14f42b344bb8b22004c4e284bb037a018225dc4bb107e2714002879d0b3e195c92b82111362199c4cd46578d26167e2cf85910cae27141bf9214897720fc2cf85910cae271400284bb150b49643469254907f167c2c88657138a20fc54284bb0eb24852542c7a7107d29fe002924d14eb1a249274a73925a215c48b49c5831e1f742d1498981ca093a4bfc7c90eed1f9618e87e492270f7c1f590cc918719a433389c49057565403047c183da07840f790bc8f13019c1114749a33e079c85641118ae20442393c0db21391986a6095bd0f15166608b8ac68acf14ec5524535950e215c4d8446b88d611fa230c86b13110e4629e870681cf0d5445a40b992de21aa00fd53f298100161c7838b205600142438a750b46007c05c85332ae2276c231865100370274529801a817329d42d18005012700dc3c4401f94ea168c3ee80048037157445187fb02e60ccc248899a800b14d41c880e72056024c3c980050ace168c42987b70a66158445187fb0036007c42b88c324dd007e829899e8037263442b8a2a800b1dac00d8013003e4a6c23080b90009118600d838f0716118229ac0e70b3e164432a862f205614d42d180010e4d14d681580e70a1a276c1c890ec8a1b167c2c88c390cad0e46815876b01ce1e4c3d1879d0722167c2c886550a6a12ec2864391831640ac3d185a30f3a039c2cf85910caa1e4c3c787a101260e341c583910a0614242b08a3f09ee127c451812908ca1fecaad809d05ea05ca230d1e508c112ee3e089ad0c7e2a12073d02b0ed6167c2cc85910036004c53a85a310a6039c0b289db06de062c33e81ff01b609243db83430efa44a411240e794ea039c0c844118176027407b40e7882240ac1b680e714ea168c429876b0b3216441c6838b09761984307841a8cc303a419d81ff0cc112ee19d81ff06da168c429876b0b32164430684bb155a03a4330c0ef14fe))) (q (ReplayFast.packedGroup 6 0x87c61e848d1891087e10f848b16125764605421f960e5764604404594a602d4512835f03fe087c93a81b314a63cb4022809511961974133929303161eac24884971b962e2c7d48e5e8f5707fc5128a5306be0ce49548f2d008603bc07280f307d2092403a873da30a454c0ac90c2843f294c1af81ff0672340c021821f055217140728535849e16b4124426794a6010c1338535043e3d5a29ac35f0672099c3d487a714a62894949929103fe340c9548f2d24ea0a443c181b3008a28fc2d483b10a26144404a937b031603bc07280f307d2092451d8075083613dc14e85091bce465a133ca5306be2894948826925260ce49548f2d03fe296493a81b3008a025432e88cb04ce28fc8a387ab0e7e1d5c0c580b501de039407983e9049228ec03a841909e60e4c29a8eab1ce63a3431d8425091a1cf229acde71d922ebca3b8b6884cf07fc52c92750366294c512835f1e5a0ce49548267016a03bc07983e9147640c420d426783fe296493a8a5304ce294c072818b06be07fc512929314a6296493a81b31e5a011404a88cb031e0924966806b00f203cc52e853518ce543c6324a5d9ca2394ca1c8b868a6b568429a4a5994a602d40218a53043e0aa42e2835f0ca603943024a53944a4a4c1af929103fe0ce411181b114a6249406a92cc94a70ce40ff835f1a06294c06c89ca94a74dfc03888b4947f1c0c9a788b4808707fc512833906be010c7848309064128ee03980790491010e512804306be3cb40904a33a7da46d40f990ac9457167c4aa4a258672063c512831900ce0a943b687690da61d347f54a258632019c15287690ed61b3c3d64a1f84e21bd43b680670fca0af41524a19a3b21612503cfad02fd280e3fd90528c5b081c31649ffa50645ca4f7c4b3028613c24edc71d0e2e04ea4e9c34f131b521c26dd27302f90946128898d09b5272e0ff89ca939f07fc97289cb84924a9c25c8222904b0ca4412817c93930c94a7c49c7a3c605fa4e2d28122e526dea3c917293630ca48369046933f04744e44505826a14124c6c889101125fe16489bc843b086410e83208fbf179c30840578bc61f7c84d402f805e0f9c02b92a28b4f165417382710b2e162c2d349758fb255a4232496380e64c024adc6210bde04ea4a9c53f25cd253602385dd0762172c3c14005800a5562499c00517c924b60029572924b00147a34919800a3b8a48bc00525e51b2600286c891ab00144ba40dd800a0372465c0051eb123160028ede917b001475b4853800a3bea41cc0051ed91a0e00289628bb300147604095800a02521cdc005073516b60029092857b001415e45a7800a232a292c005117913fe00294ec87f30014a7243e9800a528a189c00526e90ac60029366827700142d34025800a0092065c2e7262d01567bc8fba805b00b409d805507f2032c0748ecb07d63f9a065c0ed005b00b4b0784fe805b01541fc802d019613fc033831d06160c4c3b4876b06321d043a682db054a09241588fbb1e6615c41198bef17da2fac5ed8bdd17be0cc4afc42b1863a0c4c124831905b6032c3d583e91f761dac7fe8f33056208cc5f78beb0d1a523a1f4c06706320c2c15287690ed62fc46098c1518220cc434980e2827701541fc802d019613fc09d876b00aa0fe401680cb186e1da461a84ff00ce0c2c18983190a7a1574451928507d21b7c16d8c0729c630cc3a682a511890fa63b5805507f200b40658c370a7a1574450927907d20c741898fc90f0e52845f043e98ed601541fc802d0196019c61b8769186a13fc18e830b01ca088c5e48379066a18bc071813b8ae230c2071c53d12fd00b61fc85fb00aa019c09d88d507d23c9c2f880e30ed6563461b8769186a2f849d58c2b0ce612d481f8fb31dd223f42d79285112e00b21f4c3f90bf6015409d958d01c6235428f83130ed60c6447c80710312214a09dc3f9027603d43469626827723542ec40e389fe20e427f857100ce0c64185805509fe1d3415287410b5a23541fc93ab0bf61dbc18e851f0ed2149434180ef01d2088c07a83e901c624643c0818b122e04ec1bc491798d632140648b188d071da43b587b28bb31dbc3b586828b5b235402a83f909fe4eac2fd958d0b5a4d642ec856d122e019c18c830b0e9a0a943a0851f0a4a249448c8780924b1dac5ed8c03123e2ff248bd39309fd235648b825511a9246698a8501020213da48bc4ff0ae201541fc93ab0bf60c74189876b049e03a4ac680ed01b616b461b8c3118561d94582490b80820eaa47cd0ef05ba075a462cbf5295a30b2461c32b12b63dea454d2ad0dfd22763e88f84909f3b2c03381ed1f31208e3a594068f03019c7cc8ff905023d52361c5bd0ca90fe61fc931d09fd1ace2f58fb88a2f07847dd44ff80aa3faa1fcc0551fdd0eb603381ef03d23e5202ac3ad00a90fa6b0586c2863f07bc0f08fce81c73d0c79e83df1e7101563c0805501c60c7c47c9054863f038c34b831e86f3019c1bc88a91f5d0de6108820f1e350c7e349905881c7038c3b787690277171c32a40e380ce0c74185822310321f9202ac781063e230c033869700c207bcb17900700ce01843b787690ed6038c76b83e900aa083432c952d271e10dc11790611046213c967868111760fe409d405587d2019c03080390ede1da43b58055113a10dc408930906f2194c34088bb045e) (q (ReplayFast.packedGroup 6 0x6840d1876914c60c845148347075a24840c6831714860e6c56d8a54875b06840d1876906420d1c4da817703220eb43cd8748875b26d40648a2e835318bc2c981a1033a088c1a1833f149e29ec4ec419f8352164c0cf81a1033a0eb419d85a18b42197a1d6c19d075a243452785d1119e200c51488f7016a54747db490d924206840d187690686561c317800106420d941b68a0114aa064444c87a51491233e19b85d1100623dc46c45d183420674425886b013a4a744ec41a98b26067419485d1069a545442188492a8e21e446786d50351233e0d0819d0686213e111809d2b6117460d081a3033a213c3b483432b0e088c317809d00021744ad8484f833a0eb40088949127a551c4519271125d1eae1b683208b430394111459380aa262c13289548907152450340b78b42164c0d0819d044602dcac340338066120a3a4c92114aa152c93e94c28e5f1d240f081ed216d186e53380548b4b0d7c533459b86ca0b8a1cdc9b50cd229521b0c1650ed20d82156c6691d9106a60088ae0832700644ec4151822a2862010c1a3033a0cfc151401980220ca40108aa5003227ac4fa8f7b11ea23dcae788790fa227ec2ba855d1f0a279c29f89d5119e246a00cc0210022054400c8ae082a32a94194815103264afc17e94f883270ca455d92a1134e245447a8935069e0d2443c8ac3141215d44678aa880430ca40108193157627d4a1687fb114615d4568861b29f1064e0c989e1055a49bcaf787fb13ce210c45189070aba275429f8a3f1235064ea7e82ad24de27243fd834d0692228c49a8a090aea28fc554402180222b844f58019a9fa2aba008c01900221e7c0d487aa802300641cd80190b26004401085a50346067409086d303260aaa00cc0190b36186e1a6834f0692252457a88cf1429166e4d88aba835306a4132898083530d3c49d817d13620cfc4219285112e26720c9c33f04c626ac850899c82a32bb44f894fd156900660c98019031a0544194859b11ee1dd40d4834d1e2653e44f3459b86521f4440195150b0a045448d4151834206742cd884b013a4a740a8459b900623dc7db862f0342067493a815182a20d34427415186520dcc421928502a23c4c427439b94fa0ab406f40198f3e00620c9cad106523c4c0c6894882a3225c4d0401983261eac2cd819f003200842d281a30c361cbc173839b06060b640c681508c37064c3d580210032186c0aa819f033a243419f891d142a2b4457a897d0df604e48bd81e1230524763d5818d123924ee1a78984923b29644c28ad71436253c09c854527be045c561490d83261eac30d83291276063452c890d06e6210493c857f1e2624724c2c3290346067448a8ed1104924ee0c987ab0c360ca45068ad7274e063449d490d935e097c4c0461b833e0b9c4e941938652064c5098a8f069e26344868aed159a150c4d8856b02fa03c448a88410b6249e43c594b10c361be4379898493a7297416f498d951e0d3c4e9898d15a1274e547834f0b4a166c3928329033e068c0ce89d3122a209435686b9021a279c1558303031a54ea547caf515e20ca455688432a2a2a3a556d28528d22b0a509ca1315ae286c5758841250204fc547c18d129d284e1a7817d108249e45099487141a51ac5474a13959a15fc5094a3b86565452515c53f140d269e1958965934e4a8237ac6f505fa4aea4b0c53f2671250e1a489b0922b445c1b947358de21cd218bc165062d244688793992981233e1b3819f0346052c7c7484f84c6245236ac53f0ab9145e09995f6875b067c0d0836b15410c7e099815e862f1dac1b792a8855b045c51d405586ee01520d4c9430d72246a02ac1a9062e01540c780210022047c0c585930b4a1da436a876b06fe1e044f889eb13f6246c1ad88992ab6275409488ce80ab0dfc18b87ab03521da43b585a10b26195402a831f145625f44c089790a7a18f415695f280ab16842c987690caa067c00885a50346208c39f82db075a0de4286896112ca1e047fe87b100a91436077884e875b067c0ce89550a2e3e6218bc1a906160c5c185876906fe3fb218fc19f033a0eb418f8faa862f004401081a3033a0bac18b41a98342068c556833d06421ea40d48019013e02740b2819f033a5434488897912aa14fc2864a2b833e06745154aad955a0df40d4c1a10032068c0d48320955b06840d1837d0642006404f809d033a067ca868165031e24444be884b12f214fca6d4aa594fa2bb44fa86bb157529f653e89e10d6e27c2550c0db04912a2e8a781e922d52a1e8d381e923bd29fe8db820f21fd29f635c86bf156929ee9fc8fb694e704548ac4a678342068c19d95872afe0c82531c6510686561a1b0c361067a4aa252ec19f003200840d1815123960552467c19f0346233a52cc34d069e253a529c349139128fe0cf81a306ce052c38a82e28deb1bd4a5647ab8f56045c3d58a3b822a27823d5c18f031a1eac4f08a37031a28942b5879f129d28961a689c88f571e943cf87ab13b220944fd47ab865e50b4a7e87fb149e2524421951481a303448e446f591ee1f44ae3439b802200840d1819d062f048415142678a7e152c2a48e8c843f1234a3f404582ce05a4012813d29dd010e512835f067207fc7968043008a059418b830927ce0a8c1538095033a0e6c37a943b20823a4c0c780b501ca03cc12480750e7a) (ReplayFast.packedGroup 6 0x21ac3ba93390d5a2774a8a8a3893bb04344ee93c713fa25b450e49dd82b20dfc1c18385241a48141fa90c493b71d841c483870f3e0cdc4ed81750a922a248508a9893b71e7c3d18a4b214228e24ecc62f258105d6434817493a715242a58aa2939f063c52b48938c763eda447c3830712223c44389d309f2223c44389d90a8a273c449880f2b5204d451c87a3278e2b124ecc9d51555223e27c888f0a921514548488f911e0e241c389cf15562754442888b10d2200c3b18ad90f46414c51e49d587060e244e9c1170981273e1c48385026a134a4e6c33926d926d61f492d88ea31d445434217842e06a206ec0dd0311260674e8eab29fa36ba4bec2c905965352494c271125125e61c38389105925c6192811512cf41b40b6495d8c8a04ea4add4ad296623d428588790ab9252629887828d7f547c6d58e990d7e3a9a0f1d0c503c646ca496c0db0499245e35585130a46119c9df40118022252213cc01104f1067e008819e91ab00444ad46c98022276a2d3c0110b4d159e00885668887004422141978022065a002c01100091a0e008892c8c370044ac945a58022245a292c0110d9113fe00888d481bb004406e4481802212021fcc0110d050fa6008852486c3004427f41a180220fe20cec01107d104ee008813a804b004401240b7843a06f200cc04d1279004600882610031015638689928023004405b89668023067402a833b03420894317801106c225f435489b4802300443b480b712ce015430d85a514c60d1c1b1895d031e25c44c08979092e57d205bc2630031004605b89670022064205bc97d0342067405b8054936b06840ce93b900a900ce0468032935f18ec07849ab867e29824d3d20b244e0f9490c49a186d60c5a428d41110a126762998782933706c4492499785a60b3c1904995833a0094102831322e2076a004c05b011a00224c6c2772989262e2e7856e927b0a6c8d6456d801e002c0aa42bf85920afc08544838ada103c983427982ce0fa4184421b8a7a3d3a0a8c36529de07fc12481d105624b9449e82790cba086c18483210676120c0c6909d02a2262c4c68bf317fa0d3ca47498d8ad621ac61095ed183d262e6018c6718c22616af6886a82a3120c84e818d06ca53bc0ff824925ca24f44a4845902a230046328c4d12cb124405c415182a22ff45fd95ef17f1257e29d8539188d0546094815089070d94a7781ff0492074413c82b104360c24190833b25ca24f44a48483184a2fcca7e8c1c8907257c4b2834d06ca53bc0ff824903a209e4158821b06120c8419192e5127a2614241812905ba1c3c4e48bfe89070d344c5898d0f3e120c625498d869a120c624498b869a28aa4c2c36529de07fc12481d104f226341a6836529de07fc12492e5127a2724601496586ca53bc0ff824925ca24f457f836529de252458994fd1615257e1b294ef03fe0924972893d1292257c4b28b13285e2bfa4b2c36529de07fc12481d104f20ac410d830906420c8c972893d129226144c58965180626367a5884102f9262e6008c69276654124c2c34d06ca53bc0ff824903a209e4158821b06120c8419d832325ca24f44a48985180231342a48a0702520b74390899718bd261639889650f6e0d3494f88d91f6e2fdc31784a1044e504c232495f86ca53bc0ff824903a209e4158821b06120c8419d92e5127a2524612942f17e5086e1b294ef03fe09240e8827905620fa40b383210676086c05880ab016a0274972893d0cba25244af89851316063448b845905ba062436f8537131a31046328c69092e56424c6d5471e8223f43c3863b1885262e5898955160d26164af8985144a30024c2c95f069a3d0431d89c917ed257e6128c1912ab18ec7a0494f93ba0182158c3650eda1dac972876f03fe092495a82b084f30d94182827704f20fa44e7494986ca07fc12481d10ed20d0c4a483e902ce519a4a4c3430ed20d940ff83092632273a49ec33f143d24ee8aa8159218924d61b2831504f214d2497c6510b520a84113492186d24c42364c2e70d910876033821c871714f41c5491d82ca3e72234c3e508d1246e1869470921f019c895490d8aa627ba467c35d1335227e173890e83470c3c0d1486d80ce452a429c5c328911f9618587e4909f19244af483980ce3e5241ac0671d850a5614a81228d930d943644749864a53ca2e8c3531f2d164e0338ffa89030b9c41c43adac0e4f6a1cdc5bd090106a6033899483470c74429419f8aa24c9431689da832709e4355402186861944a3d40198b2606840d1819f00320cecac3862f000200841bb8316804306840ce833b04460274ac3862f032600847a089cc80430cecac3862f03420674111809d1e8206840ce833b044602741cd817302de0bd417b810d00420b944be83ad106a21b40d443ad942a071415a8133031625220c9c19313ea0cbc0d0819d0676088c04e817307371ffc43781a98342067419d8223016a2a0c04e95870c5e06a40c78ae08353227c54e41938342067405bc33b04460274ac3862f1e8100662c981a1033a02dcac39275068600640ce95870686293c0d09275032653f451b40b7833e164c0d0819d035202dc1818347109d02de31780010342068c05b83178ed254aa05bc0b7067e064c12e8a7b1399088631780f0835318bc0cf8593035202741108f41149d0886110862f0002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252a4f0c53f13c11f0e3e1888093cf14ec70b49e38ff649da4f0c53b1735276e1d2804e93ab0d3c1a48dea927f1db498c4895869e0d345da487f912a21fa3dcc34d127d00263dc88108007000c00447c780061f1a3dcc0030f71220600188809163000c458487f800621fa457c003115d1f0e00187c28f7f000c3df49cf869a0d2c59f49798a9225461a98133022e4f7a4a5c3491a1519c633887870bbe11fa0aacf2d252605524a2c5871b2d0cc619895fc927f0d245b3493184e2184a1f6c2e507d9248e4358d6c911f04a436f89ad19f1219617294411141211e35b945528d120ee4d695a7119d202e93c8f728e5b152433580c922e6202c10f47118e5a0a92167c2cf0e13041c03a81548d170bac02145f3891619ccac845878922199cac844dd892257ca268c05b017a0fbe3fd928507dd12fe1ab840389220324aa643ef80060cdc2c2817311b203e401891bc87db0ce4138861307110f5654987448713201c47e86ff278e0e1e36f812913590e161d294dc870717cc1ea40038e121c440018a011495000e0018383108e20ec1c1c7110006276c0018389070e239c25f800307120e1c473855d1142223438883ed1446161c1c1838507de40b48008409080640cc81387330d1641243c7903c87df1c441f68a230b0e1c241c184d120160fbc9e4904f20d21a2c39990750f1e41fa268c71100060e0c1c4838507e20ff4808873309a2408c26e8a3c897f12fc3888383070a41e4821901f07e20fb451144bf8e22000c1c183890d5a21942ae88a3110e12fc51c8003111e219638880030a7628c44fd80030a762a2241dc88f00051c2638485878b0e1c444f78a568e131c24001883b0e1a264c32e8865139e2a22432c9fb0e1220ec38689930cba1c4400189cf146120ee432870906de1c440018389070a20ec45088a3111a1fec443886b13aa278c51c8aab15d614e42688a0b09a61b7c173812925b1219642187fb0e221e6443283371246411c51c492380060e1c1c488410f3221943b08869108f14ec42348658e2229444fd8abc90771c440018575155627ec51e47098e121c44504892287db000c1c183850bfe126443283ec8e23000c1c4838710761c443b088e70a761c240c5893090771e74384858703162542388c7090316252a384c0030a7e1c2441d89450aba1d8417f88a11146556c94087fb02521c44528813510d64ce456989f7142e230e39089ac90771c24001853f0b0e2bdc3b0897926991c461b8817710760642384c0030e120bec4a24709800614fc2ae88a30ff605dc2c3883b03221e748238ac48b0f000c29e8389070e1d8c47343d5a5be0f5403984588b031c44384813a800720ec0018ae91562286441d8581148a0ca40018ae90ec60e241c38a0c8b070b94021458190762ac408b83830712160444284c08b0320ec0018ae913ce28a2001c83b00062b8c2c0879d1489160641d89fb156115f61b487190f2d15de2588eee82eb09ac95f40039076284c41d8add152a05d449f85411592000c507814b113e27b4a7e8ab0800720ec5158a450ee2161c2c180030afa15dc2c0834913c2272413189b11186001cad8493f90761d841c4838710d21fe42ea8ab082eb20ec49f8a95107628ac52283370ec20e241c3854902e928ae41d8a2b0f422b72515c83b1427284c5584a29831624fa509c33707061adc823948b21f5278641d8a4515c6284c4f049e787120e1c3b189e6943f154c1b08188943b080c1009452939f12449388873139d286e356896c9433151c54a4a13891a2a524edc53b1461273e1c283870a7611fa4a2c389070e14fc47348658ac2219445240d381ae034c012488f87120e1c2ae888f11420bec43449278d5a16a2447c389070e006c17f88e690ef0b9c4944875838a0aea433c11910cd20ee41d818f10ea295c51c883b07060e2408b84c11116200c2ea879b14a121d641d888f031e288c0c689231462152c1c28387091e276a433c6bb098918367f0860c907720ec44789ce90770634504883b108f27ec544483b86520d3441d8373108e219c1c183850bfe123c1f6483b911e249c537887715e606343cd894515de2a643b08389070e21d42a4883a90ef249c4478a6f10ee2a62493c79f13de06344478a13124e21dc4984a139426223c3d28a7110ee2a7a509c54b142521de2478876942b011c94548778a8e0e141c3887694270cac1c383890ec605d2506c8690ff2411a4f7c9fb1589279e2a5886893c30e0c1c389e6939f27ec532493793de238243ac389070a0e1c2a4848f105a21d4344847e911f27844e7888f031a25441a7893693c3223c0c6879b129627843cf8944926f26c449b4a0993f624da4f3c32b13cd28064fd8ab693fb1aec4cf49fb87060e244fac1171026414a4f8c2f7251127be501884293d709c47cd49e78c76525a4f0d0a1126d274e246862a939f063c447818d1245223e4f089d3111e1e6c4e749e1911e1e6c1a689d313622b124e9c88f0f52274c51894a90a961d8c4bc88fc93a7136c1ad89d289b7136ca54487790ee4f824edd4a910ef199c43b47cd8f9a11fa4e9c9b11511203e407817e911f223c4e9818f14a1274e44789db15ee0d6c4e949db911e1e8c528834d13a726c455e488f93b6274c4ed888e93bb210451d488f8ec2223c1c48387066e21a441687f9108223ac4038585208e) (q (ReplayFast.packedGroup 6 0x2a7e4358cf691f714ec54088ad0fa223ea548d05327c23542538c17d1487414c6a842419486015c120825d04c631ca120ca430ed2015c12e83290172158467a88ad04821f4453883729487290c29d8057152209741318c7095231da412e83290172006c679834904823412521c0570bfe14ec54088a125a60be451cc8ad0fa2228c3fd885a9367414c6a6485b95d6414c68445ff84ba015a270c3290035015e02b84e10bfe3872414d2851f6e18bcaa3819d067e06c452145ff8e023852270c05709c214ec68b8be11a45138627080570bfe384429d855b11461fec2ea8e088bff20a429d85ff0ab520a629d855b11424b4c02a865d15fe02ec22c81290ab622943f988a3250a224caba8e268f17386c70e90a11c2919967088e0f214238222ffc8a1114649e43fd84b51521138602b80c6890b0dbc05880ab01ca287a17cc5531eee427432e8a38818f155c3db4057818e158445187fb00ae0ace65285911c11015e0638d17123e384c3cc80b91aea381c3b484c70482382468b8db706a2158445187fb123e384c29d8117077a411c17c805684830dbc2a9816502963ddc3908271103a17c451f40579c1e158445287cb0fe6228496988291a2e19ac29d8db702be04a40b18459005202ec24282410566015c2ff8736818f031c3cc84e11a4a346433380e70f163402270c0c70f321384332478b8a76427405d92e115fd199648f8e1e89c3031c3cc8553084a14ec54088a11146229493c92d30ff61fcc5fd84b508fe0ecc7148117208e0bec43484a720fa2a7a063c0c71a3214ec2ad88a124f24b4c2708d250f16427405d866715fd138668c853b0ab6228c3fd885718de293467883410ed2154c0b2836f09c2131c68d8d011a3214ec2ad88a30ff622943f988a125a610944d981170ef6057c05280a1025204dc09684590f7e02ec42d821f25c619941e1897b17bd031e0638bff8aae1ed25fdc66b17f5292e08b8d78818f031c12d8c1a89c3052c39088e304e228fc1018a4a818f14ec540866b11424b4c10f80bb08b2031c060842508fe1384094853b150222943f988a30ff62f8e42b815f022e32a2270c8a50fe602ec22c812902be0d0c2ab8113021e045c05d8459025222943f98a350f7e216c0b0807d017611640a48143033a0dbc84e855317c6131c27080f71326129452b83d70ba6426a270c71726f6138490148818c82220251cc0bb15fd1e2e29e8a390f15156629e855897f734643348e1e97f34084367813a97eb4e743074bf18cce039a4f1d28513c52f9619d8271139a3cec189814d0d8e4b625f0c3372bf92bd679093af059213ca50cc0410761278ea4189e2837f0cec2a88a191eee1c842f88f2703b62bd433e89ad001606fa5eec1291185158e334856295971c545654af595ea19f25edc66b149d1f960ff81d30fca19ea38dc3a508350b0638d872305812e6e571860e95ff14eca3f4af98626088a57bc6211f692bd61018f0a959b074c566477d8efa191ca294af380de4baa54ec1a904450b061608a9c95e31c844674aef98b2538c6064aed959e350a574c5bd286d2b8e1e385e709e52b8628893b095bb4094790841e95b70c54085831294af4fac52b4ad9883217043814ad78aa23dda569c41f083217049a7431d863a088a568cb972bb23752567cd4729c6341a566c72305bd2b2e39087ac9593080404d4a5794ae19f2561c4b11585077e0ef84ee80f70f2403d4ac784522a943294ac5828a2632561c71b032506fe2c681be957f518c11447e58eda19243f24abd8a2614440d641e383c647ba55dc04127952ade0ff833b290a4b0255ad021146d2ace2c5911095630d7c0ff833b25822a943028652950b2a14557c6890d26495a556d44f044d188e31186529557458c86d815923212aa658a891f15f92a9611485c904452a8e49f8648953f13dc3a084ee953b3cec09d469b9e421d5c2f58f270d352a663bf87570e7e17ac97684f2850f09ac08a8286952338a42ea8e3c8ea71d4c2ae49698d9a2a444b44a95882e010420f4a9384e21c541b282e725b20a9c548d3d12675236e28988da909f1e3c4274a8f869e0d245b74a898a161572543c17d1a752a0e7408e7d28c2375a53ec34f0696351a538c3490696341a537c1171cd1299e2998682909f213c364499f8d76142c4cf4a6589fe067a4d0c1ff1341298e1ab954c94bb01049634a5982ce479a518ca31015e009252bc20304511eae3b581ff0f5529569d591fa94a3430c0f391ec949f14ec10f4a4b8f2e0c5c2f881ff0cf929260a681450049095612a8a3e948b3bdc1114a43862608a24f5c2e713d528fe13882e28c93193c324813a946328c401246c78e461c6c3634a2b8d9a16a2025c4630096119a39dc73b0e860a9a147c067051d1e2e3c58a2b0ce63484a308d00947b48d42348ab3245928e61ac95c2946f1824305813a81bb0dac06e495b8232256a518c31308e528be00e84b328a528ae70d94611b7128a613b83169447161c5a841c5838a0ad250cd493298e198250bcfe11fb9284e11182270b7a5132092c01700160492081c01d02064ef22cdc1d30b35283e35d87388e131c24124487390e6087a261c6bb0232130a506c64d0c8e04ea505c6bb023254da504c66b043d280671895771b7927ee6078c5d0dd631824fbc58f23a527be1ca844893db0e94232494b8696) (ReplayFast.packedGroup 6 0x4b4c338842511262db44a38bab0cd6087c08b83bd208e11fc06080a505f60bdc1d98869094e04da338cba10e022e622adc0fd064e004c0c581bf01fa15844519285056e2b5c39088cc856f224c37141bf8ab606fc29f855f1146004c3d0928501fa0adc3b28aae8ab706fc29f855f11464a1407e855b0c87224c503455b81fa06fc193853f0abe228c942872115ae004c4668670856f224c6a241bf837e004c3d080fd0fa60ada198c4a50c860cc20dfc53f0abe2284940917301fa004c0df855b067214fc2af88a3250a12943218a7d0661156e00980fd037e156a252d5d91bb90cc6aec8c96837f0c9c29f855f11424a041ab817f025245cc39089ad04b206fc642833119a906fe390837f037e0b7a11fc4a5002603f411f85610316228c94288931689129629f855f11464a1400980fd094a08fc3d08a8f155f224c6b14a8f81fa08fc5478a070a7e157c451928511252a3e29f855f114249e437f86df25024f1c094801301fa08fc4d6853f0abe228c9428670930721ac5a8423f8026129407e8561114608fc48f92850f42062c48a423f847e004c25287a101fa0ade15b82eb06721584451891f13050ade48f95d9056d08fe00980fd094a062c2b088a30ff61e840168a8f155e1c54174835d25b205140a682710672062c3d0823f1e6e09e40ce8aad03622f92557c56111464a1448f8bc12a022d72547c4a50fa7004c38a87d3025226b42b088a1250245cc29f80fd0f42247c74883311b3d29f61bf89e2940f5764688498393062636aec8df493071fec4f195d907a5254e9428d631ac2190c9508c7d13c633fa48ac893178108fe11f826e91f7260c11b8235225923361b182e515e24b6442fc5f11e4d1fb64498b128ab71584450928122e60d5caec855b1ad250bc6ee47bf82d255b404f46e381722d6a338c0b9112633f2252c0130aae14242528a7c81fb004c3d380fc836b06745068229044e080c18981b50275103e05c8b5c87a7215c65042b7817235ca0efc1df09d903f607e80130aae12941e985570a1229f2137c857165d08fe29e891f07aa2c5a09bc15f02c604a409b812d09ee1efc36f87d7056e021207ec49700261e9c48a801304de23ec1bf80f306ee03f44c6856111422a3c11f8a63081e351c7a580b904e233d2207c561114a1f2c19e87690cce22cc05c8c7d19fe0c24414827117de180439b87390dbe1ab496c88cf12da3bdc9e88101029a265211fc561114a1f2c503866b0cd208fc5d18953017204a46cf89ad189e1b7c46640fd898e19fc55780fd16761b8c6a340fd8ac2228c3fd88a125a649e41eb853b084a293c23f805f081e52a495594890ce22d0c37082f5078653ac823817110be03f43f6440f9ac22fbc300921f081e4892557c91f15521cb412d8c4e931b2abc576891f13192abe2b088a124f22abc4e294a9282e2cca557c56111424a048b98aa984b62aa2547ca8f14c62a666a187651ac12a3e48f866b1d1d2a1e29d8a8094fb0dfc908426f922a004c47d856111461fec45092810cfe0dfc13780bb242e281c531910f139a5532531cb3b0cce2d1a503c91f0cd6298c5d149c3a49e08dc899426f8ac2228c3fd867f242e270c07b809d140e09bc3bd8d50940f247c335877b1d01270e2b088a50fe601f453e8a0704df199c69e8b3b138609ba503ca071aa129f648f866b1d02281e08b8162939b0bd48238d50938b344caec8b46931b2e8caec8dde930747fc1199134922b1e7400948fb8316004a34dc69b153122060b39530816f172405b487f86fe28ca42dcaf51f150a7e34a8aae850f0cbc143428f853e0a3a26ec53b09b920a61ae89cc904f0d3454745a786ca169a3e1c32912290c461a68a06808b0c44022470586960d24682469f82222e5a34ec10d268919061948f4e80271a7432080131a620d2c4d88e5480271244009469d892e004a336c11527bd190600986398922125c703455b8a7e254c2ad8133114227146ed463590ae32ca050c84b1f6e029405086350c821f0a1ccc857194d0e5e1cc83970f8517fe07c80028be757f429d8b3a85f30cfc17889e284df14fc2af88a30ff62284940877b208e029417a954d02fe04ac00142578d3a18e4319887f0e0909064358b4a8027004c87641fdaaea38a202bc85710d63202009c0130482015c2ff8d391a6214ec2af88a3115a4a143e889071a0a34cc23d895b1a6e27ac679401380ae090426382f903fa004c42d853b1502228c94287fb11424b4c93c842510ae49bc8298c7d18f6260c08795912bc653ac33895330cda1a8441388808027004c12b8cd50e023332009c53b0be6095c00941fd85f223ec5fd853b150222b43e888a3250a1fec4508425041a131c194926f2b12414c435810d021e028453e87612a663dec48388690c6a1a7c41381fd04de17840be95bb19fe052c84e898d01ae20a253ec17d1ac523ee47d834b065226bc748853d2ba129c619f89e290b731cc0488d4485f30be412e8d450e0234f217cc53b1502228496982f9115a1f4445187fb11f6216a009ccdf0026156a120c24100ae29c453e8d310a76157c45687d1150d29f61a58c030a76157c45088a324f21fec25a8a6f24dd29c6120805714e229f4601cc030a7a26c47404c03865257425fdcd47012714f4049855e94e3090402b853b1502228c45687fb0fa223ec5384affa0a6))) (q (ReplayFast.packedGroup 6 0x4c0498865172e2e2c2b0853b11462bc419c8b3b0f3a2e5259dd285112e4ac459048658126004c29f855f1142228c94087fb267221946ea80b91ace0ce459d8bfb19292cee3ce92b11ba521964328b018b061fec580879d199616447344b018b060b9419c87fb0aae1eb459d8ad7118656dc490814d013a027c5304865a50a02e46c9879d1b22225caf88c8288eb004c0498b01140e49a444c84751b9614f4383855d10ca3622580c013012630542b088a318262c043fd8b8d964216445c64c1586b630542b088a1250249e49e386ff025230ac44c86df135a52246e54c2ba95202e46c44c158eca396a23ac35b291e11d4a924c139726538c5b14c0b951e2282580c53d16023026450855c980721ac5a74bfb8b22373259dd2851992331c950893119052c5e45188a105ca51043aa8b94960314f42c18f4515e31c1c5a74093892e024a09bc13711662c0209bcc9f192e14ecafd4093967604dc009809304c6036c84e8561114622b43fd87d115d62bc2049c137162e024a5f1c8931afd2cee04981370026036c22c81290316158445188a50ff61fcc5f18b178026036c22c8149213a0dac59d4af5894e21a207ec53b0a7a387a049c497002604dc07e8b4901b642740498af48c6b17c488e814302922c5a07ec497002604dc5a4818b17f632cc31a863f07aa029c07e87fe97f7004c09b8b490a7a157c45187fb10ae062c06d909d0a7a157c45187fb2b66228493c9417194d2d261b580db223a052484e8b3b83fe4b3258bc343256e06d2580c0911bb92bd61318ca11286337a578d05319312bb64518a86951f0dfca204911a4f24a049e3891102523d32523c36526d927cea0b8b749377035406c8024932b09946094137826e43b24c6c2e7234525be4498e1c91932e840488b22914f215c659905319bd21cea0b8b008d331ab4a5f44a596ca538c5d44137826e1e845478013094a1a643d38bc08d3312942acc53d0f4e1efc3a2868b1146534c5ad44a58f42129429f87a707aa1d1467788a30d161fec4358db2894b1e9c29f835f0ab24a04a839339062a07fc57a84a48ab314fc450874487a7228445192810ff64ce41e94137951e004c09b85590d3221cc59686e3892e25bc42b46998ab20d7c19d81ff0d321da424b879d131a103a34cc1ff067615645e08bbd1742154424b92710dc6228c45388a5250a23243e587ed0c0252fc34c873690e71e74137849712dd156629e89950ab2266443994e307aa2c6a4ccc7690a7a0d7c19d81ff1332538c383898d169126665b5849701ce199c5cf455996da15645de49958a7a0d7c12b87bf067a21cc2ae88a3114a1fec3e58857162e0b941388afb0c021cdc39c86df0d5a4b6415393d1028a0482439c3d516551efe1ea8b2c84af0d7c19d81ff0b06095c00880bb01b209e418b893f04ee06d40e988b50cba1c1c2ae887316a1095e3838b5a826f14fc5478013167604dc12b87bf2bb2157445187fb0f3a0f4a3dfc53f2bb212961ea8c9e84af14fc12b8769067a1e74252855d114622943fd87cb10ae2bb413882e50f7e20a40b4956d013e05349c147bf8f3a0cf4172827106be2f6430087370e721b7c3569317135a3bdc9e881d1028a2652252c3d519d9095e29f82570aba228c3fd885719de32343b58ad711862bc419c827105ca01d412187bf132d04de29f801306be0cec0ff8137094a1da42ae879d155e2636021883f9e5a2664317864d000226ec681819d01b214d2252c013026e0cec12b89f3002607fc29f883f2bb22634252855d1826154424588a7114a180446487cb0e6e1ce434cc6df0d5a4c942bb865d09fe1a640d9941c907f49a441f8df293e757646b842578a7e27ca09bc1ff06760d7c2c182570f3a004405d80d904f20c5c49f826904ee06d40ce81d30446092c0d2865d2a36367c09b927093e7291c3a24257855e14fc263855d1142228c45388a525a61fec46487cb10d636c46ce8db313e610942458ad718021974300847f0e6e1ce434c85df04ad2cee29f835f16762284451928124f2541c3fd9339278e1bfc0ff886b10ae04a436f8bfb135a1d9464b4bfb8eca321259dc53f0e892c5e435885716312bd61748f4a95db21ac42b8c8e957b04cc1a9866c955f228445192810ff64ce44358d72951f125c49c889294fb0cdc29f95fc928f125c2b048cd94b200922acc4970ab119c63fd8590880721ac64143bd8aba03069658590802703040098947077a34c469d853b0922158445088a325024a142018d0503164ce459c44038f4234dc3ce872115ae34e495088cd19e50ef64a380c100260ef43d08e5f24e2228494091730ce10ef600980c1128e0ef40c5825b160d0ef61ab83bd080617ca1dec357097e396c72f86d52bb2556c4518dcb02524a1439083bc940f12445c549478182004c2b18d310922158445092792952251a339c673291d251e0c58b388fa721ac679467183162e5a2f9ce5f0f3a39722adcb8b2bb2372a1dec9ad25423622060c497018108fe1e38abc837f42845cc40fd90de51b2060c0c1037e03f4009818b168a0cdc2f940c1802603043d081bf01fa062c11f855f064f14ec29e8ba2847f228c942891f122904de45092d3149d03062ad81bf047e03f4009818b0ac2228c94281370a76030209bc89317410306193855107ae158445287f311464a143fd88a11066) (q (ReplayFast.packedGroup 6 0x1fec5768e1684af0bfc0288013081e062c028853909ce1dc412b44e78a721574451928511424a040ff833b06d20adc44180bb04922ac40e8819d04f209dc3d542b7892e0ada207c40f03162782207c74511461fec1dc848b17c202e43ce8da685ff014400982ff09ce103a2fec86b17c5139e17f85390aba2284451818b110e1fec4c28d79087b12a4823877b022e139a207c18b07a735ec60980b885ff0f4c17f85390aba22943f988a30ff6090458094a5022a33c217fc5390aba228c3fd82ff130614e42ae88a3250a1e7415b42ff8a72157445287f3294a2c042078b010a72157454b82ff11461fec21288e709522a7a207c11519e90f4e1e989e10e890f4e45088a325021fec61583d309160ee21e9c53f189645cc1dcc86b1b2d07f64358da6814308145234051923e07f40098051014214e42ae88a30ff60dc445340a199c62cec1ea405180a2028429c855d11461fec194904709c20d246f240a193aa0f4a028c3b9081e14e42ae88a111464a043fd95a90fc601443b48271065205cc823809d014224746a840a1968e0c2494940518a72157445092812b521f8c45187fb04e20ca40b9809d00a22c540508bee80a30ca429c855d11461fec0b9809d11424a04ad487e304e20cfc4e280a11ac60144173861281430cfc0ff87891239014619f85390aba228c45092812b521f8c45687d1138a0ca43fd8173013a0c241b982ff068e49bc087810d114a1f2c9428d6313a2254c6b08f7b0eee551c357843d036206a44738201094e169456d805101421bb42fe8736938b2f049588b468fc70d2c270440f84e221245da840f1aae247406d82b0881f0d2c1e9c9b11d2d0eee138836702ca0c5c100833f1e760f4a1dcc9c5155214e42ae88a111464a043fd95a9155e0eec06d8011155214e42ae88a30772122c3f18e90877721ac5ae43b9938a14e42ae88a30ff62abc45092812b52103c011865d0a72157445687d111464a143fd88a125a60ca4435926f06e627e46d98d9f021e0bfc212847f11ce0eec1dc84ad01412abe4358cfe955336a443587fb11462a1c74349c5869627144e6c53909c127164e48da893330c5418382a6923f04440fe49158b0e3212447c5871b3921de366887689cf130417d84e68ab326b4467846100ea4e049a2443b88761302235c1d31169115e7fa88a084df342c99c8b3e83fb004c2ab846b04de538471881910aea125c1ea88a3114a293465992850fe636044498e3d08ae371409c81fc8903045c71444578ed20cfc0b2836704e2238c79d820117fe0f4e17386cd1e6e4f441f485a525b109be009818b2b5e157445187fb08ae12042ac872907a609ba394c37f0085156645187fb10d62abc5ae44818316054cad784810aba228c94289c5160224543d389c516022dbc09c8729162e1bc41bf918e88af56bc240855d11461fec4358857250a156411788931872095c1378a9705ea411c66f42578aba2284940801108ae095a2acd5af0902157445187fb0ab22d1c4e68a968ab3125c5808aa8890356bc5da874507aa22844518ce325021fec99c886b1bd636a42c18d5704b63182235c0130aae14f42ac8191111e157445088a324f24b4c2bf8481092e11ac6dc448186ce14f42ae88a3250a1fec45092d324f2059442b886b123e036c24b846b1126329c97280110cba35fc44d84811c71247e29e855d114622849699279092e247c2358d18911f14f424b8745123e0f544518d1d19564a141b580db11264b94717865d0022039c6de45598a7a062c4478b970aba228445192790ff64a142bf8b2310ae125c48f889316362ccc5b6855913312c8e29e855d11464a143fd88a125a649e45cb8857092e11ac4498b6704ae2c8a5b3c53d0aba228c9428b97114249e43fd8893092e247c5a287a71686521c61f8b3c911f062c29e8b67031614f4447874507aa228c6058b270ff6160c615488f8a7a125c3a2891f1142228c59f92810ff64ca49e3886b111d313e977815488d71d8c212866708d64aaa61ccdb31ac6160c6774bb1989e04cc24b856896cf30e43b88c5d16ce125c48f94e3167e15645d84c5d8aba228493c835b2bb25494a6080bb0cba125c48f83d51a164dfc64d4c398aba228c9428c4f2bb230e2627cbe11bd1312e5268cf89873224c5d94c3391262db2615c86b16a93056abb86e91b812dae2bf8b331faa2daa609c48b1c2d2fee04380f69307122c4c14b9786b62a5a58bcb17177d2d2629c8b3b8a763a1a58bcd611d462c061ab8a9695e30b944f14a778cce3b22503c349069a2d8a43cc34d14ed2196aec8db690930ca429f834d0035156e965927088eb21ac6ba40939c263294704853d0779004e009809308ea156c06d909d10ca281c1948af1109221e49388dcb069226c404992711ca92bc67c282631929281e1b5911d0252329419995f71c1121960098b490ab51a7e34f8b728ab743b423ac18b012611d43d0855b172e1e8443292711cbd219629f88a111464a043fd933910d637546c987a705d20ce413886131ced156e23a80130126156c5038b8b24e2199c45180e70ff62d8c60187a7162d156e23a801301261d942ad87a705d23974a20943911d6225c65f46d58daa17ce964889688eb11d44328093140e57642f984911b9517ce9348093140e14fc2ae88a3250a004c24885f325422c046c4486588ea) (ReplayFast.packedGroup 6 0xde24b84e703fa122c028803706ce11d41a0827105ce0eec0498969118e111a23ac0510aea228445188ad24f21fec3e884752a0a0d3ca448d88806f157c43b810d172e15d401b8b728abf2e5c5b9856b169d139e0fe80510aea228445192790ff6139c374838b2556381a273ce0f20a6399224bc1fd00a2004c22bce0b0b0e395a0fec18b00a2004c0fe849700a22e5c2ba845716c5125e29e8b8f1b9e534499c41fd891601440fe8b970aea228445192790ff625046018b390b062e320fec0510a7a004c5c781fd0f4e39aa245c01300a2122c2738575114249e42bf88a3250a1fec2af86390bfa125c6db46399c22414c73345fda50a1fec0b28941112e125c23a8d17194a09c4949833f00ce229a2afc18b0915139e736853d0316382c1a795d30d2a03c224bc34f2a661a24a47448b80a2122c5cb8575172a228445192790ff64a142bf89411806225c5b18b391642160c34f448b8a7a0144009840f1cd910f629e87f90ff6200c93c88a311ee5304a1a855e881f1d4c730426f840a0092120c2e7126107f61ad94e30e0e1254aad8dcf070e36320aac11523b1015e09c813516bd014602b8051002605542ba88a30ff6414c42b826500a22f3a0aac6e304ca2f42028c01300a2015c0aa826f048209940fe840f0a72157445188870ff6228421e83b917cd120e1b7870908b1103e02881fd0026015c0aa826f0a72157445687d10482228c44387fb11420ca421e886b2b123e1404e840f1ad607fc1b78165068624fc95388c11419103e2ae83d591461fec57f42ff869227c47c2426f892e09bc12e82ff07720f4e1328be887730dbc0b2876b09cd0bfe1328849161909be137834b06920d3417f856111461fec1dc89230a76312c06d801085ff27843838b5484df0ca4ae5415580ae01443b5801302aa14e42ae88a1114622b494092850fa256a413782ff067e0f4c0ff83d511c60ca47c2899487ab09943f643d38a72157445188870ff6228421e833184ba353a17fc5390aba228c3fd826510d63002137c53904dd0ade1a595c683fb07f402b4241869627320fec37121d905563b5824102ca0dbc15b81ff01b61164124807502aa07f44518a871d0a0ee49598c2883fb1fec9428c2903f90ade17f853b056e2a0217fc25d1a7d0ade451928504ba0bfa120c9e1048209be19595fc84af1f8caa3424190922eca09fd2fb0cfa17c4467413786fe461202bc2410026015c09b85390aba228c3fd88570a72157445188870ff6228421e8ca8826f32ac207885680af062c0288057048209bc3ce80510f4214e409b8be10f7d04de29c855d11464a144509281152e04fc17a82b704ae122c09b42b78a72157445187fb10ae2a5c17a85390aba22943e588a30ff657f46758bd702e218040868a1b0e7109be12080510f3a004c4f0874511461fec137885714fa3382137c857164d015e120801304de062c1e985390aba228c3fd805684df0904009826f0a72157445188870ff6228442b843d10d6321a137c9e104de22cc3838c8884df0f546674257866223220e2c3510389090612b824104de014400990ed056e1e6424185390aba228445192d3250a190c09c863906de05943b585fd03fe036c62745fd8f320f3c24185390aba228445188a525a64a143f985fd0e52058403e86ed204a1d5c0f391ee8e53224c61246ed80fa1d6c3ac95788c87224c6e1463988b202ec076863912de4644527865d15710ade02890ed06de05943b58013056e139e0ff80db189e116215bc01300a243b42aa836f067e0f3c15b84e68bfb04a409c84591a0202ec5048db8856f14e42ae88a50f961fcc450883305e217f409c82b717be308c1a88f010e6a4a2408686ad116d0ade0b0815f00fa043415b45fd9a02096c60244e79a3a125c2b088a1114a4b4c3f984e708b204a40af81171c41139e05d8bdb1c2d120e3768e2e856f40947f08bf484df062c39480510f3a09bc29c855d11464a143218c330272004c0a988a50fe6125c1bf87ed02c2461c8c281f309064622137c18b00a2004c3ce84e71766125c3808ba48483095c028801304de0f4c48f853903fe0db42ae88a30ff64a1415b95d90482059406d8459049217f403a9425062d247e1e985390aba228c3fd886b19e21e2612d8bf2856f21ac6b2426f84ae09bc3c480510f3a062c29c855d11461fec4509281056e2a5c44182f501762ac404e81728f13004c0c589e10e8a228445192810ff6248c99c8c2a84df095c028879d002609bc321818b056f14e42ae88a3250a0ada321c5390aba228c9428b010c8509be0c589e104de1572273c53f176109be45088a325021fec13783b922e630aa12bc0510ed6155c12b827109ce160c48e819089cf139c00987890a72157445188870ff6228421e8d1b11cf096c60e48a7a50a1fec7c047e38ed60cfc471820106d209c40b28f3b036606c41fc85a51326095422c47899a3a096c60f46ed892e1c0471044e784ae139c17280510f421e740c586ed0a72157445188870ff6228419f89e3087a2eaa376c5390aba22943e588a3152e2c0417a87fb05ca0cfc4f181711abe04344b686ad297e2fb2273c25705ca01443ce89470026228c94282ff067e278c12d8c5e85ff224c6aa425785fe004c12b83d30a72157445187fb11424a0427380bb01b6220c12044e7a50a1fec00885fc881f)))) (q (q (ReplayFast.packedGroup 6 0x9c43d38ea90b221ff43e58c670d324f5a0afc19101fe057c1c487fb0b221c420afd51902bd03fe0c89519038e0a2407f86b11b4103fe3d38289067a0ae429994b906fe0984a2087f9065a03fc08a816d1892199c7648129159a083c10991b925ea46da358c591151e1fe215cc37f28821fe4130885718790a266d787a71d523a7408a85910d761ff4418828918cd09b624a8e8c83f704548ad41c7832254640af837f02461bf408a867f29ee456a0afc2591ab903fe63191c318b5030e0998353138e057c0e3850b0fde1fc437286ef250207ec443817b098202f406180ff072d071e0998353138e057c28587ef0fe21fdc940883303f6221c472817b05720aec26086b1017a030c13681c7072d1ad635a8e0c8eeb1feca168cda8ecf081c95c47458a66566c53386d10cee001204bcec50a66116404b80e501da19142334739834e2c3a394d5cd0f6915de337857c833f067c322864b14ca1b243658576833f14ccacd88e914ce1b4433b819e8e2309646a547058c8a192c1fc42e38642090c17146fd84b233ea376c64b14cd033613180cd19d20d3c37646fb9682291c5ab40cd819a098c59483290df631dc06d8459025257dc66d46fb86961bb64d88cda819b0dc406646e3a7fe0b8a2fec32513fe17f2186c30d0a6b0c5413a85348d8b1de48e346b59a3e1cb470c40a58a960ca41a7876302fa3d3c421866706020292357c80b122114665cd8614814b152c194834f02fa56c418888251082029407c92810006060204ac34303fe0894953836d0ed63cb40d980950cee19d446585190d051a7e1b495208cc70da498b92d910be1e5a321c1ff06da0d0c00880e501b204f49538aa5127e283427f81d3132118e60d9871123a918ce36485768c57099412e8bea83f7109c331863303f61d9a2fed51506e60d2c5a0419b9fc2111c30741998332066c2f045b18cce007a2bfc4250cce274a2b5c5412999139e334801e8913109424489ee89c319a4212848d019218aa26bc54b0ec62bd43ae44adaa2628ea1f1c3e30799125631f80a710ae5164225448b87f21e5a23ac5732425115e14893f4888f0d0c32685bf0f05103eacb852c88070bcc52382f087c7258c15943bb83fe0d9451442b38bde4eac12641fd884217a420c41eb8432168a0aac15510d500de15980370f3207f41dd836705661dc4201827d00a204e429c8575114222944568833111a1fcc3e587d115d6383c378873525323c0426b873709aa0aec0b0811300b207ac2d583e3095a021436288d10fb507f61dd836703fa01446db83290aea228c3fd90471b990eee23a836788ae0aca17fc8a305ea5052159c48b081e0bfc0fe80510aea228445692810fa20acc1dd836715d638421b3c1390aea22b43e888a3250a1fec45088330e62100c13e803700a2004c4838a272bde212c2c28fb71f46044c2d884950c7a18c41dc8d1718320d9c43a43bb80a207f420784e085670acc1dd844724da241c5b1448b881e11d60fe80510026373c705834913623982207c2ff0f4200da17fc1fd00a2004c207848b09ce04e42ba88ad0fa222943e587f311464a14450888d106614e40af8161005611d439a82ff0de2384451384d70e6e0aec7db86af0d6a15aa23ac4751c1d139e02881fd081e138600980370806122c273857511464a143fd85391ba636dca9984e10e0a38fc1dc8c9489cf15d445092810a72111c159832b140e006a245cdcf1c160d2427384e0881f062c009805103fa103c2ba88a50f961fcc45192850ff6228444688330a720eec24595d912562e545c983370b0a1dd47db86f102261abc35a82bb09ae1cdc0b0856b8bc601941f181eb010a1f5c31888b0891715d445192850ff6374c5b18fb71602212c3178d05013a4b0436a8c94881f373caec840e880707f402880130806062c2b58539130a122a2b5cdcf1b1a294c705448b9ace35d423ac34909c10eee09c813516c50ace4328b7283fb00dc02880130776122c0fe84750a7215d445187fb05660ca4829801b069609941318cc104e21dac48e8be68567228c3fd879d05661e74138876b123a345c12d8c1888eb1e747058265187507f61dd80510026115c23a81fd1b19139e29d8e5689170eec2ab819108af1e7401b440380a2004c201857511461fec601886b152e0bd48238d8a88072e3c29f87071b190eee0098051006e0eec201857508ae122c2738e110abf099462044e791464a1412b849511464a147db87fb1096084c24bc2651795125644b8ca48917004c02880370776100c23ac57511461fec4358d7504ca2fda22bc3bb21d9111e5ca95a91c21100e7368e0b10922e3c0fe8d8d080639ac2008cc309ba395a200c70f132610042f8827102ca0da43b5881c880739b48508e6083fb21ac3fd88a303f90eee0c5801300a20eec201827105ca0ce42ba88a300a2184c5ca8b011a72160c66482611881100e0098051077615d445192850ff6300c54b8b0105ea1f4c43581731b22027444b877713b2100a1ddce6d0776103e0c58b8e877714fc20741fda4e2395a01bc051006e004c73781fd1c2615d419488a30ff629bc0b841fd80a200dc0fe818b15a10d9e37b86fd000d07f601b8051002639bc2ba88a30ff621ac6c98e690b22332c2c18d3b04b6310a01bc1fd006e01440098457012636dc02885871b95024e1aa86fb0929) (q (ReplayFast.packedGroup 6 0x52c1948d09062e34f219ec22b02960ca46888d45062f0d249f8422b86e21cc45ff420984ba08ac10483171aa615d445187fb13650c5e3cc823f11461fec9378a5b04aa100408b8d4f09ba31d212ac255147215d212ac94b1362352211fc55d0aea14ec69f42098412228445192790ff649bc5488a5a84570974115814b043e1fec9378a5b0a76157445687d1022e2bac684421f9086228c938821e845708ac4f58d610b0e350a115c3292b762564104421f95d6341a104c5790aba14ec6a3409794c215dc04b8ec5028212da069c5a901ae1b443cc855506de052c42782f101a6264a06bc0b5125d034e05a8651068208ac0d8802114ae08042f7821e80ab0154386849f09f6243406984590292159c23283a506c210c4239820908ce08fc33e40d3893e035c069856713d9052e1b7909d15ae1c840a58254850f14cc328872884d30804239421f943e0d8427b84b301a507ee677875319bd07e62ba88a1114649e43fd838b1485071e1318c84836b068c125417582fe06040b6c0bf00b60fba0afc34506410376adc90da819b2ca439c8b56810302240438024801303341a18009016a19442d492a701021e74aed80dd0536057c07a8fd10cfe48a434a921682bf020406683430012008418785a90ca2576c06e829b031602d410092a70f3a3f4433f87a7243e142424f916d01ee102480a80e1204a55547ff40dd8102062c066800901020d0c05a8651254e1e747e8867f06fe048c0fd8d9919f62d5c1c68dae810303340048343016a1944953807e801303341a18769001202040b2815f03fe126c06d836b1342340c4e582491e5a02c40ce85f100ea283406e84570a22566a0afc081031601fa061c0b11345020600480cd06861da40c8808103fe010c1af883e8103064404087a70f3a057c061816c82bf343412d8c108187057c7548d5d15ce39cc74e8117018504b6139812081030334004808103221e74096816d9682096c587412d8012033404082e50f4e0d0c07f816d0712221c3fd812d0d5a1de40ba82a1277e071c0da877b1a96096c62941c79a6a096c61e41b5836a071c08b825b1a95071e8ac844522a106d6629811721f611148ac4175819a089c04e80ef0ef621fc629416d9aba096c633412d85ca09c44b693d12676048447689ad002e43ba040c76900224a4c06c827880ff18ac68f825b18410026004818b0f4e00240b6807f1ade36ac5ab88990f3a36ba03fc07f02da0024040835f019a07fc096817504d606d45db947d284506d61aa85d10d6a2e720bacb692a0e508a0b6c00901020d7c06681ff045e0d0c3b480110c86036413c83bb127e06d40e9816d0df63f146d7416d819a0024040835f03fe004406c8279062e09a41a183bb033a088c0d2951a825b05d475440818012062c03f808119f636bc5ab90870d31020603f886b0ff249e40408b411776421c7ba408180fe020403f86b0810321ac3fc92791fa2530203fc79d001300240408d7d019a07fc03f8dbf025a38dc0c895d50936036c1b58e2b0c6a0922096c26b019a07fc1a1836d10d6546c0e387f9034a38aca3e8223090a2dea040c00901021e6403f94af02da033400480810f3201fc09694af03fe064424d80db06d609240e1863506d60c941b98749108204e419e9279282e3a0a096d4af0259020604087b4825b27246b74081801201fc0408349025a05b64d88da0825b00241b680cd03fe064406d8459049204a40e18748810303340ff83431ade272417e8eb32a36059406d89a1034a120c242822280ff03341c780108013132410f8dbf02da347c3cc8e371afa09ac33488ff1c561d8c08a832f06a20334a8d81710ff21ff42f0883103f20a1c2dc800909f6048c33f9168801329041068dff1c460cbc54d8ad50102020c03f812d00124d0a0b6c21f099236fc0b68e32813314b43be809882db05b46be44c9843e3ab4372421f8bfa13843778d1f1afa38345bd81150cd20d643b195c50ff249e49698e190a8e1094246821f08fe1e3443480bb0992427471546ef8bfa0d3c372c25d0df91ad6a7a948889c317f435a8e0d1a3e0d6c2708e188d6b152ca7b825d1e9e0c9467d45fd8bfa1ad43cc825d1ab91ad63cc8e368d633574746872d1ce517f62fe86b11c6e38cc68f8d7d1c1a38645bd866b10d61fe496986b51c56427405d8e23133e087a35ac86b0ff24b4c2a081551e56087a358c6e504ba33ec4e482fd0d6117f635a834d0bfa1bbc37ec9c919f51bbe51286ee8bfb05dc72c8d8f0bfa34d2377c72d1b311b9612e8d588d634afc6a546999b1e13846cc438784ce4ce219ec12902724474750432d86b61ba428242b981aa53a20bacdf102ea3a72144ca590acd071e09c815481ff0b94138957b0c1e1c0c2f388ce819b033407f81c7031632b2136c3332bed071e07f818b019a0984610416d82ea388a07fc0cd2a3203fc6568b290f4e05b4674854b06b603346568ce526820d7413882e51e9623745e9860119b6045c4e383870e6d05b66458ce925b653043ba88fc81ff03fc1308b0e81ff06443d3951901fe54bc0b681c71bda3e4c406890329123a220e3c8991bb252a447e87fb0b2237820b6d51901fe37c409983332bee3a720afcf93101a240c44c94c31ab103fe0c880ff05ca057c0b694410ff216441308c5282db064407f95191d3a09b4739853305ca) (ReplayFast.packedGroup 6 0x68427f8366800b036c22c83410aaa0dac0b287790c9619140c98677132600142fa856d04a60c5418b419386821de4325864501b61164299836b02ca04ec13a8317016615b438281930a4603dc1b9c04108c50d9e4c985f51259082603b8208862f4cec05b82aa850f155c281827d00420ee406d8459090e03d424f856107c6228c3fd82570aaa14cc3b4836b02ca0a1cacd88e90d4a06847f0844d2b050a1e32584530c1a560a12bce450b2232e2009c27d0042155c009819f0f69034e31286548043008402a8b0101a6014402a8021050e1e9c18b8256867b2db40498bc084af095c2b195ef17590c5e3d0828796020ce4143831704e20b9419e958b0ae90cf614380370aea095c19e88a1114649e43fd88871faa2eb42c89037124e2cba19ec563177d0c5e18b8bad01262d9218bc5390aea12a44509279111a2dac5df833d16dd0a1e19c82870aea228c27e84c70aae140c0a995ef16ca04e41bf9186850f131c2ab850306720a1c172879d177a03fca538b1285372eac2c88b2c850f14e43ce8bbd17562db42ba84a9062d008602a805101a6008414d8287097e3a14546805a85370a1c3ce84bf0ac63a1a143c25b1619095612a8e9e8043034c143802100a90a4629f95d90ea63edc31e8c98818714fc2ae88a30ff657646f18591193d00861b380c30041032621e817081870d5c29f95250aba03244518755070500861c7837301920eec00980b506120d5c29f87690b521944010892f0da20a44aed80c3061e1574aad829b114204a493c94c517ca5764a618dde871f0dcc064838e8777158c748438f8a7e157445088a324f21feca61838b9d02164466b436786ce0dcc06483572ab604a44618383abb2281402d437386ae54921b3c79d06ae5494064955b2bb204a44618ddc850f034c02a8051050e1e843d382570ac60d860098bad0baa045c3a987010ffa200c2858487111223dc26088971f6e0e4c597862f22d90a1e069805500a20a1c1b08367175220043a94367a142096c585436184b62c4a0dfc0c1174206fc5cf40c189ba49c40608baa850f1e742b1825b1629095e2b18bc08483225c58941f98efe077a05ec591194d025e31e833509cd016e1ab853f2ab654942ae805b017a228c942889707dd015602a8051166214fc0fc8055012e0144598879d19fe1d9467a409780aa0144598884919e10156028809701a61e9c3d0828705d6015429f855d04ae228c19c824084af14fc2ae88a30672278c12b405580aa358a143c7a1168e14f43d38b450ea62cf212bc53f2bb215742f98c6c81cf0904451409780a2034c04b8b4315322d0c29f83392bb215743ce8d0f114613f46af40978aae025c07387ad0a7e0d9c19c8257016a19442d480212bb60a44187892f05360a1c07f855d11423d2c6a88bef022e18048ab4287abb22b3c3b28d1284af14fc12b835d04e20b942ae88a111463d2c3fd8c7d0b22354212bc53f2bb215741b080c11a11039e04b879d0a7e0ce4aec855d1146039c12b8af12142342212bc53f0aba228c3fd95d91a9e344482382f5152e556c5ee8d5481cf14fc2ae88a30ff6576419c80e704e20b943098d4f0b2231ea04bc257012e2d1212bc79d03372d1c29e855d11461fec59e8b47208e0bd4531948e81cf344436a8c6c81af23e447640d380a243b204bd0a1167901563b28d4480a3025c02a8051031633c2028c0d303160142069c18b01a60dcc515879918de34941998d190cce124493880e7114634043fd84bb10ed034e69080d31a46428468d40d38aae034c69282870a7a31bc1de8d1a81a714cc690855706de155412b8c6f01a6346c2818bdf0336035c08b860122cd095e68c82571a3501460288d1686e73464691853b0ea6346a1b0cc7d18f2538c63640558316015404b8788868b35fc6bb853b0ea635e2115c59f21f24092104c38308da264a02ac209012e0152069c55701a6004a0e2cc1d183e57bc612405580aa0d142ab818b006e034c3db80b50ca208ac2ab87b7006e16a43568361114a1f2c12d8c05183e1cd461140d381a61eda02ac18b068a10043cc805506c2228445188330ff60dcc24888e70e02411c6e18e2f184a0bdc0e243739c3a175470a4055806e1e641b9853b0316157445287f309220154317898704b6309202ac79906e612440c5805511ce1c0408b8c2512f6380a1b9c18b1c3a385438085d50932200c6fc88f7290601521b0c57513ce15721acca790ab90d160c5825b06890d4607a93c4868b09645e3433d82721bc426a431782721bc494688a084af156c2c8423f982a2802104c097041208fc01b853b0aae062c2ae88a1114649e43fd84b51c5216441438cb2847f082404b818b047e0d6433942558b2233ba11fc53b1c7a1d4c7144209812e158c104421f99a6538c64b42098316387a0e2c1390389052eaf78cde812f025c0a58cf507aa49c20fcccfd0ea633da0a5c34b06524fc41a580971362365204bc25d041200dc194814b03f2087c11f88a3115a1fec3e8817315d6027404b865104aa08ae3f18226812f14cc1a085550ed6059404b826318d9087e0fc814b047e228c45687fb250a1f449378aeb043e54cc23d8e3f1a12095c63a421f822e353a0fcc14b03f204446ab414b86e208ac0a5831701a60cf4501821e867b098c63a43178456052c19e831708f64a1410f43178456))) (q (ReplayFast.packedGroup 6 0x8e42a88fe50286198427f84b109e213dc28483f70565050e1b6878f0e2e050a159c27d0042001419c836d06fe095c2a8819f0cc219d427f92bd04ea12c431984f109ee1ab41f883ff08ca0e3c8eb810d04bf037c0618b12847319dc38e8660825b155c3d687b504fa008411e812d04e206f4299837f06be0ce49eb82390d9603b40d08723117a068ca3991e4847309c40de853306be0ce436293d70d96068439188bd0276059c295926b08ce4da48eb41a184e20d7c19c88cf135a074c0e88145117a05062b3809e825b06842ab87b506fe09f4010835f025a001413e80210c2a0504abe80e901de03d44ba8fbd0772104c2d14141ab6a0a1c2ae88a1114649e43fd81dd0d5e16445ec412d8342155c3d681bd0f6a0dfc13e802106be0ce40028257025a08e427994032afa05041df859e8473127c1e394110c1e409407783b8843f087c11c887d2bb2379211cc4a51759087e10f853f10fa54942ae8353114619c4650421f864e157445088a5043e49e43e5873725562efa0d0c5570a121eb40de85330f6a0dfc19c823d04fa00840d0827101fe1b1411c862d0d06074c39188ce847309c419c8239074a4f4c9a288ed135a3dbc12182d08473127c11c8a6d08c906f62c5858d0dd9068613e8021000a155c3da833906be0dfc12b8509093e1eb4299812d037a097c9eb81a126aa10241c7425f86be0ae418a827304960204381838e837b127c1bf835f21d206f49aa838e825b09f401080050aae1ed419c835f06fe095c3d685332b6a0a1c2ae88a1114649e444381dd025a082418a93d70d5a06841c983a50d3a13120d0c62d093e1de436581a12ae22b8423283c70a46039484784f6825b001414385570f5a14cc3da837f04fa00841af8339037a0e4c1d287d904be1ab44d4812d05510a1e6068c5518b22264585425fab6a1574451888721f506f687492b7093e097c0de8239083603a404380ef259a119427a8ef684730f1c11c826fa4d619e212fc49f0166022423288d50835095e9c693d3062a2bcc978424184822bea129c55d09520eda0eec1dd1611082694095072b8107764398b14838b09c45238067054906dea0a88a282c3058461741938a7a2d22002c005006d06261f0924482c3301c0498c368293144ca4d414383463b320a0c49f0fb2106c088c0ef12e903469958524818f0e2c6224005800a09f4010855701b6062c12980c704e227ac17385a7272e03442aa889f0e1e1a7c09481410cea24842b3852508e6169408880f712ea3ec2088c557090e127c280875f0c224e74086846f0ac10346173827104a61ecc1a085330d8a1ca2063c11104fa008406d80d108b204a4002879904a6062c1b58557018e181432a93350d86171c9788315060e3bdc155875b203a4f0499d93c3007a03dc24f81dd0291044613e802101b6034422c8253000a0dac978830702220c543ac874b27a24f4a088c27d00420dac06d80d108b24bc41838129000a1e64129818b0aae04442b6820914be064c99d81430a020eec3a7901d05c20aac12187d92b0655e40e28adf1859052624380f302c1050e24f814301de3ef40408975060e55bc7be4143883e106c3ad874d1ec90446474845906d640847738149028619dc27f826f17f20e9c0db40d18aae062c3d985330e52192c13e80210ed20014366834104a6036c1b581650a6a0c84159828709321d6c3ac8743062e12ec0c4851d0a6e034407a80ef06e6527a068c25f0556043425b825701ee117cac1811101a215d40f6847b114504466fe81111c99095e24384530ac2560c45187fb04ae11140f680d084bf09f401087d91e62560c231849b090e158445187fb04ae111409c844d04be324a25dc56d267606f4155431784fa008412980db06d6059424f8ef3152a0c5c03e80ef12ea06241558537021a12de0b187f3114a157224cc27d0042155c0c587b30a660dac394864b01b614d41a082530d890ace13e802106d6155c0c587b30ed205941a085330e52192c06d8535064208143228005204244742c08a1f034604a40a1896901661d6c3ac84990566500424d8373816603d41b9449b81ee121c22981618ac2560c45188a50ff61fcc22281612af207cc1219137221649142bd925c893302041e38ef2890b38543338e2884df09bc9664483a322133c920447b8ff61112226c1391b690016002803683270c541388482828f051c344868d24b5051e931869324b9001613e802101b609f4010855703161ed42aa87b7068208f400284c702ca1164104819305e24fdc201929304e2050416481471326081410380250cee1d140d08fdd0a06159c2268751055650a401e841d2b062f241318c16889b00fc3ec80f7083a560c243856111461fecabc8445982e414c61641938aae1ed422c87b706820dac1298193077609c43624401862a09d427f824a87ab45dc88343bdaaf63f921ddc56d27a60c5438443b9aafa25d43a8438f86fe409443f94110fb2106a002c18b00090e2e62b84dd179d087e45187fb114249e4541838b0b22087a1b3c367022e2bbc62a4383821a012443f836782e20ccc5ea8bc529c62f62143c0db06d64e844968249256e4ad42f781a284a7036c1b5816503fe0cfc01180b51a06272a063c605271d004e0ff833f1f11001606380370aae1ed4009827d00420a1c00281938a66566c47486d10d96) (q (ReplayFast.packedGroup 6 0xe0c002818b16b6323419981b7022e368a1c1c38304ae256c248942f1cf90e0e0c5825707062004526420984122c6210fc1ff06764b041848aa280b71e74010821f00a201543d0838b00b62d6425f8d9a80b742841c78b5113be016a1c7c4bf16a50e2e5ad84bf1b39087e3d0825710d6200c47b87fb114650bc0109271043d095e0c5811504ae0e1629f870684af0cbc12b438392724a821c0c0e900c5039e19b8761026a12a408b904727be1fe4940888d0ad6039c441437396ea125458e436789222d421b0c11514950ace1598e3b0de237121a8c65122d90cf605a865106864a9a193c75316a50c5e2aa869f0f6d0c363c784f08603099461a4003800611e406280bf10d21f1c26586a1095d02563b5836d00263cb404a89bb0c5e19341868001252108fe3c2823e85ff0cbca0542c786ca532a07fc33901fd0b0618a84568567131c60a429b8a9226da148c03b06a107ee1a681fa802702c4009426980aa33ea010c27d004102be0578268850f0b1c160428582ce28ba081c1670205097e6468c850eca1e7464742579742156c0b842558d720a1208ec32f023a06da129c253042643da129c38123c106de29f81b70ab90906a2088ea84730d2c5a2421f9b3652b473e420996a213745ad42059c7a38a4a7e8d8083f70d6c1ab8d2483c7124464240f9849e074c0d140c78a7e15742b188a125024f1c45187fb06665674adb80a301f24a043b1835b0332031a0dfc1bf1aed07761318b2e837f1d946c0412d825a2b020d0c3991c0d067ea1687fb11462a244fe4179a03223aa0b0c4911999053621a8f2482970fe496c41478c5e0004203414586922db2096c7630601039e0bc847709a5031e3b293c70006443a061d41110aa17ac20f40a18a7e0c9a049c1690141010e3b5836d1e5a0cfc05a804306121eaa021c33f03fe02d406a801304522a940968024800b00dc2ab827d004200140498191067e07fc1af8043016a0c2454e40c183a628fa049c037000a155c0c880c70f42051404980c3018214fc0738b97029633ba073cce10ea63362060c0c3012614fc0a280c1033e3a94af682548183024c06382eb028a14fc13e80210182510460440c3812614fc0a280e703f614fc13e802106be031c17580c304e23d2c60440c3828a030a064c3370191030e061853f0ea6326409989610ad23b2440386872bc9039e0639021012609f4010814501ce14fc0cf80c281cf169c38a816102761dbc0d040c1828e030a049c339028a031c0028093018205345938b2d01ce15d20a6d5af033e05345e0416186721b3c5494093800a051406095af02c2067c5938b1b01262cba0cfc7c9112d058619e8bb2829b536c14d8147866a18f407140c1800a05140a3853d01822cb43a98b24818314f40a280050181051e002814506c22f02060c0c117421d4c5cc4145818e1e9c00290ec818f031c01b4143893e2fea06cc0d50102127c07b80d913b6009209ec0d90279035610280d5086202b404d412d81b214d2063c14704e209f4010814306da155c0968503047a00140cf87b706720dfc07f8145029a1c6438f88a304721fec063957d01de03d44ba81610549031e4af80c70ea616445eb419f8286155c002951882c313d42e58464829b15d44f0855c828f09f4010814306da155c0968503000a54643db837f028e0534a08819f02c22b6430a419f81d203bc7de8fb912ea553c77b414d800a050c2ab812d2a321edc1bf81470672140c0a6858b033e03a442c93ef02c1067e09681430aae09f401080052a321edc19c837f029a162c1b68503049a09243c98315077a475412093c104ae4f3cabe414d800a09f4010836d0aae140c20089a90d5a553c307814d02c355f412b414d800a051c07793b5077204340df80df0185051e24f825e8287155c3d685330f6a0dfc13e8021025a00140a1827106724f5c36581450e4a074c476846127a5051613883390ab1050e0a185570f5a06f43da837f04fa00841af8339025a0014ad78503028a17ec30a90e90e06092c126831501760364074821f29ba0e141c987d9268a078c086828704a627ea0a2c143025a155c3da837f04fa00841af8339000a56bc3d68503028a55f407480ef1f7a0ee418a82430d8a051a0a2c55d11461fec1b34143825a155c3d681bd090e127c07a856111461fec450927904fa00841f185570f6a0dfc1af80052b5e140c30a957d02c20774ac18209275a503c1c185a2825b155c11e827d004204b40cf87b706720dfc0a18ad7118624840a2814d0282291a11cc6d3117a3c7484b82a4828709f4010812d0aae067c3db823906fe00140a185090c2a097c12b957d01de3ee41dc4257837e14fc2ae88a3250a095a12fc6150aae142424380f50ac255f44519285037e095e14880c28287050c2c6855704fa0084096819f0f6e0dfc19c849f0746095cabd939d0d8609cc9e0856708c9095e0a183a3093e09f4010812d0aae067c3db823906fe0014120827304ae119427a85c90552043409080890aae1edc1c780f7017606fc29f952505fe15720dfc1bf15f5095e24f858d0b1e03bc2b383c90c3509061d1849f0b1e155c3db837f0672001478e810d2782215412b91c708ca0274077838f02de1fec40188a311ee157429f824084af1ab42e6859f04bd050e13e8021000a155c096819f0f6e0ce41b6837f04ae) (ReplayFast.packedGroup 6 0xf9c85441b7800a38d42a6875d1c7a05c418f8dc282e31c8402d40a79c4e02743bd87ff10de38442448e1c8097012c7134021800a38d40c68b7f0d920082025c0050036380c71a854d022e029c0db802d02e2012c70e417181de4f640238451281e29642e0936922ce458c1f590a88097006c70180a7275a05c4aaf844f0096123c8b141b780364eb40798d2f02e3094c1138cb0823b1c747b040219c7a1ebc33387151d9204cc6e1401b9c4e006c0db8e1d000a38d408e818d16fe05c40998dc3004238f43d7838d29521c5469188fd131a1feca168d7e8043001471a811d09f2128c297818d16fe05c40998dc30ed61e7c56b872106d238e401084f329aa129c29384b307920f1c4fe85671afe119c2318271103a08520b8c0051c6a06340b88b7e836f001471a818d16fe389c09481719c3a045c2a481708037001471381171c6a047427c84a31c22006c70e848d22c5066e04d80808037048c0cd80051c6a047427c84a3031a2dfc0998dc31c3a3844246872d0036414482692931a45066e0028e111c6a047427c84a3033600140918e111c6a047427c84a327864ceca1480890092108421f86590b7a0cfc55641a38ae238d208ec0051c6a04740d18e2682e3271c17a91d902e1068e717819f826a045caa282f52bed066e8c8848d1c39064e09a8a7680373844246801b0cb249320b6c1a3049d0586002818d1c69029e0028e350a5e4efc1eb93d92abe089c0028e350a5e3844658801b014e44320abc5bd051904760c68b7e82371db43b7813a823345f40f390aa8227170c30740fd86064492054ca7f0422084c878408f86561d8447095b10f8603c442088430c6218ec3fd8585023609fc2f0808f01521f8412e87ba81c705b40bf40dd800a2ebc5dd8fa716810336002912319d103260028f751775031e00294fd1c8d01560028e8b2a6a366201bc0dd006e492c1f3923a806f0facac74023800a0332010c5510619006e658863f1c21001e7468005800a031c0c5801b0a7a032419b80c70042001c0118727023201546bb8d6509222fc2011c05502ad001e00d853d01920cdc1ac80c7006e10dc02a80210aea038c45088a30c7a18dc31892790ff64a1407e817110963e8c01181130cba086c3c3889b13ae1be437980068037015400d80c9066e367c29d83591b490326063818b0192015408e888f1afd055e4a28d7a823b032429e8021006e0cf407e833306b201541318d7881fb015448a8c8081930084063803700aa006c6d9833d191e098c0c58d80818f015408e853d018e03241938b5a819301540638021006e0cf458c833316a249c445187fb208e2d4a063c11d01fa008406394390a7a1d4c19b8055004208bc064843d0226043c425800311d60e3a063c0fd023a055c02a80c704bd055e3b2803700aa008419e8d9c823b03f402a801b16ba04740ab88a324e2367a0abc0550042006c3fd92851096225c7db809d13b2323a08ec01b00aa008401b8db3067a323c19981b7022e369208cd5d30d1e086a07ec05501fa04645118b4a8233015400d8849037d03f600d8d8110922d72050c26319bd01561c88055003621ac3fd88431146157429d8ddf15ca03f40c580a081fb006c07e405587220152001d27925021d8c1ad910f278e530437f8199000502e605a92c080ab0cbc010801b10d604543fd81b71146157429d80550e4e2e8a02ac01b032501462428ec88043008402a8118804300841c8805080ab00840c5801b0042014443587fb1086228c15b80fd0ab9008600d80550336158c00d80a100aa008400d870716b9015605c838500a9046600d805512ca351a05cc563004212fc00d8e81023a367a02dca4909e1006e00281610232006c02d819f02ae095c05c81c724e21374456889d18fd02e605c811902c2006c0cf82570412036c84e838b0aea228c942889703c61c0464342578036098c6464209909208220cfc0b90232067c1b680db08b207fc1248075259a036c164815184ca05420cfc01b02c204640cf884906ce1c045a9419f90922d6a0b0c0b9006e0cf408c801b02c2098c0f14161806e0cf400d82630ac2228c3fd9053190d046600d805b068a006c02d80b9006e0cf46bb8c810922158445187fb0b2235e205cc01b00aa097400d805500a2016c0108b4b097e35da00dc01b10d6200c47b8fb70d2a02e200dc86b0ff60464451801b04ca49c43cc8c4c8233016c08c895b10d61fec45192711c29046643587fb1146006c02d92710f32387200dc01b023200dc1c1827d02c20c9443587fb04c6228c9388cd282c3006c08c884912ca2e7a08cc01b10d61fec451805b0aba14ec70d401b84ae0e0c13e8037064a067c05c801b04c6058200dc1190d76006c28584c3110e237c34b8a0e833f016c05c8491033e3852192c343016a19442d492a7276e537c33e89930d461b642e6822680370c942ae801b11460bf44179536828b0d340a24239869a08e21c1c55700b61eda12bd0ed00b7016c01b818b07060cec05a80430f3a0e6412b83b72562201c451927116a225846b443b79ae257645ad42578706016c01b80b503fe0cec114862f0f3a0cbc43589bf04ad0e661b1821f0cee11aa1c1c79d07050e2e0028c8909ba365a1c1c7a1000a0e0c0c5838b06ce078c36a84911b390e2e1c1838b0e0200142b088a3250a0e3e44b8c868717))))) (q (q (q (ReplayFast.packedGroup 6 0xb940c780090bb10a8e19c82e504e20a9c88c82a3031e00240c5858306ca233c4d681d1268a124c230932b1052149412186610f59130e06f83b4883b10742d3448f8986123a2ecc2712a95130e1728271135a063c004818b0672130c1dc863d05320e84086873b23aa17643d644c384e226b419c84c30e76043431844c385ca063c00487ad1186130c13083e2898704d42614503a1420e52261c503230d123e0c78489801209841da446f86ca1b8a1b7c1b703c61bac27d436b822e11ca1acc64b12b90d2623784c329fa123a195d20524220f9490d43178ff6175420441658c761aa206dc0db031601fa0a8ca7b08a5036e31980db02ca054418b836f089a0d244d8840882a3036c22c863502ca05441958129062e57dc204431784c605920a8c00903160c5c33b80db08b205941b581ff15424c7c0a841658c6a062c0b2848906b2104c31e83a1022e130a1acc04308de53f42614165831618d41ac80db02ca18ec24a83a1082604540ff846f13560dba334c5d5100623dc19b90a111b2383a0c0c3370cea0602052c25d01490d2e1a5867089a319a4a618ec926b6134447e40038a96000a0c0c54b0ec618ec19b85b103011a7630781fd0c29193e327869c8d43189c233469f87be437a34ec3a3270d18de60d8b09188a18dc62341f180c207c486e90b883130fac0c446998c7622aa055c00901560a6a343cb0317be306c1c68c268d0b0aac13882f089170da4245446988c20b82219c433147a11a448946758a96550a1e2d3bf0556171c1e24673983a308c850801a8ce30d3457e46458c7623cc44946438c8634ec3358e5e8c8719a43338d30886728f421983e707b24362219d0d307c248c218dc31b143902ae1c285330e5a14e204dc2010156026c2198ac68c7f04341d04637822e242231ac18b0012123c13283b486df11641b781ff25e118ce0c5862c8c6318f41d0462d80121eca159c25b04b20eea11fc23f056638c2315c18d0316121c1c7c265071d05e60bc88968c3706c455641818c760602306c009088911ae20081a708d517fe84594a881a30d7c19c827101a20a922fec5c5054917ee1dd863f0c7a0e444ce83b48147152c44b8f41074223ac051810f022e000a2f9c58b26090c668c5915902b24322137d2f504dd0a8e18c806705451746a2a87728733111435b840084ab002405c829b0c5e09543458a7b093109560ff833b016a088c0d2800905360cdc05c862f09223edc47888310f5a010c1cc849904aa126a2dcc0090f6d169eac19025071d02c619f83211232266c058856a8b4b18ec1d04181866e224c1d08f4111d600c4940819902fe17fc0c04587956608ea14fc29f150a1a3c34b92648af70a6c44984a28af3096c18f43278c760c9a2bad1a903ce42ca063c27f018e068a2b6c16104b60e3a2b5c3051fb515a605a8465275a576a2b1c54902fd03061b28723018100160028fd080ff001403f4009800a00222b0c0050d7d15760028980853b001414e455b800a379a2acc0052a5d155e0028cc48aab0014843453f800a269229ec00518ed14ee0028b408a7300146ad4535800a3a9a299c0051ce1144e0028e588a1700146864501800a35ba27ec0051ba113ee0028dc889ef00146f644e7800a37ba270c0051be113760028e4689ab001473144cb800a2e9a264c0051bc1130e0028e22897f00146a544bb800a3a6a25bc005175d12be0028ea0894b00145c344a3800a2e4224dc00516d112660028b56892300145db448f800a38d2244c0051c19121e0028dfe88f700144f44479800a322a23bc0051b1d11ce0028da088df00146be446b800a36aa22bc0051b59114e0028dae889b001464e4445800a339a21ec005165110d60028cd0882700146564409800a336a200c00519c90fde002897687c7001462d43bf800a2ff21dec00517d50eee0028bd28773001458743b7800a30421dac00518c90ebe0028c66872b00146294391800a30f21c7c00518610e2e0028c62870b00147454383800a39ea1b3c0051bb10d660028e18868b00146244327800a34d2192c0051a810c7e0028d58861b00145ce42f5800a366215bc0051d110a6e0028bb884ff0014728425f800a2eea12bc0051ce5093e0028eaa843700146ae4209800a33a20f1c0051ca5071e0028e40837f001453541b7800a393a0d1c0051b0905860028d2a814f001465d40838a960d3409993a726720bdc9ae404b83fe549c9534021801a002c00980e0803700140d180050036380c71a80211c5e38741da816116fe123c09a804b094203d4053808321ad029ea2183cd156617bc2f4919923361a148cb404ba482510c8c84021800a38d42a6801b1c06012c7138117004238441ca91612782029c99d959709de0ebc27840a78036380c7138e11072a00f4868808381063092010c005014e38d4025818d16fe153400d852f0942118c21185231c3a1524010800b036e1fe494084d722e64ce471e8d231b86047439092ff09d906de713801b1c061644a168cb11afe004c691848f0cd60a6a010c0051c6a1284025852f014e3874231842f0862148c2a684651c4e045c00d8e03031a2dfc0db85911962193c010848f09e24cec8b141b78ff21ff43f981b6814f001471a8e27022e006c701818d16fe027407780f30ef61fe43fe87f31112029c05980ad036e129cacb84c122c6) (q (ReplayFast.packedGroup 6 0x29a42de80b8820345cc1b340d784e20d7406b40b1861a14ec25a825e812f0c9c29c4095812e1342022c8870ff6411c08b84a905f610ec416404380e611b2009c101031e004c3b5836d1e5a26ec0ff8249012a010c19f809b016201d422c8045023e39745c581451c0d047e0228101031e025408f801b04ca313208fc0130ed60db479689bb012a010c19f92e502ca012a022c0130ed60db479689bb012a010c19f92e50096027409e8645008604040c781ff0ed60db404a833f00263cb44dd809b01620114972804b013a047c09e81451b6e152442595530ff1051619f84ac827b04040c780950086006c2af80950202063c00d836d00261dac79689bb00860cfc972804b013a56243ff886f084a0254080818f00360db40ff80130ed63cb44dd824900860cfc04d80b100f24104972804b013a19dc246844b089218bc1c9822503661e7c30780f30866106c180411f8202063c009876b06da3cb44dd81ff04920254021833f013602c403a8459008a4b94025809d023e006c0a295b0823f04040c780130ed60db479689bb03fe092404a8043067e026c058807508b20114972804b013a047c5b98a072b61047e021833f012a0db4009876b1e5a26ec972804b013a1912080c0130ed60db479689bb03fe092404a8043067e026c058807508b20114972804b013a070c080851312aa0e12080c1010536191425141018a92040427e895509cd04061a981332672201c40487fb106e0ad417b8172816309e405840ed8a2e12ea068c3530bc207dca3e40b98e0622d2031d56303121a7c86b404f831e003a024d5e70dfd008e12487670499003e080802301da03440078453022a0e84317863b0172095a007c04911fa062c00786df0dfe4aac186404980460cec95880ec80470404076800f0dbe008c1dd83af066e062c31e877711520ee2011c18b01a2003c02482e90e7e1c5408080ed0e82013c43f80e901ea018c4a7802304c21a540b58208809f43e4abe4049831603b419b810101a20024024849908f2114c17a804f0b61040600787910f1e1c84387876b01da03441af837d06fe061408081ff0c2e52ac09e82d082030dfc00481010376515ca5d81b9023e155c8e2849f02a106ee004810106fe21fc07a8381129e11ac30081a78d1e48920c2c0091fca170c2de94650202061491495e101ea1a3c90a4185830a50bc0278478830b18f420041838e7e1eb2076c009076a00240688457001e04540768185034e1114a2b94452896060c54582e90ac1069e007835f067607fc32f861701ca17b49608aa5043e0a320c2c06703a20b2c2498183088a0cec0ff82d083070834a5d944528961b5c0dc811f042643aa076c0d10012115c08a800f01da0b2c0c18445034e45120c1c00f0596074419d81ff044609e428682d081db00242448445067607fc2d040df9072079c41a40c78a620022024c115285e18c4200400f86fe003c16381d303a20d94068818f018e037c23c937f03fe0cec13c80ed01d2039417a821f156e088c23b8067009212344cb873c81bf09841df40c7831e00240c5800f058e031c06f416b84823eda06fc0df10d61fe440188f72542225c21e840128821e8410440df876a098422240c7831e00240e981d101a20d949bf81ff067609e407680e901ca087c55b92a7044618bc0338049022a265c39e83a1070a123429940a9887a3b24104404f8c7a115a007c0c7008a0df4007404586ca5232007c18f0012031c0688045001e02a402786590122037c2ab811fa44607bc0f991b7007e432206fc0910cb2037ca1d94450aae46dc91581a705020e842224091876a0eec0488390818f090c116404f808a003c2b3809f0152063c00480d106ca24fc027824903a6031c8e29457288a06ec24f858d02a21e8433c40c786ca092449f8437031e0024068811f01ea00f41488089008254f415e8101018e180c4d3920721fa455c8da84bd0502083c0c141518ac2142414e925e823f063c00480f7093e040443f86150f425172080c3b507764e6c1df404f808a003c2b380a9031e00240c5865d01a203b4074824705be04a48e2804f08ca048c1d283a7228e110c36d822b0bf629cc080404f8c5e54f410a822b009e18fc1da40a9831e00240c5865d06ca03440ff8279033a24fc9538223154a272c31784b908860a3405d825526b60544127404581a2011413b811f004a26ec06a891b0152067455b40a9831e00240dc80df0cb20614054816a830b19642ab8318815303bc054416b888a53f420440df88ae11e40488476808b01140c78009031619741b280d105b60b74123824302521ec4190893f0ed6019c15881010f021ab441180df01de21fc08a84c282031264764845281bf1ab415e8379088a501423c40d18b060ce4172818f00120a8c08680df119e26b4068824302d61ab4150943b098650ac43f40d181be233c0e8818b054620ec4d6818f00120b94138833906ca0ae43308a490f5a4f9c024809f01a1037e151810d031e00240c5858302020b5c2478445087a037c1f682090f420e64204416b83a209c4152905f03890406151818f0012062c172827106720d9480481010a4a1e3c2d3816b27021fd40c282a500ee092431487ad0e821cfc1f485cf0839169e3c780090e2a1eb2292c27105ca062c151818f00124dac565938085470ce413882a30e76) (ReplayFast.packedGroup 6 0x46c499422b8236231210fccd904c638820fdc5ff10d5074e3cf81c58f4205d20ddc26504c609745e141b782660552065c22d01960b6c1828abe834f0ee4004829b034e180442384ca834f1e84248419da32e133c930418d8bce4f320b1c52f044e57fc2334121868a199c1d7409989ca13a4203406f80c207b48614011801215cc008403f80de0c4a01ed2250d1e484a010c19d15f10046004857100121e6c01080110ca20d4419e85a92bb6172c33f932f1e32069a008c0110012159401080ef031e061406383430ed200f401f809905e204844a48229157608041018285010206da090c1850012063c010803d007e02641788565031a031c1a187690c8e19343bc828514323fa40909475054e09d45068163036f003c30a832a82c72b8ca6b412181de088c0e28087062500fe01080ef0012063c0c28343011200fc02082270ad64c8c0e24099804200f456280090aca03a4077818f030a031c3b48099062a0c3c100820306360c4c5248081096201b403583ab0c2a13cc16c87230d8e0bcc50681bb2b3d026618483430452088c552877928ea24a414381a9058a13c4279806d034500f6004856501de0c2406383430ed200f40909597003a0262008c0090f3606340c781850022074c0c9811704ca3152008c009031e06343cd801102c6120408b8e2123862dda0b1c2650c6e058c48287d1022e05f462c4163a7c2045c62c4011830a00240c7818d004203a403e81630fde1fc43fb92790ff623949378215036e180439b823f0dd200445c081fb2a89074e0108009031a063c03e818503a6064e7168b7d1c76064c70d41d3843e074c42288e0843f099458842159c2e38c4a548b78842724ec8c341c78d3a00da010c215018e008401b8447030a071c2f4860e838f008410a8419030a071a0fbc00f247a49341ec924682b3432c8c6815922b503863cd8008802f007400b80e08043085401081f701ed0086010821f03ef031c1a1821280430024063818d03ee0d0c010822b07624efc4a6864d044d08ae00480c7031a1e6c328833d016a509c497867f00a60c64344921e843f0d0c004941303ee1e6c11181ff0cfe4844347921e83ef061400481f70f520bcc2d480c706861e0c00487a905e209c41e242158ae200220fbc0c7068607dc109c0b5129907e60c7800883ef1de400c8226806f00dc210800e83c74644347919a83a704d47358e2d014a3a8a0e3c00f0c2a00da0e2c00f0c2a15c419541a7837e069c23a41bf8d2e1a3490b41bb86120d0c3b48779044e03f416085cd235a1b2c49941b798462c0c613832d1839068e29184b3159200920bbccaf0f5233aa0bac0db032105ae9d0885904910596a17853882c3048c32d85610312457209ec13d21e60844882413d841e084c8e640c5a85e0bd205fc599044d018e20f8063001d029e20d8433001d023e1bb837d0641003e047800f090e029c702879f011e003c09e800f011e121c053879b1c09029e047800f090e029c0c68b70814f029c05f81b6814f003c0478dfb0a96029c0b580c512a2380a062c00f011e1e9424340bf82ee023c00780a70e620592053c08f001e029c09e800f011e031405f8df6818b003c047862b16e20d6c6fc9489071a23f468a87fb067a328c2c88dfa817f37e4007808f0c562dc41ad872d0afe125468a80bb0022328a053c00f011e121c05387a51c05029e3158337001e023c5b88a211bf252a493f866711fa031405f8ec9003e18f41f7400f831e18ac252800f02d6029c40381bb2671029e004827f0ff64a1442588971f6e0274053862f258215b2007c1bf0c561294004827f001e058404a81e30f4206dca1781a306720b941388613100e45cc0e3417394925352047c08f071e1e6c0b9408f84ba18ac0478b371a5a26e46948a3b01c7098c42088432502038a0b9c1d302e5023e13181d3011e05ce1328c36811f0e3c3cd808f108607144708172811f1fec0478cbd0026361ca168e4a811f07140ba801303ee07e41a6808e83f307149428fb70c5e05d40098c29071e360c250856883ef1fec4358b4c82eb05d458f40e38a920d34071895683a7098c0fb81d303f2029465a41f983a60ca40fc93a702d507e60fc81d306520d3c7a2935283f3074c12e81f7014a349a0fbc329254a098c194862b196e2e0c9d3825d02d634a419e8f4513ba390a0e9c38f031a0d3c4d88b84838b06341c741bb8a92071a0dbc1b70376063c70041bb8376392449b8b88837706340db41b9826a04cc6074189822a0daa0c2c7a5001105d651d8263131e0d344208843250232dc2a4817482e70994582416b82d636d427d818d16c20d344d88dc682d7063c27d412b82560e5a0b2cdb51c0222645b8413d9c0237ec8508e0281070b2403a885502d6059409e883d059201d40e1939f0bee17d4031808306fe063427d81e306aa121c4d884dc810704a40a7810909da14dc2a684a503c613ec2ac9339101220dc15d82b506de09ac0d182eb0106121a0b5c13d059201d44bf931f02d6214428f85210a9a154c7f492eb25d205cc0c880090b160d7c19c82eb1e5a0c84a1e954f2aad05ce1bf82ec82d70b2403a81650212053c0c5818d0c59059609e82c902ca154403a83cf03f204240a74165827a15441648075023a21520a8c68d249d05161b694b4827b0b240a9811f831a036a05cc33b28ca))) (q (ReplayFast.packedGroup 6 0x18f41d0810d13320a9c1098af30491032e19b876104d6034443540c9823e1e8412f404b809e047c00480c90936032c21e833b0c2e197c12a80e50095032e08f8009053605e418640c98f0a00241ad8fc5278e29dc403880d250a240c1c288970199001e08c80070f420ba439f82df0252079406488cf05060ddc08a83a10c5e032ca224283823e126422982ad04d1079608f800907c60a6a003c1190f42047c0c4837f000e07941f440c98e5e0f9a003c18901b6001c14381a50e5e0a0a003c189023e29c440380070a764f1c10d4007831229c440388fd023e15540649173278e001a143c11f01b60a1c1f5854b055a0f7413443eb89c2284422943e7823e0ee41fb83e707790fa629d821b0a1614f47c98805112d0f9e04a83ae8313047c004829b03120f8e12782ad0a7104661bb8118877f18bc312800114c10e6e00487ac82330dfc08c823081db183419980ec8463047c00483b507720e2ca1783bf067203fc11880db07c60e6c2df85bd273a17ec31f43e387160edc08f934f031a4d7c1f1815312e504661bf811f00121cbc1bb87ad0b863f940c6855107ca156c0a9811887cb047c07f82df08c251421ddc009076a18ec31e83912bb60eea1f0c7590e5d025e004809687bf002498543dd8cda2af41ab850a87b7167ca3a90248507047c1dc83b7075e0a0c1df43d9823e156c0ca93c709364cc425b43d7a16a079c8d54101823e040424d43cfa2e6001a1e2c3c508690dc61b88174878b047c21e8f1508990f0e3bf89bd00c50f062e38a18874f12a44fa439f89661b721ccc253087e0dea0f7c4f503dd0d4e90d829124190ad61a98ed883030d6c0c042838a962af20cbc46702921194a6a842f032e1b72068c0d10ff1062e1de850b04d2086c0c582830a750a1e24d8a110931094679b823e82bb03dc05385dd053d011608b84a90a8604d41ad86572bae1414128880710121bcc3fd88870fe622443bd84c102ba134c02285b7006a0a1c15a87c50d810e561dc83b70a2e0e5205cc01301710cb63de832c872f234c5e5428988ba0a221c7d23321b60a1c9204381a75642ea1bdc49719490de65bc81331b790dbe1318b2686db15247db880526710dae65f82631c0d0d9e2ff859086ab1a141794353a09a09fc8334351aaba28fa1a4d27925562dd21a1d0e10542491a19ec6ad04850cb647684eb119d0cae1c2838d049d0c9e19f863886433c3c470431ba14212fa16ec37f05b906fe93c80c881b7036c0048189066e06fc02a821d022e411c7ec83a10ff21244317863b0c7a49e40e984a3087a02d48b780b0837f04cc0df8117099106fe09980db001206240df8501285e0d9c27b81fb03a613820dfc3a10c7a1134317863b09fa02d42c287f9250245bc080c1010a15062614d813309cd01560048055063605861bf816080ab00240c481bf00aa115c28085d50ff2036c94084991f26074c2ae4055831200240df94fd09ce0cbc82387f91006074c93c88f7049e505c02a41bf8976132423983a104d606fc317863b0c7a069426a95db08110c6e1a4831b0992294c239431b8636250c280431b8dea294c27340c5856e03141c243198ae6018a06fc7dd01bd0c1618193fa860304247f440bf817e119217bc48324a50bd60dc8b0c82cb0c7c0b2826885c717a445f42db80222aca0fac78f03e90b6698982b085af03d403042d1a1420872163c0e31ca908de163823704664602163d113046a445215ed187241a133c91042bb8652259a118c38b075e22641db421d899608740c78b76843b099458541ef95860d620f2c2590a7e0824268843c832b12bc12f940d0435061e54a84172482492c2eb904d00c606540c391fb0be201ac349924d0b8e07940f783ad00c107be2d7860711764c248d7823083cb07bc4f28060830f492c0f48186832b492c0318601030e47ec0ca943324210656925904d20a2494c908873326c60dec9284187882e4904031819500ca492c2eb822f0396207c43082b1098e1a0445c881b261241348288693249a171c310951124a6133c8c881e50c0e16bc2d5806124a21de49c7828d089e116c35386a5043a061c1b2815283cb492c349924d2a22494c908873324a24cbc15d8060832b490403284172496175c15e80610b5e065440888b90c0e1a4c8d7924d220e171c5e6845f051a494c3bc81e4857b105c925904d0d26493415e921128261f642c983750f2a0b0600887ae857b105c54a904d28261f640c2821905820af40d442c1979a41343af86a7016e0af63ca867e85771a4ca7f924d0463177488341e58e6649420cad3470d0206542f182b1054a150415d924f057a492c0f285af2362205c117867f0d2608cc118878f24a61bdc457842b0c3e21c4a4842bd8576493c9a385e3056207842f285e30d0206548d88817045e19fc33e93eb0c3249342da88af0dee1e3c92942bb83c201942ed8681268e205c33582a4810b0f5c04242b987ae0e7a15ac3d726910ac61eb83c2854b0f5c1e0400f87ce003a151c3e5001d0a861f0800e85230f7c007428787ba003a142c3db001d0a061ec800e84ff0fac00741bf865e545a0cec19d248900f60df803c84f30cfc522416ba5fa05aa06bc2e501ad05c62a88170818f031c9eb41838f1e060a089c5eb0225095e0638682848f170478c411d8aa20472121c0c72b3509061b282e2847f) (q (ReplayFast.packedGroup 6 0x9447e08f21061203cc031400d86fe007404d4005803a028c048812903ca0dfc53888fd100e008404d8005001a024419f800904e2292419393e70c35008608f80dd278e065200ec01d02520d8c08f8091034e0014051800700120084a5e805306fe01fc81283bd076a0e441ab8a710c76201c7a0841102f501fe08f81530aa21dac002800d01220cfc00480ef1fd20c0418481071e760532029c11f003a008405194bd034e03d41bf80050146001c81283bd07221cb41a24021803a04a43d08363023e02440d3800501460cfc00382e504e2014c56b846100fe0a7c079830900423cec0d983f9091620ec29b896d01561ab4309880702fe0d5c1de831f012e18042e8407f84e20014048833f001218bc1df80010ca602dc2fe40538f261e3c331401d86c6028c003801d01e60394077805305ca4b64476878f1e420572029c0db026e1a5c03f401d86fe02441848363000a002401081b30362014c05b828d04e2036c00e918c80a7024401081b306c60cfc11482030296001c06d91890d26462a010c00501220cfc00482270ad617f4556400582ea024405a8309001a028c19f8007023e00240028053004202a4172827106ba08f43d6808f1e7604fc56b80c5053a0cb428380b1248a497489b847d0689031604880b5000e047c24f8143053e4e040f540b1800e047c28384692af902a601080a3001202c412d80a90af102c608f8009076a0cdc1ca4021800a04a4175802103a6026e0518091023e062453888fd100e02c41c3810080430bac0518091023e1e840f28a7107ce23f4058838904b6086a002c09100420c54187820301360bac79b87a1136a001204dc0910042080c18780a30012026c06b88ed05ca4b643d681d50e320fe432481b32bb5026e06d807f053a127c34b813680ff001c1bf91888043024405a8309001a0cfc003822300ce06c4414800506c6246414781a901b61e848c4829d0d2e021c24f873c803b001c3469188800b028c33f800507360bac06d918c801b028c048833f000e047c0068015003a05a4100802100ce01fc41481d7029e026c33f80050312036c1f3918103d2467204dc07f002a0074048833f001a00840338169040220a405181d70136001c0048363035203a43d090250716140c1da407f814601fa057c0e92049026e0488009015e026a051c091002600240ba868b0f5902460518175009e00240668091019242841c181750146013c0628fb711d64a041e28261019a152499c83b6819b032408f800905a20a6a064c0a302ea013c06480c5023e002429a8491056e0db427b40c9814605d402787a1019a047c064843c819b036c062800904ce15640bf8807101a4a144818fb7070a52a412740c9823e002414d849b061a05e412f40c58012028c1b8811f018a0a6c00d860d070a013c199854909ce4ce440387fb208e12ea062c63d023e10f497b80a306e2104c027844d12a21022051c0a3018a0c7c00480a9863614e2051c0a303a618b2051c0a9023e0024062853b0a721e8410d83350c7a028a062c259015314f421a811f087a00242229173062e201a048c0ed09cd015613481fb0649012ea6183ce800f001c2f5817500aa012c02781db1e4e024409285eb1e4e577405c40918e7e26b2025c05502ea001c2f5811f28b63abca08885506be002c03a80912286032406282eb0eae1cfc3d084f30ab646cc0258689042202a2064c0090b7a181432a40c5800e17ac42a80750d66015409280b98eae1d641094091800e17ac42a800b1d5e516c02a817500120cec345937f156e519405a815680ab05d400380090f5a0154a2d80b9000e17ac02a86b302ea00243d6836327ca1854089837f046257842ab849f0d2a01ba02ac00902ea013c07f81650566001c2f58175009e3c9c00487ad06c64f94089833b044a0c5402a818305b901560ba80ff000e00242f5804f03b604940b28f272bba0dfc062866b02b1001e08f819106fe015400380e90cbe032404880ef01a2089c3d0874b15ee09e4066818b01b608da068c055000e03a432f833b0192024403e885301a20c543d0874b03120a9c08680db02b5034602a800701de4484429806701d2197c06480910612047c3d087570e7e023c0c4827314e23fa447e8807000a13cc1ec40c98122001c077805502ea0cec1ae82e90e7e08b498b88530445024602a800701de2ba407a80090c2a4d3c307840d0b2a179c048839b15ae122c288851d0b720df41bf846307ca284a048c055000e03bc574860f0bce4d3c30a841501ea0024048811f0ab6054c0f140918f5a19842dc405581a2001c064943f023e002430a80870122054c97592e90b721eb41b185511fca16fc02a83390555024600380c90c2a10341ef80d1287e024408ac0ef0d790246004855701b645fc8bc81e10121034606485b9009e002407f82b302c9033608f806925d20aa402a40c9856605d4003943f00121d643d080c9019a46dc06885bd2a7a19541308625299214f2064c007287e032431786950776078407a91ec81930acc00480d104c2078429e91f306be16f406440d1823e00241da83b9075e048430e40cd8d2a0b5a064c5f32a7a27dc0da404b8eb2462a003c175001204641bb8007009e036c02580c90f42093a064c11906ee001c02780db0096032408f87a109c20dfc3ab874b06fa032c229868b0412) (ReplayFast.packedGroup 6 0x204a3a811f04e6042c2c982c502a5055e062815681bb003c06280dd022204ec2e481578d7a00340ab40dd81560372088c0c5015617a41f985c302760376217926b1e6203d2057c00f018a003408880b5015e037456e83f522da235401e41118fb2044401b40af801e031405a80bf01ba192446a85f7015e0932036c06d073905660f887c10d2e15d20a0c1670281055e077803682a3545442092790a964e9c7a793e10c860dac7a28dca829710640a5414d8b1e4ea209fce1f23862dd209ec895136104562de85c10229049e70d8b75113236e208cce1f19661254709410783f24c6c12182f281e310942a4847f101e21ea054c0ef01d2066a04cc4070761022e06693a080d70e9c10e406980362de471089511b79015e02b83790f7226c40788e9480af015c09a882713620872023c4a9022e204c3bd4033815617bc13740238022006a007c00d000f028c0078127000e008c0078041293a011c0164023800e003c020808b000e01ac32e80e9023e00cc04c81d30cfe01a44b58365004501a6003806b00d203a423780a9000e00cc7cf804700e502a6025803301522de41328b0c8153012c01980a9020e046413283788233012c0198ec904ca38c2083cc1f0372027e19483108133001c035806901de03a4025811f00663e7c02380a3215e026433f87af08de00441788975057a461c2cf82f4813300cc857800700d601a40258f9f008e028c3ca809905e628fc178409986a64842039c0a3033a1a5c17b405d814604fc9264047801e091c003403b87a63472019c00f000e0104051890b01de503ca4e858b02920b841778100805b028c14f4007801e028c00380f70066011c025812708a24eb450a940f23d6162c03182b525fe4eac1e693c100ee00b427182130076074c179835105e100ee0518007001e03dc02391eb281e206495a829e800f039400780a3000e436c02e8063223e00ec2f280ab0146185408381d308ce10bc33c405d800e028c86d942100771a3c8714007800e09fc01d807328424c0c347925c800f00eca10800f0146493c344924d0b8e001c9fe8aaa800f028c926905101ca01cc04f800f12c60264003403b814600ec1508063266e484201dc0a3248200ec1a180630c2a0174083c1d323b9017634792488077028c34a9240806702ac9ec400f8066003c051803b01d244840ad4033814600dc0078589014600dc00780e9226e0a8c897400f8076028c083811900da45d4007813d020e08cc01d805d0386055c3a881510ba6072c40d9309006603bc0a64033806653fc91d41518146041c01d82ef0231041e01d912100760544990813d001e041c8e0922f03c211c42f191bb0859041e051803b02a24c8409e800f0502041c0f080330999054609e85e90bca1a3c9248281247d04f60a8813d0c290546051803b02320bbc051924b0bde054209ec0a30eb2484201dc03b014600dc171814a8077028c01b86150172028c01b930d0295003e051803b14aa00ec09e82a3001e4eac900400f807604f40079121070100ce2dd820f006504f601d93ab23ed00ee05181190296058409e91f71f4a17ac9c891c10c2208ec025803b15d211940fb843f04a605646528265035504f60b080a30296046414091f91f4a17ac9c886110476012c01d8ae908ca10fc09e815c82c3028c0a58119246647ec7d285eb2722041c308823b009600ec8848ae908ca10fc0aec39704ca32920add12f22620a048994159a20e4404140910282af055c8ef413781de04da005c01b0baa3072003c00b000e05640c2858682b3002c30a800682af0a8c8e04033888200ca0a7d24b22661f9c8fd414da2020a8c885400b8016028c006814d024e00da0a6c09b05dd002e058800d0b7a1f7c30a875922425724981930d0016084cacb84f0800f028c006811914ba001a093d11f0752242c1d5858b024e018a0a5c38f0296434414090d682970e3c150800f245d0516068852329aa189c0fa84ee827f1a5c34a925a826f089c1cc412f87ae07b40f090be824b0344ab3412183762f1c12c8bde82330464919922f052248ea08cc11924820a14925411985020a8c922410780c20a048e44005832e0012080c6dd000903fe0b1800481eb4b4400240f3825e0012076c17700090376327800481b74df400240d7a5ae0012068c54d0009033627c80048197153c00240c98f460012062c49d000902c62b28004815714bc00240a98a96152474340a38ae6001204dc2db09bd025e179803c81230514002408f800a153c56b8efd091501fe07780050be214bc2d686a1027501560028a49073d014e12680b525ca050c1b288548097063c0024043800a14bc2f2826e80432054002401d8caa16f42e2875e801b15c400240098496010c1244007800a15c418c8005801a05d40028091023e0024003849904aa4fe42bd400782ea0034027835f000e00140488009003a115c12784e71f8a09ac0e19540803b05d4006804f06be001c00280912872114c06584e0801b001c002811f001a14ec02a821a801b003408f80090536001c195400d800e047c2aa800d000a047c24c800710d606fc3fc400d800e0014048820d001a001c43587f9250249e4025400d88f613442294007801207143db8005038a00240b0400582ea001400e80a30122001c004800d05ca09c41ae92d911da1eb43a0870b0e26)))) (q (q (ReplayFast.packedGroup 6 0x28c04185c11056504c02680190fb20164293810900de06a401f80f680b33bbc00383b080a7028c8fd805900a6003a037c2171d6101b6051806c8043028c010806d801a4842029d3e32361008600680a3004207b4030812900fa014a010c12900fa028c0109373001a014e031937915550086007802d00b202143ea934700a601f40518021001a494c03191fb0e8e0b2ca0c4053899e177c1584021a68e1a042f18020805b00340519240804b3c84051802d00da009400783a501560724051800d01ee509c0a1846702920f0c0408529085e014c15f82c3044e0a54081406d805a3c8405193af0392117c00680f710b60f0caee803d0b2e001c034c04b023e1a1c039813d18a100b6051802d0bba0f0407b402581de0092029c98b28261f6414593bf021628c2020c81b039e47ea01dc2a504665022010c0210399009e2a4809e804304e4158401d9b8238945be897900350056003814d0b2e163c00e8015004203ac1d287d9282600ec0ed83cb004d00ee031800704ea0cfc2ce85970b1e0104749803b045601c4122805280830bc449e93bb0fca149c3554021814e022c0e34015803a001c0a6876d14660bcc17882c904ea0b2c020801503a2050401087af007a090414b8ac3274200960068062804307443b6859d0b2e1b2c12b81ef068209ec9d080930e36009200ac041000e0534519876d0b3a165c33781db004200543d7820b04ae0d040ec867a8083001c3b680410cde00843d786cb0b51010646b81d925250086065857c803b003400e80070b1e071c1d2814d204a0bc4179876d0b3a165c05580210cde023c3d7865104ad0086179833f00c60bc40ff840306ca024c295811102d50076003858f038e05343ec8158800f003c003800d003a03140a583a500c617040108a370ede10bc020806d0eb201a2036c0ab01a201b452c869b00ea035401240698082001c006801d001e03140a580630b82008430480330fb228dc3b7811f009601a410981850e96054c793807505a60b3c15482070282057a034c0630e7e569c3a581232782566496c80c28083001c006801d001e03140a580630b82008430480330fb20f82019c0b501b900860068033001e001c00e80c50296012c01082c10fb10086003804b001a007400780c500c6052c1d285c10e06010406f8021006602aca86882b025e113c3d7877901620d0420783548067001c006801d001e0314031814b0b82012c06581d315a6183c01085950065010617994510e5d00f606595608077029c1d68a328043001c0628021000e0074062800d15a500860108041007600f2020c68f14a100ee089868f00dd008686581f303da079c91291b9022647d2003c11f0082001c025826504c2096c68d8d1900762cd463785410022039c00d4007814600740108247001a001c08a818d01de500407a4021801a001c02580ef003a028c20b83a3152a034402080e9010e01a43ec8079030a01fc01081df0e86167a03fc5230966052406980a880f300740518417152a0e8c07780e9010e01a43ec804100f2148c2599597029202a41838625027601fc279809112fe23bc2d180968123167c2fc80fb06a901fe2fa884d2aae035a03cc0d1020200840ef93f70b3d01a6068801101ba068c2ca81ad00421b243d740418086028c0078041007a03a400e804300f2012c0078041049a0e8c02a8fb9081603bc08f80a32866020c279809105e2061403f8303061e01a42cc862f00ae03e48c9868d232903e63478697233901a60c2822300d101fe0c2824d1f724b94034c5f3053d0156126836501f10106020807901aa02041b2815708160e8c051804300fe1d42020c07901aa0204043804b00864b1402082f10b3e1f640ab8011250d0106055801d00f2010406a840b07460204043814109fe015408f815312d6012c021818500e601a202ac0d109660154a7880210b024aba0abc06728263cb43ec40d785e60f6a063d1c31c5102be19b8329003501e6007801d0146010c00684168087028c1238079008603a412686b30bd60d940b640798b7a577a021c4ff008501b60c684f2803b003c00e83a300f2031c05780d7027610bc03683f1018a02ac1d183a502ae4e8479080d50221055e03690b081af003c2fb801d00da01e406380af018a056200ec00f00f2031c057801d0bee055a019c1d309160bc200ec00f00f21af406380af018a0d64324801d0066035c1ff80cd10b203da06bc0d70862148c06280371382167c1bf87af02ba0bc2019c0d70862148c06293a128223c84066803702b600cc0aec08902e1056e56b804f0f5d007606b842f0d7a031400689c102ae50444be87150039055e0068750818f17a41f980d70d7a10bc51b93e480f3003400780af00f203bc06280ab006e1a441d18451015a04449d0815880f3012c00783fd07e617a489080b5015e031405580c7027649ac31286210c1e055c03c8f2107f626220abd12107c1031e1fe83f32242031430585bf0b7a03cc46d80c7105604be34a812e823700940b88ac50f5e06f409140c788624e8403c941112fa02cc0128171158a09dc3d780c702450446068939f0792046c46640dd815604ec32495ea815f02bc007811107e201b4075957880d309940348e170a922de2057c00f022202bc06280dd0b160f1c2b781570c5e3cc414c80d70a4610c40068037287a) (q (ReplayFast.packedGroup 6 0x4aac5af86df00b5009e71d90fb10ce1ab41218d80801700040028025002a0e4c025811f00164a040138cb31702387c0089173040a45bc6924027802a0e4c01280050146000479f800b24f202ac23384230096047c26b8b75163a505c9558b5f0dbe00aa005c04b0ff2221482385d50646006c4ce86ad21f500060028117004a012c08f809d016a05bc3fc92790016000458e8cb306b652246534001802a00940028117001602740b7880311ee1fe493c8451015a03bc00783a3074a0e4c055804b023e028c44b801b0002018c08880470429000600a80ab001e001408b80b10ed202740b787fd111211441c983f3002e1a54000852d094e1302005c09d02de200c47b80b50096074c070801b015e51bc1d0863d195d0016012804b000a038400d800b013a02d47a0863d1951002e0078015023e08740258025000a032c70a85490146038400d83a303a63894a178d790156119c21780271a3609648b98ca9100e1fec17c800b0aee001a013c04b01c2006c065811f043a45bc65488970c7a23ac94093391b76122c27f814d00b900160258025146a047c10e8e29000a32a400880b5003638540fd80951af245bc68d4005804a003c00a804b1c52047c10e83a30156028c0138e21090a3854764935b29820e340948133017623f468d8dbb250a225c00d8769030a00b42338005028a090c28c8096805b034400780ef08a20a240e8807a804f047c10e8025009638a409a8050804b0ca4007801507460e4c08f8025004e0384016821d2a2a2104940802f006639fc1a6825d0ac6353c09488e9023a049409d4033801e005408f8393004a028c01380e1005a0ca410e9515005e210c3fd8841069a0e940e980ab00961d8443582631096066404e80e3284e05246668d9502e20be2017c11f043a2a9c74a80e31cf100b601380e1002a074c08f8393004a26c417e834d04c600b4aed81a505fe00bc4e7801316a900be00a800f016a03fc1d1884f29aa04a456f402d823e2cac8508b2c8057003c00a83a50156028c05a80ff284e05ca013c11f004e08744d8834f04ca2c52013c00f002a0e8c08f8393004a009c014834d13620ca4a8a8843025a3a040718e9f00220282014c3292a2a210493c9281069a26c4068854b04ba19049d3875d221e52a432e84b1017634f402a8dd6804f012c08f80a3027a097410f8d49016a02fa012c3291e2601aa00ac0ab014649ac00786bd01de07f40128257006e052c05980e5013a03cc21888db0096047c01383c9124a2ad400a860f0ce6046ca08802905e20434abd830506960aea014c04b0c1e0bc49ce4027814645b400786bd01de00dc758802503fa052c02594dd27424f0403b80b9002a4c6caae955700120482012c0a3001e1af40778037029602cc8b684370096048c0e08025004e537403b80b905e6084a013c00f07922b142b340258246028c0a5804b05da5044397921d240a11542d99153214e00bc8a640218b2e001c04d401989020e8200bc02d0032003400b8027001e028c86d80e901de44cc883805f011a008401291fa8043028c00790db081a48cc0779107006a03a4899808d00be02240438021121e540c03083d1045e16ec06787e9259e4c2415c81af065e2a6a013c017001a00b400780a300c6021c07480ef249644cc88385d700be0234152885d10c61fac41080cf029e08bc47789c2804b178c01d401780da003401680a3005200ac01c801700c200cc08f804b004a47f404182f709e6009c718813d1d2d009e2a3802706523d3c1b7847d0641009e1308caa804b028c006802900c603a4025811f006600e4015800f082e009401e81290106093432e80270a8e3b243208b02804f2c540138c26807b0bdc2798bd104c6307a012c0a30cfe009434388fb04c62f0a019c0a3002e003401480630956028c006802900c603bc01c80330e9e012c16a4033802e00f4051800d001e00a420b8a950b8e036c0088039005600640108033016214b40a38622807b0c2c18e40338ad6028c00784170b8e018c0438a950a46012c0748ac90346020413d8109020a2864a0d8033000e0bb42cd8068802f00e4015800f014600340148063010e2a5420b80190042019ca09898b265e173c3ec828b01b6004408f80ef002e18bc05b821906ea1ebc173803d0a36148c18080a91102015c8c8403d803200840588098802f504c14587d90b9e0a4c051859901fa245c114867f047e0c4c2fc8017004900e6015800f0146003401481d301920bc40c3803c8057028c006802900c650cc016924b23f6175c0f4804b005a50cc00680a323f60194007874305e20abc166802b232203a4077813507aa44ca014c00d01461d64025802926c2179c2de8107249a1ebc3c78a748053003c014840d01460034919802d009a01942f180430eb20bcc178827d055e00fc3d790e90022493ca1f823500c201040f085bb0072145201fc00f00521d64178814d081a0034065803d06d2285c9a785c3007e3c12026c043001a028c8fd4043801e00a43ac814d081a021c006801900421acc43685eb2a064f94027803f8086028c09b402b8bc60b62014c0a30032003486d4021801e028c0b4816701023b5200cc00d0042028c8c8806d014601f40318759029600b4a0c80a3010601f415782c50032014c9b9802900564de48838f5d00de504a00cc2cd058a) (ReplayFast.packedGroup 5 0x67c0aa8d791c523edc4758e15250245cc68d801313ee001c3394003803a0014025801500360004317800f1f6e23d43e788eb25023d041d0803106c2043404e83370baa043c70a854922e64ce468d80031b7638a456b8ac5002646fc06c401d800a012c00a801b000218bc7db88f50f9e047c2ea8b76802b0014025811f0022038400e8b77163a2e042c887f924f200544f98b5e802b00740258001002a06140088005023e07bc0108b02803b00740258001002a06140708011000a38a465983330a2e37140f78021184d007600e8015030a00043258011000a012c44c80250ff2009c53b838d24fe04a405d80291b76346c0f789350e46166a014c015030a0004008800500961644a168c9118de320406081ee804f0044002804b017a3852012c00f06b60334068804b023e4a0493c875d221e5224a6194c1096202ec0938d190cba015200ec0e1030a00443b880050096047c0768e2516fa38ec2c887f9299e386a00ac011000a012c0708015195638842c887f924f20014025811f0429005607080050096005400e819f018d00760708011000a012c08f8b77163a2e042c886e906921fe200ac0050096047c00a818516f90056002804b002a06147124015826a03840088771000a012c022826d1965002e1d98471002d0016000862f000a002c00a81d320a61fec42187fd1062045c194811f13620e84a8a82fd0472098c5de8b2d1416004c5ad401580160014000862f022e414c3fd88430652047c1d088252a2a2f02005c0050022047c0708117136220941a681dc800b0014194811f1e260872002c00b000a099462b400b8016005442088e0802b007400580e100021de400a81bd001a4a0401480251586379478a8e80804b001c62c401d8022012c10f4015823e0874002804b002a3a54008821e802b00540e980e10cb6368c0db8de31586001c62b4015802a003c1948123069a028c2a4825d10f2136c6d28d511bca25c406a8ac50642027404084d8802b003c06680011cfe3a0432580288017047c10e4005823e08741a682210003003405180010156119c2118005022e009400a83930096047c005801d0036004407081850326009c442888b111249e44018215208e1644254813f05f62c742a4850e804f52042628867067a35ea00ec1170096047c7ec85d50ff21ff493c8889003a074ca408214803b5204716400b801e028c00081490156509c0028117004a00541d2804b023e002c0e980e102e2006c7ec801d1c35002e00780a300023cfc055846708460524a138005004a00541d283930096047c00585910ff21ff44019279111223dc44b801b030a009c26b8b75282e))) (q (ReplayFast.packedGroup 4 0x140018001009602c40068007001e00440c28119002a002c5168e150342386c65381170ff21ff4199804925021d7426b88890dce1b849e384a70852109c26081310255002e001854b0cce52a493f8425091a240400587cc802b000c000804b1c0e38241b3837a801f0014000804b0036003c709863b0031003e0018001009606047038e092952422c2ea4007800600040258e0b1c2e38c424a8181004632aa002c003069a0ca400080050ec226bc51d89b1108206641634005800a0384001834d000226c47338003069a26c4002872b1392038466e8da300260cc2002c003069a0ca44d8800f000a001a007c003065254544209279069a00044d8800f002a4f8472a4015800239a2007c01100060d344d880a50e56337a003c0030002012c0a88e76800b029474f4003823e08740008117009600145b985a50006006a002c11f000e09940028b12800f0044070811f043a414c3fd884302fa0772002c11f043a414c40188f704ca047c0008893160d000e00883728003012c08f800500062ddc002804b002a006c21c800080070014025801500360cdc000862f00061e141d0801f022e1212001c003000a012c00a801b000218bc1d08019022e074c71240038006001402580150036001c8508e20800f1cc4002804b002a006c000862f026a) (q (ReplayFast.packedGroup 3 0xc0038135000a012c006800914ee384a004c005000e002c0068001000604d4263804b0e5a1094246801707664e8420280bb001e046469281ff049a002432e834701e1003e24680170766000c1ad866701e1003600180010096381c70f81812386006c0c28e1a80170014000804b01c2006c0058e070d323852005c0050096001c070801b000615140058495001a039c654400b8096006c0008e0903a619a2003c00b000e0014000804b03a60384332400b800e0014025800b092a00340e980e1195e006c8508ca8801b000c396804b0022006c00081d30cd2169468d801306c1002e00380050096074c070878a800f) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41055 : (runProg 6 (evenMask 217) (s41055,get4 s41055 0) p41055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h46 h56 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z6535,(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),Z4470,(R Z7612 u44 44),(R u93 Z1076 93)⟩,⟨Z1854,(R Z5350 u84 84),Z1854,Z1854⟩,⟨(R u56 Z2646 56),Z5714,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u12 Z156 12),Z3704,(R Z6648 u44 44),(R u12 Z156 12)⟩,⟨Z1327,Z4612,Z1327,Z1327⟩,⟨Z1999,Z5432,Z1999,Z1999⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z5822 u103 103) u106 106),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R Z6994 u44 44),(R u65 Z434 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5196 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5521,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3022,Z6050,Z3022,Z3022⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4310 u84 84),Z7328,(R (R Z748 u13 13) u16 16)⟩,⟨Z1659,Z5267,Z1659,Z1659⟩,⟨(R u49 Z2500 49),Z5607,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u128 Z3200 128),Z6262,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,Z6562,(R u65 Z31 65)⟩,⟨Z1141,Z4513,(R (R Z7716 u28 28) u44 44),Z1141⟩,⟨Z1870,(R Z5368 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z5732 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3758,Z6694,(R u14 Z256 14)⟩,⟨Z1353,(R Z4644 u103 103),Z1353,Z1353⟩,⟨(R u72 Z2071 72),Z5453,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u49 Z2907 49),Z5856,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4210,(R Z7088 u44 44),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1499 93),Z5213,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z5539,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3044,Z6090,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4346,Z7491,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R Z5290 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R Z5633 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3297 128),Z6368,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z6590,(R u65 Z65 65)⟩,⟨Z1174,Z4533,(R Z7769 u44 44),Z1174⟩,⟨Z1937,(R Z5388 u84 84),Z1937,Z1937⟩,⟨Z2751,(R Z5763 u103 103),Z2751,Z2751⟩⟩,⟨⟨Z316,Z3801,(R Z6830 u28 28),Z316⟩,⟨Z1390,(R Z4669 u106 106),Z1390,Z1390⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5474 u106 106),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2968,Z5974,Z2968,Z2968⟩⟩,⟨⟨Z550,Z4236,Z7182,Z550⟩,⟨(R u93 Z1533 93),Z5230,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),(R Z5561 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3084 128),Z6146,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z934,Z4388,(R Z7524 u44 44),Z934⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨(R u113 Z2551 113),Z5660,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3321,Z6414,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,Z6620,(R u1 Z102 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4559 u103 103),(R Z7821 u44 44),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1971,(R Z5407 u84 84),Z1971,Z1971⟩,⟨(R u56 Z2790 56),(R Z5796 u106 106),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3860,(R Z6864 u44 44),(R Z352 u103 103)⟩,⟨Z1411,Z4702,Z1411,Z1411⟩,⟨Z2225,Z5497,Z2225,Z2225⟩,⟨Z3000,Z6008,Z3000,Z3000⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4262 u84 84),(R Z7250 u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1582 93),Z5248,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5585,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6206 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z990 24),(R Z4442 u106 106),(R Z7547 u44 44),(R u24 Z990 24)⟩,⟨Z1825,(R Z5330 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2590 49),(R Z5688 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3372,(R Z6498 u28 28),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z6542 u44 44),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R Z4486 u106 106),(R Z7692 u28 28),(R u93 Z1088 93)⟩,⟨Z1858,(R Z5354 u84 84),Z1858,Z1858⟩,⟨Z2662,(R Z5718 u106 106),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z180 72),Z3710,Z6660,(R u72 Z180 72)⟩,⟨(R Z1333 u28 28),(R (R Z4623 u103 103) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2031,Z5437,Z2031,Z2031⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z5829 u103 103),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3946 u106 106),Z7011,(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5525 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3028,Z6062,Z3028,Z3028⟩⟩,⟨⟨Z776,Z4320,(R Z7347 u28 28),Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5274,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R Z5617 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),Z6274,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,Z6572,(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),Z4518,(R Z7723 u28 28),(R Z1145 u88 88)⟩,⟨(R u45 Z1880 45),(R Z5373 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2720 113),(R Z5737 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3762,(R Z6757 u44 44),(R Z270 u8 8)⟩,⟨Z1357,(R Z4650 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2084 45),(R Z5457 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z5867,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4216,Z7092,Z512⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5217,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2325 109),(R Z5543 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3048,Z6106,Z3048,Z3048⟩⟩,⟨⟨Z904,Z4352,Z7495,Z904⟩,⟨(R Z1759 u106 106),(R Z5295 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2522,Z5642,Z2522,Z2522⟩,⟨(R u128 Z3306 128),Z6378,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,Z6595,(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),Z4542,(R Z7778 u44 44),(R Z1195 u88 88)⟩,⟨(R Z1946 u46 46),(R (R Z5392 u84 84) u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2770,(R Z5771 u106 106),Z2770,Z2770⟩⟩,⟨⟨Z320,Z3829,(R Z6834 u28 28),Z320⟩,⟨Z1394,Z4675,Z1394,Z1394⟩,⟨Z2203,Z5479,Z2203,Z2203⟩,⟨Z2976,(R Z5986 u28 28),Z2976,Z2976⟩⟩,⟨⟨Z556,Z4246,Z7207,Z556⟩,⟨(R u29 Z1554 29),Z5235,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),(R Z5566 u106 106),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3088,Z6156,Z3088,Z3088⟩⟩,⟨⟨Z957,Z4404,(R Z7532 u44 44),Z957⟩,⟨Z1800,(R Z5317 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z5667,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3331,(R Z6422 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R Z6631 u44 44),(R u65 Z116 65)⟩,⟨Z1254,Z4565,Z1254,Z1254⟩,⟨Z1975,(R Z5417 u84 84),Z1975,Z1975⟩,⟨(R u56 Z2796 56),(R Z5801 u106 106),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3868,Z6887,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1446,Z4707,Z1446,Z1446⟩,⟨Z2233,Z5502,Z2233,Z2233⟩,⟨Z3005,Z6016,Z3005,Z3005⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4272 u84 84),(R Z7274 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z5253,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2476 80),(R Z5590 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6214,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u24 Z996 24),Z4449,Z7554,(R u24 Z996 24)⟩,⟨Z1834,(R Z5334 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z5696,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3384,(R (R Z6506 u28 28) u44 44),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z6547,(R u65 Z22 65)⟩,⟨(R u24 Z1108 24),Z4496,(R (R Z7705 u28 28) u44 44),(R u24 Z1108 24)⟩,⟨Z1862,(R Z5358 u84 84),Z1862,Z1862⟩,⟨(R (R Z2677 u84 84) u120 120),Z5723,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3719,Z6668,(R u1 Z201 1)⟩,⟨Z1342,(R Z4627 u103 103),Z1342,Z1342⟩,⟨(R u56 Z2038 56),Z5443,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2852 56),(R Z5837 u103 103),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4190 u84 84),Z7054,(R u14 Z466 14)⟩,⟨(R u93 Z1491 93),(R Z5205 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z5530,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3033,Z6072,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4332,(R Z7370 u44 44),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5280,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z5623,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3243 128),Z6286,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z6578,(R u1 Z40 1)⟩,⟨(R u24 Z1149 24),(R Z4523 u103 103),Z7735,(R u24 Z1149 24)⟩,⟨(R u109 Z1906 109),(R Z5377 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2736 56),Z5742,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u72 Z285 72),Z3767,(R Z6799 u44 44),(R u72 Z285 72)⟩,⟨Z1378,(R Z4655 u106 106),Z1378,Z1378⟩,⟨(R u109 Z2121 109),Z5462,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2949,Z5899,Z2949,Z2949⟩⟩,⟨⟨(R u12 Z517 12),(R Z4223 u103 103),(R Z7138 u44 44),(R u12 Z517 12)⟩,⟨(R u29 Z1507 29),Z5222,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z5551 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3052,(R Z6126 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z926,Z4368,(R Z7514 u28 28),Z926⟩,⟨(R Z1763 u106 106),Z5300,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2527 49),Z5650,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3313 128),Z6386,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z6604 u44 44),Z88⟩,⟨(R Z1199 u88 88),Z4547,(R Z7800 u44 44),(R Z1199 u88 88)⟩,⟨Z1957,(R (R Z5397 u84 84) u106 106),Z1957,Z1957⟩,⟨Z2780,Z5781,Z2780,Z2780⟩⟩,⟨⟨(R Z325 u8 8),Z3847,(R Z6841 u44 44),(R Z325 u8 8)⟩,⟨Z1401,Z4686,Z1401,Z1401⟩,⟨(R Z2210 u44 44),(R Z5483 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2990,Z5994,Z2990,Z2990⟩⟩,⟨⟨(R Z560 u76 76),Z4251,(R Z7238 u28 28),(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),(R Z5239 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),(R Z5571 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3092,Z6182,Z3092,Z3092⟩⟩,⟨⟨Z979,Z4417,Z7536,Z979⟩,⟨(R Z1814 u103 103),(R Z5321 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2574,Z5675,Z2574,Z2574⟩,⟨Z3339,Z6430,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R Z6636 u44 44),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z4583,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,Z5422,Z1984,Z1984⟩,⟨Z2804,Z5809,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z392 72),Z3876,(R Z6948 u28 28),(R u72 Z392 72)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4726,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2238,Z5510,Z2238,Z2238⟩,⟨Z3009,Z6024,Z3009,Z3009⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4278 u84 84),Z7311,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1606,Z5258,Z1606,Z1606⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5596,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3158,Z6224,Z3158,Z3158⟩⟩,⟨⟨Z1005,Z4458,(R Z7582 u28 28),Z1005⟩,⟨Z1846,(R Z5340 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2614 113),Z5701,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3433,(R Z6514 u28 28),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,Z6554,(R u65 Z26 65)⟩,⟨Z1128,Z4508,(R Z7709 u28 28),Z1128⟩,⟨Z1866,(R Z5364 u84 84),Z1866,Z1866⟩,⟨Z2681,(R Z5727 u103 103),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3737,Z6680,(R u65 Z239 65)⟩,⟨Z1347,(R Z4639 u103 103),Z1347,Z1347⟩,⟨(R u56 Z2047 56),(R Z5447 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z5844 u106 106),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4200,(R Z7084 u28 28),(R u12 Z475 12)⟩,⟨(R u93 Z1495 93),Z5209,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R Z5534 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,Z6082,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4338 u103 103),(R Z7378 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,(R (R Z5285 u103 103) u106 106),Z1730,Z1730⟩,⟨(R u113 Z2513 113),(R Z5627 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3291 128),(R Z6360 u28 28),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z6584,(R u1 Z45 1)⟩,⟨Z1160,(R Z4527 u106 106),Z7746,Z1160⟩,⟨Z1930,(R (R Z5383 u84 84) u106 106),Z1930,Z1930⟩,⟨(R u56 Z2746 56),Z5750,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z298 u78 78),Z3793,Z6810,(R Z298 u78 78)⟩,⟨(R Z1383 u28 28),(R Z4664 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2144,Z5467,Z2144,Z2144⟩,⟨Z2959,Z5960,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z522 12),(R Z4228 u106 106),(R Z7153 u44 44),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),Z5226,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z5557,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6136,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4381,(R Z7518 u28 28),(R Z930 u84 84)⟩,⟨Z1782,Z5305,Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z5655 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,(R Z6406 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z6612,(R u1 Z92 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4552,Z7808,(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1966,(R (R Z5402 u84 84) u106 106),Z1966,Z1966⟩,⟨(R Z2784 u120 120),(R Z5791 u103 103),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z3855,Z6850,(R u72 Z332 72)⟩,⟨Z1407,Z4691,Z1407,Z1407⟩,⟨Z2219,(R Z5488 u106 106),Z2219,Z2219⟩,⟨(R Z2996 u106 106),(R Z6002 u44 44),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4256 u84 84),(R Z7243 u28 28),(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),Z5244,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5578,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨(R u128 Z3096 128),Z6198,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4426,Z7542,(R Z984 u84 84)⟩,⟨Z1819,(R Z5326 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R Z5682 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3353,Z6438,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R Z6643 u44 44),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R Z4592 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1993,Z5428,Z1993,Z1993⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z5817 u103 103) u106 106),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,Z6953,(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),Z4732,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2273,Z5515,Z2273,Z2273⟩,⟨Z3016,Z6036,Z3016,Z3016⟩⟩,⟨⟨Z741,(R Z4294 u84 84),Z7315,Z741⟩,⟨(R u80 Z1644 80),Z5262,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2494 49),(R Z5601 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 Z3195 128),(R Z6252 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u29 Z1056 29),Z4465,(R Z7598 u44 44),(R u29 Z1056 29)⟩,⟨Z1850,(R (R Z5345 u84 84) u106 106),Z1850,Z1850⟩,⟨Z2626,(R Z5709 u103 103),Z2626,Z2626⟩,⟨Z3451,(R Z6524 u28 28),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,Z6536,(R u1 Z7 1)⟩,⟨(R u93 Z1077 93),Z4472,(R Z7614 u44 44),(R u93 Z1077 93)⟩,⟨Z1855,(R Z5351 u84 84),Z1855,Z1855⟩,⟨(R u56 Z2647 56),Z5715,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u12 Z161 12),Z3706,Z6654,(R u12 Z161 12)⟩,⟨(R Z1328 u28 28),Z4614,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2001,Z5434,Z2001,Z2001⟩,⟨(R Z2839 u103 103),(R Z5823 u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R Z7002 u44 44),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R Z5197 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5522,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3024,Z6052,Z3024,Z3024⟩⟩,⟨⟨(R Z750 u13 13),Z4313,Z7330,(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5269 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2502 49),Z5608,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3209,Z6264,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3514,Z6563,(R u65 Z32 65)⟩,⟨(R Z1142 u88 88),Z4515,(R Z7718 u28 28),(R Z1142 u88 88)⟩,⟨Z1871,(R Z5370 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R Z5733 u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3759,Z6696,(R u14 Z264 14)⟩,⟨Z1354,(R Z4647 u103 103),Z1354,Z1354⟩,⟨(R u72 Z2074 72),Z5454,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2921 113),Z5861,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4211,Z7089,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1500,(R Z5214 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z5540,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,Z6092,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4348,Z7492,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R Z5291 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2518 113),(R Z5636 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3300 128),Z6370,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z6591,(R u65 Z66 65)⟩,⟨Z1187,Z4534,Z7770,Z1187⟩,⟨Z1940,(R Z5389 u84 84),Z1940,Z1940⟩,⟨Z2754,(R Z5766 u103 103),Z2754,Z2754⟩⟩,⟨⟨Z317,Z3808,(R Z6831 u28 28),Z317⟩,⟨Z1391,(R Z4670 u106 106),Z1391,Z1391⟩,⟨(R (R Z2159 u44 44) u46 46),Z5475,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2970,Z5976,Z2970,Z2970⟩⟩,⟨⟨Z551,Z4242,Z7202,Z551⟩,⟨(R u93 Z1535 93),Z5232,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),(R Z5563 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3085 128),Z6148,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z936,(R Z4389 u103 103),Z7525,Z936⟩,⟨Z1789,(R Z5313 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z5661,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3325,Z6416,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,Z6622,(R u1 Z103 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4560 u103 103),(R Z7823 u44 44),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1972,(R Z5409 u84 84),Z1972,Z1972⟩,⟨(R u56 Z2791 56),(R Z5797 u106 106),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3861,(R Z6865 u44 44),(R u72 Z380 72)⟩,⟨Z1412,Z4703,Z1412,Z1412⟩,⟨Z2229,Z5498,Z2229,Z2229⟩,⟨Z3002,Z6010,Z3002,Z3002⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4265 u84 84),(R Z7265 u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1583 93),Z5249,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2470 80),Z5586,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6208 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z992,(R Z4443 u106 106),(R Z7549 u44 44),Z992⟩,⟨Z1828,(R Z5331 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z5691 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3373,(R Z6500 u28 28),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R Z6543 u44 44),(R u65 Z19 65)⟩,⟨Z1091,(R Z4487 u106 106),(R Z7694 u28 28),Z1091⟩,⟨Z1859,(R (R Z5355 u84 84) u103 103),Z1859,Z1859⟩,⟨Z2668,Z5719,Z2668,Z2668⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3715,Z6662,(R (R Z191 u76 76) u84 84)⟩,⟨Z1335,(R (R Z4624 u103 103) u106 106),Z1335,Z1335⟩,⟨Z2032,Z5438,Z2032,Z2032⟩,⟨(R u56 Z2846 56),(R Z5830 u103 103),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z455,Z3950,(R Z7016 u44 44),Z455⟩,⟨(R u93 Z1488 93),(R (R Z5201 u84 84) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z5526,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3029,Z6066,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4326,(R Z7348 u28 28),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5277 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5618 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),Z6278,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R Z6574 u44 44),(R u1 Z37 1)⟩,⟨Z1146,Z4520,(R Z7724 u28 28),Z1146⟩,⟨(R u45 Z1885 45),(R (R Z5374 u84 84) u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2726 113),Z5738,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3763,(R Z6768 u28 28),(R u72 Z276 72)⟩,⟨Z1358,(R Z4651 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2090 45),Z5458,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2942,Z5868,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z513 12),Z4217,Z7093,(R u12 Z513 12)⟩,⟨(R u29 Z1504 29),Z5219,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z5546,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3049,Z6114,Z3049,Z3049⟩⟩,⟨⟨Z906,Z4358,Z7496,Z906⟩,⟨(R Z1760 u106 106),(R Z5296 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2524 49),Z5644,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3309 128),Z6380,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z6596,(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),Z4543,(R Z7797 u44 44),(R Z1196 u88 88)⟩,⟨(R Z1948 u46 46),(R (R Z5394 u84 84) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2777,(R Z5772 u106 106),Z2777,Z2777⟩⟩,⟨⟨(R Z321 u8 8),Z3830,(R Z6835 u28 28),(R Z321 u8 8)⟩,⟨Z1395,Z4676,Z1395,Z1395⟩,⟨Z2205,Z5480,Z2205,Z2205⟩,⟨Z2979,(R Z5988 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z557,Z4247,(R Z7208 u44 44),Z557⟩,⟨(R u29 Z1555 29),Z5236,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R Z5567 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3089 128),Z6162,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z959,Z4412,Z7533,Z959⟩,⟨Z1811,(R Z5318 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2556 113),(R Z5672 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3333,(R Z6424 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R Z6632 u44 44),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z4569,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z5418,Z1976,Z1976⟩,⟨(R u56 Z2797 56),Z5804,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u72 Z386 72),Z3873,(R Z6906 u28 28),(R u72 Z386 72)⟩,⟨Z1452,Z4708,Z1452,Z1452⟩,⟨Z2235,Z5506,Z2235,Z2235⟩,⟨Z3006,Z6018,Z3006,Z3006⟩⟩,⟨⟨(R u14 Z688 14),(R Z4273 u84 84),Z7280,(R u14 Z688 14)⟩,⟨(R u93 Z1593 93),Z5255,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5591 u106 106),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6216,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z999,Z4450,Z7555,Z999⟩,⟨Z1837,(R Z5335 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z5697,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3385,(R (R Z6508 u28 28) u44 44),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z6548,(R u65 Z23 65)⟩,⟨(R u24 Z1111 24),Z4502,(R Z7706 u28 28),(R u24 Z1111 24)⟩,⟨Z1863,(R Z5361 u84 84),Z1863,Z1863⟩,⟨(R Z2678 u84 84),Z5724,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z207 1),Z3724,Z6674,(R u1 Z207 1)⟩,⟨Z1344,(R Z4628 u103 103),Z1344,Z1344⟩,⟨Z2041,Z5444,Z2041,Z2041⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z5840 u106 106),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4192 u84 84),Z7055,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1492 93),(R Z5206 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z5531,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3034,(R Z6074 u44 44),Z3034,Z3034⟩⟩,⟨⟨Z830,Z4333,Z7371,Z830⟩,⟨Z1712,Z5282,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z5624,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 Z3245 128),Z6350,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z6579,(R u1 Z41 1)⟩,⟨(R u24 Z1154 24),(R Z4524 u103 103),(R Z7741 u44 44),(R u24 Z1154 24)⟩,⟨(R u109 Z1917 109),(R Z5379 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2737 56),Z5744,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u72 Z286 72),Z3771,Z6800,(R u72 Z286 72)⟩,⟨Z1380,(R Z4656 u106 106),Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z5463,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2952,Z5939,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z518 12),(R Z4224 u103 103),(R Z7145 u44 44),(R u12 Z518 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5223,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2363 109),(R Z5552 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3054,(R Z6128 u28 28),Z3054,Z3054⟩⟩,⟨⟨Z927,Z4377,(R (R Z7515 u28 28) u44 44),Z927⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z5652,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6388,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z6606,(R u1 Z89 1)⟩,⟨Z1200,Z4548,(R Z7801 u44 44),Z1200⟩,⟨Z1962,(R (R Z5398 u84 84) u106 106),Z1962,Z1962⟩,⟨(R Z2781 u120 120),Z5782,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z328 72),Z3848,Z6842,(R u72 Z328 72)⟩,⟨Z1403,Z4687,Z1403,Z1403⟩,⟨(R Z2211 u44 44),(R Z5485 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2993 u106 106),Z5996,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R Z561 u76 76),Z4252,(R Z7240 u28 28),(R Z561 u76 76)⟩,⟨(R u29 Z1565 29),(R Z5240 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z5574,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3093,(R Z6190 u28 28),Z3093,Z3093⟩⟩,⟨⟨Z980,Z4420,(R Z7539 u44 44),Z980⟩,⟨Z1815,(R Z5322 u84 84),Z1815,Z1815⟩,⟨Z2575,Z5678,Z2575,Z2575⟩,⟨Z3341,Z6432,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R Z6638 u44 44),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z4584,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1986,(R Z5423 u103 103),Z1986,Z1986⟩,⟨Z2807,Z5810,Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3877,Z6950,(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R Z1465 u76 76) u84 84),Z4727,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2239,Z5512,Z2239,Z2239⟩,⟨Z3011,Z6030,Z3011,Z3011⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4280 u84 84),Z7312,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5259,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5597,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6238,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),Z4461,(R Z7583 u28 28),(R u24 Z1008 24)⟩,⟨Z1847,(R Z5341 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z5705,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3434,(R Z6516 u28 28),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,Z6556,(R u65 Z27 65)⟩,⟨Z1138,Z4510,(R (R Z7712 u28 28) u44 44),Z1138⟩,⟨Z1867,(R (R Z5365 u84 84) u103 103),Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R Z5729 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3738,Z6682,Z244⟩,⟨Z1348,(R Z4640 u103 103),Z1348,Z1348⟩,⟨(R Z2052 u8 8),Z5448,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2893,(R Z5845 u106 106),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z476 14),Z4202,Z7085,(R u14 Z476 14)⟩,⟨(R u93 Z1496 93),Z5210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),(R Z5535 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,Z6084,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4340 u103 103),(R Z7379 u44 44),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,(R Z5286 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2514 113),(R Z5629 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3293 128),Z6362,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z6586,(R u65 Z62 65)⟩,⟨Z1165,(R Z4528 u106 106),(R Z7748 u44 44),Z1165⟩,⟨Z1931,(R Z5384 u84 84),Z1931,Z1931⟩,⟨(R u56 Z2748 56),Z5751,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z300,Z3794,(R Z6811 u44 44),Z300⟩,⟨(R Z1384 u28 28),(R Z4666 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2146,Z5468,Z2146,Z2146⟩,⟨Z2962,Z5962,Z2962,Z2962⟩⟩,⟨⟨Z524,Z4230,Z7175,Z524⟩,⟨(R u93 Z1528 93),(R Z5227 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),Z5558,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3079 128),Z6138,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4382,(R Z7519 u28 28),(R Z931 u84 84)⟩,⟨Z1783,Z5306,Z1783,Z1783⟩,⟨(R u49 Z2532 49),(R Z5656 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,(R Z6408 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,Z6614,(R u1 Z99 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4553,(R Z7818 u44 44),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1967,(R Z5403 u84 84),Z1967,Z1967⟩,⟨(R Z2786 u120 120),(R Z5793 u103 103),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z3856,(R Z6856 u44 44),(R u72 Z334 72)⟩,⟨Z1408,Z4692,Z1408,Z1408⟩,⟨Z2222,(R Z5489 u106 106),Z2222,Z2222⟩,⟨(R Z2997 u106 106),(R Z6003 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4257 u84 84),(R Z7244 u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1569 29),Z5245,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5579,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R u128 Z3097 128),Z6200,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4428,Z7543,(R Z985 u84 84)⟩,⟨Z1821,(R Z5327 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z5684 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3355,Z6442,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z139,Z3688,(R Z6644 u44 44),Z139⟩,⟨(R u93 Z1299 93),(R Z4596 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1995,Z5429,Z1995,Z1995⟩,⟨(R Z2835 u120 120),(R (R Z5818 u103 103) u106 106),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,Z6957,(R u1 Z414 1)⟩,⟨(R u29 Z1472 29),(R Z5193 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2276,Z5516,Z2276,Z2276⟩,⟨Z3018,Z6038,Z3018,Z3018⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4296 u84 84),Z7318,(R (R Z745 u13 13) u16 16)⟩,⟨(R u128 Z1645 128),Z5263,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2496 49),Z5602,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3196 128),Z6254,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u29 Z1057 29),Z4466,(R Z7605 u44 44),(R u29 Z1057 29)⟩,⟨Z1851,(R Z5346 u84 84),Z1851,Z1851⟩,⟨Z2628,(R Z5710 u106 106),Z2628,Z2628⟩,⟨Z3452,(R Z6526 u28 28),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z6538,(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),(R Z4481 u103 103),(R (R Z7690 u28 28) u44 44),(R u93 Z1082 93)⟩,⟨Z1856,(R Z5352 u84 84),Z1856,Z1856⟩,⟨Z2648,Z5716,Z2648,Z2648⟩⟩,⟨⟨(R Z164 u8 8),Z3707,Z6656,(R Z164 u8 8)⟩,⟨(R Z1329 u28 28),Z4616,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2002,(R Z5435 u103 103),Z2002,Z2002⟩,⟨(R u56 Z2841 56),(R Z5826 u103 103),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,Z7004,(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),(R Z5198 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5523,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3025,(R Z6058 u28 28),Z3025,Z3025⟩⟩,⟨⟨(R u80 Z755 80),Z4314,(R Z7345 u28 28),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5270 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2503 49),Z5612,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3211,Z6270,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z6570,(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),Z4516,(R Z7719 u28 28),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5371 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2714 113),(R Z5735 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3760,Z6748,(R u14 Z265 14)⟩,⟨Z1355,(R Z4648 u103 103),Z1355,Z1355⟩,⟨(R (R Z2077 u103 103) u120 120),Z5455,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z5862,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4212,Z7090,(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1501 29),(R Z5215 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z5541,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3046,Z6094,Z3046,Z3046⟩⟩,⟨⟨Z883,Z4349,Z7493,Z883⟩,⟨Z1751,(R Z5292 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R Z5637 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3302 128),Z6372,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,Z6592,(R u65 Z67 65)⟩,⟨Z1192,Z4535,(R Z7776 u44 44),Z1192⟩,⟨Z1943,(R (R (R Z5390 u84 84) u103 103) u106 106),Z1943,Z1943⟩,⟨Z2768,(R Z5768 u106 106),Z2768,Z2768⟩⟩,⟨⟨Z318,Z3823,(R (R Z6832 u28 28) u44 44),Z318⟩,⟨Z1392,(R Z4671 u106 106),Z1392,Z1392⟩,⟨(R (R Z2162 u44 44) u46 46),Z5476,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z2971,Z5978,Z2971,Z2971⟩⟩,⟨⟨Z554,Z4243,(R Z7204 u28 28),Z554⟩,⟨(R Z1552 u78 78),Z5233,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2395 45),(R Z5564 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3086,Z6150,Z3086,Z3086⟩⟩,⟨⟨Z941,(R Z4392 u103 103),Z7529,Z941⟩,⟨Z1791,(R Z5315 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2553 113),Z5662,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,Z6418,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,Z6624,(R u1 Z104 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4563 u106 106),Z7833,(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1973,(R Z5410 u84 84),Z1973,Z1973⟩,⟨(R u56 Z2793 56),(R Z5799 u106 106),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3864,(R Z6866 u44 44),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1440,Z4704,Z1440,Z1440⟩,⟨Z2230,Z5500,Z2230,Z2230⟩,⟨Z3003,Z6012,Z3003,Z3003⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4266 u84 84),Z7269,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5251 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5587,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6210,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z993,(R Z4444 u106 106),(R Z7550 u44 44),Z993⟩,⟨Z1830,(R (R Z5332 u84 84) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R Z5692 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3375,(R Z6502 u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R Z6544 u44 44),(R u65 Z20 65)⟩,⟨Z1095,Z4490,(R (R Z7698 u28 28) u44 44),Z1095⟩,⟨Z1860,(R (R Z5356 u84 84) u106 106),Z1860,Z1860⟩,⟨(R Z2675 u120 120),Z5720,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,Z6664,(R u1 Z195 1)⟩,⟨Z1337,(R Z4625 u103 103),Z1337,Z1337⟩,⟨(R u56 Z2033 56),Z5441,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z5831 u103 103),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z459,Z3963,(R Z7017 u44 44),Z459⟩,⟨(R u93 Z1489 93),(R Z5202 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z5527,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3031,Z6068,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4328,(R Z7349 u28 28),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5278 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z5619,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,Z6280,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R Z6575 u44 44),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),(R Z4521 u103 103),Z7733,(R Z1147 u88 88)⟩,⟨Z1894,(R (R Z5375 u84 84) u106 106),Z1894,Z1894⟩,⟨Z2731,Z5740,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z277 72),Z3764,(R Z6795 u28 28),(R u72 Z277 72)⟩,⟨Z1359,(R Z4652 u106 106),Z1359,Z1359⟩,⟨(R u45 Z2095 45),Z5459,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,Z5875,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z515 12),Z4220,Z7099,(R u12 Z515 12)⟩,⟨(R u29 Z1505 29),Z5220,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z5549,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3050,Z6118,Z3050,Z3050⟩⟩,⟨⟨Z907,Z4364,(R Z7512 u28 28),Z907⟩,⟨Z1761,(R Z5297 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z5645,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 (R Z3311 u120 120) 128),Z6382,(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R Z6602 u44 44),(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),Z4544,(R Z7798 u44 44),(R Z1197 u88 88)⟩,⟨Z1951,(R (R Z5395 u84 84) u103 103),Z1951,Z1951⟩,⟨Z2778,Z5778,Z2778,Z2778⟩⟩,⟨⟨(R Z322 u8 8),Z3842,Z6839,(R Z322 u8 8)⟩,⟨Z1396,Z4682,Z1396,Z1396⟩,⟨Z2206,(R (R Z5481 u103 103) u106 106),Z2206,Z2206⟩,⟨Z2985,Z5990,Z2985,Z2985⟩⟩,⟨⟨Z558,Z4248,(R Z7216 u28 28),Z558⟩,⟨(R u29 Z1556 29),Z5237,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R Z5569 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3090 128),Z6170,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z960,Z4414,Z7534,Z960⟩,⟨(R Z1812 u103 103),(R (R Z5319 u84 84) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),(R Z5673 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3335,Z6426,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R Z6634 u44 44),(R u65 Z118 65)⟩,⟨(R u29 Z1266 29),Z4572,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1981,Z5419,Z1981,Z1981⟩,⟨Z2801,Z5805,Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3874,Z6918,(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4722,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2236,Z5507,Z2236,Z2236⟩,⟨Z3007,Z6020,Z3007,Z3007⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4276 u84 84),Z7307,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z5256,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u128 Z2478 128),Z5592,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6218,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z1001 24),Z4451,(R Z7580 u28 28),(R u24 Z1001 24)⟩,⟨(R Z1839 u44 44),(R Z5338 u84 84),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2612 113),Z5699,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3403,(R Z6510 u28 28),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z6550,(R u65 Z24 65)⟩,⟨Z1114,Z4506,(R Z7707 u28 28),Z1114⟩,⟨Z1864,(R Z5362 u84 84),Z1864,Z1864⟩,⟨(R (R Z2679 u84 84) u120 120),(R (R Z5725 u103 103) u106 106),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,Z6676,(R u65 Z221 65)⟩,⟨Z1345,(R Z4631 u103 103),Z1345,Z1345⟩,⟨(R u56 Z2042 56),Z5445,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z5841 u106 106),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4194,Z7064,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1493 93),(R Z5207 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z5532,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3035,Z6078,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4334,Z7373,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5283,Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R (R Z5625 u103 103) u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3246 128),Z6352,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z6580,(R u1 Z42 1)⟩,⟨(R u24 Z1155 24),(R Z4525 u106 106),Z7742,(R u24 Z1155 24)⟩,⟨(R Z1920 u103 103),(R Z5380 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,Z5745,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z289 72),Z3773,Z6801,(R u72 Z289 72)⟩,⟨(R Z1381 u28 28),(R Z4662 u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2128 109),Z5464,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2957,Z5954,Z2957,Z2957⟩⟩,⟨⟨(R u12 Z519 12),(R Z4226 u106 106),Z7148,(R u12 Z519 12)⟩,⟨(R u29 Z1509 29),Z5224,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5554,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6130,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z928,Z4378,(R Z7516 u28 28),Z928⟩,⟨Z1770,Z5302,Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z5653,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 (R Z3315 u120 120) 128),Z6390,(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,Z6608,(R u1 Z90 1)⟩,⟨(R u24 Z1202 24),Z4550,Z7803,(R u24 Z1202 24)⟩,⟨Z1963,(R (R Z5400 u84 84) u106 106),Z1963,Z1963⟩,⟨(R Z2782 u120 120),(R (R Z5789 u103 103) u106 106),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z3852,Z6848,(R u72 Z329 72)⟩,⟨Z1404,Z4688,Z1404,Z1404⟩,⟨(R Z2212 u44 44),(R Z5486 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2994,Z5998,Z2994,Z2994⟩⟩,⟨⟨(R Z562 u76 76),(R Z4254 u84 84),(R (R Z7241 u28 28) u44 44),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),Z5241,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z5575,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3094,(R Z6192 u28 28),Z3094,Z3094⟩⟩,⟨⟨Z982,Z4422,Z7540,Z982⟩,⟨(R Z1817 u103 103),(R Z5324 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z5679,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3351,Z6434,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R Z6639 u44 44),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z4588,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1987,(R Z5424 u106 106),Z1987,Z1987⟩,⟨Z2828,Z5815,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3878,Z6951,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1468 29),Z4730,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,(R Z5513 u103 103),Z2240,Z2240⟩,⟨Z3012,Z6032,Z3012,Z3012⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z4284 u84 84) u103 103),(R Z7313 u44 44),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u128 Z1639 128),(R Z5260 u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2490 49),Z5599,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6242,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z1013 u28 28),Z4462,(R Z7584 u28 28),(R Z1013 u28 28)⟩,⟨Z1848,(R Z5342 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z5707,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3437,(R Z6518 u28 28),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,Z6558,(R u65 Z28 65)⟩,⟨Z1139,Z4511,(R (R Z7713 u28 28) u44 44),Z1139⟩,⟨Z1868,(R (R Z5366 u84 84) u106 106),Z1868,Z1868⟩,⟨(R u49 Z2687 49),(R Z5730 u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z247,Z3739,Z6690,Z247⟩,⟨Z1349,(R Z4642 u103 103),Z1349,Z1349⟩,⟨Z2067,Z5449,Z2067,Z2067⟩,⟨(R u49 Z2895 49),(R Z5846 u106 106),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z478 14),Z4206,Z7086,(R u14 Z478 14)⟩,⟨(R u93 Z1497 93),Z5211,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z5536,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3042,Z6086,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4342 u106 106),Z7384,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R Z5287 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z5630 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3294 128),Z6366,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z6587,(R u65 Z63 65)⟩,⟨Z1167,Z4531,(R Z7749 u44 44),Z1167⟩,⟨Z1934,(R Z5385 u84 84),Z1934,Z1934⟩,⟨(R u56 Z2749 56),Z5752,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z314,Z3799,Z6812,Z314⟩,⟨(R Z1385 u28 28),(R Z4667 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2156,Z5471,Z2156,Z2156⟩,⟨Z2963,Z5966,Z2963,Z2963⟩⟩,⟨⟨Z525,Z4234,(R Z7177 u28 28),Z525⟩,⟨(R u93 Z1530 93),(R Z5228 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R (R Z5559 u103 103) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3082,Z6140,Z3082,Z3082⟩⟩,⟨⟨(R Z932 u84 84),Z4383,Z7522,(R Z932 u84 84)⟩,⟨Z1784,Z5310,Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z5657,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3319,Z6410,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,Z6616,(R u1 Z100 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4556,(R Z7819 u44 44),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1968,(R Z5405 u84 84),Z1968,Z1968⟩,⟨Z2787,(R Z5794 u103 103),Z2787,Z2787⟩⟩,⟨⟨Z340,Z3858,Z6857,Z340⟩,⟨Z1409,Z4699,Z1409,Z1409⟩,⟨Z2223,(R Z5492 u106 106),Z2223,Z2223⟩,⟨(R Z2998 u106 106),(R Z6004 u44 44),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4258 u84 84),(R Z7245 u28 28),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1580 93),Z5246,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5580,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3098,Z6202,Z3098,Z3098⟩⟩,⟨⟨(R Z986 u84 84),Z4436,Z7544,(R Z986 u84 84)⟩,⟨Z1822,(R Z5328 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R Z5685 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3357,(R Z6494 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z6646 u44 44),Z141⟩,⟨Z1307,Z4602,Z1307,Z1307⟩,⟨Z1996,Z5430,Z1996,Z1996⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z5820 u103 103) u106 106),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R Z6986 u28 28),(R u1 Z415 1)⟩,⟨(R u29 Z1473 29),(R Z5194 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2285,Z5519,Z2285,Z2285⟩,⟨Z3019,Z6046,Z3019,Z3019⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4306 u84 84),(R Z7321 u28 28),(R (R Z746 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5265,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2497 49),Z5603,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 Z3198 128),Z6258,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z1065,Z4467,Z7606,Z1065⟩,⟨Z1852,(R Z5347 u84 84),Z1852,Z1852⟩,⟨Z2637,Z5711,Z2637,Z2637⟩,⟨Z3454,(R Z6528 u28 28),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3462,Z6540,(R u1 Z14 1)⟩,⟨(R u93 Z1083 93),(R Z4484 u103 103),(R Z7691 u28 28),(R u93 Z1083 93)⟩,⟨Z1857,(R Z5353 u84 84),Z1857,Z1857⟩,⟨Z2652,(R Z5717 u103 103),Z2652,Z2652⟩⟩,⟨⟨(R u72 Z174 72),Z3708,Z6658,(R u72 Z174 72)⟩,⟨(R Z1330 u28 28),Z4620,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2030,(R Z5436 u106 106),Z2030,Z2030⟩,⟨(R u56 Z2843 56),(R Z5827 u103 103),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3942 u103 103),(R Z7009 u44 44),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),(R Z5199 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2293 u76 76),(R Z5524 u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3026,(R Z6060 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z769,Z4316,(R (R Z7346 u28 28) u44 44),Z769⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5272,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2504 49),Z5615,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R Z3232 u64 64),Z6272,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z6571,Z35⟩,⟨(R Z1144 u88 88),Z4517,(R Z7720 u28 28),(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5372 u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),(R Z5736 u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3761,(R Z6753 u28 28),(R u14 Z267 14)⟩,⟨Z1356,(R Z4649 u106 106),Z1356,Z1356⟩,⟨Z2083,(R Z5456 u103 103),Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z5866,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4215,Z7091,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1502 29),Z5216,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z5542,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3047,Z6102,Z3047,Z3047⟩⟩,⟨⟨Z894,Z4350,(R Z7494 u44 44),Z894⟩,⟨Z1757,(R Z5293 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2521 113),Z5641,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3303 128),(R Z6374 u44 44),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z6594,(R u65 Z68 65)⟩,⟨Z1193,Z4536,(R Z7777 u44 44),Z1193⟩,⟨(R Z1945 u46 46),(R (R Z5391 u84 84) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2769,(R Z5769 u106 106),Z2769,Z2769⟩⟩,⟨⟨Z319,Z3827,(R Z6833 u28 28),Z319⟩,⟨Z1393,(R Z4672 u106 106),Z1393,Z1393⟩,⟨Z2189,Z5478,Z2189,Z2189⟩,⟨Z2973,Z5980,Z2973,Z2973⟩⟩,⟨⟨Z555,Z4245,Z7206,Z555⟩,⟨Z1553,Z5234,Z1553,Z1553⟩,⟨(R u45 Z2396 45),(R Z5565 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3087,Z6154,Z3087,Z3087⟩⟩,⟨⟨Z954,(R Z4396 u106 106),Z7531,Z954⟩,⟨Z1799,(R Z5316 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2554 113),(R Z5665 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,Z6420,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R Z6630 u44 44),(R u65 Z115 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4564 u106 106),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1974,(R Z5411 u84 84),Z1974,Z1974⟩,⟨(R u56 Z2795 56),(R Z5800 u106 106),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u72 Z383 72),Z3866,(R Z6867 u44 44),(R u72 Z383 72)⟩,⟨Z1443,Z4705,Z1443,Z1443⟩,⟨Z2232,Z5501,Z2232,Z2232⟩,⟨Z3004,Z6014,Z3004,Z3004⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4270 u84 84),(R Z7272 u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z5252,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 Z2473 128),Z5589,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6212,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u24 Z995 24),Z4446,Z7553,(R u24 Z995 24)⟩,⟨Z1831,(R (R Z5333 u84 84) u106 106),Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z5693,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3382,(R Z6504 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z6546,(R u65 Z21 65)⟩,⟨(R u24 Z1107 24),Z4495,(R Z7699 u28 28),(R u24 Z1107 24)⟩,⟨Z1861,(R Z5357 u84 84),Z1861,Z1861⟩,⟨(R (R Z2676 u84 84) u120 120),Z5722,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3718,Z6666,(R u1 Z200 1)⟩,⟨Z1341,(R Z4626 u103 103),Z1341,Z1341⟩,⟨(R u56 Z2036 56),Z5442,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z5836 u103 103),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3970,Z7039,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1490 93),(R Z5203 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5529,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3032,Z6070,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4329,(R Z7351 u28 28),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5279,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z5620,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3242 128),Z6282,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R Z6576 u44 44),(R u1 Z39 1)⟩,⟨Z1148,(R Z4522 u103 103),(R Z7734 u44 44),Z1148⟩,⟨(R u109 Z1905 109),(R Z5376 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z5741,Z2734,Z2734⟩⟩,⟨⟨Z283,Z3765,Z6798,Z283⟩,⟨Z1360,(R Z4654 u106 106),Z1360,Z1360⟩,⟨Z2107,Z5461,Z2107,Z2107⟩,⟨Z2947,Z5879,Z2947,Z2947⟩⟩,⟨⟨(R u12 Z516 12),(R Z4222 u103 103),(R Z7130 u44 44),(R u12 Z516 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5221,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2357 109),Z5550,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3051,Z6120,Z3051,Z3051⟩⟩,⟨⟨Z908,Z4366,(R Z7513 u28 28),Z908⟩,⟨(R Z1762 u106 106),Z5298,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2526 49),Z5646,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z6384,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3632,(R Z6603 u44 44),Z87⟩,⟨(R Z1198 u88 88),Z4546,(R Z7799 u44 44),(R Z1198 u88 88)⟩,⟨Z1956,(R (R Z5396 u84 84) u103 103),Z1956,Z1956⟩,⟨Z2779,Z5780,Z2779,Z2779⟩⟩,⟨⟨(R Z323 u8 8),Z3845,Z6840,(R Z323 u8 8)⟩,⟨Z1400,Z4684,Z1400,Z1400⟩,⟨Z2209,(R Z5482 u103 103),Z2209,Z2209⟩,⟨Z2987,Z5992,Z2987,Z2987⟩⟩,⟨⟨(R Z559 u76 76),Z4250,Z7224,(R Z559 u76 76)⟩,⟨(R u29 Z1557 29),Z5238,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),(R Z5570 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3091 128),Z6178,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z962,Z4416,Z7535,Z962⟩,⟨(R Z1813 u103 103),(R (R Z5320 u84 84) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),Z5674,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,Z6428,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R Z6635 u44 44),(R u65 Z125 65)⟩,⟨Z1278,Z4579,Z1278,Z1278⟩,⟨Z1983,Z5420,Z1983,Z1983⟩,⟨Z2803,Z5806,Z2803,Z2803⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3875,Z6946,(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1463 u76 76) u84 84),Z4723,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2237,Z5508,Z2237,Z2237⟩,⟨Z3008,Z6022,Z3008,Z3008⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4277 u84 84),Z7310,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1595 93),Z5257,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2479 80),Z5593,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6222,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z1002 24),Z4452,(R (R Z7581 u28 28) u44 44),(R u24 Z1002 24)⟩,⟨Z1845,(R Z5339 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z5700,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3432,(R Z6512 u28 28),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z6552,(R u65 Z25 65)⟩,⟨Z1127,Z4507,(R Z7708 u28 28),Z1127⟩,⟨Z1865,(R Z5363 u84 84),Z1865,Z1865⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z5726 u103 103),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,Z6678,(R u65 Z232 65)⟩,⟨Z1346,(R Z4632 u103 103),Z1346,Z1346⟩,⟨(R u56 Z2044 56),(R Z5446 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z5842 u106 106),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4196,Z7082,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1494 93),Z5208,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z5533,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,Z6080,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4336,(R Z7377 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,Z5284,Z1729,Z1729⟩,⟨(R u113 Z2512 113),(R Z5626 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3263,(R Z6358 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z6582,(R u1 Z44 1)⟩,⟨(R u24 Z1158 24),(R Z4526 u106 106),Z7745,(R u24 Z1158 24)⟩,⟨Z1924,(R Z5381 u84 84),Z1924,Z1924⟩,⟨(R u56 Z2745 56),Z5746,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z292,Z3774,(R Z6807 u28 28),Z292⟩,⟨(R Z1382 u28 28),(R Z4663 u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2133 u106 106),(R Z5465 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2958,Z5958,Z2958,Z2958⟩⟩,⟨⟨(R u12 Z520 12),(R Z4227 u106 106),(R Z7152 u44 44),(R u12 Z520 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5225,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2382,Z5556,Z2382,Z2382⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6134,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z929,Z4380,(R Z7517 u28 28),Z929⟩,⟨Z1771,Z5304,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z5654,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 (R Z3316 u120 120) 128),Z6394,(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z6610,(R u1 Z91 1)⟩,⟨(R u24 Z1203 24),Z4551,Z7804,(R u24 Z1203 24)⟩,⟨Z1964,(R (R Z5401 u84 84) u106 106),Z1964,Z1964⟩,⟨(R Z2783 u120 120),(R Z5790 u103 103),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3854,(R Z6849 u44 44),(R u72 Z331 72)⟩,⟨Z1406,Z4690,Z1406,Z1406⟩,⟨(R Z2214 u44 44),(R Z5487 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2995 u106 106),Z6000,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4255 u84 84),(R Z7242 u28 28),(R Z563 u76 76)⟩,⟨(R u29 Z1567 29),Z5242,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z5576,Z2435,Z2435⟩,⟨(R u128 Z3095 128),Z6194,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4425,Z7541,(R Z983 u84 84)⟩,⟨Z1818,(R Z5325 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R Z5680 u103 103) u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3352,Z6436,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R Z6640 u44 44),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R Z4590 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1990,Z5426,Z1990,Z1990⟩,⟨Z2831,Z5816,Z2831,Z2831⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3879,(R Z6952 u44 44),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1469 29),Z4731,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,(R Z5514 u106 106),Z2241,Z2241⟩,⟨Z3015,Z6034,Z3015,Z3015⟩⟩,⟨⟨Z724,(R Z4293 u84 84),Z7314,Z724⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5261 u106 106),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2493 49),(R Z5600 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6250 u28 28),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z1042,Z4463,(R Z7590 u44 44),Z1042⟩,⟨Z1849,(R Z5343 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z5708,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3439,(R Z6520 u28 28),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,Z6559,(R u65 Z30 65)⟩,⟨Z1140,Z4512,(R (R Z7714 u28 28) u44 44),Z1140⟩,⟨Z1869,(R Z5367 u84 84),Z1869,Z1869⟩,⟨Z2705,(R Z5731 u103 103),Z2705,Z2705⟩⟩,⟨⟨(R u14 Z255 14),Z3756,Z6692,(R u14 Z255 14)⟩,⟨Z1350,(R Z4643 u103 103),Z1350,Z1350⟩,⟨(R u72 Z2069 72),Z5452,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u49 Z2901 49),(R Z5852 u106 106),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4208,Z7087,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),Z5212,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z5537,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,Z6088,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4344 u106 106),(R Z7490 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z5289 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z5631 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3296 128),Z6367,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z6588,(R u65 Z64 65)⟩,⟨Z1168,Z4532,(R Z7750 u44 44),Z1168⟩,⟨Z1936,(R Z5387 u84 84),Z1936,Z1936⟩,⟨(R u56 Z2750 56),(R Z5753 u103 103),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z315,Z3800,Z6813,Z315⟩,⟨Z1388,(R Z4668 u106 106),Z1388,Z1388⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5473 u103 103),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2965,Z5968,Z2965,Z2965⟩⟩,⟨⟨Z531,Z4235,(R Z7181 u44 44),Z531⟩,⟨(R u93 Z1531 93),Z5229,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R Z5560 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3083 128),(R Z6142 u44 44),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4386,Z7523,(R Z933 u84 84)⟩,⟨Z1787,Z5311,Z1787,Z1787⟩,⟨(R u113 Z2550 113),Z5658,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3320,Z6412,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,Z6618,(R u1 Z101 1)⟩,⟨(R u24 Z1212 24),(R Z4557 u103 103),(R Z7820 u44 44),(R u24 Z1212 24)⟩,⟨Z1969,(R Z5406 u84 84),Z1969,Z1969⟩,⟨(R u56 Z2789 56),(R Z5795 u103 103),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z343,Z3859,(R Z6863 u44 44),Z343⟩,⟨Z1410,Z4700,Z1410,Z1410⟩,⟨Z2224,(R Z5493 u106 106),Z2224,Z2224⟩,⟨Z2999,Z6006,Z2999,Z2999⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4260 u84 84),Z7249,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1581 93),Z5247,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5584,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3102,Z6204,Z3102,Z3102⟩⟩,⟨⟨Z988,(R Z4437 u103 103),(R Z7546 u44 44),Z988⟩,⟨Z1824,(R Z5329 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2589 49),(R Z5686 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3359,(R Z6496 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3703,(R Z6647 u44 44),(R u12 Z150 12)⟩,⟨Z1317,Z4604,Z1317,Z1317⟩,⟨Z1998,Z5431,Z1998,Z1998⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z5821 u103 103) u106 106),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z429 u13 13),Z3883,(R Z6987 u28 28),(R Z429 u13 13)⟩,⟨(R u29 Z1476 29),(R Z5195 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2289 u106 106),Z5520,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3020,Z6048,Z3020,Z3020⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4308 u84 84),Z7327,(R (R Z747 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5266,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2498 49),Z5606,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u128 Z3199 128),Z6260,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4468,Z7608,(R u93 Z1070 93)⟩,⟨Z1853,(R Z5349 u84 84),Z1853,Z1853⟩,⟨(R u56 Z2645 56),Z5712,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3455,Z6534,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41055 ok41055)
