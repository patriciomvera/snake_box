import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966985670672) (lf 9003074071839315427408) (lf 57349)) (node (lf 127005875364007) (lf 7896071241543333707806) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 85222218055702) (lf 1646665) (lf 1646665)) (node (lf 130307497500845) (lf 9076536751577721241612) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 4899282953) (lf 13087604776) (lf 4899282953) (lf 4899282953)) (node (lf 3154468879) (lf 117659287601196) (lf 3154468879) (lf 3154468879)) (node (lf 1062963875027697860) (lf 1044936279022436408) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1144050110474928310) (lf 1153051256509267982) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 44531361882121) (lf 1144024264971190339) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 117661435084876) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 1130538760896692312) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 7969741127546529169444) (lf 3293453) (lf 3293453))) (node (node (lf 1302683) (lf 13422362640) (lf 1302683) (lf 1302683)) (node (lf 1126004372394033306) (lf 1071941932861472780) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7315693605) (lf 7969741112153366380552) (lf 7315693605) (lf 7315693605)) (node (lf 3178833) (lf 7674728341350577111096) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 138549404860432) (lf 1153055660595642472) (lf 1335435)) (node (lf 57728185999399) (lf 6715398561528040243240) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 747687708499165220) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 1153035863212032012) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 13087637548) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 138550143057966) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513254010118275088) (lf 972885282054144068) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1007723) (lf 1153029266679037972) (lf 1007723) (lf 1007723))) (node (node (lf 10537312403) (lf 16912769148) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1130493675550572552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 1108015261108060268) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 7969876235535350530084) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572064459407374) (lf 7379454319987958022172) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 882790748645785614) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 936823494653034504) (lf 7047274567) (lf 7047274567)) (node (lf 3309923) (lf 9076843020541638803512) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9463472261) (lf 900827138327379996) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 7896107275837910876200) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 1071946881670430756) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389566579) (lf 6789140487533087719438) (lf 8389566579) (lf 8389566579))) (node (node (lf 112711552835717) (lf 12080144436) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 139650057355316) (lf 3691421747) (lf 3691421747)) (node (lf 16443449555) (lf 118757658394694) (lf 16443449555) (lf 16443449555)) (node (lf 14093884496544902529086) (lf 8560027923010472411158) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615985488019) (lf 900806791724777488) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 1130533257969762312) (lf 4362543157) (lf 4362543157)) (node (lf 17181638864) (lf 1152998479547695112) (lf 17181638864) (lf 17181638864)) (node (lf 3178801) (lf 8781587017975575740452) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 7527172387765978988572) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 140747891392526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258185) (lf 8707836055084459556872) (lf 7047258185) (lf 7047258185)) (node (lf 3482023) (lf 9076734940747651481668) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 10940039198) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 7379508371979579588652) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1062940781927301158) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 882783596988366862) (lf 8523800631) (lf 8523800631))) (node (node (lf 9961448981879765196806) (lf 963875879145463872) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101716973740197) (lf 9371846814931498893376) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 1044949473161969744) (lf 65426915254295) (lf 65426915254295)) (node (lf 3219847) (lf 140747555258390) (lf 3219847) (lf 3219847))) (node (node (lf 3825393673) (lf 11543085072) (lf 3825393673) (lf 3825393673)) (node (lf 499763) (lf 747682759690207244) (lf 499763) (lf 499763)) (node (lf 1990887) (lf 8781316786604770230280) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1044920335634071572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726059) (lf 6051198665889813790732) (lf 15906726059) (lf 15906726059)) (node (lf 3359103) (lf 1044953867785797702) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 90119) (lf 105557613084688) (lf 1153056758496673872) (lf 90119)) (node (lf 8486285992611741450374) (lf 109961766567966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 972862741730230294) (lf 40136939708425) (lf 40136939708425)) (node (lf 1067481769849749676) (lf 828739301948194828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 92368171745412) (lf 783720904101576748) (lf 92368171745412) (lf 92368171745412)) (node (lf 7449468943) (lf 98967723868206) (lf 7449468943) (lf 7449468943)) (node (lf 1062963875027648652) (lf 1071957876786708536) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986913337) (lf 7674521155976508391444) (lf 7986913337) (lf 7986913337))) (node (node (lf 1204243) (lf 13690830915) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 139652339056726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777879) (lf 1071984265065775208) (lf 1777879) (lf 1777879)) (node (lf 3457297) (lf 1153012775078117412) (lf 3457297) (lf 3457297))) (node (node (lf 33537050976269) (lf 13690830864) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389140541) (lf 1107970729880502284) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 7231952413996934955016) (lf 15906709733) (lf 15906709733)) (node (lf 3408215) (lf 972878680487936056) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 734173611149213724) (lf 1153055660864077932) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 7379508369780556333096) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745161) (lf 882795697320525860) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718383) (lf 1153040261258608652) (lf 17114718383) (lf 17114718383))) (node (node (lf 42333143932939) (lf 819750800632234030) (lf 42333143932939) (lf 42333143932939)) (node (lf 3154485265) (lf 100067638165556) (lf 3154485265) (lf 3154485265)) (node (lf 14027432137) (lf 1062957274601717828) (lf 14027432137) (lf 14027432137)) (node (lf 2056427) (lf 7969930269934786052116) (lf 2056427) (lf 2056427))) (node (node (lf 12147990677) (lf 17047249022) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 1130504670667014152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 1130537662861443182) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 9076680879959936892964) (lf 3490079) (lf 3490079))) (node (node (lf 855771350710796430) (lf 9371702679952213475356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 936833944174329870) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 1071931485487415304) (lf 7449927719) (lf 7449927719)) (node (lf 3228009) (lf 1153052358839484472) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 7896125290236420390952) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296242312) (lf 828753601303609382) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104664576181) (lf 7969732108252646506510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918828891447050372) (lf 900827140072210486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 105565330604086) (lf 16308936883) (lf 16308936883)) (node (lf 16443449541) (lf 129752774836294) (lf 16443449541) (lf 16443449541)) (node (lf 141304358953199) (lf 9076545764274534137878) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118208171532423) (lf 774711497837576208) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543145) (lf 1130537656016338952) (lf 4362543145) (lf 4362543145)) (node (lf 827459) (lf 7969633025762309292040) (lf 827459) (lf 827459)) (node (lf 3424565) (lf 8560262117887677497380) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414894044026257412) (lf 9371909845535072895004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 738675560972320788) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108474212521) (lf 9003074032256896827400) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408249) (lf 1153040265016705092) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4764917767) (lf 1134993975838007326) (lf 4764917767) (lf 4764917767)) (node (lf 3020201997) (lf 7527091331768779194412) (lf 3020201997) (lf 3020201997)) (node (lf 100344827885064449117683724) (lf 1098969578946330662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 113039213249465437307715638) (lf 936826793187917838) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 96217938911367) (lf 1144019866924638272) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573461) (lf 138551351017536) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 1071971070926241872) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 1153035863883120662) (lf 3449251) (lf 3449251))) (node (node (lf 5972860937) (lf 963865983540641808) (lf 5972860937) (lf 5972860937)) (node (lf 516147) (lf 882790748511567884) (lf 516147) (lf 516147)) (node (lf 1925315) (lf 675614715594063880) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 1153029267886997542) (lf 3293509) (lf 3293509))) (node (node (lf 88858040197222780681601030) (lf 7895990176750040891422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713432342661) (lf 1071941933398343700) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 8707529812508821061644) (lf 1941613) (lf 1941613)) (node (lf 3506559) (lf 140751984590918) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 112155286855696) (lf 9076861052532334362712) (lf 1204357)) (node (lf 2751782949) (lf 9371909846634584522782) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745223) (lf 1062934734277804054) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 882782497476739084) (lf 1957999) (lf 1957999))) (node (node (lf 109962438189190) (lf 819749701120606252) (lf 109962438189190) (lf 109962438189190)) (node (lf 105015105872015) (lf 7379562416274619760686) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681615) (lf 1107986673805738040) (lf 16040681615) (lf 16040681615)) (node (lf 7852597337) (lf 7231862348601457147924) (lf 7852597337) (lf 7852597337))) (node (node (lf 12013707411) (lf 1144026463994478659) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 1130480481410842632) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 1108013062084804712) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 7969822192339821985828) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020038606860) (lf 6198817663272125448220) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 698139315632504846) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 8560117987306438590472) (lf 16443613413) (lf 16443613413)) (node (lf 3359067) (lf 8560226100085774745656) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 878296495806578716) (lf 2483101701) (lf 2483101701)) (node (lf 7046897705) (lf 7379517376979811090472) (lf 7046897705) (lf 7046897705)) (node (lf 128107132035269) (lf 1130517866685792292) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577896691) (lf 6051198666989325418510) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143932933) (lf 963865983540813870) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362444841) (lf 7527172400960118521908) (lf 4362444841) (lf 4362444841)) (node (lf 1728595) (lf 1098986071620747332) (lf 1728595) (lf 1728595)) (node (lf 14020088513050138345532) (lf 9076861015148939018260) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2080563219) (lf 711654505045000208) (lf 2080563219) (lf 2080563219)) (node (lf 3825655861) (lf 137997836664840) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 1130538762775740532) (lf 8389369885) (lf 8389369885)) (node (lf 3227941) (lf 1044925280483328036) (lf 3227941) (lf 3227941))) (node (node (lf 12886196380) (lf 7895981168451274506268) (lf 12886196380) (lf 12886196380)) (node (lf 17114341567) (lf 1044920335231418382) (lf 17114341567) (lf 17114341567)) (node (lf 16040927463) (lf 7969930263337716285448) (lf 16040927463) (lf 16040927463)) (node (lf 3178861) (lf 972885277557702724) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13221666949) (lf 1144021518205829148) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 9298122875837170237480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 91269867552806) (lf 15772262603) (lf 15772262603)) (node (lf 16980549813) (lf 9002749776382260445198) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171471) (lf 1135007172595253302) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 9371846809433940754486) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134154915823812) (lf 134150821412934) (lf 134154915823812) (lf 134154915823812)) (node (lf 1148555360443678910) (lf 9076626829067826954262) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 963857191810515078) (lf 963862685005709328) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107974313) (lf 140754333794312) (lf 101717107974313) (lf 101717107974313)) (node (lf 843811) (lf 5534689829625983565832) (lf 843811) (lf 843811)) (node (lf 3359035) (lf 1153040262869221412) (lf 3359035) (lf 3359035))) (node (node (lf 99517145063557) (lf 6641584558137745408030) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 1130504671472320532) (lf 680003) (lf 680003)) (node (lf 1049465172316979368) (lf 1153052355618258952) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3187075) (lf 1153055658179723332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 878296496611885096) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 105564659515436) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 140754334040102) (lf 130306155323595) (lf 130306155323595)) (node (lf 140204310323415) (lf 7969930266636251168782) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 783713206178758790) (lf 963880277192015907) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 9298077857433082495048) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1130538760359821392) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 9076861016248450646038) (lf 3178761) (lf 3178761))) (node (node (lf 1261056275651919880) (lf 12080021520) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564843) (lf 936833944040112140) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 738665110377365512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 1153035864956862502) (lf 3227975) (lf 3227975))) (node (node (lf 88859811120685952352403462) (lf 7379508364282998194206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931077) (lf 140747891441684) (lf 13758931077) (lf 13758931077)) (node (lf 13429720636300764741676) (lf 6125057699778824273932) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 89620801110032) (lf 140753863868486) (lf 89620801110032) (lf 89620801110032))))) (node (node (node (node (lf 1204359) (lf 286736) (lf 1153055659521900632) (lf 1204359)) (node (lf 3825541159) (lf 6641602578033813061672) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874309) (lf 1107970730551590934) (lf 57729796874309) (lf 57729796874309)) (node (lf 1648386740300103726) (lf 972854491232124940) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 9597722763) (lf 918841537910636588) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 109962840309806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15973613710) (lf 107762541969476) (lf 15973613710) (lf 15973613710)) (node (lf 1693418338862694456) (lf 1153012774004375572) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7748434236364146507923) (lf 1135024764781297750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1130484879457419272) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 1071986464089030764) (lf 778315) (lf 778315)) (node (lf 3391773) (lf 9076626836764408348708) (lf 3391773) (lf 3391773))) (node (node (lf 10551816850382935736334) (lf 7895918118056491204636) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 1130493675953225742) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 7969876220142187741192) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 9002983986652628320312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 864780749122306076) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 9371765736944066543656) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1044925281758674980) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 6789077437138304417806) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017446539126980612) (lf 1135002771931029550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369129474180087848) (lf 9371846808334429126708) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16309215443) (lf 140750642962500) (lf 16309215443) (lf 16309215443)) (node (lf 140754468946164) (lf 7231862349700968775702) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5838921751) (lf 10469212176) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 1130522262853320712) (lf 3825655849) (lf 3825655849)) (node (lf 17248755921) (lf 6789032397843495747592) (lf 17248755921) (lf 17248755921)) (node (lf 3211559) (lf 140748494782500) (lf 3211559) (lf 3211559))) (node (node (lf 1351843) (lf 7896026204447548293148) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1130534357884059662) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 9002947931467330224136) (lf 16040911015) (lf 16040911015)) (node (lf 3162479) (lf 7969930296323065118788) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1006706695) (lf 783715955963707422) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 9372080988917983051816) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 972868789379727398) (lf 15772246155) (lf 15772246155)) (node (lf 7986896983) (lf 828740401459822606) (lf 7986896983) (lf 7986896983))) (node (node (lf 81604190059559036492267526) (lf 1144021519950659638) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 138550679928886) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154915709076) (lf 17181139014) (lf 134154915709076) (lf 134154915709076)) (node (lf 141304291885248) (lf 8560172038198548529174) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 7896026205551422750854) (lf 819749693805658128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 1130484879725854732) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 666607516339306504) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 1153049058962374692) (lf 3408193) (lf 3408193))) (node (node (lf 8412526040113757855906) (lf 92369580261406) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 137998641971220) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 6789041407241773760524) (lf 7449976939) (lf 7449976939)) (node (lf 3416479) (lf 1071971067906097222) (lf 3416479) (lf 3416479)))) (node (node (node (lf 747680011046158471) (lf 900812295390167080) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 129753983303820) (lf 9371846803936382615596) (lf 129753983303820) (lf 129753983303820)) (node (lf 130306155323589) (lf 138001057890360) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144050111280365782) (lf 9076770939857856561166) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1140973577) (lf 13423370312) (lf 1140973577) (lf 1140973577)) (node (lf 1098977826827436180) (lf 9371909869724328706120) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108004270019068054) (lf 1062968269717995608) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326217) (lf 6789149506826970382372) (lf 3326217) (lf 3326217))) (node (node (lf 237595) (lf 963875879145439248) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 1044920335097200652) (lf 1466523) (lf 1466523)) (node (lf 7047258181) (lf 1153011673687425032) (lf 7047258181) (lf 7047258181)) (node (lf 3490121) (lf 9076861025044543668262) (lf 3490121) (lf 3490121))) (node (node (lf 100616656707719) (lf 7379517371482252951582) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027664485213765386246) (lf 1130494776001740822) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104127639725) (lf 7674584201973245181964) (lf 139104127639725) (lf 139104127639725)) (node (lf 94562496643088) (lf 9002983999846767853648) (lf 94562496643088) (lf 94562496643088)))))) (node (node (node (node (node (lf 90117) (lf 100066497314832) (lf 9076861048134287851600) (lf 90117)) (node (lf 127005338427527) (lf 105563719991326) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453701) (lf 137998776188950) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127393965) (lf 1153011673955860492) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79791760605864921497911300) (lf 1134999476013858856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436111) (lf 138550008840236) (lf 3154436111) (lf 3154436111)) (node (lf 936861435992506508) (lf 1130531062167699512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372058511608756486326) (lf 1153052356020912142) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5435957261) (lf 1144024269602144328) (lf 5435957261) (lf 5435957261)) (node (lf 65424767508503) (lf 138552156323916) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 140754334449752) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 8560036937906308562980) (lf 3162383) (lf 3162383))) (node (node (lf 1269907) (lf 1135017065582231568) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 1130534357749841932) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549)) (node (lf 3211601) (lf 8560172056890246201400) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 138546787147792) (lf 9076870070726705397868) (lf 1597579)) (node (lf 57727112241161) (lf 95668786282536) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 1130494776941264932) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718439) (lf 8560262104693537964044) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 1135001675037114412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 139649654702126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010118275088) (lf 1130522266879852612) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2072827) (lf 936830091722801172) (lf 2072827) (lf 2072827))) (node (node (lf 12147925139) (lf 16912449603) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 747682759421771784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 1130538762238869612) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 8560172045895129923620) (lf 3359007) (lf 3359007))) (node (node (lf 10671546511) (lf 7527028272577902870556) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 1130511268139532302) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 972852292208869384) (lf 7047274535) (lf 7047274535)) (node (lf 3342691) (lf 1153049060304551992) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10000343173) (lf 918820090991370268) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 109962437656616) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045380) (lf 1098968479434702884) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 8389566565) (lf 7231862345302922264590) (lf 8389566565) (lf 8389566565))) (node (node (lf 112711552966797) (lf 1144013272338382900) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691405331) (lf 9372080995515052818484) (lf 3691405331) (lf 3691405331)) (node (lf 14564352149) (lf 138003205521478) (lf 14564352149) (lf 14564352149)) (node (lf 14093884496544902398014) (lf 9076536757075279380502) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118208171532435) (lf 918821190502694928) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 1071941932593037320) (lf 3825639465) (lf 3825639465)) (node (lf 843877) (lf 5460875831733246869512) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 9002947946860493013028) (lf 3211569) (lf 3211569))) (node (node (lf 88253503491431971867082756) (lf 109961632350236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744825) (lf 140754333843470) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047028777) (lf 8781623031379431981064) (lf 7047028777) (lf 7047028777)) (node (lf 3252619) (lf 1153035866970128452) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 10603749406) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 7527082324569524437036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1130533259983028262) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986667575) (lf 7969876223440722624526) (lf 7986667575) (lf 7986667575))) (node (node (lf 96217938911371) (lf 12886237248) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 112163071557696) (lf 101716973740181) (lf 101716973740181)) (node (lf 65427317907527) (lf 1130531063778312272) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293443) (lf 7969930271034297679894) (lf 3293443) (lf 3293443))) (node (node (lf 5972877321) (lf 1135001672419213328) (lf 5972877321) (lf 5972877321)) (node (lf 499755) (lf 1130494775330652172) (lf 499755) (lf 499755)) (node (lf 1892547) (lf 1153002877594271752) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 9076626837863919976486) (lf 3178821) (lf 3178821))) (node (node (lf 30239724216359) (lf 9297933719155262193694) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 1130531059751780372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 7231790286609372577804) (lf 16040943819) (lf 16040943819)) (node (lf 3383707) (lf 1062968266563715142) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994902544) (lf 9003056061838852423768) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 9298059819944828796958) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852103) (lf 1130522263792844822) (lf 48933703852103) (lf 48933703852103)) (node (lf 1135037413930401964) (lf 7674674273965792755724) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 109960357789828) (lf 878297596391964716) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049777679) (lf 7896026214343152943150) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730827) (lf 1130534360702631992) (lf 16040730827) (lf 16040730827)) (node (lf 7986815065) (lf 7969669061156398088212) (lf 7986815065) (lf 7986815065))) (node (node (lf 1543675923) (lf 13691805772) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 9372081014206750490710) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384969) (lf 1130534363923857512) (lf 14564384969) (lf 14564384969)) (node (lf 3358995) (lf 7231952429390097743908) (lf 3358995) (lf 3358995))) (node (node (lf 10478020865789331144716) (lf 14362001424) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 1130538755796418572) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 828737102924939272) (lf 16443580645) (lf 16443580645)) (node (lf 3424599) (lf 1107986671322316856) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 878288799225069596) (lf 1153056760375722092) (lf 1089541)) (node (lf 31338833158153) (lf 7527082322370501181480) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 90170355925028) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1144045712696983726) (lf 9076861010750892507148) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 24740957921293) (lf 864786790463569966) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461225) (lf 7379562419573154644020) (lf 4362461225) (lf 4362461225)) (node (lf 1712333) (lf 1130533261996294212) (lf 1712333) (lf 1712333)) (node (lf 2072701) (lf 1153035863748902932) (lf 2072701) (lf 2072701))) (node (node (lf 12147925125) (lf 1144052854756982908) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 882790748243132424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453047988378) (lf 1108016360619688046) (lf 137453047988378) (lf 137453047988378)) (node (lf 3522847) (lf 1153029267752779812) (lf 3522847) (lf 3522847))) (node (node (lf 1302685) (lf 6641602571436743295004) (lf 1302685) (lf 1302685)) (node (lf 12953575607) (lf 1130517865209397262) (lf 12953575607) (lf 12953575607)) (node (lf 7986798663) (lf 1098953083654291464) (lf 7986798663) (lf 7986798663)) (node (lf 3309929) (lf 9076897063737167347768) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074117765) (lf 1134992876326379548) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 112161460944936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874766045320) (lf 1130504672680280102) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16443662517) (lf 8560027918612425900046) (lf 16443662517) (lf 16443662517))) (node (node (lf 918828892453707914) (lf 963870386754863158) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388627) (lf 7896107283534492270646) (lf 12282388627) (lf 12282388627)) (node (lf 14564237461) (lf 138004547862598) (lf 14564237461) (lf 14564237461)) (node (lf 1153061709118619886) (lf 828744799506333718) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 118209782210711) (lf 783718697226534928) (lf 118209782210711) (lf 118209782210711)) (node (lf 532537) (lf 1107970729612066824) (lf 532537) (lf 532537)) (node (lf 827427) (lf 8781289765007005958152) (lf 827427) (lf 827427)) (node (lf 3359031) (lf 8781623046772594769956) (lf 3359031) (lf 3359031))) (node (node (lf 99517413531813) (lf 138548935098396) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 747682760227078164) (lf 565315) (lf 565315)) (node (lf 128108541542600) (lf 9076861008551869251592) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424633) (lf 1153049061109858372) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4765048839) (lf 1135014319085289502) (lf 4765048839) (lf 4765048839)) (node (lf 7315234853) (lf 7896026213243641315372) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 1130537658029604902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140204310421719) (lf 972855590743752718) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671480967) (lf 918844280247222307) (lf 10671480967) (lf 10671480967)) (node (lf 101716973625493) (lf 139650862661696) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 1130534362313244752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3514795) (lf 9076770944255903072278) (lf 3514795) (lf 3514795))) (node (node (lf 5973155861) (lf 11677319184) (lf 5973155861) (lf 5973155861)) (node (lf 417835) (lf 1130511268005314572) (lf 417835) (lf 417835)) (node (lf 1925283) (lf 7674521149379438624776) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 936839987327451174) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120685952419553314) (lf 95668115193886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15369576645) (lf 1130534358286712852) (lf 15369576645) (lf 15369576645)) (node (lf 68726792478797) (lf 6051207673089068548108) (lf 68726792478797) (lf 68726792478797)) (node (lf 3539327) (lf 140753058463814) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 112163272884240) (lf 1153051261475323992) (lf 1335429)) (node (lf 31338833174565) (lf 138549069316126) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 1071941933532561430) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291503) (lf 7969876222341210996748) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 109962438189188) (lf 864785690951942188) (lf 109962438189188) (lf 109962438189188)) (node (lf 131404458746023) (lf 105564793733166) (lf 131404458746023) (lf 131404458746023)) (node (lf 15973613770) (lf 1130538758749208632) (lf 15973613770) (lf 15973613770)) (node (lf 7852597305) (lf 738671707447132180) (lf 7852597305) (lf 7852597305))) (node (node (lf 14161191059) (lf 1144026468625399884) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 698136016694919176) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 1130538761970434152) (lf 761939) (lf 761939)) (node (lf 3473689) (lf 8560118002699601379364) (lf 3473689) (lf 3473689))) (node (node (lf 10537312397) (lf 6346391615862070296604) (lf 10537312397) (lf 10537312397)) (node (lf 8389107757) (lf 1130484879860072462) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 1153022668803866632) (lf 15906676933) (lf 15906676933)) (node (lf 3391835) (lf 8707800052675719594040) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 783712101566103580) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 7896026211044618059816) (lf 7046766601) (lf 7046766601)) (node (lf 114912455598217) (lf 972867689868099620) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662547) (lf 7674512145478718750734) (lf 16443662547) (lf 16443662547))) (node (node (lf 42334217805837) (lf 11678277678) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020234769) (lf 7896107282434980642868) (lf 3020234769) (lf 3020234769)) (node (lf 1761491) (lf 1130537660042870852) (lf 1761491) (lf 1761491)) (node (lf 114852565098911132447113276) (lf 1153052356423565332) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080563207) (lf 756690501989793808) (lf 2080563207) (lf 2080563207)) (node (lf 3825655861) (lf 936833943771676680) (lf 3825655861) (lf 3825655861)) (node (lf 8523604055) (lf 140754334679156) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 1071946878650204196) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 94568469331996) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 1130531059349127182) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375)) (node (lf 3195245) (lf 1044942872669372484) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221798021) (lf 756694358199435294) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 9371909852132142661672) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 137999849930790) (lf 13758980235) (lf 13758980235)) (node (lf 16443547829) (lf 9076536752677232869390) (lf 16443547829) (lf 16443547829))) (node (node (lf 17043571204107) (lf 1135014320695902262) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 118761350267028) (lf 138005084799046) (lf 118761350267028) (lf 118761350267028)) (node (lf 17249067261) (lf 1153022669743390742) (lf 17249067261) (lf 17249067261))) (node (node (lf 963870386419851410) (lf 11274616848) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719529) (lf 698136016963354636) (lf 106115288719529) (lf 106115288719529)) (node (lf 106994141370981130044981282) (lf 6051198663690790535176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 8781695104366632828964) (lf 3391803) (lf 3391803))) (node (node (lf 99517413499013) (lf 6715371534432717832222) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 882790749048438804) (lf 1614019) (lf 1614019)) (node (lf 128108541313192) (lf 1153056753664835592) (lf 128108541313192) (lf 128108541313192)) (node (lf 3219847) (lf 972891874627551302) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 783718697226534947) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 7527172396562072010796) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 882806692436803640) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204310323383) (lf 1153035863346249742) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9346855575561) (lf 963880282359513160) (lf 9346855575561) (lf 9346855575561)) (node (lf 828761849185206420) (lf 9371864833728054919240) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415255) (lf 140754334384208) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 1153052356557783062) (lf 3211529) (lf 3211529))) (node (node (lf 1261056277933637652) (lf 900819985864507408) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564827) (lf 1130517865075179532) (lf 1564827) (lf 1564827)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 8781623047872106397734) (lf 3293511) (lf 3293511))) (node (node (lf 100617059377319) (lf 98966650126366) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 140754333892628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788191944845393964) (lf 6789140486433576091660) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 86865915133968) (lf 140753998102598) (lf 86865915133968) (lf 86865915133968))))) (node (node (node (node (lf 1335431) (lf 1335312) (lf 1153056759033544792) (lf 1335431)) (node (lf 2751782921) (lf 7379472340983537303592) (lf 2751782921) (lf 2751782921)) (node (lf 44535120437257) (lf 1130538756467507222) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648386740300070958) (lf 1044912086343794700) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 11476770955) (lf 963877534184423468) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 9298059828740921819182) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15973564558) (lf 138001863196740) (lf 15973564558) (lf 15973564558)) (node (lf 1693418338057388088) (lf 7674674278363839266836) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1220629) (lf 1135024762163740739) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 698140414741495816) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007711) (lf 1130534364192292972) (lf 1007711) (lf 1007711)) (node (lf 3440925) (lf 1153022670682914852) (lf 3440925) (lf 3440925))) (node (node (lf 10551960965571011592206) (lf 86871887822876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 747682759824424974) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 9076770962947600744504) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 864776894858919964) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 1130531060825522212) (lf 128107668971721) (lf 128107668971721)) (node (lf 16309182643) (lf 7674521152677973508110) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049483) (lf 864790088998453300) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369119578441187344) (lf 112162266251316) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 14430134419) (lf 140754334285892) (lf 14430134419) (lf 14430134419)) (node (lf 140754468946156) (lf 738672806958759958) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 30238650327059) (lf 756691601501437968) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655849) (lf 1044920334828765192) (lf 3825655849) (lf 3825655849)) (node (lf 1777873) (lf 7674476113383164837896) (lf 1777873) (lf 1777873)) (node (lf 3227943) (lf 7969930278730879074340) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 100066027552796) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 1098963530759962638) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 9076734907762302648328) (lf 16577781927) (lf 16577781927)) (node (lf 3244399) (lf 8560226106682844512324) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1543577607) (lf 819744752982736926) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 6641611587432091074604) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1130522264866586662) (lf 1679437) (lf 1679437)) (node (lf 7986896951) (lf 7674674275065304383502) (lf 7986896951) (lf 7986896951))) (node (node (lf 9961376916589078724614) (lf 900825483422752832) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93089501971846011145191444) (lf 139650191573046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 17181925446) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1153029266813255702) (lf 3162371) (lf 3162371))) (node (node (lf 1543675913) (lf 900814488306286608) (lf 1543675913) (lf 1543675913)) (node (lf 101717040857256) (lf 698140415009931276) (lf 101717040857256) (lf 101717040857256)) (node (lf 1876163) (lf 7674512142180183867400) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 9076861023945032040484) (lf 3440961) (lf 3440961))) (node (node (lf 8412490009117514285188) (lf 7379472335485979164702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 42336097181701) (lf 936833944576983060) (lf 42336097181701) (lf 42336097181701)) (node (lf 109412288176133265261412394) (lf 639588117598289932) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3441021) (lf 1098992666072973382) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 900827139132686376) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 7896125292435443646508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 936849887965347896) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144050111280365750) (lf 1153040261392826382) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 44531361898505) (lf 1135017065582231619) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098979476296204436) (lf 138551887888456) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135254427492502) (lf 1071975468972752984) (lf 135254427492502) (lf 135254427492502)) (node (lf 3178765) (lf 7231871364596804927524) (lf 3178765) (lf 3178765))) (node (node (lf 253979) (lf 12885426192) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 1130531059214909452) (lf 2056371) (lf 2056371)) (node (lf 7047258149) (lf 6789149491433807593480) (lf 7047258149) (lf 7047258149)) (node (lf 3391821) (lf 1153051258119880742) (lf 3391821) (lf 3391821))) (node (node (lf 127005875314855) (lf 7896026205547059920926) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736542807803314182) (lf 1130504671606538262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307900154029) (lf 7969732107153134878732) (lf 130307900154029) (lf 130307900154029)) (node (lf 107213926793232) (lf 9076770976141740277840) (lf 107213926793232) (lf 107213926793232)))))) (node (node (node (node (node (lf 286725) (lf 100060054863888) (lf 1153051260938453072) (lf 286725)) (node (lf 6715398561535624495238) (lf 7527172388865490616350) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 936833944711200790) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135037413930598604) (lf 6789149493632830849036) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 110512261111943) (lf 1144006675268616232) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449468967) (lf 139649520484396) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697804) (lf 1062950677531951160) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986913385) (lf 1153056754067488782) (lf 7986913385) (lf 7986913385))) (node (node (lf 5435957257) (lf 963882476215304259) (lf 5435957257) (lf 5435957257)) (node (lf 65424633159703) (lf 139651667968076) (lf 65424633159703) (lf 65424633159703)) (node (lf 729175) (lf 1062977065811017832) (lf 729175) (lf 729175)) (node (lf 3211535) (lf 9002758795676143108132) (lf 3211535) (lf 3211535))) (node (node (lf 1269899) (lf 1144024264971190288) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 1098963530625744908) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 9002758780282980319240) (lf 7852564517) (lf 7852564517)) (node (lf 3244369) (lf 1153029269094957112) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 139648916504592) (lf 1153052362329145452) (lf 1335443)) (node (lf 3825541157) (lf 6715425583125804515368) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852041) (lf 828752501791981604) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773452463) (lf 8707836057283482812428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 1144008874291871788) (lf 1155085) (lf 1155085)) (node (lf 3154485289) (lf 7084369478396991160372) (lf 3154485289) (lf 3154485289)) (node (lf 184723389906960) (lf 1044942876092203076) (lf 184723389906960) (lf 184723389906960)) (node (lf 2089211) (lf 972858889278636052) (lf 2089211) (lf 2089211))) (node (node (lf 99516339626117) (lf 17046986878) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 1130494775062216712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 140754334613612) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 8781532974780047196196) (lf 3408159) (lf 3408159))) (node (node (lf 12819095703) (lf 7895963154052764991516) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 85221681184782) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 1044909887320539144) (lf 7986864231) (lf 7986864231)) (node (lf 3178857) (lf 9076861034940148318264) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074084997) (lf 963856087936163868) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 9298059825442386935848) (lf 128105521160357) (lf 128105521160357)) (node (lf 972891882211803272) (lf 1107975678689460260) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8389566517) (lf 738668408912248846) (lf 8389566517) (lf 8389566517))) (node (node (lf 774704907278172292) (lf 1144013269854871604) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 7379562420672666271798) (lf 12282405043) (lf 12282405043)) (node (lf 16443400389) (lf 127553751547974) (lf 16443400389) (lf 16443400389)) (node (lf 14093884496544365527102) (lf 1153011674626949142) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118209782145171) (lf 963857187447488528) (lf 118209782145171) (lf 118209782145171)) (node (lf 466997) (lf 1130534357481406472) (lf 466997) (lf 466997)) (node (lf 876645) (lf 6789041405042750504968) (lf 876645) (lf 876645)) (node (lf 3244337) (lf 9076734923155465437220) (lf 3244337) (lf 3244337))) (node (node (lf 88255274378863047984037892) (lf 112160655638556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559295) (lf 698140415546802196) (lf 17248559295) (lf 17248559295)) (node (lf 13282128667113555558440) (lf 1153040260990173192) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309943) (lf 8560262135479863541828) (lf 3309943) (lf 3309943)))) (node (node (node (lf 4764852231) (lf 13087522846) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1071947981182058534) (lf 59928551661581) (lf 59928551661581)) (node (lf 65428660084791) (lf 8560172033800502018062) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10671480971) (lf 12885450816) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025331) (lf 117660629778496) (lf 134702591025331) (lf 134702591025331)) (node (lf 52232641372183) (lf 1062963871671484496) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 8560226081394077073430) (lf 3326211) (lf 3326211))) (node (node (lf 5973155863) (lf 1144008871808172048) (lf 5973155863) (lf 5973155863)) (node (lf 499739) (lf 828747552983023628) (lf 499739) (lf 499739)) (node (lf 1892515) (lf 6124994647185017716744) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 1153022670817132582) (lf 3195205) (lf 3195205))) (node (node (lf 30239724199943) (lf 6715398556030482104350) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940561512599404548) (lf 1062934734143586324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 666609715362562060) (lf 16040943787) (lf 16040943787)) (node (lf 3408255) (lf 1071975465952673862) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 109962102112272) (lf 9076843038133824847960) (lf 1106053)) (node (lf 8486322024707295297670) (lf 112160789856286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 1044920335768289302) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298226494919463764140) (lf 7969822179145682452492) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812293645844612) (lf 810742501865848876) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415695) (lf 1098979474550980664) (lf 14027415695) (lf 14027415695)) (node (lf 7986815033) (lf 1153003977911222292) (lf 7986815033) (lf 7986815033))) (node (node (lf 82814444134824463330082835) (lf 1135019267223158860) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407757334) (lf 139654889193596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 1099005862830047336) (lf 14564384969) (lf 14564384969)) (node (lf 3375385) (lf 828752496087728164) (lf 3375385) (lf 3375385))) (node (node (lf 10478164980977407000588) (lf 16912449552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 140747891376140) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 7674674271766769500168) (lf 15638241477) (lf 15638241477)) (node (lf 3490135) (lf 140749836959800) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 756694358065217564) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 98967321215016) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 137999715713060) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990771) (lf 1153051256375050252) (lf 1990771) (lf 1990771))) (node (node (lf 42333143965709) (lf 900827139535339566) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154452497) (lf 105565196386356) (lf 3154452497) (lf 3154452497)) (node (lf 1712329) (lf 1071964473856475204) (lf 1712329) (lf 1712329)) (node (lf 14020088513050675347516) (lf 1153040261795479572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 810733704834072708) (lf 1144052852273938499) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 1130511267736879112) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1130538762373087342) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 936838887815823396) (lf 3178789) (lf 3178789))) (node (node (lf 1581215) (lf 7379472334386467536924) (lf 1581215) (lf 1581215)) (node (lf 12953575599) (lf 972862741193359374) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 1107960283043250184) (lf 7986798631) (lf 7986798631)) (node (lf 3342697) (lf 1153055657374416952) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221601413) (lf 1144003926019784732) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 9371864816135868874792) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443753096) (lf 882796796832153638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980549861) (lf 8707601871202370748430) (lf 16980549861) (lf 16980549861))) (node (node (lf 7527046286980775231620) (lf 963877534855512118) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 109963377180726) (lf 16308953267) (lf 16308953267)) (node (lf 16443449493) (lf 130852286480454) (lf 16443449493) (lf 16443449493)) (node (lf 1153061709118619838) (lf 7674674279463350894614) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 118209782145159) (lf 900812289282998288) (lf 118209782145159) (lf 118209782145159)) (node (lf 466985) (lf 1130538755527983112) (lf 466985) (lf 466985)) (node (lf 876647) (lf 9002650693891923230728) (lf 876647) (lf 876647)) (node (lf 3408183) (lf 9002983975657512042532) (lf 3408183) (lf 3408183))) (node (node (lf 95119098552453) (lf 139648446742556) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 1130494775867523092) (lf 581699) (lf 581699)) (node (lf 128108541542568) (lf 1153051256106614792) (lf 128108541542568) (lf 128108541542568)) (node (lf 3449251) (lf 9076861041537218084932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 1144003926154002462) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 100067101294636) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114897932) (lf 1107976778201088038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140204310421687) (lf 1044913185855422478) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11745222791) (lf 918844280247222339) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025317) (lf 7896125307828606435400) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1098992668690514000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 1153040261929697302) (lf 3547567) (lf 3547567))) (node (node (lf 5973155849) (lf 1135002771930857488) (lf 5973155849) (lf 5973155849)) (node (lf 94905178124558540946620442) (lf 85221546967052) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990851) (lf 7969669054559328321544) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 972868784883286054) (lf 3162439) (lf 3162439))) (node (node (lf 88859811084653856798556166) (lf 6715425577628246376478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495621) (lf 1130537656821645332) (lf 13490495621) (lf 13490495621)) (node (lf 68726792478765) (lf 7674521151578461880332) (lf 68726792478765) (lf 68726792478765)) (node (lf 89620666875920) (lf 1108015258624950342) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 1597573) (lf 117653516083216) (lf 1153052360986968152) (lf 1597573)) (node (lf 22542605918217) (lf 139648580960286) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 1130534358420930582) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538450182190) (lf 8560172032700990390284) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1138699) (lf 918828887084204067) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 7527172397661583638574) (lf 131403384938639) (lf 131403384938639)) (node (lf 13960298638) (lf 140749837656120) (lf 13960298638) (lf 13960298638)) (node (lf 7852466233) (lf 7674584206371291693076) (lf 7852466233) (lf 7852466233))) (node (node (lf 12013723795) (lf 14362632278) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 1130481580922486792) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 140753058881640) (lf 761931) (lf 761931)) (node (lf 3490073) (lf 8781478931584518651940) (lf 3490073) (lf 3490073))) (node (node (lf 86321998758028) (lf 6715326497336932417564) (lf 86321998758028) (lf 86321998758028)) (node (lf 8389107741) (lf 698140415144149006) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 882780298453483528) (lf 15906676901) (lf 15906676901)) (node (lf 3473755) (lf 1153035866164822072) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 878297595318222876) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 100066832859176) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906181) (lf 1044925280483049499) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443662515) (lf 1153002877996924942) (lf 16443662515) (lf 16443662515))) (node (node (lf 80999653353768227677749252) (lf 11677491246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362444817) (lf 109963242962996) (lf 4362444817) (lf 4362444817)) (node (lf 1990867) (lf 1107993270875504708) (lf 1990867) (lf 1990867)) (node (lf 141304224719085) (lf 6125057705276382412822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691241495) (lf 774704900767711248) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 1130517864806744072) (lf 4362543159) (lf 4362543159)) (node (lf 6376054815) (lf 140754334695542) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 1098968476817080356) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 95667980976156) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 1062934733740933134) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 8707800026287440527368) (lf 15638257831) (lf 15638257831)) (node (lf 3244397) (lf 1098986069003124804) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7231862348606289805445) (lf 878294296917508126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 138549740404776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925323) (lf 936839992360697894) (lf 1925323) (lf 1925323)) (node (lf 1135041812513980596) (lf 1153011674090078222) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 17043571204103) (lf 1144014371850010678) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915823764) (lf 135250333057094) (lf 134154915823764) (lf 134154915823764)) (node (lf 17249067201) (lf 882787995034877974) (lf 17249067201) (lf 17249067201))) (node (node (lf 963870385950048390) (lf 783720896249823248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288703145) (lf 698139315498287116) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892581) (lf 6124985639985762959368) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 9003056033251550101540) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 7379454321087469649950) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1130511268542185492) (lf 1663171) (lf 1663171)) (node (lf 128108407095464) (lf 5534662810227242549260) (lf 128108407095464) (lf 128108407095464)) (node (lf 3375485) (lf 1044949469739221062) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208351879) (lf 783718705078321192) (lf 11208351879) (lf 11208351879)) (node (lf 95119165653132) (lf 7896107278036934131756) (lf 95119165653132) (lf 95119165653132)) (node (lf 130305886871749) (lf 1130511270958104632) (lf 130305886871749) (lf 130305886871749)) (node (lf 140204310192311) (lf 8560262105793049591822) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1140973581) (lf 963880284506996808) (lf 1140973581) (lf 1140973581)) (node (lf 1098979476296319140) (lf 117661166649416) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135254427492562) (lf 1044953871208480856) (lf 135254427492562) (lf 135254427492562)) (node (lf 3227913) (lf 1153055655092715542) (lf 3227913) (lf 3227913))) (node (node (lf 1261056277933637640) (lf 12214255632) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 2056383) (lf 972862741059141644) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 7969732104954111623176) (lf 7315726437) (lf 7315726437)) (node (lf 3342663) (lf 1153040263003439142) (lf 3342663) (lf 3342663))) (node (node (lf 96218610196615) (lf 9371756724247253647390) (lf 96218610196615) (lf 96218610196615)) (node (lf 56630687899719) (lf 738675561106538518) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429788191944442740780) (lf 7231862344203410636812) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 107213658325008) (lf 8560262142076933308496) (lf 107213658325008) (lf 107213658325008))))) (node (node (node (node (lf 1597575) (lf 548880) (lf 9076861061328427384936) (lf 1597575)) (node (lf 7046766631) (lf 7527046293573482151976) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745221) (lf 140747891458070) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718443) (lf 140746884169740) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624254603) (lf 11544059948) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 112161863598126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 936856485035114564) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 7969822183543728963604) (lf 1024123) (lf 1024123))) (node (node (lf 1946329107) (lf 1144031964036055126) (lf 1946329107) (lf 1946329107)) (node (lf 135802505322663) (lf 1130485978969063432) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 1099008061853302892) (lf 778267) (lf 778267)) (node (lf 3473693) (lf 882795691616272420) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399830) (lf 9371657643955939688476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 1130494775464869902) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 9002893888271801679880) (lf 1892455) (lf 1892455)) (node (lf 3162467) (lf 1153040264211398712) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630683653) (lf 900805692213190684) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 9298023796645367906344) (lf 101716168335497) (lf 101716168335497)) (node (lf 119311039013001) (lf 1062939682415673380) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224480056519836713138) (lf 9076473702282449567758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552835723) (lf 963869287243235380) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369129474180055056) (lf 117659824472116) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 16309182611) (lf 114359611818054) (lf 16309182611) (lf 16309182611)) (node (lf 139105000128748) (lf 7674584207470803320854) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 47830836371475) (lf 774706000279355408) (lf 47830836371475) (lf 47830836371475)) (node (lf 466999) (lf 1130531058946473992) (lf 466999) (lf 466999)) (node (lf 2105561) (lf 7969624018563054534664) (lf 2105561) (lf 2105561)) (node (lf 3309863) (lf 8560226089090658467876) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 9371765730346996776988) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 1130537656418992142) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365787996326) (lf 1153035862943596552) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3309935) (lf 8707800059272789360708) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2617319431) (lf 900827138461597726) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 7527055302971760164908) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 1044926383417786406) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 7969822180245194080270) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961448974183116652550) (lf 900827140743299136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 9372080996614564446262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 972891879123910736) (lf 65426915254343) (lf 65426915254343)) (node (lf 3187075) (lf 936831191234428950) (lf 3187075) (lf 3187075))) (node (node (lf 3825393685) (lf 918828887084204048) (lf 3825393685) (lf 3825393685)) (node (lf 105565532897448) (lf 738675560435449868) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876131) (lf 7969660047360073564168) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 1153051257985663012) (lf 3506497) (lf 3506497))) (node (node (lf 8412526037914533249156) (lf 7527046288075924013086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755778) (lf 1130517865612050452) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040960235) (lf 7969633027961332547596) (lf 16040960235) (lf 16040960235)) (node (lf 3506557) (lf 1107999865461932102) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2751602697) (lf 918841537642201128) (lf 2751602697) (lf 2751602697)) (node (lf 129753983254668) (lf 112161729380396) (lf 129753983254668) (lf 129753983254668)) (node (lf 130306155323533) (lf 1130517868027969592) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144050111280234678) (lf 1153049057485979662) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5435957263) (lf 1135017070347386952) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 139651399532616) (lf 1499191) (lf 1499191)) (node (lf 135254360342678) (lf 1130534362850115672) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195149) (lf 747687702794911780) (lf 3195149) (lf 3195149))) (node (node (lf 221203) (lf 918844280247222288) (lf 221203) (lf 221203)) (node (lf 1400987) (lf 1062934733606715404) (lf 1400987) (lf 1400987)) (node (lf 7852630117) (lf 747672309632122888) (lf 7852630117) (lf 7852630117)) (node (lf 3457357) (lf 1153052357631524902) (lf 3457357) (lf 3457357))) (node (node (lf 127004935774343) (lf 100066161770526) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217821732469624815622) (lf 882790749182656534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590605) (lf 8560027917512914272268) (lf 139104127590605) (lf 139104127590605)) (node (lf 95668450738192) (lf 1153040265822011472) (lf 95668450738192) (lf 95668450738192)))))) (node (node (node (node (node (lf 548869) (lf 105564055535632) (lf 1153055658985029712) (lf 548869)) (node (lf 8486322024707362447522) (lf 7896107270340352737310) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 1130517865746268182) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135037413930598572) (lf 1153012773467504652) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 110512261111941) (lf 1144021519011135528) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228243471) (lf 9372080991117006307372) (lf 4228243471) (lf 4228243471)) (node (lf 1062962225558880396) (lf 1130533261190987832) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986913369) (lf 6789077440436839301140) (lf 7986913369) (lf 7986913369))) (node (node (lf 10035389073414974177288) (lf 13690830883) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93694038668630720082395158) (lf 138552827412566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729161) (lf 1130533264412213352) (lf 729161) (lf 729161)) (node (lf 3244303) (lf 9076545771971115532324) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 963882476215304208) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 1130537656284774412) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 1153012773199069192) (lf 6778560549) (lf 6778560549)) (node (lf 3359063) (lf 936849882932101176) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 139646432993296) (lf 9076897092324469669996) (lf 1597587)) (node (lf 2751766537) (lf 7084360464600666636328) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874249) (lf 1130504672546062372) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 9076770938758344933388) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957888523) (lf 810743601377476654) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362461229) (lf 7896026217641687826484) (lf 4362461229) (lf 4362461229)) (node (lf 184723389874192) (lf 1130531062973005892) (lf 184723389874192) (lf 184723389874192)) (node (lf 2056435) (lf 140747421040660) (lf 2056435) (lf 2056435))) (node (node (lf 10537312389) (lf 17046683715) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 828747552714588168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 1099009161364930670) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 9002893903664964468772) (lf 3440927) (lf 3440927))) (node (node (lf 12819095695) (lf 92369446043676) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 137998239318030) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 1062924286098456584) (lf 7449927751) (lf 7449927751)) (node (lf 3211625) (lf 1153051259327840312) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221568645) (lf 10940022812) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 9371846801737359360040) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249731208) (lf 140754334023716) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980549875) (lf 7674584203072756809742) (lf 16980549875) (lf 16980549875))) (node (node (lf 918820095354028164) (lf 864791188510081078) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148170899) (lf 7896071254737473241142) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 138004279394374) (lf 14161584277) (lf 14161584277)) (node (lf 115457101795695841518534718) (lf 747680006213517334) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100615985488007) (lf 10603446288) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543145) (lf 1098963530357309448) (lf 4362543145) (lf 4362543145)) (node (lf 942181) (lf 639585918575034376) (lf 942181) (lf 942181)) (node (lf 3391797) (lf 1153035864822644772) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414891845003001860) (lf 117658213859356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559289) (lf 1130485979774369812) (lf 17248559289) (lf 17248559289)) (node (lf 128108608430249) (lf 1153049057083326472) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375481) (lf 8707836088069808390212) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2617434119) (lf 1134996726899245086) (lf 2617434119) (lf 2617434119)) (node (lf 3020251173) (lf 9371756731943835041836) (lf 3020251173) (lf 3020251173)) (node (lf 100344237589254090412032012) (lf 1130534359494672422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826975031351) (lf 1153029266276384782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745222795) (lf 1135012670153392192) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 9371909865326282195008) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 1130533262801600592) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 9076734915458884042774) (lf 3350935) (lf 3350935))) (node (node (lf 3825377289) (lf 900815587817930768) (lf 3825377289) (lf 3825377289)) (node (lf 1007677) (lf 1130504670935449612) (lf 1007677) (lf 1007677)) (node (lf 1990891) (lf 6789077433839769534472) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 7674728331454972461094) (lf 3227973) (lf 3227973))) (node (node (lf 56628540203047) (lf 7379481342685233922078) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758963909) (lf 1130533258775068692) (lf 13758963909) (lf 13758963909)) (node (lf 9224444023324234301610) (lf 7674512144379207122956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441023) (lf 1108004263508508742) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 109964249595920) (lf 1153049062452035672) (lf 1138821)) (node (lf 1384489) (lf 117658348077086) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 1130531059885998102) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135037413527748780) (lf 8707691942095406694412) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 900812293645844612) (lf 810742495423397932) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384971431) (lf 9371765740242601426990) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040730767) (lf 1130537659237564472) (lf 16040730767) (lf 16040730767)) (node (lf 7986683961) (lf 6125057704176870785044) (lf 7986683961) (lf 7986683961))) (node (node (lf 10134659219) (lf 1135019264605519939) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 698134917183275016) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777865) (lf 1130537662458789992) (lf 1777865) (lf 1777865)) (node (lf 3408153) (lf 7674674287159932289060) (lf 3408153) (lf 3408153))) (node (node (lf 10478164998020038606868) (lf 17046683664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 140754333827084) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 7969822176946659196936) (lf 15638241445) (lf 15638241445)) (node (lf 3539287) (lf 7969930289725995352120) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 774708756574732316) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 7084369471799921393704) (lf 3825541129) (lf 3825541129)) (node (lf 119311039013061) (lf 936838892849070116) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986913395) (lf 1153052355886694412) (lf 7986913395) (lf 7986913395))) (node (node (lf 42334217707533) (lf 918841538044854318) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362461201) (lf 9371810779537410097204) (lf 4362461201) (lf 4362461201)) (node (lf 14027432137) (lf 1130534361507938372) (lf 14027432137) (lf 14027432137)) (node (lf 14020088513050675216444) (lf 1153049057888632852) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1237015) (lf 1144052856904466556) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 85221278531592) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755165) (lf 140754334629998) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 972867685371658276) (lf 3195173) (lf 3195173))) (node (node (lf 1581213) (lf 7527046286976412385308) (lf 1581213) (lf 1581213)) (node (lf 12953575583) (lf 1130522263255973902) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 140746615734280) (lf 6912794663) (lf 6912794663)) (node (lf 3506539) (lf 936856480001867844) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074183301) (lf 1144000075715338268) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 117659019165736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679563) (lf 1130511269750145062) (lf 1679563) (lf 1679563)) (node (lf 139104664461493) (lf 8781388847497343172622) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918828892453707908) (lf 12215148598) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308920467) (lf 9298059833138968330294) (lf 16308920467) (lf 16308920467)) (node (lf 16443285653) (lf 138004682096710) (lf 16443285653) (lf 16443285653)) (node (lf 1153061709118554302) (lf 7969822184643240591382) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 819742003734659206) (lf 918826688060915728) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719541) (lf 140747891343368) (lf 106115288719541) (lf 106115288719541)) (node (lf 843843) (lf 1152999579059339272) (lf 843843) (lf 843843)) (node (lf 3424567) (lf 9076770951952484466724) (lf 3424567) (lf 3424567))) (node (node (lf 125905692598437) (lf 6346436652957855711262) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 828747553519894548) (lf 614467) (lf 614467)) (node (lf 1049465172316979368) (lf 9003083039456151584776) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539321) (lf 1153051260133146692) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10134560903) (lf 774711505823563816) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 7379562415175108132908) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 1130538757541249062) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805995245751) (lf 140747018387470) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11745353871) (lf 918844288233209928) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025301) (lf 112163608428616) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1130537660848177232) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3383707) (lf 1153049058022850582) (lf 3383707) (lf 3383707))) (node (node (lf 1261038683465875464) (lf 900818886352863248) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564851) (lf 137998105100300) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 1153003977105915912) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 140748629000230) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120682653817520134) (lf 7084360459103108497438) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369609413) (lf 1130538756333289492) (lf 15369609413) (lf 15369609413)) (node (lf 68726792233005) (lf 9076473701182937939980) (lf 68726792233005) (lf 68726792233005)) (node (lf 85766403489808) (lf 140753326932038) (lf 85766403489808) (lf 85766403489808))))) (node (node (node (node (lf 1138823) (lf 117660831105040) (lf 9076897081329353392216) (lf 1138823)) (node (lf 57727112241189) (lf 6420241649148895789096) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 1130537656955863062) (lf 48933703852101) (lf 48933703852101)) (node (lf 1648378493627318318) (lf 936825693676290060) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1006739467) (lf 918828892922937388) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 7896107279136445759534) (lf 131404458745999) (lf 131404458745999)) (node (lf 130855844003982) (lf 140754334187576) (lf 130855844003982) (lf 130855844003982)) (node (lf 7047159865) (lf 8560027921910960783380) (lf 7047159865) (lf 7047159865))) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 698139315229851656) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 140754334580840) (lf 778323) (lf 778323)) (node (lf 3375389) (lf 9002839860469435924516) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 7526983236581629083676) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 738675560569667598) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845)) (node (lf 3539291) (lf 8560262128882793775160) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 819744752848519196) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 9297978760649094119464) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 1044925283906158628) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577880275) (lf 6051207674188580175886) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000833945388945089052676) (lf 13087653934) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362412049) (lf 9298059832039456702516) (lf 4362412049) (lf 4362412049)) (node (lf 1728659) (lf 1130538759554515012) (lf 1728659) (lf 1728659)) (node (lf 1153060609606975724) (lf 6789140491931134230550) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838725143) (lf 900805692213133328) (lf 5838725143) (lf 5838725143)) (node (lf 4362543159) (lf 972862740790706184) (lf 4362543159) (lf 4362543159)) (node (lf 8523603999) (lf 5460866824533992112136) (lf 8523603999) (lf 8523603999)) (node (lf 3162407) (lf 1107975676206039076) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 98966515908636) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 1071941932995690510) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 8781587002582412951560) (lf 16577847527) (lf 16577847527)) (node (lf 3309933) (lf 140750642266180) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1105927) (lf 774708756708950046) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 1130517866820010022) (lf 1663115) (lf 1663115)) (node (lf 2023543) (lf 1153012773601722382) (lf 2023543) (lf 2023543))) (node (node (lf 25840603766799) (lf 1144014369366499382) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 9298122883533751631926) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154513055892) (lf 138005219033158) (lf 134154513055892) (lf 134154513055892)) (node (lf 17249050817) (lf 7674728322658879438870) (lf 17249050817) (lf 17249050817))) (node (node (lf 963870386419851398) (lf 810742494416699408) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 864792845495992488) (lf 666609718919331852) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1925349) (lf 6789068426640514777096) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 9076843009546522525732) (lf 3375425) (lf 3375425))) (node (node (lf 6641602578041397330052) (lf 7895963155152276619294) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 85222083837972) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 6051171644292049518604) (lf 1925227) (lf 1925227)) (node (lf 3391869) (lf 1062963868517138502) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208417415) (lf 819747502097350696) (lf 11208417415) (lf 11208417415)) (node (lf 129753983303844) (lf 109962706092076) (lf 129753983303844) (lf 129753983303844)) (node (lf 112713566560397) (lf 101165472202808) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805189939383) (lf 8707836058382994440206) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 44531361898509) (lf 13422362691) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098979476296319124) (lf 9298122893429356281928) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118761685926038) (lf 1130531064315183192) (lf 118761685926038) (lf 118761685926038)) (node (lf 3293449) (lf 1153056754604359702) (lf 3293449) (lf 3293449))) (node (node (lf 1261056277933621256) (lf 900825483422728208) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1466539) (lf 1130522263121756172) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 9002749773083725561864) (lf 7852597349) (lf 7852597349)) (node (lf 3457353) (lf 1153049059096592422) (lf 3457353) (lf 3457353))) (node (node (lf 127005338443943) (lf 7084369466302363254814) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504451858498) (lf 747682760361295894) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 139104127639757) (lf 738667309400621068) (lf 139104127639757) (lf 139104127639757)) (node (lf 94568939094032) (lf 8707836094666878156880) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 1204363) (lf 1597456) (lf 9076897090125446414440) (lf 1204363)) (node (lf 31338833174537) (lf 94569274638376) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 140754333909014) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485231) (lf 7969930265536739541004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11476787339) (lf 11543273516) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 117659421818926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388905489) (lf 1130517868833275972) (lf 44535388905489) (lf 44535388905489)) (node (lf 1040507) (lf 1153022669609173012) (lf 1040507) (lf 1040507))) (node (node (lf 3557007381) (lf 1144031961552699459) (lf 3557007381) (lf 3557007381)) (node (lf 135801968320663) (lf 738675560167014408) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 1130537662727225452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490077) (lf 7674728330355460833316) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777399822) (lf 6715371533333206204444) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 1130504671069667342) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 1153029265873731592) (lf 7449944167) (lf 7449944167)) (node (lf 3195235) (lf 9003056044246666379320) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630814725) (lf 900805692213452828) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 7527172394363048755240) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 1130533259848810532) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 12080930868) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 14564352197) (lf 138002668585030) (lf 14564352197) (lf 14564352197)) (node (lf 2089087) (lf 7969732112650693017622) (lf 2089087) (lf 2089087))) (node (node (lf 47832447049751) (lf 783713199668314128) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 1062934733338279944) (lf 4362543157) (lf 4362543157)) (node (lf 2105553) (lf 8707493781512778776584) (lf 2105553) (lf 2105553)) (node (lf 3326247) (lf 8707800041680603316260) (lf 3326247) (lf 3326247))) (node (node (lf 1466531) (lf 105563585773596) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 1130538755930636302) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841)) (node (lf 3342703) (lf 9002947964452679057476) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4764803079) (lf 918841536971112478) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 95669054717996) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1130531060959739942) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523800663) (lf 1153022669206519822) (lf 8523800663) (lf 8523800663))) (node (node (lf 9961448981879765196810) (lf 918839882200670272) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93091568025198314593337364) (lf 109964048269376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1130522267685158992) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1044917583901933590) (lf 3195139) (lf 3195139))) (node (node (lf 5972877333) (lf 963864884028997648) (lf 5972877333) (lf 5972877333)) (node (lf 105565532881064) (lf 1130493675819008012) (lf 105565532881064) (lf 105565532881064)) (node (lf 1925351) (lf 8707529810309797806088) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 9076870031144286797860) (lf 3522881) (lf 3522881))) (node (node (lf 8412526040113556504708) (lf 7895981169550786134046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 1130522263658627092) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906726091) (lf 1152999579327774732) (lf 15906726091) (lf 15906726091)) (node (lf 3539325) (lf 140751447654470) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4899086345) (lf 963877533915988008) (lf 4899086345) (lf 4899086345)) (node (lf 1433647) (lf 9298077842039919706156) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1130522266074546232) (lf 130305886822541) (lf 130305886822541)) (node (lf 1112522164304265398) (lf 9076861011850404134926) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1140957193) (lf 1144024267454660680) (lf 1140957193) (lf 1140957193)) (node (lf 31339772698647) (lf 9372081006510169096264) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1130537661385048152) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 7674593222366639472676) (lf 3244301) (lf 3244301))) (node (node (lf 1286299) (lf 963880277192015888) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 1130533258238197772) (lf 2056363) (lf 2056363)) (node (lf 7315693637) (lf 7674593206973476683784) (lf 7315693637) (lf 7315693637)) (node (lf 3539277) (lf 882806686732550200) (lf 3539277) (lf 3539277))) (node (node (lf 100617059360903) (lf 9371765731446508404766) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 1130511268676403222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127590573) (lf 8781388846397831544844) (lf 139104127590573) (lf 139104127590573)) (node (lf 107214061027344) (lf 1153049061915164752) (lf 107214061027344) (lf 107214061027344)))))))
set_option maxRecDepth 524288 in
private def p38160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db43cc87d10e7a1bc40f7808305fa0c140b480331d7a3a5478f810f02aa131c27a51c78ee646a40f651c58df2470e3aa8775202d470686591bf82c63af28decf3b237705b478751b9879a16ac26e83fca36f12cc27e51b589963a52854d0a91e8546ce0b48e94a36304e41fe51afa0fa1dba8c4c7d3231146b60b08ebca35719f433f85b721bd46a63cc873ca34f45243b151a58a7a3d1a8d1c1b503de460c0f682fd1e8a09fc2db86c9227246862b3862a89e313c4295400787f643cc3d2400580ee3bfc79685af00e6391c0018001000a001c141917303da065c39f87550eea0ff426d84dd02a6467e18a8f44a33b00bc74a80331e3e46040158c31185e064c26383e7018e0274295519b850a07b28ccc3cb0b060f8a8cbc6f9232b1d543ba83faa32705b479d51918d923d1a8c7c3cd07f1463625984f8a31718c42cb857087c3016c01983e10106116c0ad80f901fe3a5472391851bf146263b283e2a30f01248c2c1932265460e1829168a30300c40168df8a2ff16ac27383fca2fb1e6437b432980de023a193c32706de0ca28bdc0410d0145e62c585d0a2ef018404b800aa2d306d48b4517582aa00440455173836a0a0c0f680d922e31cec8b7c7c30e0d45b6008800d029d45ae0068150a2d3168c03381eea2cf09248b2c441012542361dd908ca2c710c40abc58d0b95054e0ab801902a5183e22784948c17043c09645578c1e155c3055161895e12228afc76d202d45762cd81dea2b7131c2955159813203128abc6310ca9455631891538b2e19528a8c3b30641453e2b78028a29b043c0a847ad8eaa1eb28a5c59320e545263e8876d07f507160d9803704de07128a3c6312271451609482f6a287026407846818132032233ec67d0ac21a028a0c1bb227f16ec106513d875a424289dc3090fce1d3e3e6874ea27316dc364867a897b12f409084d4a26f19ec33c831f09ed44d618a84f6a26702640635131830a05fc063512f837a0974014512d8d9218aa895c05f221544a618081eea24f006c2b850178b5e0fee1e683fa9f573eac34986911f353eae7d58697202d44961e6806b07f9448e02e806b1b5544861628380a23f1a243438f96a23b0df413a511b837616e42b851198ebe1bc2887c40f221d445e11e85b900e20822397c0830e5e44563e986f2a2271ea43a2c7c30e8944462e281ed0ebe1e923a0c7d10e81443e87e9107010544368798780a2170f341fd910981061db4883c7d10de144163428cf0a207109c2068b30a203096c14c50ff8c5203c424a50fd879a06d439b876d03de198c1fe50fb886a172a87cc5b10b992b1619e834b15891f2e3ed86990dd31ba43e550f787960f821fbc3cd07ed43d639690f38fa21db2878c529090543be0d981c48d5b1a7435650ed80de022a874c6a721d143ae1e5857908320f82874c6330a55027e12d809f01e1439e32886b8819f0ef436740cb8196003c06750e587ce120a871c6a50cea1b32870c17b074204d40ce46bb8c9a191c2b84515872617bc358446d8d4a0ec436a86cd0b6e1aec2ee90d488d311a428a846ca1bf1a9436a90dd87621b3a86dc53502f604dc0cd90d989da435e3c58726a1ab1a8c35c86bb0c6216442b850d3837201142cc82ed04860772049c093001a0242868c06f01211b8600586e10dbd11ce04e847301911c463e68710a19f0eec36850cd8b1e08ec2e750cb83760c4411f820aa19315ec0e244c5898a14aa863c31f2151431604f828d01e1430e2c585cca1830b341c050bf858a0c8a85ec1a301e2007c0a8419582fe065285dc10f02a91b4635286d0a1730f4c0dc8053005142de259852aa16b1e943dcc7d10f7142ce5dc8bb70a5542c685587a6a15f166c02983f28ed31e643b450ad8346053c00f80f0a1571f4c39750a98c6219fa39ac11107011b9e37387348147061405150a7815a02bc4d950a5889e12ac24150a3839a00a2850c611053d427e2dd820aa13b06ec106509b822a053a84cc10f029d425e0938121005142562b38654a12703bc848c25b053d423e19683c8a11b1a9431486cea11712bc241508983562832843c7670dff1f0c37f50858daa2b8a841c6d316051ed63e187b4a10306b4506507f8d461aea83ec7d30ec91e1e3f187868f1b1e6c3c6478b8dd21e2a83dc7690f321cca83cc7490f9a1c6a83bc7650fa61e9a83ac645071e1aba839c5dd0c0d41c63a487cd0fb541be12d829aa0db16cc2e5506b84b618040e782768bab155433d45d38ba615542ea50698dd61f72833c0a50bd2416a832c5b70cf5418e09583f109b141863f087d4a0ab0e3482a505f86ee0a8a82ec1bd037e0e0282dc25b04f141664c082b514ed114e229852aa0af1a8c30186bca0771a7481d50558d3a14c432286aea07b0e6481e5053a07e0f02828c7590e331f6438c504f839609d23a3c7d90e8d41361ea83d70a552036407880d0051412e06081d304f541261709042a08f046c31f84d4a08b0b14821c25b070141060bc8531031d40fe3eb87588ddf1bbc3c384eca07b0b04184503b8a621aba3cec72d0ebf1f4439b46ed8dda1d7a36ec6dd0f3a154a81cc3bb075a1b6281bc10f005140d625984d4a067074412847d78fb21f5a818c7570e471f8c391502f8fd21ca63cd87288fc31f8c3f0471f8fc21f8c3ab46eb8dd61c7a2f3c5e706fa14aa816c4550925) (ReplayFast.packedGroup 6 0x1f4c3cc87c30eca1f14383919907c63d0c2a3857f1e7e0c748b681970346391c04b828301b10c7617e83151e8a19a435f8f47078e0c72924c249249a110479d815f249145de8bb8770a49b0924049519f89b613748cf8154a2ef1f0c38380d88dbf16bc03581b5079a025c14191770dca1b8c36f87550f321f4c3ba873d0e0a0ff40f8813f01b148d67968f0f246a492e04984411e7605ac924ce95248f010c0445245a47e46e291acf0f041e090477f923508823cec2d7806b079a0cf428291e3248747ec1fe52359e1e022c19e8345008648d44b9524187f648fe06e923da2de1dc28d4d1a903e148ee2c592398b66173291bc52109e948d64b79233858a0bca918d15107660ddc14c52038eca1f4c0359202a45f0104044522d83da0af43a0c7410e6d489e2d7806b23294886020808aa40f16d412083e18872481a106cf3d07c208328dfc3d3009a46fa1f0c3e11e59472677f919523c5461626584cd23923c7a1f0c0f901fe391c6fc83e11e7605b40b481631e1e3a5475e80490326068c3059099069e06c21f0d22701fe37e407c8e4700fa0f846188c2f24423c3c9128f45230a3bfc0dd85b50412082c148828d24570c3c1c05225986230bc912522781fe37e407c8e47244e3cec0b6816902c63c3c74a8ebd0092064c0d1860b24530d540d8522781fe37e407c8e4700fa0f846188c2f24423c3c11f8eff230a3d14912d20f1e3e160c7a184cd1d2a056c75e81a3244713cc18a8152a44305840b38ebd1d2a068c087850902a1487e18a835ca43b46e48fd9129836a44a290dc5d90be148660c980c6a42f136c33e43e180fa0f82908c19303610f861f08f2ca197158c2b2802887c3432c1f08efea3fb0f34182917f23c647ee8d4877287c30f848c28f44a3830bf48e191e2a30b06d42d5805f01f2391c8f987730f321cf48f181ed05fa0c1413f90ad1d79432e1f08f450376017c6188c2f01f203fc7238df9013247cc3b787d30eca432c0158033005e3c7c74a83d3230a00a423b81130a55432e2da83cd238216d48fd8f0f219647f475e51f38b560fea1f0c3e11e5946fe23f83f287c347cc77f83e1237d47ce2d981bb23e603e4723919302c23af418f84f32421485623b852aa423068c0a951bf9e7603e407f8e47237e37e21f0d1d90b5e0f3402e81b501f203fc1f08e471bf23c3c90891e303da0bfc13f8ebd0346450a908c7390fa61d948fdc16723f546fe2d7805d036a46fc13f81ed2387470c39f51bfa286068c8df43e181fe37e407c8e470b5e01740da8c31185e47649078f1f2422484c0f6827f202e1db43e886f107c1484e1e691890e710f861e6805d215a3af480b815b0ede3a543e980490eca0f82908c3cd00ba0bf418a91e31d7a1ce439b87d30fa21d9437883e102b6012474a520f87a6163421a804d07e6483623b84bf0a5548161e583e2a35b46b478751ff8b4e185a8fcc5a707f5461602480f9230a391a1fcc1930092031a106cf3d041a0fe48fc9204a32b465439f51f987f2083c2b991e98b6a17328e4c5831e8546f602f83faa33b017c8dc45498c6a0e0218ec6b50db10c6618c831d07010fe62a18f2d0a9216d42d98eff07f247222a4cf2d23d215248ff91c91dfe47e48de51818a8644aa2a4cf2d23d247fc79d85491e3e0f4c02f8573241a020c015919d230148362a191968a93017c0198583010615247a151ff8a860fe28f4cf3f0afe3c7c2be8f431e5a47a42da85b31dfe13248e451e980be3cfc2bf8f1f0afa3d0c2648f3b239a1be43aa877523723d142a4c6310a914736041816d02c605a401591811e1e3af474a819305de182a2a4c5490a861be437b87550f321dd439e83fd239a136c26f91e91dfd083679e91ff04191e7e3e9879f0aa5482e2c4820f0b9948260dd820aa3833cec0b691c0a40f16342e851ff9e5a083c1178f0f23fe481610d8efea4071dbc80b51ff80be0f340dd85b52196082c75e83131e8a45fc3b787d30eca47fc900c1631e7547fe1e691d923fb056c8fdd1db1d2947e62c491eaa3ef06d402e91298b5a44a28fac5dd0c1147ce787823f238b0c4c105420d841a3cf48e28eff1e5a16248f6802b0066460478f83d3233b11fc8ce83f2a3e3136c17e8154a38b3cf42da820d0b1247148f58f0ea38b464c79e85b5041a3cb402f83cd0b12476404186f30fa61d948e251ef84ca18228f6c5af225547ae11f85cca38b43ec8e251e98cfe0c7c75e415782ae3c7a8f3c3cb23cb00cc1f151c1a3823c3a8e8c7190e49445688a8764841b3cfc79e8f2d23a2083479e51e3836a16bc0f751e18b6a432a8efd1911e8108368ec820d1e8a16ac89551db899647161f18f1e841b471477f805f23b2020c37c87550f7e1dd48ed8ebd041a0c4c8eec1611e1d0fe68ec912a841b16d40dd83cd041a09fc7a391dd0b4e3d04364867d09b60fe28eec3cd07fa136c33e86bf0d923d042ec8614a3b716d40dd831f09e6083433e827f0d7e3d1c3648f410bb2169c30a51c580be47648e28082a3b300cc0178e9523af132c78f51d5805e44aa8e9c1a31c8d474679d816d1e1e474477f85b52381474679d8f2d239246fc0b68f0f062a16bc0da805f079a05a42828e9507fa42643b981a30f32391c39e91cf850607b28e6c3cd036a16bc0f783fd23970bf426d867ea3933cb42d781b51e76017c7a291b90ee6)) (q (ReplayFast.packedGroup 6 0x46b62bc859f0b8946968d28f3aa33f03fc04151078b42001a79ec5bb23891eb62ef852a8e07441c3814707851e0e02261c6f90f5a17121f0c7ad0df1055e31490ce8123130c29540058122015c79683cd1e7a055c6b9806f00e201b475e8eff1c8e06d42d780050b6216cc7a08f450516139c18291ac800b001479e81571ae61c1c1248f2d07c23c7c20291671e751c1e796809102ae35cc0388eff0b5e01bc75e8057079a3cf47878219041a1cfc3aa87750e0e16cc8cf51b1832e46460c38f3f877e06c2383c09102ae35cc0388eff00de3af47878f2d0b5e015c1e68219041a1cfc3aa8775233e024402b8f2d02ae35cc0378ebd00e23bfc10c820d0e7e1d543df877500da391c14185af1e7a1c1c2c48f3f241e3d048c88559079a46c433c520f8bb2185a383c0050802172c79e41578122015c006801d1e5a00142008f3d186230bc20984091e763c7c2c684cb07e63a5425f81570b3a16d42d88eff1e8206d410d828502b607b475e873b00e61f0c723870701f2037404b92151bf1055e0ab8f2ca40f10042e547b38fa61eca8d6d1ad03e146d60cb815081233cb400284011e7a02448da8f3b082610146b98f1f04924806023808ea3bb03748edc7d10e051eee3e187baa36b3cf48b391b4a3b309b42bf8465243546d66b98f3d000a102478f84cb1d2a476c2da8eff0436056c75e859d00be06d42d88f41050a07b439d87c30e0e163420091d9009a37e407f91b5032e068c723809701b146d600284011ae6102478f8f3d0b1a476c2da8eff0b623d042658e950436056c75e91d90022167402f81b5050a07b439f87550eea46d28edcd7302af3cf400284010812055a8ecc3d3186230bc1f991d3897e4706227852a8a8f1d0415d40919e5a02442a351ad8e7e1d543ba83fe8ecb10040454547800a100479d84051e3e104c2a38d728ea306d4916409181223cb239bc043011d0b8e30b873f0eaa1efa048c2e31dfe16bc03581b51e1e0f3400284011e7a08640488d73235a47042ad855d0b1a162478f8f3f23a6391c141875103da1ce439d87d30f861d94383873723b23a5408780430052025604a80dca3b3163478f8573007a0f9239bc4650e6d474e0488d73000a10049278f3d2382162c7a1858d235a3c3c8e986891e89474e27984d7096e473e0d18150a3830b8c0488d731dfe3c3c10c85af00d606d400284012382391c14181ed0e761f0c383875101ba025c39b51c185c602446b991ad1dfe3c3c10c806b000a100479e906d1e8a44a439f87550eea022c00881a30b5e01ac8dac3cd02a246c626d83fea35b02446b98f0f000a10049228ebca33f3d1427383fe8ea303d439bd2211bf1151e023808a812300142048f1f01223c3a171c54705c63cea2a3c0051e7a104c2028d73240e3c7a171cf0f1e7a1cdc2a38f4505c6162c3448f428e6f3af479e8f0f000a10048ee8d7304824922171cf3d0b6a3c3c002840105c6174237bc7e30ea20db22a3cf3d0b6a06ec002831f04160b8e1208d7308123c7c048c167236900160488f3d1e5a151c00280711dfe01b4723828300ae01bc75e85af036a09241e6800d002e459c79d84df07fa1dbc3b987d30f321d9439e81f105fa0c141ad8f450b660f8478f815f1d2a0bbc7a191990b0600e41ee8df908b64862002cf3d01223cb41718eff0b5e35cc2a386f700e6391c02b821b01f2464c39b87d10de2020c8ec80051e75464e0da821b239d1bde1718eff00ae3af47968d730dee01f48fe8f4502c63cec8ec815b1d2a01e42d78547079a03fc6fc922509963c7c8cf876324261f448f1876d23611bde6b98ebd02c63cec8ec82e31e5a3bfc02b821b010616bc1e686f90dee1d543cc87750e7a0ff409c91e2a30b18c433c42e39ae601dc75e920100ee3af42a3823f0b6a3cb402b801b23b2056c74a82e3079a0c4c7a2918522fd0b8e1e68c31185e0d6c1ae820705c60eb41c0828f1e8247e48c2d1c10edd151e79685472325457e10780928a8f3c3c0378ebd0a8e01c477f806d1c8e01bc75e8f0f079a015c0068017186230bc220815d1d2a46b48af87d101ea1d8c6fc920f03263c7c063918508b60f728d6c0711dfe3c3c0378ebd05fe01b4723897305060d144b3896f058a45428c9cf0f1e5a35cc8d69192863b137c18e51ad9e1e015c8d680771dfe47641e681671d2a457c3e88763233d47063e98765233d46a62c491f4a33f46148ed46698a860fea18ec3cd043e16bc921820d85fe478a048c31d041a35cc79e8f2d01220924044919f23c219a477f519f841a35cc79e831d0122092404480431d2a459c79d815f1d7902467968f0f24963c3c0488ebd079a083c1208eff036a01ac2d78669011611048cf91a907fa1dcc3cc873d23c607b417e828323a642628d4c4db1dfe01ac08791c102a9467e787919f1e7519a62d7806b036a003c00880411bf203d472381a301e2053c80b827f05fa46a43b94091a4a219a4048525180d20f3410782411dfe16bc17f91e30e7e1d543ba83fd09be3cec2209245a48a022a927c0430115492604792458086057474a5235899a3d0a90ec0972489470e035921ca33f05ac74a47c580d6470c89446698882151e0b28f3a863b3cb41e6820d1ae63cf491a824924923af48f08eff00d616bc926844108723cec78f8089002200ac020919f1bf20ff43b787730ee2) (q (ReplayFast.packedGroup 6 0x4bc7258c3518723d5c6fe8e9700ca16ac04b803507f61dc43ba916f01ba036c1408287032e054408486e5036e23c4271819d0e4a0db40c481951079464e2c983f2a3171a3c34b8f56a2ff148424a454f9c8a3bf47498df7036a0a0c0318035012e0374382916f0e7607a40f682fd0a9e055408486e0a2eb08c47985173a02e16bc141911ea2bb03748b881eca15b42b4797840d1e9144de80b85af0506086488fc775222f1cfc0f6510f8462086478150fb8b720822873d0e71e5e100c79050e7882e102c78e50c985fa054a85ece97081a3a4a856c42308163cc283ac5ad221d185603586148dbf03d436f503d8b7644da74ac06322e5391e03991749863012461847bf8b461efa3f1c57524551f662d391c68fa710d4900431d80d60c723e8c07321591f3603990bc8bcf1aa42f347c387a6391a3e0c05d23251ebe1e9918a8f4701ac8fe47a1879a45fa106c06b04191e6e342911e8f3306cc86445158d3a14523cbc6a321cd11b623690de8f2b163487d418f82f2063a0ccc17b0331067e0bd819e8d671a7435941c9836607220e1c1b30385071e0d981c6832305e40c8418b82f2062a0c6c17903190f761e583dc87bf0f2c1ef43e587960f923c9c32f207906860bd81a0833b05ec0ce419b82f6066a0f8c1b503e107a60da81e887fb0f341fe41ed836a07b20f5c1b503d51b0634f86c08d8f1a7c36346c38d3e1b0a3bcc69d20e91abe34e86ae87ff0f341ff46b18d3a1ac2362c69f0d891d8620e8e948e571d8439547218ec21c823aac79b0ef11c563cd87148dcb1d5437246f98eaa1be2371c7990dc51dce3cc87728e031e64380477d8f821df23bbc7c10eed1c263e087088e931f343a446db8fb21b6a1b6c7d906d91dee3ec877a8e171f8c385410d8fc604323a5c7e30e951e163e187848dfb1f4c37e400b8fa2002a2edc7af0bb5154e3d185528f231e842a9451f8f2e147a3a9c7950a3d1c2e3c8851e8db71e4c28f436d8ea60db2086c70b0219002e36d800a8dc71b8c00546e58dca002a888c06523f1438e037922ea1bb01ac8f150d188264672866c1b922b943160dd9116838b16040e2501780d6405a857c6a521b942a62da90cca13f01d486241198306046231ec6a70c79098e0de82628d971a9436546cd8d4a1b32367c6a50d9d08260dd8208840f06ec10341df8372077a0eec1b903b907660dc81d883b706e40ed42058376081235cc6a30d711ade35186b685a306fc16841d78372075a0d4c18103511af635186bca0770e5481d43f387a60fca796c077213d3c7e03b91e09e1f0edc87140cf8d4a033a77fc3d3215d3af6032806b1c7d391e23d83f284170ddc1b88322800b1db475e806f0416022400290d11c8e1db42df80470a16110a105cf2d041601ac77f8ebd0eda08f478f8f0e9c8f3cb410580651c8e1db475e806f2222068c8548088a2233cb4105806b1dfe0194723876d1d7a01bc0d190bd03e6054a868cf2d041601ac77f876d1d7a3c7c787823d21a143f625984f4a15300440a84f47a3b61d8a7a2c19701c13d0e17483809d7b082c75e80691e593d0620e83e29e77025c06e4e95807a0f8a618c193025a30be00f80c48f7f087488843c3847a024a105c0051e5a082c20891a484173a54796876d000a3d04787820b1e761a2c3488f451e863d1c8d183150c621efc77f420ba45a001479685a121523d141058eff043a43f43e887a524ad0a362ee860484173a547a08f0f0eda00143428f431e8e01bc6188c2f037608f4188835d06b6081410583c305ca16e414650a9a45a3d047878e95000a3cb42d0876d234613cc18a8eff0cfa087488891de9e833a540028f2d0b420d3419e91c91e3f001434b90a91e753a5675e8f1f1d2a057c8d24f1f9e5a001478f8411080e475c79d4f1f9d7a00148e28eff1e3e3cb47a08f46a38b47149078f0ea38b001434b91c4a41f1db411e91a3241d496e10780889e3f15dc2bc8f1ea37f164c8df50458766411289fc23d00e206ec88b85b9051e0a4c89f5249808e0222916d22d0009468e038823d1e793d0600285a1043a44447a0924923451cfe3aa873ea4b31b2433e5257843a1712915c2310b8942a63468f450b7613cc18f90a8a27f48ac10547bf800a44e47a08615836a16841e6821d050a44440f685450e7e1d543ba87bf07fa185426d913ea4ab113c242525380da022a912c5b7244944460da82852221494602384370651492e2ee902ca49300148cac5a1232949161e3835c851b0e041468498a13f06ec18f909ea487001c2e251bb889e124a79ec1bb1e790f8e1e5857907c53c7e8dd8f1ea4270f3490951898f4e0f2c2bc9188a3cb0f2c2bc91e483df06d40f7522d8aee48b28e3c1b523f20a2c8e352358b42465a916cf430af2132478f52258d9219e28e6c0f3010544fe35f867ca17701dc0dd831f227d42a60028693215135ce2d083fa8edb35cc8d290bb09b61db47964df98a8a17123b6c005085208cc1e685a100be0ff43b687d102da058c0b486f11e1e3af474a810f0d223d0c17791cd01fe37e40248193025946ee2678f42a367039c01450bb800a35cc8d284ff0b7e112c8dd90bb049e001411984290a0a290285dd1b302c63af403b83112175484e26f83fca37735cc8dd91a4a33706d48cd520f9e8a00143428f431e8e0bbc1e3835ea38b3cec00286932469) (ReplayFast.packedGroup 6 0x3c32948c45f21d5497692e84a2a51f1ee430d4ef98d2e3be2946c44f09014a1e75d81651e194a161db8380a403038409a81f0a38b1b9401a8e90a36b01bc0444e9785de1342084c3cb01ee025c23081090ec60f7a084d1db0016036c08491b48c2b02dc200820f0c2a11042e382491d2e3be478086950d1e3c1478392591e113a5e74b8e411c92391434a868f1ca2394c31892010cfd3a5e0318e9722e63cba74bc2811e1a1a543478f35250a4a02718c16b1c61185605b820f080218547258f0305023cc2727c6372449185605b820f0802185474b8e3f00ce168c72287a31ca64a1c72484371c8615e48ce87bf0f4a393c3af91c522d14a1e3488e5124b2395274bc005016e18542008061250e3bf407e85a11d2e0fea945c785094d4a1e05b820f0802168c94391a50e7a1d7c3b987a5202e4674944cf2f086e3c72943c4010d161a4494091a50e7a1dcc80b8f35250b3ce492cd1370931471617e92591ca9185612680b7041e10048e28e371c7e39142d18ebd0c2a392421b8e432507001c8ce46158d161a447298e511caa0c5489b86151c9d471600280b7041e100407e91c4a503018c8b98f369e5744dc79552618f4a3b068799016894b00f490242878bba1eba05bc005016e129414380711d8238dc72280692502023c01580470082010c7218dd71c6211849308e4b0b6a05748bc8e411ca2468c2c18e5307ca46bc3d0526180d24982940c0711c8a01a41078241047a392c72085a124fa1e9c3d2907d21e60ff426f8e492442375c3728e4302ba132c718527d8b8a46742bb86971c8639442648e489d830a1c85e8ec09e8f03747a383dea4f741f41f252779d763ae46f58065012e1184334c66901b947e688684a29d83001405b84a523f23b02372c0390dc944de31892249d833b0475d85a100ca0fec3b8878501fa129a726c3ab07910a1e1438e4d1c8a38fc05b8e37094a024c107824924ed0a1e72684a5016e0014049820f049244dc75b82811df20594143853d1e1144de1249136a0ef27e45038135159527e609c813713f1393693d80b71c7e12947258e4d00090f7683b83dc9e4707bc8fd83fc9c9b391410e85a31e46405c08190f31bae1e948ce85c51c8615d48df8e4c9e473c8c71b5277a4ee390293dc4a5016e001407e8f2324f148ce25185c508b649ea900c2fd186947e607e8f2392fe04e409b897312823afe1da81a89bf30a0c0f644e383da1cec3af87bb0f4a37e430b44a5812602dc2528e37000a3afc7919201099638c4124815d1c81129625284e3217b090404944e3894a01c475f80b7000a138c8fc8047011e08f485e44a5894a024a8aec04721cf16341f944a59d7e001429e8f0901fa12941248ebf0a7a3c6c1078ebf0a7a02dc762806125023ce2252c093000a457405b91f9041e0184141917103da1cec3c2874501fa138c023808b002e48cc04b90e705760994064845b094948ce8b880fd215945c62d185af1e61457677e840d1e0542f627184cb22e2057485e50e79bfa10346fb50ad8506457261cc0fd18713afe00290ad1d7e39242058e44a15b439c0238071011e09048564ebf800a3afc92690aca41f16cc2e84ebf800a02dc07e920f1d7e0184919927d08163c04940c5af041a30e439e877324ff04dc1ff527d82ca3cba918c03d233144de7868ebb1dfa0bfc07e828312e648c44b34eb780ca3adc89b8eb4a4f715cc1f952799d6a018c75d8ec1043a45ca93bc2ff186949d604e80c6a4e725cc09f897ea4e30904937c071011949b62d99184a4d706ec2dc920900520b2c08c510fa21e3c4c10e8ef8a4d3150c87b5267a35e0ff2932c4d30a42120a931c44f0905498601c86e50b42469a92fcdeb1d823aec75c85a100ca00e48d386e4a4bb1e143b352578b2649528c5d18b1e321a2c789520fa466483c20582191e0148ce786840b1e213afe75f840b1d7548ae6158c2d0a5547e6760840d1d7502de05b80928e0b01948fc922b1e5a16d4104827f01c21c148b7907d0ee20fec2a185ab1e523804916c46121ed48ae0328df11df647f404b80db0cd31c148b7907d0ee2153e33490f6816f02dc12090ed041e01bc008815505fa48ac0218041008e00142a78c351c7e03f48fe860f12f9153e7228df701ee153a915d0ed008e0014873853d000a3ce42018f2aa41f3bf410c8f0ca40339142018e42816f02dc0495175a2ea3c328fcc065202e1dc48b7828301c10626798821d1df902de8768041008e00ac002820f09c602dc7258e451bae390c2d091f8816f001403790ed008e01040088151032e05542718043016e03f4307820f00de0bf42718c3500ca25f48fe831f031216841fd877121e645bc3d280db012e46746fa51fd9be2118477d40b780563cc46fb8f1d1d2603dc04b84610dca1d9c37f80b7023e25bc1a89232a3f31b948f1d0772339478678584611be5138e2718f3108323c728efc7570781475e8ce8579007a47263d391c7a0fa48128e2d1c51c8a38fc74b9016a38b129c3c0875f21e6471479890171e0547168d28efd1d7a35ca8d2c0630506168c0f6519d8af217128b8cf13081a3c32791ce4b081a391274bd10d094d30e6031828303da45c40704c35a02e23c68fd90dc907b0a0c04b85af22b91b9623090ea89c710342018f22850f3af472491731e010a060329172836f447c80b4189879a)))) (q (q (ReplayFast.packedGroup 6 0x1b9206fc3b5064902de05b80df021201c4002854b011201040818dd68cd301a490944a78b76431a05bc0df021202dc24c8b99172e44fa05bc0df0cd238dc05b8e4902ca390205bc0df016e10dc72184411c9600140848e450cd21c1420084a68e0b38dc0348401041e090411e8e4b1c821684003927c8cd3037c0848071016e00142a586691c921c1478f8e41248e38c2382c0df0212152c00280b70cd239247968e530d16392a334c401088210dc72584a71c85152e06f8109048208f47258e411ca21262253c071245e06246eb40df800a03f408484a7048201c491785b5041209fc05b843908821004002881700ca037c24c854b0e0a37ec04b8461007219a2382c071048216d4104827f245e152c3828deb16ba2d7c0b2913f1be51c1603280970072037493b916f09be1dc48c7454b80ca152c6f8923d231d037e40b8065000a0424253824100e248bc2da820904fe02dc21c844108023c7c79680df1bf63d3c04b85ab2481037e03289d71bc245340cb80df0e0a45bc01c8771237238026f0cdf51be605ac6f04df580ca4a524ebc0651bea487479448178212129c05b84391e3a0904038922f1bee00e400285b5041209fc2008499051e205c75d80611c7d205e1208071185a30ac2da820924120ecc35fc31707010256032918f102e1dc48bf916f012a49aa2a5cf2109be3ae2253c10900e202dc200800513ae0194253823d234648bc2a58f571bfa16ac07b809707f61dc48b780dd04fe431424c454b894e0424038823d245e275c0328005016e10042d083fb0ede41f42a580f7011200ac02383e31be9152e00289d700ca02dc20085a107f61dc48b7876f20fa129c0848071047a48bc75e86bf086e497c2a58dff218a09fc6f880dd000648126ffc0650b420fec3b7907d1d2237d46ff92050006175a748c0650b420fec3b7907d012e1b942eb8f248a9701c411e922f0a9615dc2bc8f27099a3a4235fc065080216841fd877122de01c411e922f23463c1404b85d701ba1afc13f90c49e0b37ec3458e008d7f3d7c3458f4a894f275c002810900e202dc20084a7086e1afc29e8f589e07116c3024ec580721184749c4a30f061e0483e90f30a9d038607084949c7f025c2308f468d7f01942d083fb0ee243cc3c287bb0f4a1afc07e8e3f09451afe8ce85c50d7e3c942a28e929c7f083c118922f23c11afe8ce85c51e1615dc3468f271e563ca22ebc06522220a2491f44a7894e3d2405b8443008e00140848071080212642dc86bf0111129e4eb80b70212175c24c81090b72001405b8401094d275e0848071016e10040028ec509fe4a244eb8e3f047a48bc6fb80f703113c063c284a29df7064c17d4e3f816e3b1427f89d7251215e408484011c7d3b160848ec5047a01c405b8089008e110a77cc4cf05e93b169498f2e9be33ae46fa80611e751afe8c584a71e261a5407e8f551eb244dc3188f530cfe0a240f9896a894f462c34b869101fa3c6c78b8df1226e1afc2538f150f02167c144928e81c3113c22b921881bf038400480de9d7b0c44102815304fe3d1275bd1f907f5175e03281bb0802110c7888f490d1a1a4c2d08f4f1e9a3d441fd85bb0f5e44dc3b885d71e961eec7494eb58a521252749c2890c2d3a3e2af86049c7f16fc8ba8f0d0d1a1a4c79b8f351e7216ec31891370cf238fc799409b8136098a71fc6bf0b3e0a2430d90b50b8937c68c591851e2d275e79884411e5d0626372846124b9042605b8401021238fc72285af0312392422084371c96390c10e8615a4c246720c4c1090c2a00140c481031bae438c71b8e3f016e39142d78ebd0802137c1fe87750e7e129472089d7055a07c417e835d078e39524ebc1ef05fa04d41ae81ad13ad129610c820c8313042471f8005016e185472285af1d7a10040c48e49088210dc7258e43043a46743d387a520fa1d7c87986e503de0ff46eb90e3027238da0c4c1091c7e001405b86151c8a10040c48e4b0872390c80b87710f0a128c2308dd721c612944c54189880208740c444a589be38da0c4c5af202e30d487982fd0f4a395493e92451c81042630a80b7080200140c480651d2603f40848f01088210dc7818efb0b4215e41fd876f0ee241f43c28eb709460104917845b002e48642524109800a3a4c07e818900ca185405b840102123ad426f918f0ee21e146f884391d6e48bc00b80411d1d3ade07e91fd094137c67498f031e121a2c3488f0724b23c12084c4ff080201bc871810908723c0c77c868b1e0e3c241e3921e821337c40328efb23fa00e408483df0aa2469a749c18900ca02dc2008005202e1dd439f85af050607c417e80fd0ee245bc74980e10c2a04d475b835d078e3b1277ec1310dc13a4e86480e08313062477e47518afe025c01c826d0172421c87b4189800a02dc30a818908723c742208f2f08021d446fb804121c648bc75d8019250e057c7498193025a0bbc8bf84d08ea30a0c07e80632529062614180fd00c61004798818922e246943a8875f077e1e942e2919d0aee4a2479a92930d160d7c1ae928105de0c54749815f24f14a5604b846101ba476c3c084a2a193065c86481f0a38b16c42c485cc9ca31a343498e531ca244dc72a4e8f8942057c22d92191d1d12962528e8e9d2341f403283cd1d2237d40858097238a1b8277ccf031df23c02949cf310d2e) (ReplayFast.packedGroup 6 0x1040458f0b00c2100421e843720063f347498df11e4e1e9241ec83d041e37ac7d2823d1ef2391c7788067049240742d182431eb638ac01b82690f321cb43af8df91cfe07b4142902321561e9c7858fed1e0a3a4e20685c4907b018441e8e43200520f671580611d2620f475c808f080210dc2208fed1f9a40742d081089d733a4c7158047008a3f347ad827d04d23ae241ec10300ae01c40368fed1ef220f473f4e9380c23a4c0238437011e01c47bc821d0ba64072749ce2b0206391c7788fcd0072118404984011fda01a47494e479c56018472392511f9a3ca4200843d0882400c80e818982060622794ce2b1c8e024a75cc49d08c2122450e4e479bd63e941078243049208f47ad901d1ef215ec2d18f250e5a42ac3af87a7234a39fc72390030b8a10347f64e4780c210f47238fec9bd7018479484411e66400c6f58e2b02063d041238eb91eb609f4778826921da256c7f6804708063f3275cc12f1e66400c6f58e2b02063ca4196824704823d6c13e8f79064e09a417f89589bd701847948441008243b47788deb1f9a132c7984deb9e5201047a082471eb600fc2c38061088249c47bc8deb1d723c4439c90ab21de3c840e382651d620b4c6184deb9e52348c690822504323d6c6f58f789e8301848b28f289e6f018c3ce8df89e6737cc0304f3182ba3ac2794c061203a1a4c81384c91f9a3fb42038f289e57123485b4f299e563de4038901d00c23ca4801843d0d26409c2648fcd04623ae492791d71d613cae80e80611e52400c349902709923f3478582311fda101c03587bf2046123c8b98e7e9e530184349902709923f341188eb9083246743d28fed1be23c9e7608f789be310640848e2b008246743d290f300e237c41fd4eb99d7240742d08fec9d7301842208eb9217a3de2792c03704d243ba790c03d05aa071a78ec441008a091c1944e4780d601bc045802b008a01047ad8e2b04d243bc396875f21e6437417e8e471e2f136c1ff4f1180ce0bfc0f74f0b80c215e475ec5771f9a13248134df180ca39fc6f8808904723d6a725c4cd1d6137ee2cc81dc9bd7091c02280711289261e2c781da8ecb160c01e8dfa8ec31dac37381c680c340440308fed0ec2261c7ad87650056011c0208fcd1c5610141348e408ecb01840378765202201847f689871bd640747ad806f1c96161c75e4e4b9bd640747ad876100de3c2c7888fcd021e00fc75892050ed61b9c0e382d51c96022278ac06b0b5e466a789cec10e593c463b0806f1e221ce43b7808904823de403585af21ba47c41fe4f1180de41f46f08ebd9d7a3f32785c06f1d7b10e40454deb9eb63c2c75e8dea9e1b133c8134f0b8056011c0208fcd1e1338ac13480949d7b15ec20885a10ec246d411e8f791bff49842e24979a40a41f44bc498780c240440228987203a1a5c7d282432369261e0228061048e46d23b0c20f0ec23d6c02291b48ec308a41088225203a3de436fcf1f1f490256114841d1c8101867f68ef1130e39fc36f8e2b0082404427d809500c23de40389271011a37fc80e406189be018402082830b5e1d8480e8ebd0eea1cfc8af8df89d7b137c1fe8e95080a37f68018fcd0b1a1f0a3b0c5af0822087488f83fc812b3bc426f8e7f00c2100404a901d0b420ff43ba873f0ec23de410e8df88ec3100477884df1cfe018404a901d0b420ff43b7907d00e237f480184331f9a1d8475892471bff08f46f54dfd9de2137c73f80fd131502562008ef109be39fc030843f200603f48c787710eea12648b7873f0b6237f47bc824100e21264104924704fe02526fec061050616bc90049878dbe38ac020806d01123bc48088ebd130e3de411e82411bfd261e2008fed130e3d6c10785af1bfa3b0412487a5203a3c1e2bd85c49e0b123c8014ebd8dbe38ac75dc06d24413a5626f840b07f939262d885ca930f090c6fe46df9de2404436f8e7f130e01b47244e418b0e43bc71bd07b2409261e7f690111de21b7c73f806d1d2a390426f84fb12a2261c71b901c930f029421c843f1f9a400c2448461130d38de11882291f4a38dc7ad4e418802040c8018e41087e3fb47e6901d00d2137c01c85a124ce3d0274ad011041e10047788ebb1ef205947d2824304923d6c80e803704d215ec2d18e918f32391685589798f4e171236fcef12022025c07a897908021b7c0cb8e451d22491c1078e951ef23aee11e8dfc9d2b3a5475cc5af1fd93a4603080711fda3de426f85af050645dc1fe4e459c8a3bc24a2c5b50b1e482410481dd208a076a36fc979080203d477890111fda13ec26f8165128a3e940af81311d623a4436f8f7900e208f49234e91808600dc01c8f5b1f9a090c1758e538b3607724bcc0f501a20294808897909f63bc42838e5192fe04dc4a04979a02213ec4bc850512fd25e64bc81a89c9709247d2497986e20ee41d782790a06257c4bc82a712d1392604580431c8b057c7584e43887a024a720c0470866023271fc59b03b538de8698e318d22409a700c4cb1f9937fe6f5901c9bfb05947d24dfba40648126fbc045011137d603692489be714e48154df1807e15ec2e287a720fa42ac87b90ef08b609948bd4deb8d2e3e926f0c03f2409375e2d1822303d92e662d7806b13af0a140db48178b4210341fd877121e61e143d292328e0b0a542dc909c8a970a5487d4109a3c6)) (q (ReplayFast.packedGroup 6 0x1846e5828f203a348c690823b128a3c140278f4c928b01844a28dca8e0f162c11f90f88d7f18d4168428fa31601846e586df0b720a3c75886bf0526478a35fc0611b960a3c7a2429380ee0c44904428fa3161b7c2dc8d231a421c1c03b820924120a4c14786be8e0f46e48c580611b9639fc07c80591de21c1c7848f49005600c40198f5b1ca63f327a4c0611b9639fc02c80f923723bc43838f090466020c37990ab1e923d6c90e8799222238aa7a4d1b900c2372c73f8059046603e404186f320fa462c77887071e12409c2bb804f03ba166c9028fcc9e13409c2bb80611b9608cc169921f0de642ac7a481c71e113d260308f491b95487e0308dcb01063d260188f099d723d6a383cef100c2372c38382ef1e911c1e73f918b23aa3d6c90f87071e11487e0308dcb046601240288e2b1f9a4874210873322fa4732784c0611b9600c409684cf099a064c7e68f0920214756027859905e20772383d18b0dbe16e46918d210032044410482930e0d462e7f680611b9608cc73f80f9082a16848c59011243e47547e6521f8b4201846e58415046639fc89bc0f9226d462e0308dcb082a168473f805901f2465c8c551d580c2372c26591d51d61462e10780611b96020c018816d23163d6a90ec57b1e4948660419213a38e1bca900c5a1082a00c48eec57b23c1408e016912a8bcb17941314f4982c23e9275ec0611b9610042048f490b9d25160b08ef08dbf408c6f586df203a251471591dd1d7a3d6c8fcc57b0b3e391479251cd805a01648e651e382ce3e9275ed1f920223af48f151f9a3c61bc43af90231bd601846e591f91ef247f602e90bca3f3478c8be87ab23ba408c36f901d0b3e37ac8ce85c51f9a15cc2bb869700a6409c7d282ed046e07728f1c0611b96478c8f8c05f1fd9478e8ee80611b962514715802d1bd6467a75ed17d0f56477481186df203a167c6f585c5233a3af28f0c4c30105477636f901d237301848d38dca928b1b7c80e80611b9625148d3c4151fd9466e02481930c160b4c3b0c7612409462e11b8fa4928b25147f6517580c204146e54f0b8326043c6f9c2eb025925160308dcb00be408c36f901d0b3e37ac4a2804d25063f324a2c0611b96408c36f901d0b3e37ac4a28e7f1be63ade07c912a9c631a4c8134df389321b7c80e80611b9600c4019802f1eb63f34758859b0f8610bc6f8c4cf1c6240424a2c09900c2372c02f90230dbe40742cf8945006600bc7e68eb12432116c23d9003020a3ada4a2c09900c2372c6918d21128a3f346f9900308f637c490c901102d23ac26f9c0611b96408c36f901d0b3e37ac082912a9be312fc246852a93af167c92149458dbe40742bc80611b96017c811859f1bd6490a36fc0611b9637cc082900301fe38ac8b88fcd00663fb46f88deb128a012c7ad8587240a012c7ad8df10ec61dac76086e70dbe3de24a2c0611b9637cc082900301fe38ac7858fed1be2408c2d3805f1bd625144eb8f78928b01846e591711f9a3fb46f8805f1a46348403a89451eb61b7c618d1490e591b7e2c380611b9600cc0e390ef05a609946188eb102b63c8436f8ef0a2e3163421887c29be701846e58fed22e2104c2078df3202145c68118fed1bd645c45cc8f78a2e345c47e690231fda169c0308dcb1e1637ac6918d2100ea45d47ad9177806244aa8bac05312891f0e02687c2a2e3408c7f685a700c2372c6f59137806644aa235c46b0efa1d4a700c0611b96109420d8e012021251611d8944a17b16a48cd508783264562785d02300c2372c73f8059051203e478590f323b6037404b90871c553c2e7858fa5219201846e580f900b237ac81186f10df6020c88f8e2b012e42f4758815b1fda3bc42d38f1f215a3de285ed11f1c5610040308dcb226e42f289fc4091fd944de864858d00a2431c1f98f5b08b609a405c511f9be23fb2888c265186143260308dcb005600c40178f5b1d62431e122858f1e530bac0ee4f0b80c2372c7948033005e3f3475884cb1e153ca67948e2b00c2372c07c902300b237ac86286f121e6421e7f68df12221186e16b90868c33162c2e5454d8c32153430d4f2980c2372c07c9023051201646f5802d012e3ca4862c0611b96020c0b6816720223ac426590bd9fda10247e650b58b0e43da145c5a9005a03cc14550878b0a071a7afc40907f53d5e2c3922c9eab169c016810122553d4e16283249e9f3b043784df180c2372c6f88409009a3f327a6c1671d613d2e13f80f09e9316347e6428b851637f6041911903d937ae6fe8dea9e8f163c2e84dfd9bfa40740308dcb043608bc1138f791f4a3d6c78f804f1e8b20f47784f41a0fa0f7a799c43b0ba53cc63b983fa9e5347743784f0b82da4042723c20f00c2372c6918d210b1e077475c8ef11c8e3c1603b89449d7301846e5816102b63e941758eb09bfb01841198dca9bd701846e58deb044e3d6a6f8c0611b96100420784091bf937ae0308dcb1be23e946f58e4784363de26f8c061045e372a6f5c20f00c2372c119901d0b1e3c7c0ee8ef105d620f60ad8eb080c301846f8883d1bd6083c220901d043a3de4038922e9be3457c6f5cfed107a01040308deb1f4a37c42d085af203a3de4220824924dd37c60308deb1f4a37c48b3901c9be301847858df100e23de40368e7f234a1d7c3d28e931be737cc8014df1907a) (q (ReplayFast.packedGroup 6 0x15fc0ed820f047208ec5878b79006610842d089789117060c0c2888b111200a2947c26b16b94a260dd8183030a4a241078233161e0114014855b03b54a260c2818321722da42cf81bb250e00a42ad8b6d03b6101c11c91bd161d4a1e0c2818321722da4022804f161e2d5421091d6833704dc0cd41d985da0762941c0b303214a062c9859109a149f63a7875a8bc71aa42f1852aa4f3050c0a48028a4ef12cc28584d285430bc4150464f8c92193c2b8526b898a120292fc7e10e460ea4913819f0c22034424d525d872202ac0c852599f7636cc2048fd4a493100c20d8d8aa48b07cc14e42a18b32077a14ec2a106e20a7291fc1f30417082c14d523d8dda147a919c4bb023148b603a8204a44f0ea429b86c49ef30ccc7bc521f88ae028a8f8c59503b5409e08d9026a3c71b5c83f51a18ac246828dcc2ef0ca91f2e31c8e008d8f1f2c81d41a18d8e40bc0d050a181a2428228ac1f305350dae296851484cf0dac13382dca34f17a435e518b8dc61e42861c533218545de1cf86c2a2eb1e3427650c98da60edc83f86cd0d9e17e4864513f83960bca88fc2c505ed3bc629b8ef09ef30b041c78f790d5d44461d08535027e198c0d083090e9e1c9a885c5b9040d43262db90d4a18f0b2c25b81188f9f1bb43e750c58fae1aba861c65f0d8541c613a859503b940de0e582f4a05712cc27b50278c7e0bda80ec6611595404603a8028a0070ea43618feda05e067a7e6c11f031d3e962af85ca9ef341c416f4f5b85f23d361bb82769e9317bc4e544c1898214aa7a2c6670d853c9e09c83089de30e8c33086c29d8f3b1c233416f9d6205ba763c77d0e391e363c687e89d631c643874e318b2609d4715c25f0c0937c602891929bd7164432a85670c0935a60f982989acb163c0ec40679bd6019c03580691ac9019e6f58d7d00ce35a26f5c05b00ba017c7634dcb8b0e3c92691c04503b51b7e1128f24851f162c87c411380e640da030c28f0dbe01846e58d231a4212440898033005e3f348ad8eb08227044c36f828f1fda01846e5848f2006103c7788deb1e4d044e36f828f1fda01846e5848f2006103c2488ef11be238c46f58d231a421bcc37890ab21e6405c1fd8f790a8606ec03a823b047e3d6c7d28f250062071c71582d501323ac4024904d0a56044c0144f27820a020a791c073021e42e2785c5af03d93c2679280ff0e5d3bc603091f11b9537c60308dcb23e237c47f64e0182220b426f8c0611b9638040198fcd005e3ac480e84cb1be138060308dcb203a10542d091971c0117962f283809c0337ac0308dcb0106041470090029d7b00c407f872f2439391e2d18f069c633fb47858e31203a3c2436f828f0a963de42d78ebd1bd6391c3d285c49c631b7c7788ebd00c2372c7188f5b006216c42188fcd1c8e1d8c8cc90c3204d3c362d791769e173fb436f828f0a963de42d78ebd00c2372c7188f5b006201746f5900322ea442a784cef100c2372c7188f5b0b0e15ec7e6901d0862400c0828e311eb61b7c147854b1ef216bc75e80611b9600c402e8deb22153bc675e8deb1485391e7238ebd80c2372c7f68415203a1b7c2d88ebc9c631b7c0308dcb1c6210047f68415203a16c47a34e319c623fb275cc58f0b9938c6718901d0b1e43e436f4e7f83460562725c4db05fa3c8a723c6df051e152c7934e3180c2372c7238fa502ce3ac48ea8e309c8f1b7c147854b1ef216bc0308dcb00ba37ac7238eb91de2392c86e81ed05fa09fc3e84e4b8dbe0a3c2a592271ef1391e1af83c72055380636f848f051d1c1e2cd842f0f85152e03a854a851f01846e5828f1ef21c1c70082151c8e013c7ad4e019c9601846e58e7f00b238047e680331e12020c378875f051e3de46fc8e4b00c2372c73f80591c023f340198f0901061bcc83e854324093c2673f806101f2372a725ce011f9a018489f8dca9c031c1c0288e471c02132c8084e478e0e0a3c7bc80611b96085410f82231eb63e94863901c9c03391c71587071cfe01846e58f09203a45c480180fb1c02392a784c0611b9639fc21480f91c97392c7238e2b0e0e01440308dcb1cfe0164041816302da00c47788fa51e163d6a725cf091c964072784c6f121e6391c7158707051e3de48b890031c02405c7f64e4b8e0e1a447864e478e0e391c80e84cf204e392c34890109c97132c3834e479cfe01846e580f3005a1c1c028828f1ef2132c8088fed0b5e104c89582151c8e3d6a383c0611b963ac438391e2928b00bc20f9204907b0b540e147079d621c1c80e828f1ef201846e58223005e39fc02c80f9234a1cf48be91a701051c1e0308dcb005e0a3c7bc8e7f00b21b7c2d887071eb608547f685af01f237e439e917d0106103c204900322c63f32383c2450b1e1b7c2d880611b9600bc1478f791cfe016410d80f91fda16bc3e085d10e7a10048be8082851f01846e5828f203a25147d28f1f1de220f4147901d128a3e9478f80611b963c147ad82270e0e392c7e64f05809e431a725cef100c2372c265816320211c1e147901d128a3e9411f90c900c2372c73f80f900b21c1c399917d010610042e947078dbe0a3c80e89451f4a1c1c8138585219201846e58e7f01f201647928e2b223e48624a2c0611b9608bc4a28f5b006239fc02c80f9218a1bcc855861b204e05b40b38e4b202137862c38de0928b) (ReplayFast.packedGroup 6 0x310407f82bb0e861ecc8ec8835985216960288bc905c7060c0c0816702b630945fa8311029d0826418837d04f20b8c94788b7106a169450b8b1f01fe082453389791841299e1718835142e08242d28b1f01fe0df413c8831116e4a3c015818503022524533909d178208fc61291fd0dea1d1495792aca3fb03fc01585290a4a47f4041805f245547f60b38bc900a230a42048c2a978300ac58f80ff04aa30dc1888bf500b62f04041842102b630a479fc05117912f062cf85750a5214948be87ab0b8a10549154a678b3a16d46158c3700be15d420a91e084132c7c107929d046608242da8c36942f20d41718a17041e4a741138229041216d459d4a178b4a0df413c883105c622dc94781c50e621d149578529092606140c080f10a7e2f022d2c83506fa09e441882e3116e4a3c29485250bce00ac5ae8b0f0b02089c877872d0ebe285c2d291fd16c116962ec8b5d0b0200ac11390ef21561e9c39681b3002600541bc8f3f16f216d411f909d16ca16945b483cb0c261b7431685710b162e1417a888f85ae2992309c5a716d916965b28b5d0366004c00a837900a216345aa82f30ae20b54316888f14b61b742d28613171219b45334f3f8b3e171420a8b6c94bb2d540ad8b5a942f0df413c818503024a5450b483586fa09e441882e3116e4a3c52e8b5d1e7e083c114821116f220d45b04f3f8b0200ac0bf818121de1cc43a28f3116a60a2479f82b894bb14a44188047090e0df413c82e3116e4a3c0c28181255229740e287310f6a1d148ec92af01e22e82957c28901ea0aea52ec047030a0604614846514ba0a24956c0f1172d4aa602392ad1852119495452ad841e011c114821125521194652883518994aa69548a5c916f4a3c2948b8118824ab49578b43008e121c6568465143a08a410888b6a55f4ab45c080ff044e2522956c581170214a410781c50e661da4956804700a22d0c5f480ff255e121467492b188c62572957c1690a7633ea956cb81005632b4943c46507c90b8e418837d04f214a40c1817f030a42e4022804f090e0b8c6568b8116862fa4232826d135e4a1c0e892ab823e298a943ca1d043608cc45bcc651a1220d62da820885c714a40c281832172121c418804506fa09e42ec8835116e2c3c1718b61041216742da8b7904664a1a171c21b05c522de13688b708ca297450e92a9855a257245bc26d165603fc4578c4d041216d46528233129122be142821b142d20d60278045030a060c85c802b041e20d413688af16562f4c07f88b7189a25e614285a900ba1d0615d874103d922de0c28183217208dc0b38c72915f11942bf91d911431edc445c76907c920d610785d9008a2c3c1718b6104762de42cf928685c70a142d4805d05c607b2418c37d04f214a40c18373030a222c45081b9038242e49508029090e20c441a826d12f22e045b0829b050a22da41ac529090e0df40bf837316fa34646548cc925520a6c6308285115e02cc41a52a98b4e00e4107823904762cfc68280ff08124a9e02f929381060f848ce483186fa09e44508185030606e401485292172121c0bf889710624a4c1be82790a5206140c188a12172121c0dc80290382222c1b9897905364a9a450c88b06fa09e40c18373030a4a3c953829b037622840145293a5262df2953cf31254b14a424d5295851203c45a9528fa52a4a3c5be529584d209b461e5149a2920a241418c64a29314a42928b9b050a42ca798c185030203c2445c37d04f214a40c18373030a4a54798914905324a9495390b92542121c4458b6116a62da45b6806322e6101c2048b79048e2c3a445c26d2556222a953c37306fa09e494a914905323cc42948183030a4aa413692a7111600a41e984872557225c2328c4d05062e82954cb6116a62d74141826b11154a9e1be82791e6209b444e52a5a52a060c0c292a504da228495352a18306061495052a5841e4aa28a4cf3106fa09e494a8529091e12148a4820f254a4aa65b08211043a2d744c38b78a54b060c0c2826d112e4a7c23190b918aa08440025149891e060c0c292a504da225c94f846307a642e462a8cbd005200142d7806b0aba07141f9872d08024522952c48f030606149528b5d04d6225c94f83d3254f227401452a5891e060c0c281b9217200a494f890aa547446404152a183b606e42ad802891330e741e048978306061444b889900514a7e94f846308be2da294fcb7108ca327294ed29d0422089c591529d9842086c58f5297a52e08a410e8c20a52f30dc1088c5c9e630df413c8183030a3cc40148b7d037230f4134817f105e4a5c44b80ad0fed4a5e5be81b9187a09a42948485091e1fdc07a8bb49e9733242d7806b1e953cc61be8279252a31845be852907a6121c6548cc9007216bc0358f31187a09a42c38211113243bc230872d19ca1d7c7a5cdf9091e2ed2798cc61199216bc1e98ca90072156c0ed820f1e6234141238b3f01fe10248954f31841e3184664806b0b5e0f4c65484071e6201ac2d7818503021cf48d281ed1e962ed294ac529030606140dd802907a6156c243929716fa32a46648039252a30f40ed820f047208ec59f8d0501fe108494dc5a122554a560bf826925294a5e29483d3090e4a5c4bc529982da2dd294bc26b114125e62ad83d302fe25e41369295913220c4949c0ad0ff525e65b48b6d16ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4a3c8778b5c80ab04142478b7080130824418802b06fa09e407f800900aa1d0c26187b7091e2ec23dbc05f0aea08cc20a85a123c1130e02f83cd01fe09b4015809709861edc652805300a230dc5f081b3044e071405ac72d0e62002c37f811d01691ede07f84090be1130e2ba8233082a168426191cc8e8700ac07f826d198a08cc3db87390e860aec13f87bd00a22f5c2478ba5234a31440ad81670b724274600831118ed1ef629484870f7a32623dbc5750a52060c292818520fa42ac0e2922b21723264232842121ed015602a88350f6d1ec62138cc48bcf0fb453940558a52121400480ff04da01ec418837d04f201542f3840f14e60fb422345e780be01ec0c1818519c208cc9008415000a29cc85c844680ab017c07f8463253e3384029823324020012004c26d041220c4015837d04f214a40bf837900aa07040d98581044e3c9439685e70f62121400483cd00be3c24204840f193a33b402882f917b60b644d58a630152047400540098a52121411385811e4a1cc437f872d036603fc136802b06fa09e4004802b02fe257449a87f908c64a7c0548051001604745ed4009801202e441ac46319791ec602a82270b023c94399917d041220c401587b11e12473402f848f17491ec62f382270b023c94396875f0b6209b41be82790f621024209883522c6328241ac5b1106a1e54658483580be089c2d888351e6608fc3ca8c4d0b5e37e42478ba0906b07041bc82f5111e1e5463947b1844e160479287330ed200ac3d88795250e32623d8c5251982107c3d88c988bcf089c2c08f250e621bfc2d880ff04da00ac2c585e7017200249038f088f6f03fc136837d04f214a4242895c8c5b18b465e8425198118b6207841319b9179e01585e700a2118c264861317b605a466e46138b62458a2f3c4650b0216c430c822708023c2402f8c9880ab0824136883106fa09e42948183030a179c30980552172013c0e88245090e18b42328c7302ce2f4a316ca630c5a0d145e7462d82fe047c4d745a58a4a135a02ac26d00560df413c8c2100ba169435e8c430c5a01523d8c05109a901562d8807b0a521ec402a9163090d015653f91630c8a01540958a628f6314a42428a7c8b4b083c07f826d0b1618b42d285b122c6172c61484010afe43dc3a8d115010518b62d8846508c630a48b180048c27179c07f826d00f60df413c8613253a2522309c7510411179e10488310bce18b430987518b1e43e2309c54b0c2518b62f38209106208ec316822f01fe47f437a848f0f0a00146158463081e128a316c5e71062184e5cb8097045e03fc136802b23fa1bcc37e80b908ca20d22f3c5e7047608fc61245e7841216c407f826d1d72179a2f8c4650ea1179e6128f1f17ea16947998163186516961be82790a521214958800486670de42928f3d114108264188013002a0df413c852906e60de429285e704120a6c199820f0be2089c119822f0c5a16946208d090c263222316c3790a4a2d745bc8b650c27163c2da8f3d12f1169629488310a4a179c1be837304120a6c199820f0be2089c119822f0b4a121c0158013002a09e407f86130c5a119464c462d84da2572309c613194a15fc8ec846508121edc3b490f68c27169c1e6826d0bb216d43098c2518e6163c2bf91d908ca15c43d888950c5a1b72309c5b506f2149478f8f3d0c26163c4bcc5711143076431e46138a4a13f46148bf5188a11942738a7a8b4b014c2d245f18666083c1be837304120a6c29485250bce20c4009801506f217c430983d9116e08a41128b3b164e16d42c68f3d0ae218f48bc84310925184e2f88b0f06fa20c41b9820905360ccc30985d904fe2f0459545f1906201149478529008e121c1be827906e6082414d83330c2605fc29285f1116e2da41148225194a31cc8d18f1f22ce32d45fe8ca109f213844d88a7b015a257a2f8c37d06e608244188045251e14a402380430bb20ccc14d827f005614942f88b5d23b21ec43dc86170b4e48aa2f8c20f0a4a08a411285f108ca4a7c5bc8b65087e16d48bc916709a917c62bf85d9114217c2309cb4312f2010c114822517d234246448f1f1826459c0af8cfa86670824418802b0666184c45b826b0b0243bc39687b914d22d0c0238cac94d309fc2ec86170b4e2cbc0238c988c270df413c827f0c2625e42ec8a69161e2f068ec87b10f7247fc5974a698a520f642438045251e2d742328a7c92f32d0c0228c408c2715fc015826b21de1cb439887330f721ed43b48613250e2e02309c5d90c2e476430948b7916e014c0238b1e916f2cac0228c288f7b11944ae433386fa0dcc104829b04fe20c40158333251e22dc2c090ef0e5a1cc43dc8745057609fc07f8b810bb2184c30b433386fa0dcc104829b04fe20c413c85290306061485c8487066603fc5c08bc10bb22db42d3805f0c2e0fec3b987bc8667013c0c28183217209fc015818112f20ccc5348bc104da0aec3a187b323b22f4c0ad816717fa31cc944c31122d92f065b4840916d929a60c281832172020c37986f10dea41f48798745057609b45b48b550afe25148cc90f716ea2e1494f928916f208ec2da8a67887645e2199cb81195a09b42328a1d03a207cc11b8a6314d20ccc6444979830a060c85c8978942f2f5c0b38c7692f3017c5b68ccd04da0aec3a187b323b2326245bd28f16ba) (ReplayFast.packedGroup 6 0x116c8f745f183121c1402a80ff219501560c2818321722da42f88055170117c60c2818321722da4119859f235a1e945b690f3237901560198b6d00aa17c25ddc5931789015602a8bce8e0b06241198bbb237200b407f87050b42017c75c8083186645f43d585c5233a15dc61484c9188546e61198b5d0af62db42d0805f248542760c48233229e42740c491b90312453c8658704a3cb0a546104705846616fc294852524563af48fc805d00b2016c6668c51174a30042a58705062209528f0cc991d7230a28dcc02d229e08cc2df85290306061485c8483088e46e48ecd29b193146e601691b9197a168495351b98372060c0bf818508c204244778a3f1382168401481d1009e2ac408f8bd6a2c7029c005509d830606145b6909d0b42017c85c8b6900664a4a8a7c10501fe2dc2865c02d0be142765ae8b6d1d73017c9004bcf81f203fc5a9418997762cdc29d8bcf16562c3c0c48b329d2f14ec693c52909251efe03587be99db025c07a85d699bb17742db86c9091e18ac589827f012e03d40329240992b08a490e4bcf961e00241be8183030a42e413a8b1f04d208a48fc8b430bba164c1e98183030a182453b889d07d200a25ddc00906fa060c0c28bcf17762c3c5958593217209d458f822923f22d0c2ee8691168e32365a786b50c0d2ff6028860a978b11e48fa4bbb846613fc0048183030a1a5c348868b17fa42e464a8bc5170a32346218ebd23f2017402c8d2718d22eec1898704992b08cc5c48c451d7a017c66a4bc5899e33745e28c9499bb133c3188185030642e42c983790d6a19541798bc5830606040b18169178a32d618a814e97fb14946398cb119722ff465a4bcf89fe00241ec86970d221a2c66e8233179d33762928b27168e2d3c5a58bfd8b2218c435a91b909a52f3e8f2907d0f4e46748f2907d0f4e46b434583d909fe14942d085a309a214946668cd519b23144364863120792f0602f83fc94d3177488d4a67830605fc2928e97025926c62c9895c935f060c0c2856d229d26b62c9842f12bb11e41f949458306061486548b78a5216c4249488b8abe1832418c0831e821bca261c5890876172a0ecc73d0ee60ffa0e4c4350ba102560e4888b0e650026418802b06fa09e4294800916fa130c2438ca903b22cfc022928f187a22dc4a28ce5087e10f4682809519f12516081846112b922de6648043008a22dc5da894519ca11842018a72928b0df40bf83731e62123c14d894512f3256c4d680ad14e525165f28c3d06f210142038cf91a0a459c1208c8505e6089416a8a18916f332407a88b712b6101449ac53b19f122de0688eb48e8714ec26945f184664a6a0ecc00906fa09e441884c3195200ac5be85f1187a013c0ec8d05084208cc07f8743225633223a1c5a11991076665485f1187a1d0c0ec8895881233223a1c58f041e086c8f48c6083b332a42f88c3d0b1e2f943a186f30de241f487991991a3a332480b8c610476076441ac16719091d0e07f808300be33222f8c0ff044e372c399917d1992017c204808289872df40158053008e01449478c3d167e2f9411380ff098605a467c802b1992017c041840f0b4b14ec67244c3844e1bcc85590ef0b0a347426480b582d233e2004c831016a00242928209808e010c2694009816a0df413c883104120024261802b166e22542d28b2f0be2119445b8b2b0b02014458b874321561e9c3098b3b0452168420885c48be30024104883106fa09e426180b5112a16945978b3704da00ac2f888b71656014458b87430e621bfc41a88a1812e03d405c45f18a520f64202848714e516962008831041200241be8279098622542478b1301ea17c42d2489584da0df413c888f8a52223a2d2c3ed165502d61be82791062082400484c304da14a42d280b5111f121459987f988c61fe205ac00906fa09e441882090b4a130c136802b016a15fc232848f1626025c07a80b90dfe1d9c1f240b586fa09e4418820900121694261826d005622dc59581b300a210bc58b8743165e0f34447848f1626025c07a80b4911f019441ac48f16251d0e2c081c104da07140e4820f253a08a416c85b9167645e45a340b5816a2c5a2d2c4c30a52011c24385a50a76011c136929f0ff232722d2c529008e121c021826d0afe11943a185a517b61fe6081895c8b4b11942948487087a29cc5eb840717c216c430c85a48e8714ec02287bd143a1d0c220895d252e03d4081854b17511ef60bf89af008601141bc8181023e298c91482f28e871d0c539804502fe26bc0158a1d023e0f943b586e70b86072461b4743808e010c2d285b122f205fc4d78043008a0de412482f32555130e015852906f22c3c02380450086121c5b4928f16ba130c5bc85b10b4a1d0c94f87bd088245e41248b6505e60d1453147bd8a4a134a3a1c5b1087e1862261c57f04521e6485587a716da101c2d085c4801300245b68009041220c4015874316a603e43db8b790b621ef4261840908262da43ca8b74898700ac07c87b716f2017c04186f30de241f4855875f09861fe411d8b610b5e37e2261cb5d0b02130a3fcc02b0306061485c804f16d22d542bf90f7128a466494f8b7514ce2e123decb79041e089c75c8b5c8e8700ac02a87b716f2123c5b8840f0e86083c10d854b16c11d0e02f808322561bcc2a185af21562d842a5823b0987)) (q (ReplayFast.packedGroup 6 0x3cf45fa84fd188a139c44d8a7b05c600a479f90f0823b017c016914f0b123d540418c410de246a487983e880b7002c016813d229e015490085290306061485c848300b6326408e820f0476314402e8830823b06140c181b902fe047450e89a310fa00a402781d317ae047c515411d843608bc08e8c5080b704f4016914f00aa4804004805f00b61dd437c8083041e153e29491c50925016e02f813d030a060c85c802d229e0154900800900b608bc04186f320fa153c11d8a168a9f14a409e8483129d016e02f8185030642e4016805b0a9e241c3c18a17a02e0fec9348c4c920f3c1402f876b0df2020c10d8907030606045e5815b02d22fdc62c922302a231b426d85ab1781241e02d87838b1247a22a7c05f030a060c85c802d18e6153c3c184a28a9f41f42a7405b8476091480b8c48801704f40048055240209a400586f121e6016c48385290a4a48ac612805f142e08fc78f8f3d17ea1e84622405b80161bc487986f304d20994016813d001201549008589045e016c7aa8907188246a41f4d0f107d2285e80b8c2087d30f4c2d88183030a06ec01483e90b95241e13285290306061485c84830f0346a4249405b84d2060c0c28c2b21723d0464c400b84d2099409e80552402002c02f805d00b631446158c0104764a8478f804f142d002e134802d027a453c02a92010106086c117800b18a230ac08ecc771e3e3c14600815b17ad002e117821b04d204f48a78055240200240c18185079a128c3c090f307f6169c00590b91842310488c8c24801709a41328055027a48040048529090646a4656800b014f31046448f0517d1002e016817f138a029c08e83df0ec6241c00552018a52060c0c2818116f22cec6708cc5005a453c207805f25124a1c1348c37037242e42418447194a23bc014804f17c23d043798083043608bc0ad8c5d24023202943cb7916763384662914f2512103c294818302fe06149438c37037242e42418447138229cc4778029009e074c5f0811f15614a1e02f840f005a4a1a944c05f081e00b40c1818508c2329485c8c37250f089c921d1811e11203620d880d179d446611f91c4a0074a645b24f5782c22d92531c537200525562418608915f020c88c90bc901b41ec7ab433384d2255209ec05506662cec5bc80ff005a04f4684800906fa060c1b98185198a169c457829b0376490c1e990b908f200a413a805114c6132467a841307da2032921cd09198a169c59d80ff005a3294204880d0a761122920c18302fe013c6f95213845e3202406c183030a0604406912b044e08bc61b8c81009e2f840ad9201a5123032457c05506662cec09e8d0916f206140c088af03764804652840919da03c45d852018b4e2de407f802d00120df40c1818507a642e423c802904ea30dc028822714c6132467a84132255298e5f08c3704d2089c0d9805f079a00b40bf83791a1a0be42c282d91e4a298c4d5811d0e5a02a400548af827a01541998d090b4e2cec02f8b7901fe00b41be8183030a317410d828503da1cf48be80830812329485c8275186e093c13488ae86670ccc09e92a4a3ff2d846328c5119da2e6a8fec02d00662da2199c18506fa0ccc13a813d06e60604078829b095a42a2199c4ab066547e64b5897b23df0a9c4b05095a12a181a7d2c43b09a10cce256833299bb089c1178c24866700242c48fa50c1104f6004813d19ba0cca8dcd1b90826102465051b99932107c66050cb806200b45ae4cdd8b1247d42d884a90b952f3e1138dca8667002409e8bbb00aa2de459d8ca5005a03fc1998bcf186e161c8658cdd1e11432e2048cc4979f2cec2ca90cb179e337602f8cc4979f16548fa845b06662eec65280830de641f487b854322563312199c5dd041e086c113822f18ba30dc64081bb0b7216549508333002a15c209ec00900aa0df413a8cdd179e2de48dc8cf5027a083c10d822f18ba32042dc829302c6303209ec595219646e40c28183217232941e580ff005a47bc662805f027a020c13f86f1091e476c79d8bb0a3df33d46888cc52213017c88490d0a37314e468a413d805a017c04186f123b643cc379848f176244ac8c79017012e036c2a88c5d0dc242ec09e8c0ca3130df41b9862b091e0a625e7c5b119ba00241be82750b2a06140c181b90b9a0734014848f179e207a66ec05500120df413a859521962c3c59d85b10b2a3374591823b0b99337659785b10b2a17342d79189166e083c1228b2723862d2c66e8b4ea31316c426150cb830a060c85c84010be2392459d45f1880217c42048e49198917c62008e4919490156004837d0306061402a85f12196462485c8275177546260c487048be317c4865c05521962ccc2118b370a7a2d3a865c427213b105465e45f180aa00242f8909d0852108420a8b6d0e6303fc11985290a4a48ac64c8ccd198209a490e89ad00a21cc45eb84c90e8a334415d815b0d0a09fc1428c0119aa42ec628509d86fa17c413a805500120de45878b1f04d22cbc2088407166e2cac4d68051162e13245a382f905b229922f8c0550306061485c85f10e0b2cac2038b2e8be306140c190b90313108420a8c9880ab0624119870500aa00b407f85f1253600b40c28183217208cc6668c99186746248d645f1831242743828055005a06140c190b9046617c464c8579091e2e9490991cc978b) (q (ReplayFast.packedGroup 6 0x4a7410e821916762c9c2c78f0503ba0bb426a41f1801616bc587809700aa015c856405580aa07c407a80f9161d07c602a800b03e22c3c5a9914f00e621c45ad431d88260c72438c1630a762dd22f3c18302fe00bc8658df316a907c602a800b00ae040c07f8b33162601d40398b2f16462c6c2d7853b166e137c43887750e7e203415685e703e20c145a54871964621562d783fe901b42f43dec48f1685179e02a8b23041e4a7410e8b3b0b1e48e202ac00b00de01b42f387bd0a7601545b680f517491ef63de8b5302062ea23dec0f501fa2dc22f3cb5b01ea2e5202ac00b00da179c0bf818103620dcc29484df00aa0f24199c53f09290156005806d0bce05fc0c081b100e200341e38541066601543a1c15f17950156005800d02fe06040d883c70a820ccc03685e700de149427b837306fa01c414c805502be2e422f3cb7501ea2eb2199c18302fe299c096843306aa024a02ac18302fe060407a828313d2057c09a8b5515160d3c096400b80aa002c2f3843d001217c4199808702fe0dcc2928181036214fc1e48a6709a5179e02a800900161d0c2f885e6827b1ef409e8407083a33023decc99194a1044650413d827a33123a1c08b001517c62c98047086625722f3c0430a4a1d0a199c00b00aa149429d924709a504f62028cf480ab002c00480551a4e179c09e8ce10482471209ec00b00aa06ec2f885e7193a00240c18525030a16fc3de813d0b2a01140ee8029197a101c199823118f6434c17584d68667060c0c0885510f6110c285815110fe04dc602413d8bce015469387bd001606ec2f880090bba14a4241837d0a4a09d41998005045204f402186090b22135a3dec00b00aa06ec2f885e716e2002469385dd0a52120c1be8183030a08f411c827506661ef4014855b0c111ef60028c7b02fe0de40218bdb05e61ef416a89ab015a255a2f3c00b00aa06ec2f885e7101a083c120823910e2329461b8cc508c200e4134858721de100c83d90f690e314a42928871112e1b94084876b0b421b9c64a922a912f326461485a1192a15ec7224871881a106464c480d80aa203469345e780aa349c2f3880d8a963ad22f3c00b00aa06ec2f88b69041e090411c8b7916ba00fc2bc841916da16848e48e9286672dc4134800480ab179c1be833304ea01545b687fb020625823fdc5290a4a2db4134922a8f032ec41418c5c8c2b30841418b968be3060c0c283d3008e00a22f3c5e706fa0ccc13a80550016002429485f11a4e18543fd84830f0210342018ca48f034a5c081817f0f022034409c97d126e02cc4ad480d810e24cc4a780b312911e060c181850f011fee0c18185008e1e06014810310351856004837d066609d40058589116e46a487884390b9517c62948b6116ba08442f890f10c2a2de421c83e909251856108840d24c2391a2f8c183030a17c45b48593008e00a42b586088be316bc2018b99170246a430a8b788bcf15a41be833304ea00242ad852907a62552199c529092a01540c28183217214a424181b90016011401483330bce2da45b084030b5e01ac0c28045030203c413f83fb0eea1cfc92d81ec8bcf06140c181b9008a00a4081881e86672db464c810308c2204a02accbd18aa2dc40058529030a060403585af00aa03d45d480f10926189c13f8333000a08440f687390e7a42ac3b9921d1e4a405c6708573240d0cce2d7806b0306061485c8045193a496c0f6873d0ee6405c2008407011a091c670413d8306061443788710051015662a800b030606140c0805501e209fc09e81b92172011464e802924b616bc03581ed0fea1cf4123877319c2101c80b413d8b5e01ac5b8800b06fa060c0c28275000a09a410887f70ff607b40148739008e42ac6e58c9c80ab31545b8800b06fa060c1b9818505322ea414187ff0ffa00a4022827506660012005c13d00162ccc65e805f112e453c5b88055240214a424984950bce226c62a854b101a083c92180048bcf04f402a9201001210041f4400b8012015409e92010b1214a41be8183030a002c22d85e7229e225c2498495235209d485c85f1101a1e042308c99120f313444dc21b23d91e065b68b610b5e1e0244bc183030a432c85c91fc8f0344ac10d8227045e2d845ae8b651e0a3c7c52e45e78016116c02a813d24020024294837d030606145878461165642e413a87808017002402a813d240216242948183030a002c5878b2f0bce2c7c85c8483165600e42018d270bba181424a8b4f0d6a2d1c2c190f70ec643cc80b8b23101b08ec2a545e7827a14a4249837d038209d40048055027a48042c485290b6246a487285ca87d31624724400b8012015409e92010b12002c200840f07d2392466643e98a5204763088492801704f48a7800900aa48042c4800b16da0474107821b23d22d8208ec05f0306061408e8b5d217247f45b482e381061bcc83e918121ed047602f803100b7020c78086f48017015409e9201001214a41be802d00b60704113880d04ea002c2418c9923523d54656400b8016016c1be81c104ea04742f38896823b0f4c1be81c104ea04f48a7800900aa48042c48183030a0fc401481bb0ad6181c08e8227005a314466c805d0d6a3c242c28cd0823b089c016805f2485016e005813d00aa4804004852906fa060c292818500b609d4915811d041e4a7466e81bb1e3e) (ReplayFast.packedGroup 6 0x31846648c1119f213dc2d784df0cd2281c4bf877501ae445a50ec20f143a2d760498b3e943b08cc68289cf195220d4006895519ca45c4107837d04f2089c4c38c3c939f20d45ae807100ee2cfc6088a1d0466089c1178d05187a273c6424a1d906a2d740388b3f006601d45da80f91992287402b800d06fa05fc0c280830de641f48558b650a86168487b8d0508b642a461e827721de03349474b65906a2d746648075176a28740389137167d2d7650e883516ba2cfc019893592aa33946308b3f199224d410d80570b5e058c6088073176a03e495187c096bb318450e883512aa33941be83730a4a01b4037853b176a0a646648c1119f213dc14184df152d29760b68c84943b33242028a1799f216964aa85a4906b002441a8cc892af013423d9130906b20d4682895519ca268c23d8ca9080e255467289a308f632a422d88351a0a255c9108b3e92af15e42d0803312ae43da4d1c37d02fe061406380cb009609da4abc05f0ec643cc7af4835801220d459f8957134520d64aa8ce5001245c46548181006620d450b8c6100ba086c66484090b5e405c4ea912b0eea1cfc0f6827f01ae450c5da4a17906a16d44aa8ce5001245c46548cc90812290c1138f47187920d60048a1717ca2874630823f106928761be8009142e2f9450e8277187a083c4aa8ce500ba22543b1875f217a3d2c68c4a2ba16a116c0654a1d848a20d250bc37d030605fc0248a1704ee072c0964a1782fe0614062489592aa33948b88ca9006605fc065845b112a42d24efd2032169268e020808c92af0df40bf8185048e002c13b804101891cbe2c3803f0e5e43ba4aac95512ae2df424e837d12bf09dc4aec52902fe061406580c5009a12024aac95716fa12742948183030a012c4af895513be30424aac49d0a5212540368b3f12ba268c6308cc912aa041410d8f4f00ae020c01789e982c62f942658cf893bf33244aa89a318c201cc0378bb5167e086c140495d92ae2df4025849d0a5225724aac9df12a926ae26589aa93bf255c5be804b06f233242068403081634146548cf9048e163c26584c903ba459c17b49a3893a14a44d180750929273e78289ab82b62f924d1c95716fa0614025849d0a52060c4afd0b912bb12048984957814a25745da89a31356257c59f821b12ad26ae63080750015268e4af895592aa2cfa4abc95f167e0174016810112ae020a4afc95d176a0294036800892bb034424e8eb492b3133c5f249578de243cc80b8cc892ab103c664494f8a6e067a3d8c40f0f6125262ba82230b8924de609816319f522de29883950d61225e09f86671831223e81883c090e3140c09b8c08901b05fc3fcc18103611ef610d823318b91e5629b8ef1205e43823a0c22f18911bee2078f5483e3002c0f88b1300ea2c8c0398b1b0e821ef43ca8245164e0bfc58786fb167e09b41be827906f20dcc190805512b11e56005800d03e22c4c03a874106fa1bec13c879500ae2cfc5878b23163e0714396875f101a2c3c59f826d111d1ef6005800d03e22c4c03a874106fa1bec13c8795167e2c3c1368b2f164601cc58d8181139e261c58f81c50e5a1d7c09a90dc8f2b083c4c3929c8df71d0400581f116262cbc03a8b2300e62c6c587800d06e60de429287f90f7a09a437d8b1f048a2c9c19082ff10e21e5459b84f709be2b52438cb2306fa0dcc5a1829b050a2a323fcc58916460df41b9820f238a2d0c14d8285247221c23dec00b03e22c4c0398b1b00ea2c8c597805500ae14942a38b430f2a2cdc27b84df13151e563a083e9080210ec3ca4547850a151c85e479596661d0400581f1162601cc58d807516462cbc587805500ae1e8c5a585b30f2a3b145954741801607c45898b2f00ea2c8c2d7807316362c3c02a801b167608743a0828516861ef4599840d0f4604245a58b2b0b6e1fe42ee87af168e15dc6ff47f98f7a2ccc587852906fa09e459f848504da1fe23dec00b03e22c4c03a8b2300aa2c3c3a082850f791d0658980751676225c3a0825290e32c6c5918b2f06e60de42928b4b065613f4273830515151d06589889700ea2c8c10e8057165e16bc0f6873b0e8a21c459f87392156325458f8595001a05fc0c0874104ca48a40ef4741962601d4591821d00ae2cbc2d78740912f01d4591821d00ae2cbc2d781ed0e761d144388b3f001a1bec15d41f183e22cba438c26d05751bee132889683e307c459b80d10a5214ec24a41f181a214a424a800b03e22c8c03b8b1b09be13fc29284f7161e01541be887104fe0a245a186fb04f22cfc136895e8df7002c03b8b0f00ae0df445b8937167608ec13a8b1f04d21bea49bc0771636137c02b8411231e1dbc8558c95163e08dc34b8b26916f16e42ee862b00ee2c6c26f8057003a0de4292910b116e463c3b790ab02be2c5c8e28b3b192a2c7c2ca91d5223619b431e48b78802104449b4871801607c459180771636137c27f852509ee2c3c04b805500ae21c40fa81ff040622dc06e916f0ee20ffc8c785a1080224de59d89338b12173a45bc4df161e0df40c08279167e09b4535813513bd225e13491f1163d1bee5dd8b2b080a2c6c26f84ff0a4a13dc53a86fb2352112237dc45b08f22cac01c840511421bec37f90f30ece49a41fe4871801601dc58d84df09fe149427b805512d107c627f800b001a14940f081f1041e)))) (q (q (ReplayFast.packedGroup 6 0x10542f340b980f2123c005807900ea015406d80b9198a2de462e802d113502e603c80db001601cc02b8055016a02e439e917d0ee6020c8fe802d005e2db45ad8b55099616843348b74817302d403c80db03f200242ee800b00e601d402b801b003a01540fe85a122560fec8fe802d0ee2164c5b880b90f0a16dc3fd90d51e06128a0fec0b500f2036c0fc8009001601cc03a8c511802460c66a85b70ff633620fcc00b00e601d402b827f03fa331462881f91bad07f6005805700aa0f340fe8b7918ba00b42d78dfc83fb002c02b805500f605fc0fc8dd716c22fdc75e802d1842254c40c89390106094c37886f524821d145e582bb0216458a0fcc05502fe060439d874503620efc15e40db8f62427467040b996f22d6c5b08b89082a1e8a03cc00b00ae007402a80b5001207f42ca8079198a2e945b68097005a179c8e686f30de21bf43af91db234a314403b8c0101b6037413f8289199a17742dc911b017207e42ee80570a5214948d084950f8225fc30284fd095249ca3e0c5dd00360074327c2070ff64352103c37306f2149431e86b50d9902e60048595001600742ee911b0b72006c006805506f214940ee81db040e099405c91a108b619b4302864f0c79179e2138cbd080210843a08c9880f3002c02b800d00aa02d403c84150b421f0403b90230b42105405a8b53232e2d6c2f38f568f8310540058057016a1f040168b5322e62d823e0c5a1082a015405a912a850f15e487b40798016015c0068055016a00245bc8bb1005a26ac04186f10ebe01e4606807718ba16bc3e0407980122ec45bc800b001a26ac6768d090bba015402b80b5005a020c37891db21e6025c0fe85950036007403d812f0f4201e468885b922360a1c13f87fb21aa25fe2ee85290c56181424a84a90cda19ac93980da8ff717748964287801200344d58057016a00b404186f123b63cea0fec00b00ae015405a800921961cc404186f3215607f466287fb0f3230aa0fec97f00aa02d486580090e624a6c005807b049e07f403b805500ae02d486580090e62020c37890f30de642ac00d8c3716f22ec46068dcb1e1233b43d08ca50b0a342468882871a191cc688e800b001a1cc420a89ab9356103c6704731998a2db42138421085232f464c8bbb0e6126ae20a8413081233d44d68ca492ff02d402a89528f7b317463291ad1899179e04191cd0bcd1d0623c8efe852731541418ba8816b00241078741016a25fc2a7800b0f7a01d4149497f8466089c61b4293816a14a4149849a816b1d0405a820f03e22cec2a78229163d0a4e3a0820f0f7a16e44b982930466089c6068c370b2a153c005800d03ba0bac0ad8be092e708cc9094783895212523a0c20f0a52482c2d887411e66124a3a0d20b0b6a1e0c10785890a9e002c00681dd016a07c43a082ed1e0a149426a474184361d022a7c04b0a9d1e0e05a929d041e1e0a4acc675065524d666284091949153e2ca827303b502d605a820f0126083c21f854e816b256405a8c81041e24d410c8c5c92b302d4107893504620874624493580e224d24aac47d226102d61078529016a2554036807100de2fdc10e8c0d238a126a4aac20f126b48bc00540b5816a2256020800d001520d60c181850ad215ac01440b5816a496c3a1c52902751696294800b027701b424a40b58be2083c0498089087a10fc0388a67016a08745f0815f19e902d63a18c58801304ec4aa8ce50b4a2cfc664843f1a0a168421e8cf90802060c0c080090ec643cc334868b1822348434b806f196a3212004c13b016a32a40048c3d0b0e00fc20092048b4b285c49a813b00f602d427f84491992017c6548009187a00fc20089590b4a3c34041872f18c21bcc132807720fa225400545a5906a2ed403985a4906b04ec03d80b509fe11244ac80f3106a2df24acc009187a08541158c611e3e321241ac0b51952002461e8587007e04ec200919b10691696004813b12aa33941be817f04ee002c25480ca80131694006804b0011169609d895519ca1694682843f08762cfc67c89591e0a29724acc13b0b4a34144aa8ce5087633e421f8835167d169605a813b12aa339429285a5167e10f4268813b12aa33942d28b3f087a33e48698c8512b205ac5f24959830605fc178812c926b058c60845a5827601ec2df80b50b4a112241ac16917c902d64aa8ce5027610c4682842f19f202d43488d1c816b25644aa8ce5027610cc59f842f016904ee41a89cf195204ec4b98bb500da01cc49a497392e6318409d89cf195220d4006895519ca0df41b9837901a225fc608806f167e332420a84131a0a33e48b884cb09922f9468e89ab187a09ec17c82d905320a0c9478a5a9357132c8b8837d135609e471f49ab86fa0de4122827905ee43324bfc97f0276255467289ab0a76332467c841102ca34141248c8493572cfc4e78ca902b627a24bfcb5d139e32a44aa8ce512fe03cc4ab8b7c92ff03444b98c6106fa0dcc14c821b0506252a4b9c13b139e32a441a807100ee24d66648b3f1822104c4d58cf8827720d449a8cc9079a01dc6088075176a25fc59f8a1d139e32a402b895519ca06044ab8b7d005a03cc8e680971282202c4a686f303f21b8409d8972926b25fc59f89cf195220d44aa8ce512ae2df4016893492ff28740c0883500ae2554672852500da01c4037853b176a) (q (ReplayFast.packedGroup 6 0x17742b6856f135e081c4aa82bc814f002400185890016007400d8819014e17742d88571021601d4271820723120af2103c5dd040e1b2486a44e3801600240018819014e042c03980750b12177402f80b500aa020c37890f30c0a017c247889b231e43c45fb84df086a3162085c00b003616242d8801d0bba15c4294837d06e6042c14c862b092a12a43e0860482174714294823b223a1e0c8d440a780be02d402a80830de21d7c379800b079a000c294852509c6193c03b912b0a8615442d38b812166304c78480970dc2042c0b080a69033002400183e900be02d402a80830de21d7c2c484e30c9e1ef62da85ca8c9f47fc8a48f0a89c701540058075113644ac2d38c64857b14a415e862a898743dc83d90ee857b03b424a42a1886226c20c4c45b09c5036e13f81b680b30024001818900b216d4294817f06e6060424981b1095a14fc499823f0791016600181890b6a0034005804d001214a43278295092a130c8dc8009000606242da8529001a002c32782950b121254261847d23ea0164132911900960124026802b016a0a8437990ab01b62f4c614883d18e5036e0048003031216d4294800d0016193c14a80150b12125423e91f500b20994308804b009a00ac05a80db01f20af206dc0b501b61cbc61540db816a0024041912b0de6150c2d5907d215643bc06d8c2883130624006800b009601340158009000602d40bf8c4d1842314402f84090f7a24d462a810501061cbc379826520fa28aa3dec00d001601346268c51081200ac63287bd0b4e3adc5cd4189801a002c0268003016a00240f0805d031246e440c89350f7a452415086f10ebe42f40f685af19990a86006800b009200ac04180f9054205a45d64935801a002c2ee85b1231218a43274819801a002c026818923720024001858900f602d449a84451c91062602e81e1001a002c0158009000602d440c88af126a16c4327827f031206dc66a8cbd0b5a04146fe41b78b5e06da0c4c009016a000c0f08819126a16c40098589002a1774006800b031214f486a493583c200ac00687bd126a2e945cc8bb6926b017407c80830de21d7c87990bd202e3332457c00d0a5222ba40cc00d001601342948819115f130c2d887bd0935206640c8409083632f240ccc99081e32723dec37d06e60a6c798464f802600542c485dd0ae218ac32781898c0a030430340798b0e3c82001c00900f2000c20091bf0312000c03c8009080246fc49a47b18372012c0144003800601e43d88ca5006602d4004817f030a331402f8819186e09cc02580cd0f7a116c171481980be1ec46528033016a00240bf85871032041407c8ce1176211f424780cb1a1209942d38c3121dd20662c3805f006602d490c47bd820a255467047b180121cc602686f588fe44c22ebc95500110af67208b96854303e45c840dba33231046228c430bba18c42c8911a800f168c2e2400380f201ec05a80090006001c0158033006200bc06d849d020a0af423f91e117a6165413981df05420bac658869318e50af60bf8185019a09cc6148bc9237e132c22540db857a0022003c07b016a00240bf818501b6175c0638955018a1bd413282730ed6001c3b646f588b60a1c05c45d781b602d408285d70de6020c2f3c05700b1175e08280b5001214a40bf8525030a41f485586f50bce43ac22d80cd04ca09cc3cc85d724551bd6082849d00f602d4004852902fe14940c2847f237e033422584c904ca09cc3cc922b1886017c2d0857701060f8474945e7816a476206dc009016a0034026804b0dea036c22d85e720fa0a1c64c80b91852041475c46f58096003403d80b50a52149413285e721561e6491585d701f204145cb848f0ed9179e02c86f30ede020c07c81051ae62e942478cbc80b306140c0805f00ba01646288ba5052a03c206dc17f0195001e3738798800701e400180b5001205fc08280db00be16840038ce908fa2554065802b009609946208c310f31001e2d080b5001205fc00380b92262032c015804d00960994614857b1d21001e2d0805f016a001c8d640db816a00240bf8ccd197a11f44aa8957019600ac0258c9904ca30ac8d690b10f31000e03c80b501b606ec00185d7199a167c61980b50012060c0c28c9907a6013401481fd00ae47722ebc0b52535138e13280cc857b44c405cc47d08fe3272001c1bb016a00240c18185000200ac0018033006200bc27181fd0bae0af403a802907a647845e98273054202e465841fd8a5205fc2928185245607f464c44e382fe061465681fd18810af60bf818517422e5c0fec47f03f309cc06640db81b6168c03c80b503f233340fe802b225507f600489551a4d07e62d1805d016a0a1427140db80f201ec05a800918a2319402f8eb9184216542a782730096094c0ef82ed18d202e62bb89d680f302d4004800b00aa003402b807900ea01cc05c80db03f207f45b08c5117ee319401685a11eaa020c62a86f122fa43cc3d586690f7a26b462c41fd816a002c03c80750172002406d81f903fa47f4016802f16da2e045aa87bf0aee133c5c241fd8016015c02a80b501061bc43af8dd7050a002c02b80b50b46015404186f10ebe07bc17e90f306e601cc6668c13126e1e8c1fe8d2b09b619f429e86ce83f3002c02b805516f23174684802d115d036e005800d0e62036c4d58cc481b7) (ReplayFast.packedGroup 6 0xd96301907e861b02b40c8430b83960952171c3bd03510af6025827303bd0a4e23a852a840f168401985790a0a499c90241fd861a0da418541f986ce0d943a9411182221afa0f8c07104821f4a0c4c44f216d04f633491fb1e21036e0c181850f6102e616c81c6816b01ac4eb40a787ce113202dc03f238d0166254860e805711e4302400380563ad4001805b03e20024053800d12aa000c02d80a7165e016459b8073163601d459185af00ae02d40048b3308162e6474a87a316861dd45a5873f0b6e3c2c13f87fb169d029e02c800300b62cdc0f880b50302450c13f802b1666029c5918b2f081606da053c4e300570164001805b166e07c405a800902fe11f44aa8957019600ac0258b2f1656099458f84051c81016e44a80b50012060c0bf818500b61004053800b12aa44c4062856d08b611fc132813d037600a406d84e3048202e43fa413d912a06140bf80a7001603141328009226211fc22d856d00b6100405a8181027a450c13f820701b20af209ec0a700162254004856d00b61004898847f030a05fc062826508b6255405a837d03060dcc14c80b9027a18543fe87ff005104f602d840100122254053800b226211fc0fc40b983fa03640c440a780b6100444a8059016a00242928071010a01b403784f70172015405391310ada11fc0fc80b681730dcc1be82990302252c49d8951026e0a4a02dc05900b6002c02a837300e20df4036829905c602e4292806f09ee00240c08781027a3944149cbf705062e5209ec13d0be20a4c206842319810b8e292806f09ee06044b3896910e224fa05cc05b001600241f480b883f306140bf80c504ca44c422d80b501b2130a02dc89500b6022a06dd131001206140bf80c504ca116c2b68059016a04f41718c37194a03662c380d880b7225400489550e85016629d80db0006016c02c800903e246fc3828b2b0af22cbc2d080b50a522ccc74987a521e6124c24a90170c9e2c8a06dc05b01b614ec3a140598a7601640018b3b00b614a409d80dba442002a02dc059016a14a4200805b086e10f444a81f9198a036c62e849509c714a4327849281b7138c0c2818100d60a045d880db01e1138e038806d18ba0a045d841f989c600240bf818503f21692271c5a5080202d4294813b05c5130e64c8c4d05022e82171c17f030a031c22d80c504ca14a40c1852503020b8c01484c30af2036491580050b423a4c3d2881f0312450c76091e50925130e2948181193230a42d0857b0b8a207c3d281fd1d82450c626829509250b8e0c081bb1d6a450c13f82070af6036415ecc99036e3132103c5290a4a48ac61081b780d606da06cc03f0985033603587d880b70164001800903e2016c398844680b7000c0f88401085e2cac004847d016a05fc4aa80cb0056012c1328e41163d0166001805b088210d45958b2f087610040048589016a033459180590bba16c406c85cd048a2c7c01f8ec10e5a1d8c0858bc5216903662d880090bba000c2208435165607c420080b502fe061406c820704e6012c06240d983e216242e6824b04e63232066c00300b6110421a8b2b087607c420080090b1202d429482e301b2033410384930c622d3c2859224840f2c9c58f803f0b0e2d1c71b861a819b00242c480cd01b316d48f540cd8882000c21a8b2b001207c41718b1f080202d459380cd1bc21dac3738079099a2c5a066cb2716961a245a3405b801216243de800907d214a406c800d00ae016c06641fd993a03f45d04189800a03f45cb40cd800602d4004817f030a07c45a18b23237e42f459580590e7211f485580cd04ca09cc58f810b807e161c87740d9816a000c004800b237e036402088af00b103660048589128a172a05cc52900b701b424d4059965e2ccc5a18b2b1646100c5cc40038012000c02d840107d2002402c805b00063a5c8dc82a10c59029e4aa805480b70024001805900b602e405380b50bae002c02a805701061bc43af80d900ea314485e848f1999036605385290a4a0024001805900b60a8464c85d716da02e402a80b50016015c04186f321562f3c91586f123b61d7c1e5837d06e62e940858097199a0a7c85e828918a2036411d807710e63bf4600405b8a52124c05380090006016c0fe82e3185616d40dd80590b1202d42ee818919320f4c23f857109c618120c4ccbd020a179c0c441fd814e32f4082805b00b2002405a817f030a314402e8207038209cc0fe80cd0066116c4184207814e314402e8cbd020a016c02c8009016a30ac0c486f51931062601880830de641f40bf81850e5e062485a405b816a029c0058055197a016c02b801b003a0024001858916da00b404186f10ebe3ad403a8c51217a33342ee85b10c0a15c410382bc8217042c1f4405b88b6002c02b8055014e02d45b6802d00b5029e00180a7005a00bc3b691fd21962d542658f0520051db60048059014e00c4019876d0dea30a23b6c00900b215b60bf818503f309cc06240b9806200cc0bf8185054247f4614847d03f1029e02c8009014e255405c8d2685c708ec2a740b9814e00240018589016a17742b686050c0e116c23e847f04ca09cc171860f0c9e1db40828c5513be02e23b6c05f0e5e241a327c18503020a5403a80f085c7017c03d876d18520414171456d80b2029c004817f030a031c30180c48aa3007489344e38b62))) (q (ReplayFast.packedGroup 6 0x1bac41e4f0d8022006404446b38a620e5435984e29e1709e413b8f09809637ea781c04b00920bca0f3c1e70ead275e7058d8d01e6396a30fc61f13ad30a677e8c2901913c0617b804f05e93bf600b800d01913b16011801501893afe29b83a903393af632886bc929f0ea44a74eb987e204ac2694eb7878240c45fb4eb18442361a74bc51309d93a560778629092d3a4e2b3855f0cfd3a4638887269ca30f9c2694e478b22181a722c5bb0cfd39063f586c49c7f06f40dd829a9c6f115485b4df9a44e0ea429b8fec9be7165430346218c42189c2b841478966142c1f384d08283051c0a080289bc303bc3978d6900ee0a62595c6a71655375e024804b05f535a614f82990b724822695c6410db928ae515808a9a4f491c91781949a43198c7934d1d8966135c26a850b237d34663c684e8977712ec2954125824a2eea686c651228934263938d058e2205ca67dc2f30b320bda67cc65709f933d61da832292ab0b144aa4ceda1861fa4394861483cf1f843c041e583ce07948c54ce980e6053a672c34d00fa05da670c06d01113376026915899b340fc81d4c09858a3022668c34d02e933362dd867a8d671c843594cc98a46134a662c1011a8931862d88c60998341441e0464f8a6a193a65eceb102ed32d68a1800d2265309691780411849299e0a3814114cd080e90f86270052080c1514cb180da01c414c4bc98d46175c06785b7179132b6097872e9867074c6194ca98d9e1b3430e866c840b005c1024bb58cae04bc5da4c458b66311433d418d815a0632652c0bb014532861ca830c993308bc119821b1ec1325630892268ce719cc3934c8d872a41025d8c3a90a6e2ec49134b2792e62cec1188b269913064c13a4c85880e3682615c3a9185532066c3821d1b8d31ee162832098ef01fc2838174945701bc5154c3d814a30f21b4c3950a620da2639c15f1ac51ace3ef86b284e309c41c04c6d96fa06a2634cb2904622cf2632c06f029d31862d986d098bb19845314c5986ee09d262ac5b30cf5003e00780f098a310fc2e94c4d8a6a0ea43a1813f176131261d390c2988b15642e6416f872a05bc8204c4385ce0e02620c74b0e2d30f637584e2986f3e7477681611b8930ce0208274986301cc04f4c2b84b60a6483780d10c22304e609894e985300440aa4c25802e031a610c255049a01c48a04c1980860bea609d02f244d1b0632b86110d812f3e1dd8bce982345b48da4c0d817e09d2604c14b0649301609a830898030d440e58b91858a2e425fbc53721c12fd6006820497d345fc27b49578732255a5f2c11b16a92f861bb82f897b70e2435745f58cea1b422f9d1a7000515162fa85450be52f5e068819897a718948674bcf8c4a187c5ae4b5396a613da5e5c5b304a12f2682690d4978b055c5a385bb05352eee0e882f2976f1ad417d49af870e0c323f5c9af0fd51bd61b783770de92ed63c08bb1a05e06725d6c1bf16c12ea691390a1129d2dc63148b7084bf1aa412f8380964714dc591408d80da02325bec0eb16f92e962f486ac974314c43584b9b874a067a5cbc0ed23652e560c182c7208503a62988395172a063a071c0e901c526ae06b83a513552e56834903a972304a41794b8987ce49da5c2c39d0696223c30a4b8186ee0b9c13a4b7d81ca00a25bbc13902e52dd61bb82f481c7038c0144b718776424a5b2c129032a09cc17d4b61858e00a25aed04320ba0b242b8494987ce25242684b5b8a9e0be25aac63f05f119ce38881748cdb19cc3364b538a42124a5a3c29b168e0a7a4aec52912ba12125a3c0752411095e12b827a967f072c1274b2f87764242595c2c907012c8e06b819e963f15642aa867e926b24d417c4b1787aa124a533d04d225d297600f815494b718dc2b84a2b80da0b8a50ec25b0006412413a4a1787ce1202170c27705c20e024f4c3bd0da1277e094819493af18942b8466d8cda15c24e7c4b509a126c61cc9052935f1bb41e049ab8a6a067a4bfc39d033d25a625490e492cf030c13c4957866e0f024aac3b50701254609f8535033925262908480928b04a449fc0c3032924ee298925c926f072c499493586ee09ea06fc2c501bd24ce12d8276840f101c103413d8b5e04f205ac40d0169241e2d18948915f104c88442678716099a44ac2291d791c162d08e9282131064084428b80c60a2a2c2c44f0e0902e62c280b890e70abc8f7487180be3d7a0cdc535033507262c681c8907b0e347e6483180e6473a350c03f1c8105f60318df8821b05f408645db8d42176a3dec3910f791e0629b87808e870e8c3a144e3872a138a40cc06b1e151ffe037914c894f13cc25347fb843a46923d0c0690f410ba67d586850d1a1a2c7cc42bd8b2a0af2088c2e902211fd60298e3e8fb310e48ae47d380a643323e0c3a90e461f8429b8781033a195c09784f88f7b14bc94147b19dfe46fc13a4783824e06523c0c3a90d851db61ca85310e321f5c0c7902720751d4e0f991508e8714cc7a24731876e1b3224bc44f0956125a186c52f06191cbe1dc80ef03511c1692b84828deb0b1c2b646e796ee2dd429546bf82963afa334c4ab0a81193e86c819c8c2b14d409b819c8bcf0ecc6b445d7877a1b322d2c377039609da2b6c29b053e026480844e38a620642261c44f095612121f4c13503310da60c887210fbe1ac21b3c5090a81) (q (ReplayFast.packedGroup 6 0x31d42bc870518fa123c1408b9ea59316842d18c52a58f1aa435292c70b6e18aa963c68d196e335c2bc86970e0a340467892c58a7234d295fc6a90d4e06e41e9859b0ae216dc95f92c38d2e4b063458c92a57f4afc63f8c9309921a1464752bf8d264aee95d92bd8d1a340295dc4c90d1a34c295cc4c919a54ad695a8c79199e46b434986971936334c2648cc2a56b4ad464586931a524ae465784c90d2e33f295cc5790d2e1c1467e8ceb0a7234ba95ac5a1235a17142bb92b51732313a95acb9925694ade64385f118f94ad66258c6b0d2e132462d4baf98b61fec5d752b3998e329c2048b3ca56315e42bb8cb2a55b16bc108817d0f3a042a955c26b21dd4aa62cb9034a54f26342f78988a54b16c42dc824ea54701a427383fea54325844a982b112f53e661bb8f98979f1a945e74f09826a43841988d08812b161c04a470185da3c2209ec21302791b7e03787368a87010c8764037806e09a4450929d0e02150c39986dea53b05f445086ff0e754a6e17e90dca5334a646e2816b1ac54a660b681671d594a5e0b28d6ea52b0bf43af90dca52704144c0519f805a086c8cf528f82d23a7a944c05d0436020a892c5af22494a1e87983fea50b01c439b52838fd645da940c52109a1488e91183c8a4e7001480382d71f2949a69348a4286e30dc41e4526980fe254a8e8c6d70d7140d62849034926b072c49a47ada502181435487ac8deb32348e8819c8bfb0b2431086f48bef113c0c086a320fe033c2eb85fd0bee188c52d52678752430a817c383205d0636297818c840f017c10340b9807602e2930c37d000617a413c4e3f806200122b6ce3f0ad9497e29b925ea0eb01ac83a5257870e495a856c183215949768ff91d91b3210646df525ba452124a92bccc103213be677c82f2a4ab132c2405069a0d20daa923c39d0c29453603b914c9737035c5cd45d1a3b61742921c0f901ea03f469d5241802e0034062522b89aa134c329804d07e53cb679684f4a36746cc91581051a9148e60948f5aa45746cc7385201a3fe36649008dbe84c70a7413152298a421352911c36f05e9482e0dc920a93a719844e9521d9bae44ca90cc52709252d1e1bb82c5168d3d3606381d31e9a3c0a0acc4b702b125560c0895498d331a41178233190547fe8ff8fc508123f82909cdb11dc6056c754520b837a09da901d1ff1b3248062038da2a3ff10542108fb0a3fb17a400151f59b6203fc70f51f18b16163c17a4d3d820634f26c1cd390206363264ccc991b0608741188d7a9b0732646c182191b21476e0dc91da932702b44c94d238b2a348a445c555111547be02383f2a3cb3bfc8f251ed8ca60bd28f5c12b0111479626982f109a147862c684d0a3bb1d643eb8bdaa3b706ec12551d99fa63fd420a8db0932f02bc0558996a39f011404651cd8d4a0b1494251c78b1e483a8dcc07300ea31ea5b0d05d16c20e028d9c0f901fa36c27b9c28905063dca8d4c02d01fe1eda8d3c521093503ce72e8d8f01e6383252ec01714b943ae1d286149d2f3a5c3bc4ba18d761ae23a6c3950e321f5c2718ba1014a43aa12ccc05058209643a651a58a0a04dc6848614a34314bc41e519b89661f028a0c3a1228141ce2c49072a3330cf40ba51978b32195284fd09f0631462e73d8e7d0d2e397a007c06d001e022a8c4d16f19d1179600f82cb0bc930360e68c0ca3070c541ac509b8636426a8c0cd3b1c3e05a46f35173808244ca8b7c01f003203c252dd04d14b614aa8b1c48f0885426e08a863905a11e0e05f8782964701dc84d43a7874e2c8a8aec7230c2945460a5872ea29f0e243584efd9dfa48828a4c04521d94506393874f180944ee5fb87270e9e1984602425984b20e2c1b64c0585820cc46025137887a493a676c3a919d90b7e19882de976b02fc0ca4753876607cc1d485370ea62ed4191509186824242893cf4b24fa07f288ec48f24a9446613a85dd04af165430241c18382095a86cc3b721b218743685109877a1a940c0905d2211445e31490b4a2170cc41845109a0fe17e45e450f18a5611dc26b50eb8bd209f25bbc50516ed18d631a8654a0f341e441e42db8702070415f838d023e0b6c41e50d98ae219b431186d0a19b0124096432f865e3d2a7abc3ad1ead3ade1d48eb6a19707cc1d98c2aa16b07cc1d9906e9c830e7c72050b1a162040c0828d40a163388407f8dbca15b1a9c1678380a143007c00880c6a13b007c0634ba98e461f845d4509584b603bc2f3509387064102848d05320a941ee19f8cc11079419e0dc81bb0499412602080c6874704e41d15041873e40be1a083c0a04f1d5c3f090c2a04718c433d45f5876e17d2808c3ab06a60f22801c6290535082e1d981f306a6400c39487e90f02489c32b86110415400e1a983a90a6e253c0ce80d1025e179c1bb87529a0b341438d4fed896e12d416843a38746199c89d87429f9b164484a4fab83fe0a627ccc31705313d7e2c781dc965f18a45974f5784b63cec3f28725175105be08f816e9eab163c13e46eb8a621bac82a4f4f8a6220f27a3c4b31e8d3d2e1cc83c09e770e5429887190fae3cea5d4c3a917513d1e32b84f89e8b010c0964951874225427a0c5550ca93cfe3ea87789e77138c83386b09bc30ee46f04e5380a6394a16dc71b0e920b6a798c58b0ca93c9e05284889e430eb41e446eb8fba) (ReplayFast.packedGroup 6 0x23d6352833715c2198469a48d98d461a9436c843b835a054a121c37b06ea0c8c29182430876335c47a84f50d124ae221dc413081e10ec464c53d0a7e337a21dc05306fe0dec6818cf309961324150917105ee09e43e94243848614f43728cda860306e42c788cd1816019c0ef86a90d4e4b042b888d9193600cc903820f0d4e1a94180867909e645ea180cc5300ba0dd41bd832319ae47dc180873d119245f40b680831986041421d8cbe91b32a9c2048e4b17f20dec1ba8323041e1a9446c868f18e214f462d48d98602236432f88f097f3083c6378bf9173234b2725caa70812083c35386a50cf219ec26d84f305fa4674478c8f122492a9e10786a70d4a313c2d78aa7196e19e433d84db09e60bf412190dd23f62f02553cc4f041e47dc39e877321a2328c29e8cba919b2a9c605806703be2cf42c78b31119a4b0472548cd964a16bc035820f06fe0dd4352837b0b6616c41918b4d05362d148948301050a1cf446687731e2d392e5988b250d4e1a949688b4d1c961f341214e4b8b5e01ac10786a70d4a19e4725867aa5a32cc4592820f0602481c61a52cd8af24b2e21091e6a59305a45e652bd82da059c5ef52b7805a00bc5ac52a38d2e2ce293fc16b163146760b68c5aa2f705b466151498d1a335a605cc79181631d496081df1652083c5538c830b6616c4649917b0e7a1dcc86890b398fe14f464b4c8b8a724b1a605c1df04a6077c5948c790812312c1078c0b0b62322a605cc4b041e302c645cb991915302e1078bf98d521a94315827f036d2a9e0ef85bf04a52a3e23290f68f8b10542108c9a87c7132c5f1431d82c22cf2181ccf7082a2ce2033c37b06ea0c840ef820f0a46094c0f583e30b3a16c427e8067169a324c6378c1b19ae0c74680853d1a69019e033837506f60c843e2830311eb0dfc1ba829b0d4a314c667830111e90c0e1bf837505362a3c5fc830309ce2b52547c6a522520c0439e87732546305447ac285119b2a2c32f8a8e8f8b0dfc1ba829b06f60c846258bfb18f2322c18284e721651b9665d840916a10f8e0dc837b06ea0c840ef82530b1e07ac35486a7258215c4372852309fa0dec1ba83210f8a0f8c47a88cd169a335c2048cb6919b1a944668301060a2fea47acb2518a6102462747c586f60dd4190820f08021f1429e8c710a4613f43528d350602233646c865f11991f166258bfb18f21e8c64946e586f60dd4190820f0dca2ca45fd816318fd1b9629184fd0dca2fe46298c5b18de137418188cc8dcb090c29184fd0f8a1b9460d47c58d4a0bfc46c88cd0cbe2d340b18d0087c7148c27e837b06ea0c8435288c911ea240c3338c9318de0bfc60d424384862ce466184091945090e1218b2d0826326a121c405083e2cc20f5c6a70d4a31520efc239048607ac1f187c5154e077c1bd837506422fb6352852309ee19f20efc04506f6302c2cd84c909960bdc0ef8bed18f245246014bed9816132c264840106fe10345f692b718fa17a41fb4bed8d262fb40ae8c16a2f7312c64592cf2179302e605840717fe31d43498cb302ba458e2668bd4981731e4601815d17b21a4c2668cd2954f1f141f181eb0802090c11c8c0b154e458c8bd868d18f145ee203868d18e9458e66b8407196d2a9e29184fd008a0dec2cd83f30992132c17b81df127e2a9c6498c1b02ba2fba553c37b05ee0dd4190868d18962fec63c8bd1060a139c553811f137145260ae8bd89817302c9618cc2a1670a145454f11992e1a3469a47c5808a1f140f54c0b8822279695e8c7e8f8b100487643f78f8609e21f1c1eb07c610048a443e3848e08e462f82431906303c17f837506fe083c02281eb0802331c1bd8321041a494c14c8bb3050606a44f2873d0ee616bc035927e83d7091c0f58cc703d6091c3e282391d82317a0f5c7c521e61d7c121820f03d60fdc1f146e59816470c60143f787ee405c60143f78b463c4480b8c7887c708e40f587c521e62fe49648c5300d20fea0f5c2392592083c3e2875f03d60f8c3fd81ed03de09fc1fb90f3041e1d7c85e81ef05fa07b413f87fb0a4e1a9c35285230dca1a0c2db87d121651b9626d83fd0fa22e9a1fbc2fd04860fdc3e88b9e87ef083c3e2875f22521f445df43e383d608e43e290f307f6314a0f5d2cb0002083c11c82430f8a46743d3907d0ebe0fdc03592d107c607ac1428ccf0b6e4b0464d848f050e4b3422d92910dca332c5b7827322f507ae10781eb05fa1f421f1c37f06ea0a6c2db92c107c6326a1fbc2392596091c3e290f306fe0dd41fb829b00de011404585b72582314c0328b9d0d4e1a948b187cd89e619e21fbcc5300ca2e741fb87cca59708e412187c521e61d7c96592d118a601945ce52d18ff601ac5d352cba59e083c965827f25a201ac0f5830119ad4b461bd83750646314c0d1815307ef136c1fb52cb86f60dd496552cf98f201ac62552cd98ae01ac65f52cb86461f42963c68d0d1631fa3e2c7a5048608e4123820f233a320c62f8cc70f8a091c11c820f04861e948ce8c5f198e06dc1238d13198e08e462f820f0d4e1a941428d0b186a0bf483252c18d521a9c0dc83d30b3615c295dc6930d2e4aea95fcc9325821a1463f84c9191d4ad63f186931a3d46761bf8375256a4afc96492c704fe0a648ce8c53189e15e4382848f18ad46760db919d19354b1e9638c791896)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47da562c00723aa33224d6c0070a4626b47d285d2935b001c8ea8f331991241e35486a30c09232629c8cda913716c42e7460d800e149c241854f09010c0e1818401000e174a181c89b0c1a4acc59e8cc70826103c181830119c51f163e28b31080e2cb244dc60d113623245988411080e2ce41808b2c9193183444d8421082a10a464d83011985226e8818b35082a32fa306c401000e024a180c0070c1a1fd20ebc00706fe075c0ee859504f108ee346868518ea07bc6594237994614e465d41df8d0a2d22003c00704760c040ef823718f205b40b38cc3099a2f62445cc8318ea475c5e847d399061ede647869118fd1a060199290847708ec1808007046e31e43498cd284770c04003823b198d077e18081df16610c0600382370476077c1808b3d16524a8c18081df0a7a2d42180c007046e08ec0ef837b0d020c04209840f256633dc67184c909960bdc3e94301800e08ec34082371906017c3db888b0eea1be4180802f17c6132c121488b8f6e4b042ce91bc8f6f001c11d868100be329c01987b70603001c11d823719060c04082816d19c6205e29d8cf68f6f017c37890f30f6e47cc68947b780be10bc26d918e8d03001c34092c10b764aec0038681258216ec11b92be8d03105402f8007046e083c3db881718ea323c2bc8207111607440e586810e0a232464b468180661e9c3d5907d22fa0a1c041845b01fe03e45b38681173d205e3db8007102e081c44d8cff02c2305c3468d3111eb13cc217489b800e222c178820702ce05845ef8bc7094e1a345f7488b8d4e1a8c8cb48178f6e32cc0b6816722c6328a341c6a70d4a16ec18f86828f6f001c11b87b70d2631d23dbc007046e081c140442f8d4e1a9403342818d2642ca033c5bb0cf1001e0ef820f0502001c5928067189e314c1038c5b0f6e1e9c83e842e8f6f15e43828c570a7231c2217c0070502077c5928067259a313a033c00718a6014c0ef8007164a019c1408245041e017c015842f0896315c0828816885f001c10780670502077c592802b18b610bc0178bcd099e1a44635442f800e083c033828103be2c940158c5b085e03fc07c8b63173a11ec8c392c8885f001c10780670502077c592802b18b64b0412286a70d461edc63184790d22222c6358b3f232d00ae2cd802b18ae10bc3e1874116c646a4631402b83de31ac2bb841500be1c1408287ab22fa020c01784cb1799001e01587a50ebe077c03380070502083c0f78b490d0a2d3444d82fd062a45a458e489b8d4e1a948328b311e2a2d12015c1df00ce001c14085a3041e07bc5a485770d22171459c8b51220614e459a40078502001c015841500ba4652015c28100ce00ac35386a3158a1c1e6698691198500ae003875f0f4a1ce414085a300ce0cb410784ff03de226c02992c1005623343e989ad0e0e0d441758195199623d42db8cd30d0a335a47ac5a3036a0dfc1ba86a30d4a0a6c66782850bb222d455189b515422a343cf86610c821b1a466ccbf084e171244dc06703de001c39c907d05024ac49658c9a800f0a0410780070802109c2148421082a330c44d81d1193632fc77f805d135a1c1c3fd90bd199e44745d3489b997e326c3e9c7d30c1b014c1bf88f4805715dc669400780ce1a9c3518ac5050200ac003860d00561e947608c9a8c1b0a0401580070f4e41f495891e6800f4ac4107800683df1a9c3518ac48057017414085a300ce083c85e802b0c1a33ac08281ef05da0bac6948beb0aee00bc1f0c5c507c24a220f7c05d217a1fec5dc85a303de0bf4352889b1a5a333c565919f17060af468d89070f4a43cc8928139182a01cc4664acb8de243cc90b91249137017485e86a70d461a1444d48cd80ba0af404c8d1b2172241c08787ab17d645f401780828c1b00ac14087fb2582083c2d1805d03de019c35386a30b6e2b2c91a919f119a2b8448386850c1a2e4c15e9197170d2e4e35386a3232e347a306c59b0d521a8c17681cb1a3e2e1c23f860c95c30a04033805d220e2b2a466c05d233e0bf45df8cf117160414041802f17de0bac15e8061120e1e94879912509b604e44668c1a95974b042db86a70d46335c3428cd3158b0bb48cb402b841e017485e82810ff600ac3d28ac51596123c5d34acb85020174883802a958b3b04667402b841e017485e92c10b36014c1408067048a077c35486a70d46241c01585b71a3626b423c8cfd0c1a1a4459f889ba32e34a2015c9070ff6166c35486a3113600ac030489b8d0a4b042de848f177a133c2648b9302d22eba140cac500ce09140ef8b3d18be017410786a70d4a0a04671810515962b846858cc7186a226c17e8033005a00bc8328ca716f62f8c6898099060a3c8c6074ae1a17a4a2c39d4acb80ce09141078c5f158a0a0446cc52709290a066638b99050223646854ac580ce09140ef92b30802019c12281df167a317c02e820f0b364b0477f859d08b6331c209840f19ee338c26587c30e822dec95b8d0704da03fc94e8bb30a8e123c68548f58e0e26b413c48d9891e2eca466c073021e39fa1f1c6a70d4a19e433d84db05fa23c2033c06703be094a180ccc703be083c04192b30826059c1f18cf6848705b467b4067919a302c03381df06ea0dec29183010b66171c2d883230486236427a853d07922b1246cc3750d4a23641e488f515a22b2c553c65f1a69) (ReplayFast.packedGroup 6 0x338c0eb8cef046608c410e8b3518fa315c8d1910483af08cc1188b3521a631f2084c20d24320194106858f0002001c35486a7037216c42b880150d521a9c2d885510a4e12542a58c570436022459a406582120004106860d000e1aa429386a70d4a06e40eb80650b1e16c42a88571002a261c483862b092a152c077823b18c6086c0448b4084770dd4352845f122630ac42f40658212001c032845f08c208ec683854f16f50196106860d0606001c46c8aef00ca111a11dc1d7041a149c24a8001000e152c11d823300ca2c9211dc21d0001042608481d7841a4862084c1d7000e0424653858f0d4e1aa42d8854b189e1544000821b1bee2cb20ebc20d11b104260008007046208cc10e8c75165a313c0388f3d047501960368df6800308343068303000e000412b8bd523aa042465385a12562075c5b585c50f4a43cc0329187174501960328d7283af029408480070002095c5ea91d5009e075c1758c7519661a4c6534257841a000430686a90d460d6c12b8caa86b70c0c0038a430002042465385a106060834221844706b615541ef8cb70cca0f8c62746658236468c47a888b02ba2ffa1efc0010212329c2ba85a1060608342e287a50c1a001c29386a30d4a0f7c90c8c4f0b33152c24a435b82120004653835b047708ec65b43dfa1e61d7c1e681b521ba449433286670dba29642f58a4c86b700040848ca70aea083464f86a90d4e06e41ad85710b7616dc62780b5195d0d6e00388808213000400386a90d4e06e42c78109196e16cc4408570846f16c490c4109800e0c0c000858f0d4a295c8f486610cbe23c46274001841a1834003810906b608dc2c781090afe000401e811b041a0c0c00383df199248140f7876318fa43cc0b38b35008a1104194920f180e1e8467843df82362f1a11bc109041a1834003823719c60d6e22f8a4a846f1684000830323ad0426000811b1992000408d820d0c1a0c0c29184d70212001c18182370a16290a11bc1ef0b32001c35485270d4e0dd4352837b046e195c1ad887f14a6198451983232236124a1adc6570d521a9c1ba86a506f6197c331888714720c8c140d11b243108de2cc86a90d4618143528d0724da0182084c5a123ad0006106860d0606001c3528523046e47542688281000200e42308a3f10fa29341ef850b0ec629243af865f0ed61c141ad85a102111c1635486a70d4606e42c785710b661814030435b8d4a344c217867d2536317a000c281000e08dc8ea852309a2083430683030eca001c8ea835b0ea20c0c40b8bbf0b2a341c38287a70f4a41f48798000902f001c8ea881706b626b42a78b670d262dea4d6cc870d26341a40bc0071a3e153c5c347518af2160c687435b800e47543b5881706b61d442a785831a3d205e782858f0606001c1ba86a506f6148c2208f1d148e1cdc90784fd00da0c9452081a9146227e43338c1a8ea30c0c003835b0a9e2d0402f803323ce04143a8476b8606001c3b2c45f0ec90a06003823723aa148c268804f041a1834181837b19de160c1408ce31e0a3d7c547914519ce1d942328b73135a2cd402f803323ce1dac37c808301f248745d547658a1e28fa140c007046e4754106852309a2183427f828119ce168400391d519de160c02783030b8a1e9c83e91e70eca205c59a4281800e47546778595177e0a02547c58f120d26b6253800723aa013c18189ad22ca338a4d6cc7d19ce33bc2c185a1256a1e9c83e8765102f2dcc044801707f11d9601c8a8e894f1aa4351825687bb2e6468d435b8b1e1aa4351860516fd08de1068bdd07ba183418180070a46135c664835b03de2f8c11b8bd087bb001c22f846117ce153c5ac435b8d4a28fc526850b149249b432f8bee846f168411b810916b108de2bc8303000e153c5f3845f07ba1f8a106c20d046e13fc5624237841a13fc59f420d86b6083411b84a70d2631fa253c539046e08341ad8693192d0c760038e42846f2e744d68d1319ee0d6c00386a706ea1a941bd82370aaa19e433d84f3181e0c8418e8bb916790c760b08c82846f2e744d68d1306b6320c67b820d000e1aa43538237009e129c2dd88f50aa2303c5cf831c894f320c181800718be129c7218b3c894f087c1f185b71a1603345d98161181e13cc0878830846f18fc5e3420d902e08342bc8236800348140008d72841b2ef41ad8303000e1d948ea84a70a7232ec64b8bf3007a48143b1875f02ce2d445d78c1f041a2ee463844a7800e47542d0835b173a0c0c58c8c9318ea2f4401e92050ec643cc58e84a7085e2fec26d806907f92c762d08303000e0dd4352837b259e312c1fe822309b62ca433e8baf06412c66003823504422c647218b249633001c8ea8bdf169a2c64253815d16392f7e0038bb88ecb14e4699435b8eca2e74962835b0ec90c4e35386a50b760c4c33d435b8a7207bc29184d7135a0c0c0038bbf05d615541ad83131c862f7c59e8c5f04360f8a5efcb5118e2088c1f14765973a0c0c00386a70d4a148c6518d0103de33fc3b28bdf177e155433c91350cf51d9635385230d4a40f43b28c5a978f148c26b4baf808a10f41944b9d902e14fc6818baf17392efe0278f28977b2b1467f4bb9808a10f49374817935a205a5d7c1ef0cae322c7884b9d935a2e725cfc43d011d2e7629c8b939a2e1a163428d32967f148c2684ae1843e)) (q (ReplayFast.packedGroup 6 0x7be47c850f03dd08de160910a846302b4763402b846214fc015423187a6327c64e904c845f14f47e14219873e0f020f7c3d307ae07bc269820d8c7e046c07441ef87a60f5c268413b8d4a413201cc5e9005f02941b4402b87a632e465d904c800f17742f0829e800300bc015803919be000496080071ca607bc63e82ed19de1a44343813a83df1a3c34b813b99e216cc6714039841a07bc09d80070072475401792bd24fd07be09d80070002394c01c82ed23aa2f440f7820d800e0004219809283df05a459441df992e1a5c68b413b800e00043fa81df000e00e48ea802f0002394c1768c7f02763bfa0efc37f08f611e413c413b88664af459c4039800e000401780390b362efc29184d4807300bc000813b08621f4c000813b086210cc01781d7005e00e20ebc693046233fa09dc0070002166c3fa837f0e820fda01cccf702da2cf2017c53d005633cc18080008057000400380530a4e12740158039086e00ba01cc001258200e424e85b72431042696392c31a0101861ca9053116d00e601c8061258600e44f28061805600042cd80070a46042201cc02b0002001c2cd8523007210dc0308109a1a608ea030c02b000200e421c843719ee331c24e92c10b360f4c18186a90d4e320c030828118bd018610c91c31732344c2db8d0a80731274000802b000e014c293802f8276023a015c1ef0002166c003802b00c22efc0eb810900024b042ce8303000e332c6638bd90a9e16c42da802f16de333c01c8c528213075c00380010b3601845df8e5305da00ac0f7849d258216743fa826507a60c0c35486a71996334c5ec854f0aee00bc5b78105046604244668c530f52446c3a28ccf05764abc0ad827f174e300c188922c83af00ac598406180562cc40158001258201842da85bb198e452463c4061820a00ac00380010fea09949608061198e31e462985b1045e01742a38cce80c300ac0f780012582167418180071996153c5b78c7918a600b40eb868d050a335c2db8cce80571274354800107a61a9c2cd828106060004960802b046e04140f7859d000e01842d885b71a0e317c2a7821b041a44aa030c10500be0004960859d0606077c62f8061045e0fec62587711e0a1e145e684a302d2116c62d84351dfd077e08281ef00024b04003830304362e6468d8d0b0a9e16cc0ef8d2d005a41d211bc49d046e2cf2015c3030056095c5928b45043a2e6212bc5bf00024b042de81ef000e0c0c352805f0466018412b8105010600b40ef854f07b9095e37892951595077e5cc8b8280c307bc0038c6318ce153c37d8b62805716fc0f780012582001c2db81df046601846318c6f0a9e041410688af18b600ac3468c4a80c3000496085b703de018402f8303020a095c94440618b7e00042cd8007005e08342a7806117ce1a345df8c8684af0c0c91a420d8002166c003802d256e2efc10641df80024b042db80071ca62d343468b2905da077a0f7c49d00024b042ce83030a4e07bc12b8287167a15d459884930b722c9410e8dfe850f1274000800700a6149c670849484af000424e8237258108365bd8b8b0d1a2d9a0f7c1ef00f617a424e80012582095c2d8820c84af112c000859b0606001c29385231dfe290c2428c690e0208ee5df84d483df04140f780070466254a0f7c00700024b0410685b70b7208ec21a81ef06061a946638c5f1a26086c52b8a4f0cce30d211dc3032525083624e921883df17a424e80010a4e07bc92a84c9206907be2858efe8213088c2d1810507c100e614281d68003042403d8039093a18340008303000e326c1068cc7088e07bc665854f16de11841198a3e83df000464d820d198e15e401c849d021201ec22383cb0c1a0c0c00385270d46117c3408af111d628fc3b18235044631e462981ef0b32334c66785d90b3e34aa106c1090002326c01980390606001c2c7820d199615fc22f90f70ece1ed411d8265243643e4667423b8002326c01c820d1996117c0848033060615fc87b87630ebe163c1e580070d521a9c0dc8d65130e00542b885b30b6a095c66b8c5319a62b841768c78841b00e424e860d094d04260008007166201140448039093a149c09d408d8e6e135a01cc0010212083401c8cc7000e163c598843f113602346674039841a042401c80010606001c64d8cc7079615fc2c7823b1e0a07bc5ec8cd324621d8c2e682578b3a16c42d985b5199e335c62985d90c5e06d436e423b800231e44648cc3047616cc3478cd68477000463c858f000e1aa435381b90ae208bc440420d821208ec000820d166231e418e869719850836000820d166108ee084800119b608ec63c816d0a72330a11dc00103de14e438342318d221a5c647408d808a18440038527011a126a106c0070a46434c72184d08073000464d8ccb000e08c45988d2304ca153c5b78039041a331c18184a708b60a1c3b386ff11422e9c25791ce8463001c2a78b6f00720834663859506061a9c11980ff046246b466784a70476116c6298287222a4a2211dca69095221ea118c579000e153c5b7803906064722106c0070a9e2dbc2ca83030d521a8c483845b1be609941068b310462314c25490a8846303fc10d805d25121bcc37886fd0ebe228485e8ba7091e333a106c00718a1075e10d80ff00ba37f2084c001197d019603880888003019410680010212) (q (ReplayFast.packedGroup 6 0x43cc8be87991782020c132826b09b604146928a5d185211f4679408f9a6a0a5c046808f0786336c638806f052e0004623813d045632ec9108b8f1e26372a09eccdb080e04f465d408f9a6a336c0008c4706fe0dd41bd8523183e13f4273808f18e20cac3d18305080e103465d8cf30be209dc692826b14d5023e66d808d047a01c4520808f080e011c65d4297800208a4623403b8dfa0004623803b0d4e1a8c0e380b905a6454c699422b89921a120f8d17909ad077e9268b50827b011c876408d811a325c09e81eb1a6a1a243478d33052e340a09ecc9700021a9c35186a506f6345c0ef86931e22340c69986830cf5023666d801503e206ec0468c970002311c354837f0d4e0dec09e8d170b6a15c42c5858d0b1247c469986e51a4a09dc16b826b14c104f664b808d16a204f40f8831f1e2107c617e8c970002311c0468b51045600c41ba86a506f631c4191832119b6437439c90ab0c3605b46998d0305aa13cc0e3926d0af6345a09ec161183d023664b8001188e0dfc1ba837b0a460894046806d00e201bc5e1829918e2336c60f832105060bfc3808d3509fa139c545408d827a1bfc3838523052e1cdc0f8824101191cde35383750d4a0dec19183210b661f3214bc0010d4e1a8c1bd82968e0f1bfc09e80010d4e1a8c1bd8707052f0a5c798470783d634d464b86891a651bfe64b813d05aa1bfa341c555052e455a16ac001188e0b5c16a86831a651bfe68b813d19b60004623857b192e089437f84c9197600fc20387608dff345c64b86931a651a0e2668bf2827b04f463886a70d4a148c341903d09e91a0e68186ff192e1a0c38346ff9a06325c0b28c1e894b00540dd86a90d4e10442028d17197616d42c68570827b340c0008c47192e089437f8c1f19b6129409e873921561c12383c68f1a691bfe64b8d030dfe1cf43b9873921560004623822519b6405c382c001188e102c208840519e6345c65d91710be22e3c0e28d248e03000435386a51442315461046ff8002311c1128cdb0b5e437440c817d05fa09fc3e88bc28dfb132c5f946fb8b6e0f8a113c20f0002311c113821116a24a1463846f3867e008a378c4b30a12134223bc19509a61354026859708ee0fca373d15b24c51b7600a827904ee0264851468d802a0ecc12d82c5208a2e540c292611e0600a48dc8faa8d030d141a58a268ccb005406d800a88c700448b5445f8cca118c70f845f1c25118e23184651f7119967fb8e2508c23f1a317c38712ad183660f84e71a6908661c382188b470eac2d145c5869e42fa2dec3ad20dd168e1a78f528b3f0ea430a4569a21e089411482111ec1158e20684271b29005600a85bd162d156e1bf800104e9129e05683d5873e0f4e1a59256852f133417942959f863f7c2048dbc8277367c6d784071b8d0076760872d07b9005614a80150a7604ec00e4295852a17142de85690ab60f541e9859f0902129c30342958ac615a431585bd0b462194494860d052e0a54615460d87aa12522e2c5bd002a183428788f91216207c24f853d0b8918362ad85630a1e172a2e2c3d31f863f7c2038ffe8b7b14ec00a45b98f8a4aca2d2c00106fe09da2d1c3d501de12522cfc3d507a63b14241459d82ce3a2a011d2472062226200ec01d07aa008c87f84928b3710546cb459986a240da09dc1810275160608f81728aff05dc388875b078115e692381371a1115de81f88988a9f0e7c2a74575869e39322a8c3891709153e1c190272081151e330833b03c63d8a253c6a302fe4132251c5a5206d11ee828818e88f30b141a782f6886f0e244ab42eb858a0d3c1d5832085771414775402b848e077200ac2bb095a150415d84ad162e0f5424a85690ac600ac31580ef002a1a8c36b904d03df05fc0d84015857612b458b83d5092a158c2b4802b0c5603bc30880d1002a0bac2ad83e10b9a1b6421b81ef10a237e4415443790d624bc105879511a50f860d786d885770aec00a43d7870a2e12103c6d30a8100ae01586a50daa1fe4826402b82fe04ea00ac3d3002a009e2568442802b0bac01588dd035e210400a85410dae10da00ac20705d600ac46e81af108206b442e8015209a04ec351890311fa253c1ca85310e4a1c641f040158a7e005400e82eb0056237404581af004e0f5c43d402786e6009c1e443d7901e01f45a7420785d600ac46e81af1082005400e808b101e0f541e983d70046034424a84ab11de031c05686e708f241345878b6d16d2081c5bc447987a62c445b78b6b040e2dea015c2eb003a005423c849d0a7e11ec826802b19b6340c68b808b040e2d4223dc53f002a008c0bf8841101e12ac47780c7015a2e3223cc2eb07aa2c5c24a861101a211e40bf81ab02762174481839d182511e617583d5092a203c1df81b103461cbc15788ac87c3063c08d83e0886f07bc47e4027804e00541aa812d07c10fde1d6910087c30f4c1eb84d287bf160495543dd84d6042a180c26b25590bae00a8401003a022c1e9830105d60d6e8ff84130852107c7d9431d880a10446cd4095807e0252180c55b0ac6100418083d32406172c6df43018ab6158c200831d080a1074180431d8ab6158c20083d31b32365420885cb1b350c0e20e8da48603172c6d242ed88423212175c4010577158c2ad85ca850f105c2028da085030b1489f4257a0d21ef211dc2311941) (ReplayFast.packedGroup 6 0x2d7211ec0150cd908b600a856c81b7005406d422b802a29a2114c01524f1089e00a9096844b00548644221802a44ba10ec0152235085e00a86ba83db005423641d7802a4352034c0150ae100a600a8028807709148e3402b808a00aa018c049210d007600e853d006201a401d86a70d4a148c81e810881bb03f406e403180d200c40eb81ed1672104459841ed8852105466141d780d216fc01d80010062094435281ed148e1a8c522801d258e075c31f86d9035e06b44d089d5207641843c041d783ae1eda0f6c001042e07b46134217800208b41108c22806301a401d837506f600c41908bed021100c600085bf049a148c36f803109a507c68aa84d283db08b410b8c4a83932afc53285ef157501a6034801d039214f435186a7007607c4798852323c2005400086a90d4e07b20f8c01500021aa4353837b23e207b60f685710b6a092c2e941ed8aca17420f5c5890c09077e19a8eb6839301a400e853d039201b40458043008e33220e4c37f000200740e48275003a1aa429386a70d46148c0ef8f3109a216343ec86070a7e12120efc03b0a4e0dec8f88e49093507262938041011601b4199406980760074641806917c605ac29e8cf680d301a400081c9049a01c492741c9812601a60008c3b190608941bd825503be0bd468782d7145216e40008c3b00d2286413582690391077e0008255167a30ec641822503d6338c08281df129907ae59e8c830a72090a0efc425083633dc2648ca683932dec8df8d06838f022c0e1c043032906ce0008229043a308a09ec2290422317a05ac85310b20a9442b408f80022c841358b40811b109c949405b8002023402d8c3e811b09ac1348b7e80d300041bf8275237e169202dc26d16bd00ee00e86a30d4a0f1c36c401d8076345c02d801d044e083c0008c470a46084463885b503e1016e00e820f0076345c0008c4700d207242da805a80d3005466d803b1a2e0074107858d241e34d41138bf30002311c35486a70a46340c27a84dd00d223cc2b885b518e208545a880470652057c60f40699a06007466d8001188e129402dc21118e100c60238328803b007401d8d1719b60234018805b1a06104c0ef405b811a336c01d8d17003a016c0008c4706fe1a94034824916a2103c6799171171e09d407f826912c901a601d8d17011a336c00e805b0b1a1a94291920f1a6a06cc60f84fd09ce294a02dccbb0dca100c202824919e63ccc6814031803a00ec68b8cdb011a148c02d80690b660c4c0f580b518e20c542d784f70062071a034c05b003a00ec68b8cdb011a148c69a85ab00d2023c27a84fd18e200c409e81b3a4a22d442078f3319e500c666d806b003a00ec68b808d0002311c1248b510dca00c4207858d099633cc3e18bf3171e09a40d992870e5906ce0008c470d4e1a8c05c81c31a660b4c32a40699a6a016c00e803b1a2e336c0468069183e06cc68181ed04922d44372815b0df907b60468cdb0076345c00e805b1a6a01a40d98d0306ea0dec3308a33065616d40e3c1c9027906ce60f8d3506ea0dec20984a516a231c41958249060a28ca034c01d0076345c66d808d1e3e31c433090dd0e7242ac0348d0308261c145a84069803a00ec68b8cdb011a01a409ed1670dc901a6000813d188d016e00e803b1a2e336c0468001188e136c02d8c71016a34d426e866700d2340c86e82490e721b94855813d8992132c69980b917e502d635386a50b6619e2034c03b0ba6345a02dc4db1e3e10bc306401d8076345c04686a500b6136c00e8c71047e10bc5538a46803b005466d803b1a2e016c35486a70d4a01a469785b1003a15c447f84db0d4e1a9433c8aa6803b0004623858d0b1232ec00e8d2480d32e6466d405b8076345c66d808d15ea016c69785a700d21dd439f808f1e2a31c2047c523016901a689283fd18e201a478f8c1e80b7005457a803b1a2e336c0468001188e1aa435385230b62023c43c85710ae6163465d805b0ede449463880b59e3e0c4c27e408f8b621aa4352823f18e216bc03591250eea1cfc0f6827f0c5500ee01d8d03016a02341898c7119b6023c697803b1a0610440008c470af61efa047ccdb0076340c35386a50a46023c638903d007602d4681408f811e02d63458d34811f0004623821708221bea01dccdb0002311c2bd808d0d4e1a9414b808f062631c405a8b51027a101c2068cbb19e617c40d9906505fa437439c90ab007506ce0008c471a4a09ac1bf827718e20dd4697829b050a297a09ec08d011e0c4c63882970002311c2bd8cdb07c616dc3df8d2e816b0234047831318e20a5c66d8001188e15ec20a83e30b6e34bc05a853b19e5023e14b8cdb0b4200046238d35011e2d4420a813d183e1e843b987ab1e0d04f666d808f16a210540008c47006234d414b85a10af616fc1e681b30d461a9409e8c711726071c17e822b21ba23c469287390e7e197c32c90ab0aa62bfc2f68798838f336c20a8001188e00c42d0857b0d4a08f416a8663038e2f0487a90ee85ab23c432f8ad0838f09942df8b93082a000462380310b4215ec1e681b30d46198c32d8bc10ede42ac3cf81c70bda0b4c7e68d24847b1a8c3528aff0cc22b3a115c001188e1aa43518e4704ca13243508cba827b336c0468311082a16840008c471e0e10540008c4700be22545c780310b421e9c3d287ab2156)))) (q (q (ReplayFast.packedGroup 6 0x4241aa82f505e6181c31f811b025217cc02d88a301d220ba084c1090aca15742e641098b421a8c09e81b30c320d3c0844619910606fc0dc82f505e618fc08d84cd825203a441641b386aa419a084c6a5110a15942b781bf037219ec43b86610366344c17a82f3099a04220d9c8770ade1a942b2867b110a19841e38d34827b06ec0dc81b3027a30ea21ec433087a13622f9c013004203122d0c1bd037e0e04009801b004205fc062800a8ad306f40df920b23fa0e022afc8bf0c8a2482294c603241514960dd801b004a06fc0a88cf502a9129615a889c87c7004c01283c3835e04b21d1c7190fae12921bac18703610bee0cb81b085e30e741cf886c85cf208410c82b98eb21c644d784ab12190a7e29991770e9a1f92147c0e9106d09ce2578540849b0e3483d424382fe1a8c82e422d8cea055a115c6710d9508760f990be81b74a9c4b0400784fe0efc132800724c208741d68b9504b60de4781822d07920b9c17b82f303960a3c06d8cb103721a348a3824d164e33ec1398629228e18440bf8525030208ac1218a390cc6294a139c5250a7a13d2121d1470302090c4e9424d964e000c5a58d1119aa324420a85a10fc6444c15c42438c2214945d88f57025e13f41268897048628da126ca510487192418f422b935226444cf8bb1189a04bc27e89a481cf039c6b58ecd02ce3a22073c0e71ab6058474d40e782ba056c6c640bd853e08ac14c400781ce0b9c1d683c9000e02f41398bb6817b3af4003c0e7075a0874821905d04b6001c13b81d500960f8a003c0e7075a096c595821d20ba0b9c5ca83c904e60bec2c88007018602f4060847f08fa17ec1ba822d048632c4115824d0b624a9422383f70ad2038c382853d050d001e17380e704e60bec2c8863f0bd202941d6821d20860afc822825b172a0f24302855f0bba001c5a3822d01a202fc619804d061618640d6853d0daa49dc26982f10d660e8c1e189bd19da26e21e1cc5d13920cf488843a3933226744ca833d07450bc62588a1305e22b5c6768adc85e3317458585050cc6436a073c21d208a0eb4821825b209e09d40e982f10786039c6b442f184b609d41d6821d20b61654595905d063e44f403a85bc85cf096c10e83ad05ce2e04930838085cf08741d68b9504b60124116870104ee07540e590f9075a0f2429f825b0e0209dc1d6821d05ce0e0406d87070a5212042658cb103960bc42f9920b0d1a064c1e4844b0daa1cdc3168b33166e108c59d4737875a096c65881810e0a32644b98077163640ac83b4707875a096c3808277043a0b9c1c0818503263d32382c70713a91c06024821d075a2e5412d822d0bd217740018b2b0e0a11fc2c991870e011c161d683c90a7e08742f48003208a0eb40c9825b0e0a1554300918705321cf439b428786b649741438741863a365239ec7050b121cf41d6830b04b618048c3829903ea0124221808a8e7b0eb429e83c88e6f1bfc9044707948e29147ab89a08e0b0eb410e85e90006410c82e804907c508761bd800105e60eb41bf870504ea064c78182f50b4a164408d863f0792007435486a70d461a9426684cf024608b410e81ad0a7e1c1c38f80e910ce30ac495471f905230ac426470780d216c4221470586f60004179811b05ea18fc354837f0a4e1a9c35186a5075a0f240d781ad0a7e391c383812b099e048c240870500b626cc0748a8712c6278c53f8ba90e2e0632383c37b000247b2382c031045a1c0610e82988dff005c00680c68dfb341464646fb911e0672376c3e72116143c29084d28dcb14bc05692568d0b180c4b346838ca22d9475e462192ea06bc56488cf0d062b6431086d30bda0eec1578a8c8c4306ac4fe868515b61b9456a8153026e1882372c68315b21b94554856d825215b44ef46e5835e2b241c181ab13fa1a1425986dfa0821f043ab46838dbe2aa44ba81af15921a0c15a8a6c8dbf06bc5648389035627f41ce868502fe0d2c1e08b850eae1d6456a84b302521f5c81a87c10c7e2b6c5ed86a5031214b456946c597d21264097861117611a160d78ac90d8a2b643428383155214f43cb46c5835e2b241c48685835e2b242848ad50696008c34246bb8ce219ac03446b1873e0d2c350d0c30e3e0862341c6a10a5a2b4c49f80c303561a0c26790a48d430d041c487790fbe1bb444c83c1208227f41cd8adb16e22a32341d05715b20e241df89fd073a06c41a58b8501862b5434184c28d27096c05d80e7243d1a2e36a83b10d9911ee1c3847b04311a2626a8bfd09a11a160d589fc8d070e241e087590fae17a403086b1137614b40bf8ad30de212cc1f3801d052519fe1cf866d8706424232cc4ad0a81188656d84db0cfa141432f8eea8c3f1c643eb8c8d208e1aba306c4ad040d17f636986b88bdb1b340eb86ce8ba3188c30e80688b7345fc27a457b843642f22b8c099009200522b6c6511a3a3af20ebc5b720fe17740eb45538a6e0ff229cc7170faa1292236c53124ae11b403044a589c622dc236c0a50bd2130a1fec3a90e461f844a786c501a2184424b41138cfe473433c4015802a044a1f1c0150bf90f0e00a8bac86eb00545b04333802a2e820a0c01502810ca600a90d8863f00543104313802a187a101c01504050b5600a8c6c852f0054654426d802a2e5a128c01516f9038e00a80e2849b00545e74243802a) (q (ReplayFast.packedGroup 6 0xa6009802883b709c40ed42598a921ae2009c25904ca004a2e2c5090cd116860978cf88af70eec367456f8772016a0e7c1cf126515ae16592328ad312d48e045658a763f7a188c58b0b121ada187c011001a055208cc311061e0462144ce9d02b6363a05ec3b306ee0b3405e426784ce0a22138c00104e115761c186f2863b104c18e42ed88320bb2294c36f1f31149602e857a89f3010c8da43f78a1243f21d7c3ab0b890e5e2c59156871718844dd402b8b1e00aa0f2c1b503c9080e2b28202853f0df4533429783061792144c1811791090e1d0913a837f0cf469041bd867a2dda0ddc3a1180906e61db8296836f0f9c931413d8d761b3206cc2cd0c7902d625980218a1613da00dc6d30bd9004e12c856b0aca06ec0de81bf0026008490585e90006036405a829f00b618ac1e287fd00360a2474182831ef902d690581bd037209d405a80c30ad6157430240d9837a06fc35283b1070102d649081bd037209d4052920b0bd20da4423402184b2482c009802111660abc40d405b8d460e02012c0ad06d100862f482590ad6157402d802511ce00843024025853e201a010c0a501860da441c4013804a09640de81b90486061c05a801311ce008439087df116e17a413b4021837a06e427180a504e9004e13f81bb002606f40dc802107ee169400e82752266100422d847f027a06ec0dc838b036e308c06c8c4e871730b406c8c9a816b1a8c01080b48487090c12c81bb037a06e41c583ad00420fdc35285a504ea15ac2ae81bb01de1814061871e8717009412c856b0aba06f40dc838b1071009612c83bf072e061c05a8397030e00921cbc56b0aba06f40dc8243108e0e2e905827501861812121c29f0fda090c1d983bb0772200c41287950fe10db61dd838085e314b48a740f18a5e495a010c3ad0ad1006e00d8021034e03c215cc38d06190a7e15c8243053e0eec1d983b90c4224943ca886085df143427d429f853e0abc45942e785de0d6214fc2b9035e238a05ac0130042016c14f80b48573016c0098021018a0a7e29480c680b706f40dc805b04ea02d202dc1bd037209d402d418f870e14bc0c7413d841e06ec2de83ad241615a48e2813c804b0a7c284829f0aba004c012856f0c920b9c15c8525108d0b9e15c829f108e06fc0dc838b06961a6c17a82f3099e046c1c383c10eb21c642f9818b014a429215cc847053e0ae41b682e7077e12cc27c85a107320e7c178814b11a90db61968387078213343ac863f0e320db215cc2e7053e211c15c838b873a0e7c1cc886712560ebc46842b9865a0e1c1e087590e3212cc27c812f0572052c43386fb0a2218b40c7833b8c7e0cea15cc32d096613e41c383c1003600940a7882104ce0efc36c82b906cd0b9e14f884707160cb41df83970db224ac1738366872f006c012867504ce053c815438b853e211c2ae8013004a15bc324832d070e06fc0dc83970cea099c1c583c1099a1d6431f87190c310e5e196839712491a6e2ae8013004a15bc324c655025a40d2316c387099a248214fc29f108e099c1a58387122a008c43045f3921a26bc41045a184ce06c210ec351043914960df81b9041b0bd410682f2872f0e7c1c381bf037214c42668be508f50a7e423829f0ade159433c81bb072e0cb42928326872f0e5c1cf85a10d4224622d0c397073e0e1c0df81b90a621684266847b0c7e19142f945a1873e1a821cbc56f0aca19e4495891d069606f40dc85a1114a0e5c38c87d709c622dc05285e904f50e5e1c381bb037e1c3c3ac83c1072e0c8c195812f0dd614140ba8825118601f41a888848b430ad4412429f908e0e1c0df81b9053e24ac46a85a1073218bc26687590c7e191438c88c30c33323408d82f8853f0e1c0df81b9073e0a7c10c87570eb21f8438c87d7218624642668c8d20aa18fc2f9c11b05f222f214fc1b9066e2344465865f053e09622d0c33711a915e63f590c28aef0e244d886ae8abf0e241a085770ef1151e8cd8756899b33641e044a58a0a198c34c42678302099a1f1cdc51dda056c75643af876a06ec0df814b12b10e2e1ce839910b50db6646833b823640d2152c5050af10a3e055818a84cf1a941de905c84b3016c05a41b387821f3c34d41a183ce086205ac8e3094a206a02dc05b076224942b7805b07620eac2b2867b04ce09641d683af072e06ec00d802503660d540a780b50a6e0a3c43a8661026a3b24141828503410a3e0dd81b90cc204d476182111d9106ce0dc805b04b206fc17982f50ade0ec41d585650cf6099c1d681bb03660a94147854710dd0a960dd81b910ea198419d8f6304223c62147c2a50ca2046c31f84cd110506ce02d82590aba476c0d983ad07620ebc2b585650036008431585cb087e03c424c426784b2016c1d581bf03722244133887706aa0bd41798651023618fc4688129051d099e1d583ad054a22a212cc05b075e09641d6885910ae0aa43f8425984b2016c1d8892484b30f8c02d83ad04ce016c1d5839704b22244154880284b30964154913b1119096634f817b10021fdc330825884cf22241d583ad1152229c34f817b026a099c3928ebe84cf0eac1d688a906620b041c583970e8e099c1b6428985120a1472b43e38c7e47442af41098a1e196202dc05b0b4200742ae856f0d461954291850f07c6135202dc5a10d4615ac2ae81bf0372) (ReplayFast.packedGroup 6 0x153c46046c58a5e0932357c4ff0a7e03a447b86ad879a141c7f442318a021b32080c101124e218c491869f0a6e0d2c357410181d208c40d586ad01d2141c4808101107d129e07488f703561cf2118c0e903561b1435684a704622402356c75111f5129e1cf80e90a5a0e24253883f0696127c37686ad07811b1641388230fde0406296834b0d8a0402118c231109d1d464118231109513fe07488f709fe1cf6424881d0463127c11846ed87960f3403f842a89ff142427f891709d61bb2080c39f02020d2c42286e510291bb60d588628d5f05ec1e883cf0a5a48f43b344eb8a6a13ac86b92468d5b1d543ae446b823611aa1b9c373003506de1dd801a820314140db40e9895a1ab407481ab109103a635681010d5e0e1c28780e903021bb441186a3040e1504413850507fa20543ac84b30e3214ac385881108ae063c815811b04520fb493b46ed8a1e1abc37682070a821a844938909073e0d2c372470b87ce2e240a3811b0d6a3c9c0c546ed81d2248a0dbc39f0d99040628780e90d5e06dc08087f3104606043518207104e0e7c366881509661bb2080c50f01d204044918207124d1a861f3803082031abc1cf80e90a1e0d2c36686e50202246c48283e70a8200c6931803125190406357834b073e1b94074850f070e061c1df83cb03621c2c48783e717123ee408d86a1020215fa385c18109661a8c376c52b07960f3422b902b1f620fb411446cd87a20f34299865f1a32430a074c50f0d5a1abc40e85410d560efc15a82af0db222d45b8889e805f0f9c074863f12924a042f4802f21c915e61cf8389069615e2362c39f071211ec19d84cc8d5f1abc47246bb8e323282357c1ad0d5b06dc43146158db20422018c6b50c061364018860e88d7194481a439382f211aa0dbc1b70a1e18341c9423187960f3c4d7852f04610e4e1c9892687fb0d2c10c43938d3e143c25683fd0726245a235c3d1079e14bc056846a836f06dc08443fd8a6e0ea40cfc6c501a2067c53187290cae1fa464a84ad246e124a0dbc9230ea206dc29b8926871f04a481a41b78ea206dc0d783bf0d5e0e3c39e4393879a141435d8762871f143c3b88ced025e40ac42241b78ea20e4c17d838f073a0e2437681930a7e05ec34e83fd0d9a14b4097813706961d9c3ab87e10a1e06dc3b743fd8eb21daa1c7c6af107623a434e817b07fa1f5c366852d0252237c45d838f0c2a33b4470461587ce1bc431f81930d5a17a48b043fd875218521c9c7510d5e1a740bd83d1079e0ff447483a907261b6c30ac7e50e4a1e040ce86150cae04bc17788e08727143c29688df07262e243ea915d11c10ff63a887650a1e0ff41ce869d02f60f441e7870b0db61d5c39287670f0a06721fec52d073a1d443b2850f0ee61ca40ce8615025e1e143b387570fc21dbc5c483fd123d1e161e681651d491dce3ae876b86961d9a3b2c6af0d3a143c0bd811b0eca1dcc3b587250fae1b34296839307120e74376c34b0df50e4e41d86ed11be12bc1f38e510186136429088930c7e285c1c98ba48ee71d9435783bf035e1cf43b8c69d02f63afc5d887250c221b34296861910851d96287815f02ba1d941e3850f02be057409b812f02361dc447488e1206a12cc8c6863f0f82195c3e386988ee31a74287817b07a20f3c1c488990eae1f84385852d0ede0f2c1e683e71f611dbe48889051e8e45da376c6ed11bd1d9e1c488988d5f1a74287817b07a20f3c29883950e161b6c38b87570faa1c94646883d0d5e438408d863f0ece1dac09b815d113240d4470476b9d7e06741ce88e88ecf046c3b38ebf118a11e446b476782be05741e38765879a3e223b1c17b07a20f3c29a85050db61e2427547518ea214d43b184ad0712143c1ce8917069612cc1e084f509ee1d5c364812f0e462f5c24c47638daa23923a8c6d50ea220242878389073a0d2c5c286fb102a04bc09a918d0cea20123a8c6d5032e14fc0d8817f0ea21d8c35287651736066c87088ab11c208b446347658d3a05ec39287270d9a1e2c29688df0312238428284ea8ec7034406b88ab0ec318a424c47518a1e0e24157876101a22e143a84761873a0e240cf87230696477a3a8c4990d9218a42dc88b08e9b1fbc5cd908d106506460bd83d1079e147c3958721033e03dc0c847458a6214b4421473d90761b5442747378cc60e8409f864e8d771aec3c692668e3f0edc00d44eb87a20f3409b84ea8e0f01f41a181768e0b3af43288b5a843f3e8c6e3821f1eed1c063808fcb08123faa380c421082a3eda379c22709ad1a061a686808dbb20f462082368d9b0f3c1e886da8d77144c288865f09d11ace1c1811f0d4333040c540e981d240ec08d87dd187a4992109c21322511a6e1d98353247d1a36255860e8c93138426e8eca8c7b09b4151462d86de417a30cc4ab23750a0e7658ed109ba3b3a0f4c28300c607a209ec5910bbe01a2009c013027915c600985708ba3004c2e845f780261aea0ebc01303ad006e009801a8be7004c34645ed80261b7200ac0130029179600985f68a93004c52d433380260cca0a0c01302810ca60098328863f004c18f431380260c4a16ac01305a906e600981b884db004c136425180260942071c01301c508f6009823c8453004c11442278026089a112c013044909c600987ae842f004c10b41ed802607b2034c01300d1))) (q (ReplayFast.packedGroup 6 0xb14195428b8c0217ec03442159c5239ec7ba8dc51ea2405410a828a846b08d410f47858b8e110a3bfceab1dd205747ca477d8002310a2cdd25905da166c7d747739f3a3b4c0b18d928e03394c6fd84d082771c0409d477187de13423b7c25b181902fe05f81cd04f91db68d384f6865f0e0c19746f781761bda3b5c2cb00b51cae4f690b513a11b6e13a827d0b1238aa2b4c1150dae00e21dcc15b1d3d08660d7811483cb337494641158772045450781e500721a8c4c585691612154c3ab9093157a1dac4e3872b043218bc1968ad50be61b6a3b5c4870db515a62b481b08ecb12bc1f3850f088915a622784ab02fe1a8c2fe84c1040d0d0622786a320ae180c93541e5877200e4351898b0ad206dc5848b01073e07944e386e50db60cb41a08337157a17cc56a41e5807215a40db8b09131606ac50781e50db6432c3ca8ad48ec7032c710474d86a219f228dcebd0ca2277c094853d0a350ee608a8a010ad2262c01c86db036e2b9c0f290cb0f2a2b1a08ac5690772060401c86a313161cbc07781e50db6096c1c085e7022a0a622b4c56913151d1622a82168def02fc01445f98bfe17e403441e783ce18ba28ac3b30a291b6e36d8a808dc72c243308ad483cb07945724319863218e472246db856a2b922b4ca9f055e2b92277c6a50ad213ba29cc6db0dc508d611a8eb08a3b147450841df9b5e10446e34039960e262c01c81df0e99079615b8a4e83bf00e429c81df03ca0efc0d8853909fe077a2c2c6a721810796061817f095607942c2831f07a71a9c2b441e5927e1a4c24b80ed044d077e01c81e50a720f4c4c58389056e2c245078a4f03be432c56a43d393161bdc58089c7141e14b4056839d07a51bde1dd825b02fe1a941c0862902ae18e4597906f213e39120f2c5390072262c0d58b7101de0ee412d82b705322c0458489c7149e07cc056839f15aa0cd407840e981d20792371c0e90f211b86074879e8db703a437146bb81d21b8229cc74500731d8c01c8ae482ab30bc0a84039938e05540d6853921be1874311868b02aa271c0d686bb0956283c352844f0db606e42c283ef00711b6e58f81530a92307409a8ad48d771b5429cc539141e154c58441559316271c0aa81ad141e1abc5848f570dee1e5437587190e421f7c45b81c90ba22b520aac98b138e2a7c0aa86bb035a283a35dc3a70e4a1aec5804155938e2a7c58481ad141e262c06b83a521be1b5430e87651602095c540868b0daa262c65080ad0e2e1c8436d83690e461f7c0cc903b026a18fc56a84790a82055409584cb22624a7a3b2c48f095a14ec73d850715e91d8e0d78ae48ebb030c49f84c721491d5629e908c8ea714ec6e247518a7e14ec7e4429f876a06a414f81410a4e0dfc652474d856a2a023a2c98b0e570abc54f429f82820a7c22b8ca48def24ec6508a7a8db71bac55e430b86aa0c2a089cb2b022500e601c928c8d5b0d3c356451d8cc227ea1d7c5a3229a0eba28dd1bf09b10b768a090e08383147428d86f703820b72366c7590c5d08360e582c5041905568e6834f047a07545ba4115822a01dc0aa46af8daa4232243c60320ae113c061893f099e121a356c2c50eda174234fc2c506a21d4a342c25b0d091a765d48f3e8c9f1b5c3cb45d18e4a1f943c08ebf0cae04bc2d145cda46e42da11dc5f7047500be254802e80271874009457184c20502281c34f000d13be1f783f10ba205ec24b44eb83461262274c5331c81120e23b852a88cf08a40d443d18952285a02cc4b300b2113c728857121c90f3e2d985cd079b162c2c486bc87974a042414393877a0b52186c4b30a1613d211dc4b3045213f20f1c3bd0cea30220bdc17b2381064632f830c82f712dc128410183c607f2074c10111ca08ec0d78927035a218c34586570daa07b40c880e907a205ec48d8503026e193c1d2908d117105ee0c889170d16195c36a85350d3a05ec1e883cd079e04dc27787890f1e1b6c39585310e990c361a2869884770404472823b035a141432f853307a20f34274878f0e56167c431423b8322245a0fcc6d706c906462848191020207e446f823b020203a428388da8477040407488db0d9a127c40441f981d2064400e8750832306bc0c8869f09d62124297823b103a14bc0d683cb07a20f3c05684670efe1df4390830d03f20e4c434853712590e4e0d681ed07251a7e0c880e90d590e4e8f185e9124e1a7c357839310911abe29b886289d703a427586ad903a127c47b44eb83da116c27589230477207442483cb079e08ea0c8c0e9032219a435688ec83231d1434f86d7124603a447b81ad035e14fc431881d1092141c29b83a90a620e540c886ae8e8b1b5449344eb8e8a212c297890e894f31842e5433b8fae1c64646833b2075040607488f709d6040427f84a710390406080890889d713ac4314751831206043a844eb820213ac4844751889e07bc85b44eb81d200742278197077e06c40bf850709d614ac25989168e7b154c29c46ed8ca2415a281c91b0a0623ea366c6af0a7e0f347f446af879a3f4a27fc0ef0d1908c600e852a820313fc0808231103a14fc84684a7855e22d2118c0e911ee0f3440e8507093e3f4a080c927020213fc22d80e9073e129c47b88630d5e08c448b84b30d9a3af446086df87061b7a366c6b50de237c481a46af8d5e04041b38797122e) (q (ReplayFast.packedGroup 6 0x42d20a0d1170766093c12d817f0b0a1dbc2f38099216a07cc10782fd10ca06bc36c84e9028201cc0a882cb091e0c7c1c081cf0b2633cc66d8cbb18e2100c61a44e983e60ecc382824f035e219401c90b50c2206ac427886707060cfc2ae84e91429219e57590cb1405213e4278867158615444fa4867a19627ca432c24f0bce03b40a2486390ae25c22f6c0ef0361093e85a85e703e6096c04c86ff214244cc82485ed039a0a342c4824e90c3096c88c905a90bf0d1428946718ce22f4a3f6c58905191e6e35386a900d10ba63cd87ed05d23e7c347901e8f3718fc3cd82e9201a1a547d047e38fc603f40828d449013088437b8274858320244b641c18582070242ec39f2185216e31483bb17891cae5b886290e5518b60ab86290c59216615a89e0907320e408a481f903e086242bc6eb127118b618c862c90a7490491047078e361c44383485180de0542427c9ef19da2aba3b5c6bd099e0652333caad0c5e2aa20dcccfb037119562998666863310bc18c456f83061daa285c1810add07c628581f086330ddc18c417b830205ea2c8c5910ca920de2f483d08913439424486b525011ebe7738ffb09be3f723d5c65f106d0a4e2f48003052502be057899713b91d06259922a8b3306142cc435b896e1eaa18ec44f0f5d0c0e900874106b60c74181484d9ffa3ba426f8fde9097103c7f04451856a287a10dc21b19010ee61dc845083a3074460c47c99dc6139c7e947c784720bd22e3c5c70b9201a22fac4b31d7116762ce8d6c852f0a5c24c45618d4a47022a5c5611e810f4622783d087730ee40b381611d1911466b78d9302ba358a11dc451047512a60c4801d00b312a402c80b487df0fbc24041db85f2447c1a881da83c70ef435f85f503c619d40a5832b06a2152a020c04122b11e1e0c481148d33191434c87c70f921e1c3eb8e96890b113c242914b24c521266d991d9082236823c9c00d025919362ff864d0d79144e08f81730a261bba2c0c6c10b71144e289870c85bb438416e8f090e4a1a1c3a382de870b0e147a587570eb21d6c3a587470e220b7c3c986870b011d1622882168c3f19440a342a586960a92172c1f30e090b4615f8b5484b31424815423d872a187a100c23d0e6100468e891e30b221b5c35183ad04b63c843fe805b04b206bc17285f9063e16f410081f705a2004485087ce83cf19840f344c58d461d1426248478d7a3af4785476b84b60ecc3b54741a4020d6c3a040bd81de02f22e6c6a50cea1732422c63f071d210e2f3876f04d920ee09791b68ddf20ec41e45138a261bba420c32f24fa1e4a41fca7d056a2622333c7430272199a2c0c33f0b0120ee08f8d04907304e409b89f6904f18fc16f4809855e26323c4c80923f11c161a88c7a85c701f4668425d858a04a44ef8d0d06a21c120e9c1cb0d4a255412e83b7058a060412f81d503a608f40a089e90f120b8a2ccc261104d15c61bb82f6853f15c44aa42518ca21662072c783053e068c07580e504a2089c8634833827220ca333c66722e9080689e85bd009608042fc48378cc627fa419c07d067205d2417c335224d20b6656817490570d54790482993c217bc509482787664482412c931016624f2411c6451ef120862f78b0c82030ce408040af815e264a408c3450b0116863f0872324be3afc3c085210b411ace49c87bd12c1028e11080a280b3142c02c4595867e1aca0edc59503b511de290847690132024408480f855e203a40fc17f216d004e00990ae85bf0e3416f451b8a361e5a277c18109dd0c5e18b8b228df701b491745e784b6179a10ec3b3043913361c384cc894b0e7437d420384da080a108c33d094900de10880368467126411985b70b71207609780b49037047c37a4817829602d240ac1cb06b92046549880f855229c2404c873056a297a0e1c0410385201e0a588058cea46da3fec0030ffa4982102d22d04091fb6174900a811312e41048088840b1afc10287ec8f631aa471b42339d6a08ca2f1ceff0f6209da119c49922fe178a10dc23304363dda170c5a505c11ed649f80c30f69200e8fd88188c5717742d8862a90033aac774815b1b79004e1d880128097096c0254055800601543fec5e9134507c625981f109e91fe6352852a8fef12cc26947f3a34e13d23f8c5891ea91fbe22584450b1a43e22eac5590ba91fb635f8bf508cd1f8e72d80f91b1915ae2598209011612e6037902a81b312e406c41458dee064c0a2856a8cdf126424a923708aa1f8a06cc66f01b11fae129824b0b1e39223f1c5b7225907c60f884d48fbb171c10b4235a2da1bfc11a404ba0b6012c13b4235a13a053a10fc21f046a364c1118f648fa74a646c9928f1f390ee61dc8ed28fa30a2c82547cf84b641c482d47cd8aaa3a3a3e2d02b217613d239ac1830e691efe37f92208f6f1edc6a780ff1bbd1ede07c80f51a81178e2f1862a89f7450c03984fa8f6b09d45df82790b2a09d2051c0290dee028a311c25f00d10b7e160811f05bd08ae311822a8f5f1e6413647ab824639423b8c6530ee11ea615782b714451e9e15789b48f4b19d4193456f84b615ba025c04b22651e8e1f684488f43011c8c9479f882a403a3ccc18317750db6352825b06d91e460ae8f9c8c030d2c19e86008f1f0abc4f5478d829a051401447898a960caa300c345154917ee19e8a2e8657) (ReplayFast.packedGroup 6 0x2c43ac871901d23232058c06112ea04044bd8023128e0d2c0d58863071206041e080b1073641144b540e98046251c054812f0a0a01844ba81ab127204044bd86b1131e1a941a4863f10c6046c0e980b18046251c1da878905ca4a82054c023128e14140308975035624e4080897b0d62263c35283490c7e0d2c43186fd0236074c4b08257131204044bd8023128e0d2c0d589391d2a11b41cd896a80c3008c4a3810112f606ac49c834b073218bc3ac833b13161ac43318139131e1a941de806108da2622030c52d020225ec19b83990712008c4a381811e9615dc12b80f100c21d5c321864112c202c405485eb0e9607f418482bf0586410c074896a83a71a940e98be112a90d26080897b0696008c4a38181030e1b1c43184cd0cae0e6c4b5821d208a4a82080c023035a251a011c0230692262c080855d12f51916282885e86930d244bd8101804604044c681af10ad0e5636a8f0e869304044c68023073a0cfc1ca8975205e1d5c25985090f82263c33a91b7025e0d221cac0230202263419f8135069319141894101872a262c1a4897b004612cc28481010dbe263a080c39513160d244bd86d3036e17f483f896b0c8e04044394395869225ec2ae80228693008c0f6898f0a6e0d244c58137068a197c28281af0a2624e21a4c0230dae41fc2f481ed131e090c4ba82b18006094636b91d10c8e12cc83f86a30a5604f40dcc67707ed008e0dc897500461e544c741b98446008c4c781b912f6193c4c686ad0de906e6011898f0a6e06e449c838704a2254c1a481a1094a195c32f812f236e262a128c2b112c2088c011898f037224e40f38975058a20bc128898c8563008c4c781b91272079c4ba82230562254c34f82a712d506e60dc8223072a008c4c78ced13160d2c3b385a10ead06e61118023131e33b442741018da608ac2fc4023837218fc1118023127206bc4bd834b02020c4c1cac65113190c4e1c48767094a0e543ac4101825e04d409b8975100a262a011c1b90446008c4ba91b112f61b54857868b020218c44b586530625008e01182228373088c43281b912f521962fe898d04460e248d88939170a213e1c7898a8deb06bc49c4023876e006c4c681b912f60e241a580232362262c49c8675096614240bf92370ff106e60d689470daa06bc49c81ed131a1abc4b583a5020225d478782c5069e262c29a81370dea046c0dc4101835a251c34586570daa0ec409a884f0e4e1d3c080895306aa0f22427c95113161b540f681af131a24e409a833d0026042425985090ca6260426a850702361bf2417d1b112f61ab44ba882f0e521fa4778482f97ee25d21bac19706e920a64c0870795320abc56f4673823e1c1c646419f8a1a12b40cf419d8a6e0ea4339819c83cb12ac0f284c2904337a4707816b1c49064628281908ef73abc777815d1f4516763bd859d02da05ac6a8477b9ace3b3c0b48e868ec301ec29d8295081e106c7db472b950a2084582466790522832332c9b31e922712005c183001609b2006c137027227f2005c0030bd20034005837d0956268a10dc21b24d22d3a1bec00b0cca0df400185e912bd13a61bd800105e50e5628890c48447099c4f98223049f099c4f981ab136e093c1ca8ac10d62142455e439584ce27cc0d98abf072a13a42f28aba89d3099c4f981ab136e25c40d98abf015a14bc1ea84e8849f099c4f981b3157e093c274cac1098b0ef400d424f84ce27cc1ca8541069606ac4db8971073e1ac43728abd157612bc1278ab4872b099c4f981ab136e25c40d98abf0d4606043698ac1073e1ac41a58abd0dca12cc8e08aba8367099c4f984c504ce27cc0d98223835a2ab20d9c39509d22af428283bf06961cac55483590cce0e6409c86630eb620bc0d9871103c216fc0ba807b0446094c516472b85fa13a455e86b11582099c4b882b514ca0abc15b872b151113a613389f3035a06ac55689b706761d641fe8667100e2b02262c1ab136d11a619d875884cf0e4413382fa872325c41c88ac10daa42345448469055a28b2234c39115821b548468a8901ae0e941d8901107922aa4196813503321c9c084871118ee2ad21c8c267136e0e4408d84c50e4a1c9c38c877b0e221d8455f86d723c604242f48ab508d201fc2838abd09d204dc1d58175067a2aa23b0c267136e328442744e98722131439387110e4a1dec13389b702361b5c8f181090bd22ad403f8469157a04dc847817488d314241b386690fee127455d83d9015a11a2262c11b0b3e3afc5fb8abd025e056c0af8aa90a1212cc8db9035016a134c33b856b22aa2cdc262439184ce26dc1c887170e4613a21c8cc8d031a2afc55d86d706ca2994147c391051d13a62cf8ebf157a04bc12c426790ca25c43b08ac1055e2a24274826690cb06bc5564761835e2ab43b081b715120abc4b84761835e2ab455f83890ec20d2c5c28899157a1d6c787871106ce2aa44b8813518ee12b455a4861875214dc19d87e50e4a1e040ce86571075213e39e8aba8ec32ab41ce8971109e2b043698abf07120d2c5c28767157a1d5c3ac875b0a120cec3918711136e05fc2e68aa9026a066463b80d101ae2ad454484ad0ec1213e1338aad12e20abc54484e9856e0ad451690cb14c9099e3ca8aa8849f15ac03f85071b89073e2ef8266833f14dc0cf41518a1e13620a0c14110c2))))) (q (q (q (ReplayFast.packedGroup 6 0x332029c053029212640d2853b0ed905260d38052819b1bc4028903480a7033402940cfa14e204a066c1d10a7e033a029c1d1095a05240a5861900a6083c0d6853f034614ec24d91a70fe6115c22a84670412081477f804d00a240d413885bb0b66033410a81df1b89085610a8fe908523faa10ac4130f3d033610a821f02d238d47538eb3019a3a6210fcd4f1b5e37440668d86840b082426986f105ce013c81185bb179503ce1aa82f280a705240a58053035a0d72029c1d10292014c07981a30a76126c8d38f2d08ae115413140f383a212b42e980930292052c02983770c32096c10281ad0a7e068c29d87f31932175452183031dfe1f0c77c86811932462c2838f7301e6252a0e8c4eb02930b940a4836683531d8414a8d9f080636ba0a4c1a900a60dfc0c08f2a80a7014c29185272432126c29d81a309ed050e1548a7680a7142402981a3205504ee77687911d59014e0d682d503020e0430c86bf093612648d381a908ae48dc29f84ad02860524014909b0c72033c18787c50cf61f342d9805305c204ec7a184d28277375c0e88093043e04ec3db894c83a3074481942e185c21e22029c04d00a609ec3c4430f8d7e333415142ed9f023e1c2048d8c85ab0b54176849903460b943cb42ed85aa14fc3cb42d583020b541c042e58a7a14fc5a942d58a120fdc84d902a85870fb43d187dd09b10a061a88280857f1eb413d41e3839e10346df41cf83720704211840b1b4907062138425109506e642491d90852104c7ea418b869617ea0c4c6491f1502c6058859b05da158a089c5970d7902c62cd80b10836100c6d240b19b36103c7d940a981622b8c84080df160a02a43ca8ad2815302c457181ad141a0624581811301be2c1435680a8831302c4571864f022702c45718113035a283409b8b01026a2b4c0c48b030046015602a8250831302c457181890445044e0588ae30446044c36b8b03031306bc37589c48227088c06f8b0501622b8c0d681af141a008c4e283a90a6e3afc08f838d10361c9458187190e8e474483f818b0c7e02ac16f864714fa2b4c2fc8345234a06e45804101868a469206fc0b115c606b40588ae3035e2714345865703da2c0c50680df04463d3c38b874b03762b4c1ca8b010a6a04dc32240df804602c457180df0d5e2a7206fc0b115c60ec484282ad07920d5452540b18046037c03a89c52112040458280b11602008c2ae8c4d04462b4c34f82b71495040603a89c50776006c581838901622c045c29088816301d44e280b1160a06ac50680b3153a0eec00d834b16061d9c3ab874b045a055c5698657026a06ec1898845044502ce1578022816301d44e2908900460abc3ca8a9d15a60adc15a8a4b219629f203ac0b3160601d41a58101160a0e7c1fe87570fc214240588a0d022645dc288824d08f605e623582228227195c33091b702962b4a080c0b3160601d40c383bf210603a61b984b320fe1fe40e781b0816701d41a5833b0eb20ff43b38437160a28344038ad280eb02cc58086b1160a46c450683bd0a0a0d2c1c3802321061b4c375853104460ad453e80750da2195c363863f01d22b4c7498b1f0732255c09c860524ae1d6c37e80a50e22046c49a82e3149503a60c086a50046411406fc2af153901d658080230d622c1484182b514fa1bac11191b1141a0ef40c086a50d9203a4097813903522b4c82280df06560d4403a90fa81d30d2c58080230d622c1484182b514fa1bac11191b1141a060435285050dfa046c074866315a6074c822863f153a0e6c26640e98dfa046c0c386c70a7a14fc31f8eeb1ff6074c52e830f0346031c73c80f71c4d02ce58086b1160a46c450683bd030214141a58023077e033c2eb85b70cae02cc07482230f2e2c0c37e86c7056a046c31f8a7d03a6044c5f088150ae102ce8d88a0d0d622c142eb8657019e0ef40c086a50a0a0d2c097813903522b4c248852b096e20fc1128b030dd61b1c111863f03a604ac16a40b18d620ff42a38b00815306bc4e240618696197c0bc40238046251c030898d035a25ec080834b03c602cc4c7839f0d4606041e087570fc2430c4c580b112ea19840bc818913120afc0548511073e0f043ac87470eae03c423d80a5023640d431f86510d6a070411142bf8166263c011894700c226340d6897b073e1e5c0d582230d8a24e20f1c023128e06b44bd838701510406059898f0046251c0d6897b020206ac49c80b10d62262a0bcc39f250502c601189470162052c81541018046251c030898d0d46060408081790312262a0bcc023128e06b44bd80b3131e1ac4054410192ea25840118947035a25ec4c481ab12721ef438c86cc816701844c68023098a251a058c061131a1a8c0118947030214244c581ad12f602c4097813912ea0ed40d581a9127214f429d81790d621e5c4c782230d9e442408f89610bca262406584910a5e1acc059852b01221c845ab8de5096212fc6f384e50a3e11746f140b18046251c030898d0a1206b44bd898b016225d41da81ab12721ac400d898e81d3144c28886ee8163008c4a380a90046251c030898d0a1206b44bd834b13161ac44c786d322121e5c4b08385044502a60d5893880c304044bd8023128e06ac49c886300c225d4054898b03c60cec4c7875907f902a60118947035624e4080897b0d62263c35280a9025e) (ReplayFast.packedGroup 6 0xb2431b82f905ee135c01d832d06aa3bfc3fa81fd0126037c0f0821b2429037e345863724c2158202ac05501be06b40c889f081bf037c0f680550e2e1f84391819115723afc3c0859f025e195c8db8ab28323193c06fc1ad03221b540d08a0901be2bf20c8c1ad0e2e1c8c0c881bb03c7282c8468a9b05ca260a0ddc1ad14121c843ef8133138640ec0dd81910e2e1c8c846803921d62a620ddc63f0322437c38d871106ce0e5425986f1206a2b34309811b067a04d40b986911a2a122c3fc419195fa1c843ef81331386068481d863f035a015438d871101be27c40dd8509206a15ac08d894103c620ac1aa819113ce0aa44ed41e393aa0d34672807d0d0e1a446c98dd31b8e0d3c2ea920e837706b402a81a101be27c42ba81e281bf015438b87230e3204cc4e1859f10c2037c55941a195fe06b402a8719156e037c50541918396488a02ac0550e361c440dd81a103da2bf437491d10c7e06b40c887170e46167c57a41918322281a0ddc7210fbe04cc82a89c2834304cc4e18af70a0a204409b81a080ab1c843ef81331386015436b905515f5015638d874900aa2b34169813313860b7c31f850909661a248154055872a1c843ef87170266270c28486690376466c4c2905500aa2bfa0ddc1331386047c0d68941140a41540568a0b04a206145f883f9171906860d68a0a831f428486640df8f2a037a099c1af006b00d456f40df8ba22b32067c4b30f5900d60118035055e2a6201ac03500eb0ad4011403594ee008c03a80350776006c06789c314122bec099826301bd04ce1df817f003a24fc08d82a50f0d033e03a8a09006a0eec00d8023077e033c08a92470e4a3cec57d40cf8776006c00e8133019e1d6438c833b135e063a067c387003a2264317832d019d063e33883bb0036096c578862902ae125c33587d1063904ce0ab822d0cae2b3431787570eb21d2c19d81bb156d033e2f98acc80eb01d45b88035806a2bf203ac03514f2423407786290a7e126201ac03500ea29da01ac2b5006901d603a8afb019e00d40c78133056e28a2099c133138615e40f7418f8266270c0c781a118022b320d0c18f0266270c21b87570fc21d0c0f7418f819e093a099c39f077e0ff43ab87590fc20682078c3510419033e0788a090706033a078c0f100ea2bea078c39f035619b44e1403580ea260c1c480350cfe270c10f80cf873e40bc3ab87e1067e0efc29b855d0f020bcc252403592de01d44c1880b019e136c078894103de0d2c01a89c281e301d44c181ab138611a41fe40cf80ea260c1c483bf01e101d61df8075019e2bbc0c78a0881e3018408a40cf80ea099c4e189811412079c1578acd1532154c3ab82b72126290c34f824e80eb06ac0c0839f13860a9c03a80cf07fa0d2c1ea875701e204cc4be407593861a8c1cf83bf130201d438386e5049a0cdc8228acc85731ac408a42a7830212ac1a084ff15320a9c53b42ab83ca1a32133c48720b1087e0d58940842b454408a41ef82fe00741df811502521424259848283c7078c0a9867d20ee3bda0d9cced156504c6098818f03de12cc28487c10e2e087a098c18f0366260c0f78861026106ce29b821517361ca43f492670366142401c421585ce29dc0c7845b15322bec1d6825b0a5a1a743fe801d042a41141c841b38a6e063c22d821503de12cc3e08717043e1f546768b9b0e4a2bec16a852d0ef206cc4e1834f23ca2e4210fc6d70f2e06bc4e1852f107a099a0f7cced15e9063e10a82e7061e1d5c0f7818f21262b7a0c7c30f0e2e087c4ad896f12ee0aac4a68281023604a40c789c2843f035c53186570cbe0fdc08a41ef83de087c54841ef832e0b9c1878717003a0ae41688313155629bc0f790448627007415b89af049e270c34f817f208a286a168c2fd12b625bc168897685730c3c3ab82b9212625da15cc2e7061e1d5c8498a6f061e1c5c15c89c302fe00746768115096614ac28482d304b6432c3c18701191211da187c53707521c8c3f08ebf0d86499c179c12f0cae46dc08a42e785ce1c9475f812f0fca14dc1d492670d86489c32b86610c2246dc566811513162e6c54b82b30d362902173c2e70e321ef44e187290fd214dc1d492670d86086432b83f685cf1c643de89c31d7e04bc2cf825904310b9606b83a51356066401c81351e1e2b32170c3730d4a13042fe42d595ea0cec57d42d1959a0074822817f1386096c4aa9190849b0e7c297824d049d068619d90c3022904ce3f08723077e14440998af322ee195c32f8661022a2b342598509236e1f040a58a048267270c2988af10a221b4c3cb8ab10266281488480cf0b2904ce5cd81b7152904c60d789c2806b0e241cf83c10eae1f8491385370e4625fc25287590fae1c6464688b72076138c2be8641006a06840998131012e19742ec8538815f02bc4128942852b0d0c19c8aa484e3376c6ea84df1bb9033e067897884c714b42af81b3073a0efc1a585510dca04544e189df025214243a0421f877e20a210bc535026e14141a28698842b1e5456640618a660182104d2a907e50816372807483c7078c80e8af883c7197c3318ad083bf096c42d41bf84220b440df41d18a0a1cbc097885e814302841c041cfa0f20b7a0e0c345044506e60dc81cf0382078c6d141a78a9646120d2c6d51619033e13280cf102602ac4e04149842e)) (q (ReplayFast.packedGroup 6 0xbdc80742059b7a0b7c7ef41dfa3fa25720c4cdaf1fbe3fac29d82d11fd10566162821d03e60a7c780808724da40ca0a5d13709ed039e7c781031c1902f615980bd0312039c0ef8159029609620acc0e703b2081408a82f9056e05643398222840b060400e904483bf076405e86ab05662dc430a40bd8566062415b8ae903b2096c05e80e683130764073818903be28f4159825b017b142c42385ff0179077e0c481d90302039c1598a5504b606ac3518225108e269c10f8a570c060e7c102418983b2039c10a8a3b071207640c080e70566096c0d58061134e295c37591cd044505660d589be81cf039c256840a8203100c73840ed8f5e1f2427084dd1db9039e07382b303be0762073c1d901ce378412d82b281cf0acc0d8810106ba102c07380fd02b23044693850f016a01b472e81150cfa062471c40e78362096c080835d0816101c0768d270262363419891871d36039c0b481530a1a3e3a0acc49d0816143c0ac83e7088905660ec82b304b6102c287849d080a103404c810901de03b442d83f903621b640b0868307820562207c19302c1103624e81010261102e049840d081601fc080835d1b1a0cac054440d86ba024c29d810100fe0c746c7440b89560acc0ec825b0202024c1988de103610cc63da80c302610a5614a8a2f0662289a204ca03056e2762203c4051cb603d470581b103263a6c8718ecd02be3e3c29e877e880b0d7408087e2880739a426f8e3a880310047318e6b05ba39d2200c4011cc20cdc736440185b60bb473243fd9b8a371c1768dae87f70fec7118e1b05b638521fdc3fb1c260b7470c43fb85da0cdc7084159a06a056426a43f59f823f7416f8dba87b736ac16a8db887831ad478542618c1e49d424a40c584c2096c06241d98f5207621d8c6630cbe2b6a159c3b1056e0acc53843b188a228ea0d4c5af03510e6e0c9818e869344341a44283850606247c484e71f35062626f8188872333b401c415588c649040aa42e38a0a0b8a1c6c0b1099201521c2c58d1c910de62fc827c86e7385c70f84df1bd90d9615689d883b328ec0ec8022810710040414349880212821a3c40121ed0d0e20083fa868310048c74013885a004a19fc42b00250cee20f8012867310840094337883a004a195c49f00250c7628380128633106c00943138832004a188c3db00250c0e212801285f3140400942f7882a004a179c41300250bb6208801285cf103c00942e5881a004a170c40b00250b7e204801285bb101c00942db880a004a16ac40300250b4e1fa801285a310a400942c98846004a158c5c100250ab62e18012854f0de4316428f86f20c62144c79b0a910a1e1a3833f066a289200cc0190f25099e231860a84c704540f6803884ab105c00941cf823e0e8409a81cf0a220b720e7c345039e1bbc34386dc84a315a483f8038849f1424058424d84b60eb41c0420d8f4e26fa03fc07f002505860b0820c81ff03fc098c1311b0503fe126810501fe4602126c24d02d6090a126cd5b020634da0b0c1610b39090e69e91f481f7275c07d8cc51bb108f66ad80fd1a85076615b823c835301ac0ec413d8a7a1ae483f83110a761a8c260850f0992191c2ef8013027a16c424c86090f06494c0d440df80261a041af809301bd08f61568a92845b004c27a906d0605087e08090450d01086e282834b02e908362ce828902be058c6ab41fd8c8e273a0f1d21303c6057c0b48d6a83df16d402a41e78b8e09520f1cea91d12058c6ad41e1850e1134009416182ba05940b08d5c83771e5457541b9848e174a0d9c1530771068672484988227464c08983f28323000477f846f216d062e2d282db04ed050e1ce857e827f12dc3794133907a047c65e4131820a03fc7054101869a062a07dc0fb01ee34e206fc2ed249236242078f7e8103020400940b1889606e40094055888e02c4009403b8606004a01ac44f0da60b843344013806a06b401d805523c617a40f68013141225bc4c2824319da2b34158898a80ab00ec8e881ed23c61b5c0098a090266191c02a83650bf2040428483f7205619dc8b6860b04121fda02ac143007607b40098a090266270c06f8055023e2ae40988ab080ab015409989c3031a0a3c54a801114e5040609989c315fa0ea40988ab115da047c08040df807607b436b80131412015409989c306ca037c57e83a9027e047c0d9413f8266270c1478a61020229d206fc6d723c617a4351836708e2000c85b403b80aa04cc4e1803b1e9e2bea01dcab50027004c50485750266270c36a803b0d5a2bf201dc6d715f5004e50480550266270c56680130236323401d86d50dae04fa01dc13313860154009811b191a2b343cb803b03c6260c393818d0e222bc42e281bd15ed00ee09989c300aa004c08d8c8d0f2e00ec2848983031a19a4578403b8266270c02a8013023632343cb8acd14122bfc5fb87290fd20e840c88af68027282456683a1002600ec57e80df0f2e00e44a887290fd206468618afc81bf2b3436b8c4d007100ee0098a09159a0e8402a8133138640d428484b30ca200ec09f853109c608f40528725026a06642848acd141215ac06f853f248504fe3ca8afe81bf1e544c2403b8a1212cc2698367205645b4255820880272b3450486d5007640d43298012807707b401c8951027e1c9c3a7868b0cae1b5435291ab0c96) (q (ReplayFast.packedGroup 6 0x14ec7ef846101c900de7c681651fd2024c021924f0996494c00b80711f6e39bc1fc8f6f1c3a3e34109853b1fd63f7c1238461006e3ce2109c21306261592109cf8d07b23fa4048816582d6059475385431dc102061078081012636ba0e4c4a70012174a0e3c3a107d1038609a831d2331036e7d18f8505ba3e3204ac4f50b7212ec13684fb032901fe286865880d748840e340638ba60024724403d850e0a52004c0090b92025403f858f0b1a16242c5820f007a3f3c8148f5d007e186c396875f00c63a0424782f71fde40941208f151ef5018e10782f71fde09047bd85af02f900f604a807f0b92163412f803d0392025403f80090b1617242c6858f041e090406d806b00c60f74180872d0ebe07a410982fd1fe61bc458f40db844208fa035cf3905b6036a01ec1c9012a01fc00484ab0b9216242c7820f0152119401e872d0ebe1ee4035848f01c2090475d8e0704d638ba070c5c900fe02542c6825e807b00f41ee82df1caa380c75d8d7880d701fc2c785c9041e39bc72a82df07ba353c396824121e6395c035821301c23a120e4c00900fe16342c58fd1012a1a543a840e18aaa156486e91cb017d036e29d8f508013172404a807f0012163c2c685891f0a3e9c78d820f07ba1cb43dc80db0482364c16f8f8c81b73d941358fa9091e09da04ac07f0012100c7ca858f0012100c03f858b24e616347e18589200a4a3435b800501b609bc0e480951df6388206dc58b0b12002425181c0812b09bc3b1407f8a7a14fc142858b0b120024201858f0b1a172403f8095251a101c06d8f9320021a547fb40958b1616242c6928d09b213448bf91870fe101fe946800500fe099414f8f8f1f723fe416b84d9012a117c024918701c10a7e37882f904c501fe94680050de2098c03f82f91fee3ee46d8826f1dfa387a142c53d0a7e0a1400484030b1e16342c4858b0b9215cc1078005251a0f3436c829f1f723fe401f861b0e661da426c80e5035e117c1cd8dd7230e098214fc2f90de215a2142c009080616342e4853f1f023e3c16d8f8684df11941378a7c840b08147e142779f1a3d9478d83011cbd097e048808e847f14ec7ba422185b63dba047c53b011d04fe29d8f9c8217118c87640e5807e0f92048c09105e60cec7db40919b5e0b6c6cf408f8ea61d4402ec2df1fd10026004853f00b9002600482490b1a367c7db85c905e6163402e80090ea100f679c83dd1fdd002602e853b0b92002416f833b00ba08fc124858f0b12156410782d11eda3cbc1ee872d0ebe14947f28fe9091e39ac0f4817d05fa16b489c8fe68013017411f82490b1e16242ac820f001235c46be8da704ee0f72004c23f0492172416d800901ca04fc6c04009807a0174124858f0e5a097c02e82490b1215cc107810b07ba3c94132808f0012370469f804908e60242072c20f0b92092402e82db007a1d7c2d7817d00d642f407282211a962d145a1848d01210886247848b162a2c4c04840e58442352201ec05d047e09242c785890b1617241078285007a03942028dab1b0a37241ef830122461cb46a6875f217a123c6e742859ab235546a98d5f00d600fc1ef83010e5a350c3af90bd091e3582072c0e500ba08fc124858f0b1215641078d711afa369c05c82778e5a1d7c3dc826b1b52123c6a381e902fa0bf42d68dad227236ba135c5d9050a16a430b40e58b920b6c072805d0492163c12fc53b1ae9039602e85c905b608fc124858f0b12083c05c872d0ebe04fc1688d8104d601ac85e80e50443123c6e1413f8a76017205fc06b10a9017611f82490806163c2c685890b92083c002829f027e0f7c396875f21e602fc6cb8f671f5e017486e82fd07fe136c58f866307e9063e0c78fb91b2e0bcc7d7418f831e0cec16f8fd2831f368416d8db0817f163c2018005041e09242c6829f0b92162409f83df0e661da42b980bf07c904fe2098fbc81cb35246c08d75255a368a05fc58f080600142e4831108b608fc1248589041e104c232840b017e0f7c065872d079a1d7c06d807f1b4235fc40c81af101d02fe10785c90806092411f858f000a0994085872d0ebe162422d841308ca102c4d1858d0b1602fc37f8277035e48e41c485a506b21bc407282fd04a20be42088da11fa610342488c3101223b740ad8ea2817f172420182490b1e162420984650816162c2c6818f017e202405d813e831f172420182490b1e00142c4845b08261194205858b0b1a097c110818f05b2088a110d0a11eb609dc0958220878301fc0114389871236846bf8f151b6d0e2616f83890a4a3daa16cc3c105b20b7c6ad44139fae0b7c6da441185be43746bf440d9cd207a47b5440b9a760b7c70b42d185a2369c16d8dc0880f1b4c35b44059e6a0b7c6bb44038b92100c195c0a90656008a201c5890b1a127494643ff87fe16bc6bf82df1ecd0f6e32885fc87833a8c16c8fda86730ce41e083190626364219ccf811b1a0ce47c843c19b1202347c143b19b263e1418c8f9487130b7c18c8fd8869b0d34040817486bb0d7416a82e71b3d0d766d783191f6d097e12f8fdb1b720b7c7df43319e5a13da17bcdcd1fde0b7c7e740a1814214aa168c33b05be3f8a14fc0051c7e00fc6cb425f84be3ed41738d9c84bf0c641ed422587621b8a10fc2f9043b01fc0ba42158ace380412f4189816214fc1fe818905e6) (ReplayFast.packedGroup 6 0x1947dd40838106025404bc3371fd5025616e82db201d020e7db875100ef0bb47e5406585b63f5202dc02d05da0cdc7d74057830a114a01ec07909e900b60168fb91f620b947e2402d805a3f4c16e8ff4805b0b541898fe08057169c110400982fe06ac12d81af001200ac02b802d1a4e00f40ca893f176a1bdc02d83b305960e0429181190d022f4459481692165016e904835702a61554207853b03de143c1f9403d805a1a4c113402d805a06bc015800903fe00f41ab807700ae06ac0bf805b0996143c041405b822a075c0898282805b00240388077035e00ac0ff83570356065404a802c80af00ac00481af0356015c0ca893f176a019402d81ff00ee0d5c016850d0a76082406f405b8dee051425d9209066216d429d824e80af002402b807704b1015e09086f70056049c3e7402da4220582015c00903ea07cc3b781af04b606ac0bf860106b200ac016805b0a42148c1c08291014612ec02b405b835606bc015800903e6016c33e8509001200ac0f981ab035e07d40fb805b199a19f481184f7097a053a02dc3590c02016c0a9850909e9016e27e8056805b00ac00481f3035e0d6430081f703ea096c0d5836f06f60c5c01687350d2608fa016c1ab032a1bdc167867b236e015a015c00903e606ac0bf836d1fda0c5c0ab828f0c5215ec29e84f68013002402d81af06b2180404b802b005a096c0d580bb0fa604f46c98f9d22da054c7c682f304e6484413b40bb80b606bc1ac8097005600b40d5817f0db20db405d81610f96055a05dcfed02a6426c27a400980b606bc1ac8097005600b412d80090fa602ec1f040098322016c0d783590056094c0048097005a06ac088815f0862054c25984f522ae1bc2088c05b035e0d6401582530322002404b81ab2422416c2a081af035600b404b921100b605fc36c903906da0854088860507ce0f2a0c8c05b035e0d640158601012e00b412d819103661fac81c829a8367364c7ce83031f2906460d7802b012e016c1ac82530012092c0d5817f02be054c0c884b30459057e29f813d986e1dcc0b6929682271f2c1b640db87c6036c6398d6e81b705a40b18e8c812f14ec015805b035e096c0d5860106b2036c49f853d012e14f41ac850d0365036e287805b035e0d64300802b04b605fc29e80db0186259c00e86e708ea0ec206dc25b012f178c1d840958a7a0ee2015c0950056143c049402b812a143c3b78095005a016c0d7825b24a643b414e8299012e24fc015835901b5037676b8edd05ba3b9206dc53d0a7624fc3bd803705ca1dfa04bc02d00b606bc265860106b2189c81c826b01b500ae01587ed12650256016805b0356025c3b7809501ba3194037810f03e2022a06ed02b012b016c0d7825b01760d6404a40bb8776400a04ac1af00b606ac04a409780b600b40d7825b0126216c36c8658812b18040eb402d805a06ac02d81b7012e06bc28480bb18ca043c0e1806f0116196429f812f030e025432b838b01ba06ec50140dd8716210411140bba056025e0d783590c0206dc0d58057822a19f40a98225001a3b42016c05b035e0d64342817f005a015c28780bb010714ec06f4057827a094a016c05b035e0d643008685036e06ac13f81d709b6044c0af820f0ede092c81583f70b6601e433d902303fa12f435e82a1029e33a415e80570fc607746c58e091f0e3964016809701061c0c06e41dd86821dd439f86f9103235ec702802d0105075e08a81530cfa0a0a0afc113188a0fda089c03b016212b405dc7830225016e05d805b0ade210a02dc0bb0ade0ecc0bf825b00b6057c0eb81950dee01cc29441d7817606bc2b7817f04b60ecc2c281ab0f0619340ee825b2422075a0afc783017615bc0bf825b0766161432681dd02be075e101837882bf0a3405d81af06be0c9c1e7856f02fe096c1d98585032a1bdc0af8ce10546075c29e84b92449057e0ca840f0a7614f41c686b8817709bc49f81af02821a041af819501762ed40bf815f050e1e343d2428784de06540bf81af176a02ec49f814106be1a040af836d050e1d540b08ce1054d0a1e8da831b0e62433c29f853d0c4a1fbc13580b082bf096c1d985850db2325c1c082cb02be0a1c4188528850f0ecc19383b90cf23384143415f9d3e1e3476983b902be024c286813a8077112401d428d835e06ac908426f82fe096c1d9858504de050485a906b063d09be093826e850f16dc151426f84de030c3e742858a7a0626058849d031109be0d7835f02fe096c1d9858503564844137832706420b2c31e85b7050e09f4729919705090a1e2db8deb051a164c142c6f1244a423433c426f89f206bc340835f076609bc2e9801d050a14ec2658338850b043c27c81af0356484412d817f04ee20c4058803b0546122c8ad426f821e13e40d781ab24220ecc12d850f04ee20c413782a284ef05fc2598701057d09be25687ee84d7174c00485ca809f2e2418e40498e6a04b4027804918b1097e07c81051c6508fe3b781f5005108861a4834284270b041578aa0840b06140c1802882cf0acc0114165a0323fc4176902081cb0c0c17082551b2902067cb82e51f1101e62e9800920d901161ae8204806f3e3401b8daf02da059c7f48ea70a76132c1ae8fde806f3e3404081651fd200dc753815d1dc201bc8769221008a011c70e8f391f6e161c03c87330ed2)))) (q (q (ReplayFast.packedGroup 6 0x38f40018dee817f3c3442840b98b021262044c4b3011102de0ab8db0814f14345f4409f80a2164c3028835098e1eb204cc04700ed02560f580228123295c75f89d8811b0dfc1bb818109660284114406d810e0214014405f8a1e1fdc1f5805d861a1ec42fb40458752067a01fc50f014d00de40180be802f14147fd4005806e001400b853b012900de002853b008a024c1248037063a04ea01bc0450126091c021925324e2001400b80450a760c747f487511ea23dd473d92ad06020994134809102d238a2002c017008a00ac049820f00ba091c1208249011a493c0368005006e017a002d24f00da3f7c7e180051ee239cc956826504d204fc7104037806e3edc7b48e670b5e0bfc61c8137013d00de16a8f391ede00dc7378587007e0bfc22d81e924f61ce2046c04501260174124801700561dfc02f815d1d4e0b54750405f9f1a0b547c2405d802e030200cc33d06962b2200bc05f008a005c8af80470126022c929807100320924046809909960172046c045008e165c04683f28133026479c8ea71ede39bc7f880b71fd5026604c82e51ce63aac7b89007000a02de07b87fa8133408473e8f771eb23abc05c85af1e6d006600b836700320114023808b00e2494c02f801722be00ac05b805d0992028c3bf8139026e026471a8ea71d320b4c61c409982ba3e347d680991ec9017600b854080330114023808b002e017408090e7099600dc00c82f903762132046c0bb0089017602e804480bf011477f805d808e02ea00bc53b008a17c4023802b0126022c107801700e212ac08090e71dfe0fcc12882f90272165c8098fe91eea3d4486e81650e7242ac0e280b91c520fe4756404580ba14ec02285bf0119011602e802b008a371c02f85b50b66361c6d781a109ce0c14090820f013d017e022826b1b8d011602e805f008a132c400405f808a0b9c02e802b0996056c753405d80ba00ac02f816307f9017e1e08dc480bb017c02e80db099e40ac05182f903e201e480d405f80563fa40b18dae805700ac77484ab00563ba4256802b1dd207d402f8eef05da3b8202fc02b1dd2017c21f87d91db6037c77682db1dc1037e015853b1dd1017e0158ee90a7600ac77484ad1ade3bb41798ee0805707fc0158edb183a307c0198ee105c2474c77640338a1e19a2015c02b07b21274072402b83ee116c06f83d9093a307460f82151ade00cc770802b1de616c4946844f238216249258069051218cc77b8ef50b56160c43891af068d00ae02f81f708b60414015421583ee037c22086688407143c2a040df893a042406f41ff821207fc6b782e71dc107fe084849d1dc2039417287d91ddd07de084832a83eb14ec77641f189ce137477641eb950a0ad457541e5808e28aa0d4c50d04e5064e031861882d311f477e40839d22086a03bc0c10a76030429f80770a7e020a00cc2190ad200e43cb8018827f064c4294133896e134a08cc6312355045e05481330445030608c802c8163494c0238168814704548e88038813f06a486e409981ee4372039cf8f0a7a3e52025c20f0c3201cc08891c5009501ce039853d0d1a083c6fa84ab0c32083c058858d0b621d942e74073841e045a025c68d0956498c37d805480830c7410e400b863a0d32001c003035e45cc0d68cb50196004404c80c7009a012c92581eb00a9000e0d681af00161864001806d0082450c313809e80071864005847f00aa16c4039853d000609aa039c4450145002e2278493035a06bc0f28111009a002c8a1807300da1694060813f0a7a02c41e88384827f044433484cb169e30740ad8bf0822f048433440c1835a06bc0f28111009a002c8a1806d07a201340d7813f070a02c2005c00b0b4a09b412681172381027e1d681ad0182027c14590ad04d9000e0f88273089e10d4240924b092617a42c491c50b8e16c400186a721d20a2429591d10d1618ec303824d0c5507c60d681af019632d4008804b0b121fb4816860483df38c413e41dd84be08f20ecc1210a81075e03c80630d95070e3e686230aad059e0ec904502cd04ce297813283770b94807407780ee3fa2080c5090ad5025e04b837301fa09c204bc0f50206040204ac0771fd2025c7db4077812a01da0d9d13304c101de03b8fc883433fcc80482e71ba5064636b81b0831f12d431884d4823304640894169a44242920afc00d15aa04d450741578a7a36f206fcee906263bba06ec0df01b9044e29e811281bf055c06f8ed481cb0394770415786260b5476f40df81be0372003c25b04ea000482d85e9075a287400341458a1a150208cc53d02320b541898fea822708bc0898ffe824314f4090413f897e14ac9069274827b42c401141218a7604842878093011b0f046e38dbd05ca0232090c50f0ba504661178fb705ca3f2a089c2dd1fbd0446255928c81ef1e7405c40ed81ee008a046cfeb011a36ba040c0811f1d02467f78fcf05b6404a02ec0911f9201746e240e59db60b5477440df85ca3b6202dc05b0b1241b41fb853f00b6018c29e80df014637c413587cd0d6a496a06fc05b0b1241b429f853d2496181436b832b0ad20684076806d034601ac0d8405b8a7e14f401687a1050900b602d802c8177494c34640a3831e03940c780a31b320b546d140a3831e0b9c18c8fb080cb14fc09f405b80ca0b2402d406580ca0b8412a8fb280cb) (q (ReplayFast.packedGroup 6 0x154111902f0eb61c440ba812f0952001429e832b0202036a02ac31d001e04540ca807d01860a045da80930ba60824047805480fb01ac028817f00ea01f4541406b80a20d2c007811502fe04e43ca804501661c343ab8621003a0c741e0817700ea424c08d822302ce04941408a5e80a3003c08a817f15d201445758795008a2b2418e83c100d612a429f853d065604046d8406b81920014195814d00d600963a98dbc801f065c26d8ced004a2bac0078ae8804b33b40bf834b170a0a942ae83d7004a0d8408d822301f24444310807d161a084c541825b239901f6351871f02ce0a0404a4025826e020c923400f8da61c7c0ff4007800e061c0cb800f036200940c3807d0daa19a428486d503ae42bc0f684ab032e098c1558091026e452c06e407d832e061c01280a700fa02ac01c82ab19da17a41b48b0c8157007422784ab03be42da053c01d089e12ac36b8669000a02440f484f1029a0df2048c155038901f601280a5214a02ac542873d15061b5c8e884c90cd100960c380cb002202b40544011863a0cac0088e290a7e387a008c53d0a763882007c007023a0dd4008844f12d2004441b80a5004a003c1b4819e804b00440c38197035200e40aa80e4802303d405480ad030e032c2ab800f0e5638b4012819e800f0304008800706e9003e0228390800f02a40078007012200e4031807c81230424676819e80fb01145864007801e085438b871b0e461f8438880eb0d5e024401c85a1000e207403e40078d5e061c0cb8adb039e071c00380d1046a029a03ec5030282088c52b834500fa05ba048c197026e499c4a8824f0122050456d40eb8fc21c8c075803921d6499c55180f58daa0422075c723095a14342d081a501a2018c55183a5033204bc81540638a1a12b436a854080230304008403b816e36ca008c375001e004407583c1063a0cac0cb803b014a018c05b80a9018e0ab41858a55042a1c7438d87090e22041c07080d7146a140c51140c78382045a05bc53b1b7d018e075803b07820c740c385d300c609ac2da85bd196a126c22b80c7039a092c1968355022d00ee05b803b04d61f3407a86db048a174a07ac2790a7e0dc201dc53b007503ae0c387bf01d601dc05bceff03dd0046007818700223bfc05b87bf03dd02de1e0831d065602da008c3c1063a0cac00780b7030e1efc00880eb83721b6a008c32b0225003e08e83750dae003c0758101002103ae36b83c1065636f2007c11d06ea0f0418e91e30bfe003c8f7813a801f04741ba83c1063a1b5c0c38197001e1d4c008c19702160012007c011001e01e41fb400f8a7600ec075800f01ea100208ec187032e143c0c8865881830dd4060804b0daa07e408e8b0d14ae0e8c375870f044600bc07883c101c22b6a08ec73d0f2a113c02584ab03f2295456c820b1542035c08e8df88183061c0cb84ab0cd206c41b381d9202203020e7c223039e2b6a079c1cb01e5071633490a5038a13248e841c58986429425f825f038a186212fc55b052503ae3df83fa81631a3407580b083770bbc0d181ba84ab11642954243939a2b6c110c399066a0882064c6a302fe113c35c84c10cd101763648498807b115c22a817f22da00f41f5805d0db2090c2b680090c1203243b542538d4a1a8c36c4243a31206ea011c2430045059e0b38022808301040114097812e008a10fc21f0045093e171802281cf039c011424d8812008a05ec0bd00450836106802281ff03fc01141dd83ba008a012c025004509263f18022826304c40114247a3ea008a11fc859004508f6419802281f703ec0114233856e008a117c78f004508b615480228457339401142218dca008a10ec9af0045086e8d98022842b3284011418d831a008a107c3a70045034e069802281ab035401140ab8156008a06bc0d7004503d607a802281fb03f401140ad815a008a083c107004501f603e802281f303e40114105820a008a09cc3bf0e46083c9238ebf0a7a04e408a420f8e46466c2cf811483ff054c41c802a83eb05fc0fa41fd8dae0422028c6d3045601420fbc17f0d4a207c284812900be11da0fad0450011014635184b3101a14ac83f85df0665008635184b3030214ac2848457061a00840fa818f045201440fe41f5861a419402940e98da603a2016d073229600b20d0c66909561a820a3c3e7095e1a8c0a381a10e8a42da0f8c3b70a1e072435281eba3a601da017c50f005d07a6255844f0d461b5c3cc81e919d2125201ec4b30a1243b401e818883d306a400241e38d462552026c04d242a031a0acc35102b1056e0ad81a88227044c016408f8a7e023a09fc087027d07162558484837712b411941a58cde1502018c0310cd104961d98124819f142406741a18a1a1e12016c4430059009e2868026833f1b5c0d241858a1e0d6a0b4c5090be9029e25680a682cb143c72841638432271a0aec5090fed00460fc801082b712bc385413f8a1e0b0a018c4ab006104960f9870506a20b142cc81250f19005e32f80168143061405040db81b614fc0f1413b8a7e1d4a09cc12f0a1a001205cc4ad0171048629e8db082072b642f78a6c81ef13440a884b71e89039609b802a8183054c06f400d82a600342b480050ad20422006c00d0181037e2878004818319f40a980df0182008a06fc1530cfa12b418e853b1dd50306773810301fa) (ReplayFast.packedGroup 6 0x8fa004c0070022266c11f8007001100c60038011133601d44f08031001300241174031800e00444cd8a1300ea2784296834b025200c41c583990aee10dc31f87570eb60e3c3a587110dd2045428281bf047a072c4ec4031800e00444cd812900ea27841408012805f363c29e8d92804b0e7c195802f10ba0092017c34b00221f9c388820d020a20b2015c06500e5009608a850d017217b402986c10375008627f820c803b1c343f0885d1399006e257803e802b04141234013800e02f4126400f801e0092008c01b030e06c400a801304461bac0088075150602f484a82128023004c111811f002200541a5801d004202a429780b300ea11ec52f81b70129008628784af04e6081c01080a50b2a0e7c04a402187ce12bc2878488803b0044287801d034202a200ec1870362131435180130446047c00d83b5101a004400a834b0a5e02cc23d8aa3017a096c285856f0a2a179c0c580490bba04fc07140138036061c0d88011002a004c3cb86d303c614fc00e80a90a5e02b4059807507aa2a8c12d8a84803b194435e85e10a1e0f9c37690630796031404d40138036061c0d88011002a004c36c8033015214bc05680b300ea0f545518a85028202f2009c01b030e06c4008801506961a9440381150a0a0bf42878187016601d405e835100263e7401780f10a7e032c073401b830e06c400a801d004202a429780ad043a0f5439087df00562b6c1de801b15b20bc405985e902062a3449b80bc8057005401082210151008600e880d030e06c4008850f002a0d2c1c3827307ce094c0108f4b0eb21d6c38c87110dd200ac2b484b302b642dc0b480570ee208ec36c402b837a084408d863f02a10086008850f04e600bc00e801515b21b4c30f82b915b5007640680110a1e005411186eb003a12bc13983e700422b643698adb00961ac451a81470ad100861cc832f0b2a1d640528747104e0f2a00ec01504461bac0c381b10152087438c8759015a14bc1ea8187048618bc2628ad8802300740c38011014a02b405490a5004206c2008c02b07820c740c38011008a064c0d880b1031100460c38011005a06c2015c3c1063a061c25580a9015a14ec2558036802b061c00a831d078200ac05480ad006200f4022c32b1c3e1efc6d8403d806200ac05480ad002a0f0418e8187006f14fc71487bf1b8900c601580a9015a0054008c53b06560f040c381570f7e0042015c007002a280c015802d803a06040c981ea8057001c00a801d140612ac0c980b103c200861f8817b0d190056084850f002a00bc1f3803115d100560038a03015200542b4802115d21b4c57585330cbe00ac11191a10e2e1f8462481d1152500ae003802115d21b4c57580150ad21414054825314063af4328802b0236063438b871b0fc21c443a18c4904562b245498a3b02b21cba015c0070a0a143c501818109b213541f684b10caa2b241da82c503b5008600380150ad2141405480ad0a1e280c0c386ab042a095c37583690db21c6c3908a71044617a438887df207618fc010811b03a6136456483ed047a14fc51d81b31269008610a871b0e221bac111825714e2141411581bd147603c45644015800e02a41298a03030212cc29580150e421f7c01086d915d2033c1de836b0dd640ec53882230c7e40d4066812307260234114877d013a09ea010c0071406061c0748019902e008200ac215234206340bc8ae880272a0c55085f315b1003e09d8120801719942ab8ff6800f001c00782fb002600544e68045063a0f0400c87950716082c00589b48033269c04985d300960ab405b832b1b65002e06b8a630cae20ec10787270e221e541c583c1063a06740058171068a269c08d8223050208b44d9401580260bec0cb86af0daa1a2c1ca8063136a0c7400280d709e6462473d401385f6065c0b1813719da27340f686af0daa1a2c86f89cb136a00ac32b861d02a60c5410b822d04020c6c11189b30ca6075417a400f835e003c00982190a6a1544282813719da2bac00a80370e4e1c443c586e9049e28ec01680190c42087c0b982110e6e143c08d863f09621352016c6a504321aac0bf803d015212ac22791c103e20f4c258875d09da195c30c8329005a0fba01ec52d06d61de45388c01044500de00a855119da2bac3528951033643ac56480d1152618a40fa849714e20dac05440158aa233b457581370faa1f6c391871112a2066c875824f159203445498a3b0c524912009c17f09521424054852d0026046c09482230abe208c3bc8ac90faa17341878aea802705fc25480a90a5a142481a863f002600543ea87db061e1c44575805f0b9a0f040708620802b05fc25480a90a5a142425984db0ef2088c0ca922b03ee01145754013869647743b3400f835e05fc0cb800f022a01441a58013095a01fc286825300b20c3485b80b508ae00540ae83ed006d00569088129024e089c00a918300de03ea01bc78d0079004e0d7806b00a20d2c1ce800f022a0c741e080550c4204d4070870d0e261c4438a87230e961ddc3ad81c721c23d2c03a823301a6035c06a80fd0a32145c1b18361060e0c240da80370b5a05f432d833f00261ce439d83d905621ecc37087bb0a9a176c2a283110d76043408d815c80ab0f0418e8051069601f40a18383044604a402a407d87820c74028834b073a003c08a817f0236))) (q (ReplayFast.packedGroup 5 0x2c007850f011202fc00880a3001206bc0a8843d07ce0fb46128ce1012d004e00b801305d601c48f540178a1e003436a868b0a8246ac219863709a1004e21e847903b21b5400640118026003c2868089000e006400780130a1a0044318800b00120d5400e8653035e008400f8123058e061482480f30aae005a010c4b3010a021c102806d004201a43cd8254804319dc0a78258803b002400780130dae01fa00cc00f002614340088009011212cc25c8019010e134c00e86d70026003c2868009002200641cb8026803b003c0048145035e182c0a540138022003c0048013003a03d40d3401d801e07f400440198866455436b85408027001c007850f0012004408c83ab0c62002c32782c50ca60d3c00982eb10a202fc3ff801f030612dc0998185035e03cc27481c3009a005e05786671041004e03386d50791004600481af001e12b4003800900161a2c008800d0026168c007850f075601ec2a083c70dae15a41928505059a18d42c883eb0222031c4cd4013801e143c004800b0d1600341d58851017e1ffc00f84b7059604cc1a981af02ca41241f58433064615040fd81f304721b5c3cd81ef22de0a5a008c30d001f002c0048101001e003436a868b03ae2c7c03b8047017647ba007c00b0202042c049831d00120d4c00782eb1c9a0c9c29e853f00f20704040400f812601c412080990115003600680070f561472005c1ad001300240d580110012004c0058e950419002e00b800f00260024256800b016a0c340d1805c8017003c00980170012004408a85050da6143c00580190cca155c06587891c4a03bc0768e76801712b4369850f001600665b8820c802f0424007c00900260f0418e8019002e003a00cc3bd0392079403b4017877a072424e832b016200b427781e080270084009831d07820cac00b81150a1215ac09d8db0802f004400b89bf002e0084009832b07820c74008834b003a003c106807500821efc4d9812f20b6016c002401783560022009c009035618540088019137e143c256801106960454282802100122734012854f0056005c111874d0025006600c8008804300240d5800900220082004c0071406001c008899b02fe0d2c004803104460e0c019831d078200d450a839f00c215fc10c811b0a1212cc23b8230806b0c741a5871f006a0d64195802a80670024287860d000e00240188223070600444cd8a15073e424c030875704321d2c05a830d000e04bc3518011133605fc259852b0062088c32b823707161ec422b867702921e32018c0070022266c28d856d07b60974287811502a619f4112815f057500260038011133600c40548009128a) (q (ReplayFast.packedGroup 4 0x2c0ec40058012004c24e853f20220012009c001001e0024009853d01fe000c10d824902d60772009d01103b1002e24e8005895a001c00481ad001e0c741e085d306ca00ea000c001000e0024002853f078e002c0098011867a27f2000c0150256048c0028009078a14fc1e386d7001e0b1400b80110a0a00e425980190052004c050816d0d1e1a5c34a86a70d5200045a68b3d1692079c91d4019829a0962008c009000a14fc29e800f0436000c0088022802f0024002853f0a7a003c18e83c10436000c0114015801200141e3853f0382004e00780090262000c1244011801e002410d80030029001600481ad0212004400b801304ce001200bc1af0011004600981090012004426581ad00ee01e40eb83af0019004e084850900230f0418e8dc5001f004400780090a1e004c0a8843d09aa48a481a84390a820f1c1748e4f0925004e0078013010a004400580170ffe043c84c86f101b20fac01083f6802f003c2878013010a021c10280090022474400580170a8206bc1e286d5078e007400c812d01ee007c16583e7013e0fe4192832104b2094404b842f213d007612c800c80330b143e382ea802f003c28780110016002421984d10de212dc00b81af0a7e15d47a2401380120044007800b1e1a143c04480bf0026006402183c28033) (ReplayFast.packedGroup 3 0x4003815d206a165c001853b0a7e00240d680050cd212b41f9916d2055001e001853b001206b40028001001a1a2c0c791aa8007000400780030a7a002c00383b88017000c00480050a1210ea001c0030002003c07f80078006002400783c70279000e00481ad000a00040d7800f000608d40038161078e1502003c009035a06bc0018005046a14f406f4003800600240d680050002003c00d83c1000e0d9c00686a50d1604648d58b4f0c6e43c2003c00707820c7400481ad000a003c1e38011005d000e00481ad000a0004007800300161b5429e800d009e086a005c2030325000e0018008800b00240028353078e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38160 : (runProg 6 (evenMask 217) (s38160,get4 s38160 0) p38160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h60 h64 h72 h76 h80 h94 h99 h103 h106 h112 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u106 Z2356 106) 109) 112)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3998 u72 72),Z7809,(R u1 Z3 1)⟩,⟨Z980,Z5262,Z980,Z980⟩,⟨Z1818,(R Z6258 u99 99),Z1818,Z1818⟩,⟨Z2779,Z6957,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4300 u56 56) u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1151 24),(R (R Z5495 u56 56) u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1971 u110 110),Z6510,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3050 u124 124),(R Z7166 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z366,Z4587,Z366,Z366⟩,⟨Z1369,(R (R Z5803 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u60 Z2250 60),Z6648,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3378,Z7494,Z3378,Z3378⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u94 94),Z6086,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2529 49),Z6811,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3689,Z7689,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4042 u72 72),(R Z7841 u64 64),(R u65 Z29 65)⟩,⟨Z998,Z5328,Z998,Z998⟩,⟨Z1834,Z6350,Z1834,Z1834⟩,⟨(R u103 Z2829 103),(R Z7015 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4356 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1199 u88 88),(R (R Z5582 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6542,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7256 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4714 u56 56) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1407,Z5976,Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z6682,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,Z7524,Z3458,Z3458⟩⟩,⟨⟨Z750,Z5078,Z750,Z750⟩,⟨(R u29 Z1565 29),Z6130,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),(R Z6848 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3773,Z7721,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4152,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5376,Z1025,Z1025⟩,⟨Z1864,Z6386,Z1864,Z1864⟩,⟨(R u60 Z2947 60),Z7084,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z292,(R (R Z4455 u56 56) u120 120),Z292,Z292⟩,⟨(R u29 Z1255 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2165 106),(R Z6574 u99 99),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3233 u64 64),Z7314,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z550,(R Z4774 u72 72),Z550,Z550⟩,⟨(R u60 Z1426 60),Z6012,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z6730 u64 64),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3545,Z7542,Z3545,Z3545⟩⟩,⟨⟨Z883,Z5148,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6166 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u60 Z2642 60),Z6864,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3830,Z7746,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4238 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5433,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z6430,Z1937,Z1937⟩,⟨(R u60 Z3006 60),(R Z7128 u99 99),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z325 u39 39),Z4531,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1335,Z5716,Z1335,Z1335⟩,⟨Z2199,Z6606,Z2199,Z2199⟩,⟨Z3320,(R (R Z7369 u64 64) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1469 29),Z6050,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2512 113),Z6760,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,Z7582,Z3620,Z3620⟩⟩,⟨⟨Z936,(R (R Z5218 u56 56) u120 120),Z936,Z936⟩,⟨Z1735,Z6210,Z1735,Z1735⟩,⟨(R u113 Z2714 113),Z6903,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3880,(R Z7776 u99 99),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4007 u72 72),(R Z7817 u64 64),(R u1 Z8 1)⟩,⟨Z985,(R (R Z5273 u56 56) u120 120),Z985,Z985⟩,⟨Z1822,Z6266,Z1822,Z1822⟩,⟨(R Z2783 u120 120),(R Z6983 u99 99),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4314,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1158 24),(R (R Z5517 u56 56) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1976 u110 110),Z6518,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u60 Z3056 60),Z7180,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z406,(R (R Z4607 u56 56) u120 120),Z406,Z406⟩,⟨Z1383,(R (R Z5859 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6658,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3395,(R Z7500 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z688,(R (R (R Z4872 u56 56) u72 72) u120 120),Z688,Z688⟩,⟨(R u29 Z1504 29),Z6094,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2549 113),Z6829,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3718,(R Z7698 u99 99),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4122,(R Z7847 u64 64),(R u65 Z34 65)⟩,⟨(R u24 Z1002 24),Z5342,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1838,Z6362,Z1838,Z1838⟩,⟨(R u103 Z2833 103),(R Z7021 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z256,Z4374,Z256,Z256⟩,⟨(R u24 Z1204 24),(R (R Z5594 u56 56) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2057 103),Z6550,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7265,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4720 u56 56) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1411,Z5988,Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z6692,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z7529,Z3465,Z3465⟩⟩,⟨⟨(R Z776 u111 111),Z5087,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1569 29),Z6138,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),(R Z6852 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3795,(R Z7729 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4175 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,Z5384,Z1035,Z1035⟩,⟨(R Z1868 u99 99),Z6406,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2979,Z7088,Z2979,Z2979⟩⟩,⟨⟨(R Z296 u72 72),Z4476,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2176 106),(R Z6582 u99 99),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3242,Z7330,Z3242,Z3242⟩⟩,⟨⟨Z556,(R Z4784 u72 72),Z556,Z556⟩,⟨(R u60 Z1431 60),Z6020,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2493 49),Z6741,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3566,Z7546,Z3566,Z3566⟩⟩,⟨⟨Z908,Z5182,Z908,Z908⟩,⟨(R (R Z1654 u88 88) u94 94),Z6178,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2670,Z6875,Z2670,Z2670⟩,⟨Z3859,(R Z7753 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4247,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1107 24),Z5445,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1947,Z6438,Z1947,Z1947⟩,⟨Z3025,(R Z7137 u99 99),Z3025,Z3025⟩⟩,⟨⟨Z343,Z4551,Z343,Z343⟩,⟨Z1343,(R (R Z5748 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2210,Z6614,Z2210,Z2210⟩,⟨Z3333,(R Z7376 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z580 12),(R Z4820 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1473 29),Z6062,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2516 113),(R Z6770 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,(R Z7596 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z957,Z5229,Z957,Z957⟩,⟨Z1751,Z6218,Z1751,Z1751⟩,⟨Z2734,Z6912,Z2734,Z2734⟩,⟨Z3885,(R (R Z7781 u64 64) u99 99),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4015 u72 72),Z7825,(R u65 Z21 65)⟩,⟨(R u24 Z990 24),Z5302,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1826,Z6274,Z1826,Z1826⟩,⟨Z2787,(R Z6992 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4322,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1191,Z5532,Z1191,Z1191⟩,⟨(R u103 Z2019 103),Z6526,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z3066 60),Z7205,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4619,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z6666,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3434,Z7515,Z3434,Z3434⟩⟩,⟨⟨(R Z695 u16 16),Z5057,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),Z6102,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),Z6833,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3733,Z7706,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1007 24),Z5353,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1856,Z6372,Z1856,Z1856⟩,⟨(R u113 Z2921 113),Z7039,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z265,Z4399,Z265,Z265⟩,⟨(R u24 Z1212 24),Z5608,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2083,Z6558,Z2083,Z2083⟩,⟨(R Z3182 u64 64),Z7285,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4751 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1416 12),(R Z5996 u99 99),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2339 45),Z6704,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3491,(R Z7533 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5096,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1583 93),Z6146,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2602 113),Z6856,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3810,(R Z7734 u99 99),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4188,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,Z5406,Z1039,Z1039⟩,⟨(R u109 Z1905 109),(R Z6414 u99 99),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u106 Z2991 106),Z7092,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z300,Z4506,Z300,Z300⟩,⟨Z1304,Z5671,Z1304,Z1304⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6590 u99 99),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3263 u111 111),Z7351,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4793 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1441,(R Z6028 u64 64),Z1441,Z1441⟩,⟨(R u49 Z2498 49),Z6748,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3589,(R Z7551 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z923,Z5195,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2678 u124 124),(R Z6880 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3866,(R Z7767 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4256,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R (R Z5460 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1953,(R Z6448 u64 64),Z1953,Z1953⟩,⟨Z3042,Z7145,Z3042,Z3042⟩⟩,⟨⟨(R Z347 u72 72),Z4565,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1353,Z5759,Z1353,Z1353⟩,⟨Z2219,Z6624,Z2219,Z2219⟩,⟨Z3351,Z7390,Z3351,Z3351⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R (R Z4834 u56 56) u72 72) u120 120),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1490 93),Z6070,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),(R Z6797 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3645,(R Z7611 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z962,Z5237,Z962,Z962⟩,⟨(R u106 Z1756 106),(R Z6230 u64 64),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2757 u56 56),Z6946,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨(R Z3982 u72 72),(R (R Z7795 u64 64) u99 99),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4033 u56 56) u72 72) u120 120),(R Z7831 u64 64),(R u65 Z25 65)⟩,⟨(R u24 Z994 24),Z5314,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1830,Z6286,Z1830,Z1830⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z7002 u99 99),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4336,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z5547 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u111 111),(R Z6534 u99 99),(R (R u103 (R Z2028 u99 99) 103) u111 111),(R (R u103 (R Z2028 u99 99) 103) u111 111)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7226 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z455,Z4686,Z455,Z455⟩,⟨Z1401,Z5964,Z1401,Z1401⟩,⟨(R u45 Z2303 45),Z6674,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3452,Z7520,Z3452,Z3452⟩⟩,⟨⟨(R Z745 u16 16),Z5067,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z6116,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),Z6841,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3756,Z7715,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,Z5362,Z1018,Z1018⟩,⟨Z1860,Z6379,Z1860,Z1860⟩,⟨(R u113 Z2934 113),Z7057,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z270,Z4415,Z270,Z270⟩,⟨(R (R u24 Z1223 24) u56 56),Z5616,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u109 Z2121 109),(R Z6566 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7310,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1421 12),Z6004,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u112 Z2478 112),Z6720,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3500,(R (R Z7538 u64 64) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5132,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z6156,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),Z6860,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3818,Z7741,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4198,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5417,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z6422,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z3002 60),(R Z7119 u99 99),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z321,Z4512,Z321,Z321⟩,⟨Z1327,(R (R Z5703 u56 56) u120 120),Z1327,Z1327⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6598 u64 64) u99 99),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7356,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨Z564,(R Z4801 u72 72),Z564,Z564⟩,⟨(R (R Z1462 u76 76) u124 124),Z6036,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2508 113),(R Z6755 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,(R Z7556 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z931,(R (R Z5204 u56 56) u120 120),Z931,Z931⟩,⟨Z1712,(R Z6200 u99 99),Z1712,Z1712⟩,⟨(R u49 Z2682 49),Z6890,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3875,(R Z7772 u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4274,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5472,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1962,(R Z6500 u99 99),Z1962,Z1962⟩,⟨(R Z3046 u124 124),Z7156,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4576 u56 56) u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1358 u94 94),Z5778,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2238 u111 111),Z6634,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4853 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z6078,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2525 49),(R Z6805 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3658,Z7625,Z3658,Z3658⟩⟩,⟨⟨Z970,Z5248,Z970,Z970⟩,⟨(R Z1787 u39 39),Z6244,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2769,Z6951,Z2769,Z2769⟩,⟨(R Z3991 u72 72),Z7800,(R Z3991 u72 72),(R Z3991 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4002 u72 72),Z7810,(R u1 Z4 1)⟩,⟨Z981,(R (R Z5264 u56 56) u120 120),Z981,Z981⟩,⟨Z1819,(R Z6260 u99 99),Z1819,Z1819⟩,⟨Z2780,(R Z6958 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z164,Z4306,Z164,Z164⟩,⟨(R u24 Z1154 24),(R (R Z5504 u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1972 u110 110),Z6512,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3051,(R Z7169 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u24 Z369 24),Z4588,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1370,(R (R Z5812 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u12 Z2251 12),(R Z6652 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4866 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z6088,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),Z6812,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3690,Z7691,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4043 u72 72),Z7844,(R u65 Z30 65)⟩,⟨Z999,(R (R Z5336 u56 56) u120 120),Z999,Z999⟩,⟨Z1835,Z6352,Z1835,Z1835⟩,⟨(R u103 Z2830 103),Z7016,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z244,Z4362,Z244,Z244⟩,⟨Z1200,(R (R Z5583 u56 56) u120 120),Z1200,Z1200⟩,⟨(R (R Z2053 u39 39) u56 56),Z6544,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7257 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4715 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1408,Z5978,Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z6684,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,Z7525,Z3460,Z3460⟩⟩,⟨⟨(R u80 Z755 80),Z5079,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),Z6132,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),(R Z6849 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3774,(R Z7722 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4155,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R (R Z5378 u56 56) u120 120),Z1029,Z1029⟩,⟨(R Z1865 u99 99),Z6390,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u60 Z2957 60),Z7085,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z293,Z4466,Z293,Z293⟩,⟨(R u29 Z1266 29),Z5652,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2166 106),(R Z6576 u99 99),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3234 u64 64),Z7318,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z551,(R Z4775 u72 72),Z551,Z551⟩,⟨(R u12 Z1427 12),Z6014,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u49 Z2490 49),Z6731,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3546,Z7543,Z3546,Z3546⟩⟩,⟨⟨Z904,(R (R Z5153 u56 56) u120 120),Z904,Z904⟩,⟨Z1639,(R Z6168 u64 64),Z1639,Z1639⟩,⟨(R u60 Z2648 60),Z6865,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3854,(R Z7747 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4239 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,Z5434,Z1091,Z1091⟩,⟨Z1940,Z6432,Z1940,Z1940⟩,⟨(R u60 Z3009 60),Z7130,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z340,(R (R Z4538 u56 56) u120 120),Z340,Z340⟩,⟨Z1336,(R (R Z5721 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2206,Z6608,Z2206,Z2206⟩,⟨Z3325,Z7370,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z574 12),(R Z4811 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1470 29),Z6052,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2513 113),(R Z6763 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,Z7586,Z3632,Z3632⟩⟩,⟨⟨Z941,Z5220,Z941,Z941⟩,⟨(R Z1736 u42 42),Z6212,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2719 113),Z6907,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3881,(R Z7777 u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4009 u72 72),Z7820,(R u1 Z18 1)⟩,⟨Z986,Z5275,Z986,Z986⟩,⟨Z1823,Z6268,Z1823,Z1823⟩,⟨(R Z2784 u120 120),Z6984,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4316,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1167,Z5526,Z1167,Z1167⟩,⟨(R u103 Z2006 103),Z6520,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u60 Z3060 60),Z7181,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4608 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,Z5862,Z1384,Z1384⟩,⟨(R u106 Z2270 106),Z6660,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3401,Z7512,Z3401,Z3401⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4890 u56 56) u72 72) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z6096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),(R Z6830 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3719,(R Z7703 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4124,(R Z7848 u64 64),Z35⟩,⟨Z1003,Z5343,Z1003,Z1003⟩,⟨Z1840,(R Z6366 u99 99),Z1840,Z1840⟩,⟨(R Z2835 u120 120),Z7029,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z261,Z4379,Z261,Z261⟩,⟨(R u24 Z1206 24),Z5598,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6552,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z3158,(R Z7271 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u106 Z505 106),Z4730,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1412,Z5990,Z1412,Z1412⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6694,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3467,(R Z7530 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z5089,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨(R u93 Z1580 93),Z6140,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2589 49),(R Z6853 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3799,Z7730,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4183,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),(R (R Z5386 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1869 u99 99),Z6408,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u106 Z2982 106),Z7089,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z297 u72 72),Z4490,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),Z5666,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2177 106),(R Z6584 u99 99),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3258 u111 111),(R Z7344 u99 99),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z557,(R Z4785 u72 72),Z557,Z557⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6022,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u49 Z2494 49),Z6744,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3572,Z7548,Z3572,Z3572⟩⟩,⟨⟨Z920,(R (R Z5188 u56 56) u120 120),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6182,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6876,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3860,(R Z7758 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4248,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1108 24),Z5448,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1948,Z6440,Z1948,Z1948⟩,⟨Z3037,(R Z7138 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u103 Z344 103),Z4553,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1347,(R (R Z5749 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2211,Z6616,Z2211,Z2211⟩,⟨Z3337,Z7381,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1477 29),Z6064,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2517 113),Z6771,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,(R Z7597 u99 99),Z3641,Z3641⟩⟩,⟨⟨Z958,(R (R Z5231 u56 56) u120 120),Z958,Z958⟩,⟨(R u106 Z1752 106),Z6220,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2742,Z6918,Z2742,Z2742⟩,⟨Z3886,(R (R Z7786 u64 64) u99 99),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4016 u72 72),(R Z7826 u64 64),(R u65 Z22 65)⟩,⟨Z991,(R (R Z5308 u56 56) u120 120),Z991,Z991⟩,⟨Z1827,Z6278,Z1827,Z1827⟩,⟨Z2805,Z6994,Z2805,Z2805⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4327,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1192,(R (R Z5538 u56 56) u120 120),Z1192,Z1192⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u111 111),Z6528,(R (R u103 (R Z2024 u99 99) 103) u111 111),(R (R u103 (R Z2024 u99 99) 103) u111 111)⟩,⟨(R u60 Z3067 60),(R Z7206 u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z6668,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3436,Z7516,Z3436,Z3436⟩⟩,⟨⟨(R u80 Z708 80),Z5058,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1509 29),Z6104,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R Z6838 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3735,Z7707,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4135,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),Z5357,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1857,Z6374,Z1857,Z1857⟩,⟨(R u113 Z2927 113),Z7045,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z267,(R (R Z4406 u56 56) u120 120),Z267,Z267⟩,⟨(R u24 Z1213 24),Z5611,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6560,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3183,(R Z7289 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u12 Z517 12),(R Z4752 u72 72),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u60 Z1417 60),Z5998,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2394 45),(R Z6708 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3495,(R Z7535 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5098 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z6148,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),Z6857,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3811,(R Z7735 u99 99),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4190,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),Z5407,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6416 u99 99),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u106 Z2992 106),Z7093,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z302,Z4508,Z302,Z302⟩,⟨Z1307,(R (R Z5676 u56 56) u120 120),Z1307,Z1307⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6592 u99 99),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u112 Z3293 112),(R Z7352 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4795 u56 56) u72 72) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1444,Z6030,Z1444,Z1444⟩,⟨(R u49 Z2505 49),Z6750,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,Z7553,Z3591,Z3591⟩⟩,⟨⟨Z926,Z5196,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6194,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6883 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3868,(R Z7769 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4257,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z5464,Z1140,Z1140⟩,⟨Z1954,Z6494,Z1954,Z1954⟩,⟨Z3043,(R Z7151 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z354,Z4566,Z354,Z354⟩,⟨(R Z1354 u94 94),Z5760,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2225,(R Z6628 u64 64),Z2225,Z2225⟩,⟨Z3352,(R Z7394 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4839 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1491 93),Z6072,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2522,Z6798,Z2522,Z2522⟩,⟨Z3649,Z7614,Z3649,Z3649⟩⟩,⟨⟨Z967,(R (R Z5243 u56 56) u120 120),Z967,Z967⟩,⟨Z1761,(R Z6232 u64 64),Z1761,Z1761⟩,⟨(R Z2758 u56 56),Z6948,(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨(R Z3983 u72 72),(R (R Z7796 u64 64) u99 99),(R Z3983 u72 72),(R Z3983 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4034 u56 56) u72 72) u120 120),(R Z7832 u64 64),(R u65 Z26 65)⟩,⟨(R u24 Z995 24),Z5317,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1831,Z6288,Z1831,Z1831⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z7003 u99 99),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4348,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z5549,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 (R Z2029 u99 99) 103) u111 111),(R Z6536 u99 99),(R (R u103 (R Z2029 u99 99) 103) u111 111),(R (R u103 (R Z2029 u99 99) 103) u111 111)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7240,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z459,Z4687,Z459,Z459⟩,⟨Z1402,Z5966,Z1402,Z1402⟩,⟨(R u45 Z2304 45),Z6676,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3454,(R Z7521 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5069 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),Z6118,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3763,Z7716,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R (R Z5369 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1861,Z6380,Z1861,Z1861⟩,⟨(R u113 Z2939 113),Z7060,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z281,Z4427,Z281,Z281⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z5621 u56 56) u120 120),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u109 Z2122 109),(R Z6568 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7311 u99 99),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z524,(R Z4768 u72 72),Z524,Z524⟩,⟨(R u60 Z1422 60),Z6006,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u112 (R u80 Z2479 80) 112),Z6723,(R u112 (R u80 Z2479 80) 112),(R u112 (R u80 Z2479 80) 112)⟩,⟨Z3501,Z7539,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5134 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z6158,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),Z6861,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3821,Z7742,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4206,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5418,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z6424,Z1924,Z1924⟩,⟨(R u60 Z3003 60),Z7120,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z322 u39 39),Z4515,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1328,(R (R Z5704 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2189,(R (R Z6600 u64 64) u99 99),Z2189,Z2189⟩,⟨Z3317,(R Z7361 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z567 12),(R Z4803 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6038,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u113 Z2509 113),Z6756,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,Z7559,Z3616,Z3616⟩⟩,⟨⟨Z932,Z5212,Z932,Z932⟩,⟨Z1725,Z6202,Z1725,Z1725⟩,⟨Z2705,(R Z6892 u99 99),Z2705,Z2705⟩,⟨Z3876,(R Z7773 u99 99),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,Z4276,Z141,Z141⟩,⟨(R Z1146 u94 94),Z5475,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1963,Z6502,Z1963,Z1963⟩,⟨(R Z3047 u124 124),(R Z7157 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z360,Z4583,Z360,Z360⟩,⟨(R Z1359 u94 94),(R (R Z5784 u56 56) u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R (R Z2240 u99 99) u111 111),Z6638,(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3372,Z7491,Z3372,Z3372⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z6080,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2526 49),Z6807,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3672,(R Z7626 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z971,Z5252,Z971,Z971⟩,⟨(R Z1788 u39 39),Z6252,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2770,Z6952,Z2770,Z2770⟩,⟨(R Z3992 u72 72),Z7801,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4003 u72 72),(R Z7811 u64 64),(R u1 Z6 1)⟩,⟨Z983,Z5268,Z983,Z983⟩,⟨Z1820,Z6262,Z1820,Z1820⟩,⟨(R Z2781 u120 120),Z6960,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z177,Z4310,Z177,Z177⟩,⟨(R u24 Z1155 24),(R (R Z5505 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1974 u110 110),Z6514,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u60 Z3054 60),(R Z7172 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u24 Z372 24),Z4599,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1380,(R (R Z5813 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6654,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3384,Z7498,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4867 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z6090,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),Z6815,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3691,(R Z7696 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4046 u72 72),(R Z7845 u64 64),(R u65 Z31 65)⟩,⟨(R u24 Z1000 24),Z5340,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1836,Z6358,Z1836,Z1836⟩,⟨Z2831,Z7017,Z2831,Z2831⟩⟩,⟨⟨Z247,Z4366,Z247,Z247⟩,⟨(R u24 Z1202 24),Z5587,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R (R Z2054 u39 39) u48 48) u56 56),Z6546,(R (R (R Z2054 u39 39) u48 48) u56 56),(R (R (R Z2054 u39 39) u48 48) u56 56)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7258 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z502,(R (R Z4718 u56 56) u120 120),Z502,Z502⟩,⟨Z1409,Z5980,Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R Z6688 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,Z7527,Z3462,Z3462⟩⟩,⟨⟨(R u80 Z756 80),Z5082,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R Z6134 u99 99),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R Z6850 u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3793,Z7725,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4167,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,Z5380,Z1030,Z1030⟩,⟨(R Z1866 u99 99),Z6394,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u60 Z2959 60),(R Z7086 u99 99),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z294 u72 72),Z4467,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z5653,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2170 106),(R Z6578 u99 99),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3235 u64 64),(R Z7319 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z554,(R Z4778 u72 72),Z554,Z554⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6016,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u49 Z2491 49),Z6737,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3547,Z7544,Z3547,Z3547⟩⟩,⟨⟨Z906,(R (R Z5161 u56 56) u120 120),Z906,Z906⟩,⟨(R u80 Z1642 80),Z6170,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2651 u56 56),(R Z6868 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3856,Z7748,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4240 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R (R Z5439 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1943,Z6434,Z1943,Z1943⟩,⟨Z3015,Z7131,Z3015,Z3015⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4539 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1337,(R (R Z5739 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2207,Z6610,Z2207,Z2207⟩,⟨Z3327,Z7371,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z575 12),(R Z4812 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1471 29),Z6058,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2514 113),Z6766,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,(R Z7587 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z953,Z5223,Z953,Z953⟩,⟨(R Z1737 u42 42),Z6214,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2720 113),(R Z6908 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3882,(R Z7778 u99 99),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4010 u72 72),Z7821,(R u65 Z19 65)⟩,⟨Z988,(R (R Z5281 u56 56) u120 120),Z988,Z988⟩,⟨Z1824,Z6270,Z1824,Z1824⟩,⟨Z2785,Z6985,Z2785,Z2785⟩⟩,⟨⟨(R Z190 u72 72),Z4318,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1186,(R (R Z5528 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u103 Z2007 103),Z6522,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 Z3061 60),(R Z7187 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z429,Z4614,Z429,Z429⟩,⟨Z1385,(R (R Z5871 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u112 Z2273 112),Z6662,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3432,(R Z7513 u99 99),Z3432,Z3432⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4899 u56 56) u72 72) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),(R Z6098 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2551 113),Z6831,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3722,(R (R Z7704 u64 64) u99 99),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4126,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R (R Z5348 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1843,(R Z6368 u99 99),Z1843,Z1843⟩,⟨Z2893,(R Z7030 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z262,Z4384,Z262,Z262⟩,⟨(R u24 Z1207 24),(R (R Z5604 u56 56) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6554,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R Z3180 u64 64),(R Z7277 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z506 u76 76),Z4731,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,Z5992,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6696,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3488,(R Z7531 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z5092,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u93 Z1581 93),Z6142,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),(R Z6854 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3800,(R Z7731 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4186,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),Z5389,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1870,Z6410,Z1870,Z1870⟩,⟨(R u106 Z2989 106),Z7090,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z298,Z4492,Z298,Z298⟩,⟨(R u93 Z1293 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2178 106),(R Z6586 u99 99),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3260 u111 111),Z7345,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z558,(R Z4789 u72 72),Z558,Z558⟩,⟨(R u60 (R u12 Z1433 12) 60),Z6024,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u49 Z2495 49),Z6745,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3574,Z7549,Z3574,Z3574⟩⟩,⟨⟨Z921,(R (R Z5189 u56 56) u120 120),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6184,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6877 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3861,Z7761,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4250,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),(R (R Z5450 u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1950,Z6442,Z1950,Z1950⟩,⟨Z3038,(R Z7139 u99 99),Z3038,Z3038⟩⟩,⟨⟨(R u103 Z345 103),Z4555,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1348,Z5755,Z1348,Z1348⟩,⟨Z2212,Z6618,Z2212,Z2212⟩,⟨Z3339,(R Z7382 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z585 12),(R Z4824 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1483 29),(R Z6066 u99 99),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2518 113),Z6772,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3642,(R Z7598 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z959,Z5235,Z959,Z959⟩,⟨(R u106 Z1753 106),Z6224,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2743,Z6924,Z2743,Z2743⟩,⟨(R Z3978 u72 72),(R Z7789 u99 99),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4027 u72 72),(R Z7829 u64 64),(R u65 Z23 65)⟩,⟨Z992,(R (R Z5309 u56 56) u120 120),Z992,Z992⟩,⟨Z1828,Z6280,Z1828,Z1828⟩,⟨(R Z2809 u56 56),Z6995,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z194,Z4333,Z194,Z194⟩,⟨Z1193,Z5542,Z1193,Z1193⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u111 111),(R Z6530 u64 64),(R (R u103 (R Z2025 u99 99) 103) u111 111),(R (R u103 (R Z2025 u99 99) 103) u111 111)⟩,⟨(R u60 Z3068 60),Z7207,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4678 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z5960,Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R Z6670 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3437,Z7518,Z3437,Z3437⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z5061,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u29 Z1510 29),Z6106,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2555 113),(R Z6839 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3738,(R Z7711 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4136,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R (R Z5359 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1858,Z6377,Z1858,Z1858⟩,⟨(R u113 Z2928 113),(R Z7052 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z268,(R (R Z4407 u56 56) u120 120),Z268,Z268⟩,⟨(R u24 Z1215 24),(R (R Z5613 u56 56) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6562,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3195,Z7307,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z518 12),(R Z4753 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),Z6000,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2395 45),(R Z6712 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3496,(R Z7536 u99 99),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5111 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z6150,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2605 113),Z6858,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3813,(R Z7738 u99 99),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z87,Z4192,Z87,Z87⟩,⟨(R Z1041 u88 88),(R (R Z5413 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6418,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2994 u124 124),(R Z7094 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z305,Z4510,Z305,Z305⟩,⟨Z1321,(R (R Z5694 u56 56) u120 120),Z1321,Z1321⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6594 u99 99),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u112 Z3300 112),(R Z7353 u99 99),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4799 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1450,Z6034,Z1450,Z1450⟩,⟨(R u113 Z2506 113),Z6751,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,Z7554,Z3613,Z3613⟩⟩,⟨⟨Z927,Z5198,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6196,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6885,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3873,(R Z7770 u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4258,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5467,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1956,Z6496,Z1956,Z1956⟩,⟨Z3044,Z7152,Z3044,Z3044⟩⟩,⟨⟨(R u24 Z356 24),Z4568,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1355 u94 94),(R (R Z5775 u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R Z2236 u99 99) u111 111),Z6630,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3353,(R Z7396 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z4845 u56 56) u72 72) u120 120),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1492 93),Z6074,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),Z6799,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3651,(R Z7617 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z968,Z5246,Z968,Z968⟩,⟨Z1773,Z6238,Z1773,Z1773⟩,⟨(R Z2760 u56 56),Z6949,(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨(R Z3988 u72 72),Z7797,(R Z3988 u72 72),(R Z3988 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4035 u56 56) u72 72) u120 120),Z7835,(R u65 Z27 65)⟩,⟨(R u24 Z996 24),Z5318,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1832,(R Z6290 u64 64),Z1832,Z1832⟩,⟨(R u103 Z2827 103),(R (R Z7008 u64 64) u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4354 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R (R Z5555 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z6538,Z2030,Z2030⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7241,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z460 12),Z4690,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1404,Z5968,Z1404,Z1404⟩,⟨(R u45 Z2305 45),Z6678,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3455,(R Z7522 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R Z747 u16 16),Z5072,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z6120,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z6845,Z2575,Z2575⟩,⟨Z3765,(R Z7717 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4149,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5371,Z1023,Z1023⟩,⟨Z1862,Z6382,Z1862,Z1862⟩,⟨Z2942,Z7066,Z2942,Z2942⟩⟩,⟨⟨Z283,Z4446,Z283,Z283⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z5639 u56 56) u120 120),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u109 Z2128 109),(R Z6570 u99 99),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7312,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z525,(R Z4769 u72 72),Z525,Z525⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6008,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u112 (R u80 Z2480 80) 112),Z6724,(R u112 (R u80 Z2480 80) 112),(R u112 (R u80 Z2480 80) 112)⟩,⟨Z3505,Z7540,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5137,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z6160,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2626 u99 99),(R Z6862 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3824,Z7743,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4216,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5422,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1925,Z6426,Z1925,Z1925⟩,⟨(R u60 Z3004 60),Z7121,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z323 u39 39),Z4516,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1329,Z5707,Z1329,Z1329⟩,⟨Z2197,Z6602,Z2197,Z2197⟩,⟨Z3318,(R Z7362 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z568 12),(R Z4804 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6046,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u113 Z2510 113),Z6757,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,(R Z7560 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z933,Z5213,Z933,Z933⟩,⟨(R Z1733 u42 42),Z6204,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2708 113),Z6894,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3878,(R Z7774 u99 99),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4280,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5477 u56 56) u120 120),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1966,Z6504,Z1966,Z1966⟩,⟨(R Z3048 u124 124),(R Z7162 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u24 Z363 24),Z4584,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1360,(R (R Z5785 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R Z2241 u99 99) u111 111),Z6640,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3373,(R Z7492 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4859 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1496 93),Z6082,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2527 49),(R Z6809 u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3675,(R Z7629 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z972,(R (R Z5254 u56 56) u120 120),Z972,Z972⟩,⟨Z1789,Z6254,Z1789,Z1789⟩,⟨Z2777,Z6953,Z2777,Z2777⟩,⟨(R Z3994 u72 72),(R Z7802 u64 64),(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4006 u72 72),(R Z7816 u64 64),(R u1 Z7 1)⟩,⟨Z984,Z5271,Z984,Z984⟩,⟨Z1821,Z6264,Z1821,Z1821⟩,⟨(R Z2782 u120 120),(R Z6970 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z183,Z4312,Z183,Z183⟩,⟨(R u24 Z1156 24),Z5508,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z1975 u110 110),Z6516,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u60 Z3055 60),Z7177,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4605 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1381,(R (R Z5858 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6656,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3385,Z7499,Z3385,Z3385⟩⟩,⟨⟨Z671,(R Z4870 u72 72),Z671,Z671⟩,⟨(R u29 Z1503 29),Z6092,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R Z6817 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3716,(R Z7697 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4047 u72 72),Z7846,(R u65 Z32 65)⟩,⟨(R u24 Z1001 24),Z5341,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1837,Z6360,Z1837,Z1837⟩,⟨(R u103 Z2832 103),Z7020,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z255,Z4370,Z255,Z255⟩,⟨(R u24 Z1203 24),Z5592,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),Z6548,(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7264 u64 64) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4719 u56 56) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1410,Z5986,Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6690,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,Z7528,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5084 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),(R Z6136 u99 99),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),(R Z6851 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3794,(R Z7726 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4174 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5381,Z1031,Z1031⟩,⟨(R Z1867 u99 99),(R Z6400 u64 64),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u106 Z2978 106),Z7087,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z295 u72 72),Z4471,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z5657,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2171 106),(R Z6580 u99 99),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3237,(R Z7323 u99 99),Z3237,Z3237⟩⟩,⟨⟨Z555,(R (R (R Z4780 u56 56) u72 72) u120 120),Z555,Z555⟩,⟨(R u12 Z1430 12),Z6018,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u49 Z2492 49),(R Z6739 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3564,(R Z7545 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z907,(R (R Z5179 u56 56) u120 120),Z907,Z907⟩,⟨(R u80 Z1651 80),Z6172,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2664,(R Z6873 u64 64),Z2664,Z2664⟩,⟨Z3858,Z7749,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4246,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1096 24),Z5442,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1946,Z6436,Z1946,Z1946⟩,⟨Z3018,(R Z7136 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u103 Z342 103),Z4546,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1341,Z5742,Z1341,Z1341⟩,⟨Z2209,Z6612,Z2209,Z2209⟩,⟨Z3328,Z7375,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z579 12),(R Z4816 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1472 29),Z6060,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2515 113),Z6768,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,Z7589,Z3635,Z3635⟩⟩,⟨⟨Z954,Z5225,Z954,Z954⟩,⟨(R u106 Z1749 106),Z6216,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2731,Z6909,Z2731,Z2731⟩,⟨Z3883,(R Z7780 u99 99),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4012 u72 72),(R Z7822 u64 64),(R u65 Z20 65)⟩,⟨Z989,(R (R Z5299 u56 56) u120 120),Z989,Z989⟩,⟨Z1825,Z6272,Z1825,Z1825⟩,⟨(R Z2786 u120 120),Z6987,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z191 u76 76),Z4319,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1187,Z5531,Z1187,Z1187⟩,⟨(R u103 Z2013 103),Z6524,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u60 Z3062 60),Z7202,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4615,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5954,Z1388,Z1388⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6664,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3433,Z7514,Z3433,Z3433⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),(R Z6100 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2552 113),Z6832,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3724,Z7705,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),Z5352,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1855,Z6370,Z1855,Z1855⟩,⟨(R u49 Z2895 49),(R Z7033 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z263,Z4388,Z263,Z263⟩,⟨(R u24 Z1209 24),Z5607,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u112 Z2067 112),Z6556,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3181 u64 64),(R Z7282 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨Z1414,(R Z5994 u99 99),Z1414,Z1414⟩,⟨(R u45 Z2338 45),(R Z6700 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3489,(R Z7532 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z5093,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u93 Z1582 93),Z6144,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2591 49),(R (R Z6855 u64 64) u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3808,(R Z7733 u99 99),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4187,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R Z5404 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6412,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2990,Z7091,Z2990,Z2990⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4498 u56 56) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1299 93),Z5670,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2182 106),(R Z6588 u99 99),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3261 u111 111),Z7346,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4790 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1440,(R Z6026 u64 64),Z1440,Z1440⟩,⟨(R u49 Z2497 49),(R Z6747 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3575,Z7550,Z3575,Z3575⟩⟩,⟨⟨Z922,Z5193,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2677 u120 120),Z6878,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3864,(R Z7762 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4254,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5454,Z1114,Z1114⟩,⟨Z1951,Z6444,Z1951,Z1951⟩,⟨Z3041,(R (R Z7144 u64 64) u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u103 Z346 103),Z4556,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1349,(R (R Z5757 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2215,Z6620,Z2215,Z2215⟩,⟨Z3341,(R Z7387 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4828 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z6068 u99 99),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),(R Z6778 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,(R (R Z7604 u64 64) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z960,Z5236,Z960,Z960⟩,⟨(R u106 Z1755 106),Z6228,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2754,Z6930,Z2754,Z2754⟩,⟨(R Z3979 u72 72),(R (R Z7790 u64 64) u99 99),(R Z3979 u72 72),(R Z3979 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4028 u72 72),Z7830,(R u65 Z24 65)⟩,⟨Z993,Z5313,Z993,Z993⟩,⟨Z1829,Z6284,Z1829,Z1829⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7001 u99 99),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4334,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1194,Z5545,Z1194,Z1194⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6532 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u60 Z3072 60),Z7209,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4679 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5962,Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R Z6672 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3451,Z7519,Z3451,Z3451⟩⟩,⟨⟨Z724,Z5064,Z724,Z724⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3741,Z7712,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,Z5361,Z1017,Z1017⟩,⟨Z1859,Z6378,Z1859,Z1859⟩,⟨(R u113 Z2933 113),Z7054,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z269,(R (R Z4408 u56 56) u120 120),Z269,Z269⟩,⟨(R u24 Z1218 24),Z5615,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6564,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z3205 u110 110),Z7309,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4758 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u60 Z1420 60),Z6002,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2398 45),Z6714,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3498,(R Z7537 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5123 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z6154,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2612 113),Z6859,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3816,(R (R Z7740 u64 64) u99 99),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z88,Z4194,Z88,Z88⟩,⟨Z1042,(R (R Z5414 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6420,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2999,(R Z7106 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z308,Z4511,Z308,Z308⟩,⟨Z1322,Z5696,Z1322,Z1322⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6596 u99 99),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u112 Z3306 112),Z7354,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4800 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1460 u76 76),Z6035,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2507 113),Z6753,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,Z7555,Z3614,Z3614⟩⟩,⟨⟨Z930,Z5202,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6198 u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,Z6887,Z2681,Z2681⟩,⟨Z3874,(R Z7771 u99 99),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4266,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5469 u56 56) u120 120),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1957,(R Z6498 u99 99),Z1957,Z1957⟩,⟨Z3045,Z7153,Z3045,Z3045⟩⟩,⟨⟨Z357,(R (R Z4575 u56 56) u120 120),Z357,Z357⟩,⟨(R Z1356 u94 94),Z5777,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R Z2237 u99 99) u111 111),Z6632,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3357,(R Z7397 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4849 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1493 93),Z6076,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),Z6803,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3656,(R Z7622 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z969,Z5247,Z969,Z969⟩,⟨(R Z1786 u39 39),Z6242,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2768,(R Z6950 u99 99),Z2768,Z2768⟩,⟨(R Z3990 u72 72),Z7798,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4036 u56 56) u72 72) u120 120),Z7840,(R u65 Z28 65)⟩,⟨Z997,(R (R Z5323 u56 56) u120 120),Z997,Z997⟩,⟨Z1833,(R Z6292 u64 64),Z1833,Z1833⟩,⟨Z2828,Z7009,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4355 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R (R Z5573 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2043,Z6540,Z2043,Z2043⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7247 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z471 12),Z4691,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1406,Z5974,Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z6680,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3456,Z7523,Z3456,Z3456⟩⟩,⟨⟨(R Z748 u16 16),Z5076,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),Z6128,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),(R Z6847 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3767,Z7720,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4151,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,Z5373,Z1024,Z1024⟩,⟨Z1863,Z6384,Z1863,Z1863⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩,⟨⟨Z290,(R (R Z4454 u56 56) u120 120),Z290,Z290⟩,⟨Z1254,(R (R Z5648 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u106 Z2164 106),(R Z6572 u99 99),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3211,Z7313,Z3211,Z3211⟩⟩,⟨⟨Z531,(R Z4770 u72 72),Z531,Z531⟩,⟨(R u12 Z1425 12),Z6010,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u112 (R u80 Z2481 80) 112),Z6726,(R u112 (R u80 Z2481 80) 112),(R u112 (R u80 Z2481 80) 112)⟩,⟨Z3506,Z7541,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5144 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z6164,Z1606,Z1606⟩,⟨Z2628,Z6863,Z2628,Z2628⟩,⟨Z3825,Z7745,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4220,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z6428,Z1936,Z1936⟩,⟨(R u60 Z3005 60),(R Z7127 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z324 u39 39),Z4519,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1330,(R (R Z5713 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2198,Z6604,Z2198,Z2198⟩,⟨Z3319,(R Z7364 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z569 12),(R Z4807 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6048,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u113 Z2511 113),Z6759,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,Z7562,Z3619,Z3619⟩⟩,⟨⟨Z934,Z5216,Z934,Z934⟩,⟨(R Z1734 u42 42),Z6208,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2713 113),(R Z6900 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3879,(R (R Z7775 u64 64) u99 99),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4292,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1148,Z5479,Z1148,Z1148⟩,⟨Z1969,Z6508,Z1969,Z1969⟩,⟨(R Z3049 u124 124),Z7165,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4586,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1368,Z5788,Z1368,Z1368⟩,⟨Z2242,Z6644,Z2242,Z2242⟩,⟨Z3375,Z7493,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4862 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z6084,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2528 49),Z6810,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3679,(R Z7688 u99 99),Z3679,Z3679⟩⟩,⟨⟨Z979,Z5257,Z979,Z979⟩,⟨(R Z1791 u39 39),Z6256,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2778,Z6955,Z2778,Z2778⟩,⟨(R Z3996 u72 72),(R Z7807 u64 64),(R Z3996 u72 72),(R Z3996 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38160 ok38160)
