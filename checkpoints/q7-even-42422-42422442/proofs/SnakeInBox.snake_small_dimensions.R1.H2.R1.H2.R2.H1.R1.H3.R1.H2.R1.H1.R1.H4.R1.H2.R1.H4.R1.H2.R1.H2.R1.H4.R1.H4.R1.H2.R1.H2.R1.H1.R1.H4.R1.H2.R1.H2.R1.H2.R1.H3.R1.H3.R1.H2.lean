import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s31341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878294295977984016) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 7896107275837910876200) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 17181925614) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 114354578456608) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 40134926082057) (lf 1008900880973979692) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 9298122882434240004148) (lf 59926403915789) (lf 59926403915789)) (node (lf 183623811153934) (lf 936823494652919816) (lf 183623811153934) (lf 183623811153934)) (node (lf 7986798679) (lf 8560181053094384680996) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143082831881) (lf 6715299469142098378768) (lf 18143082831881) (lf 18143082831881)) (node (lf 99517816152213) (lf 1130481581190922252) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 9076861010750892507148) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 130855843004472) (lf 3162383) (lf 3162383))) (node (node (lf 100615582834835) (lf 9297915701458217795608) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559213) (lf 1130537657895387172) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 1153035863748902932) (lf 942183) (lf 942183)) (lf 3375445))) (node (node (node (lf 1335443) (lf 1134986279256350736) (lf 1335443) (lf 1335443)) (node (lf 10847144912192706764834) (lf 8264952087519248678956) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128107132035269) (lf 666607515399782408) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639725) (lf 1107994367903711264) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110511187435657) (lf 1135006073083625524) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 7896161326730020814902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448785) (lf 8707908112678497615880) (lf 5436448785) (lf 5436448785)) (node (lf 2007273) (lf 96768163774502) (lf 2007273) (lf 2007273))) (node (node (lf 114908697059465) (lf 7527046280379342618640) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 1130512367651176462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008923978503880856) (lf 7305649321597894688782) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3490077) (lf 1153035866970128452) (lf 3490077) (lf 3490077))) (node (node (lf 31338296188951) (lf 7084369463003828371480) (lf 31338296188951) (lf 31338296188951)) (node (lf 141300197728433) (lf 138001998282822) (lf 141300197728433) (lf 141300197728433)) (node (lf 8929278100447367282850) (lf 6125057705276382412822) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 918841536568459288) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 8265042159511796252716) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 882780298318970888) (lf 1679437) (lf 1679437)) (node (lf 24696914000) (lf 17181818912) (lf 24696914000) (lf 24696914000))) (node (node (lf 5167521805) (lf 1008913531800387648) (lf 5167521805) (lf 5167521805)) (node (lf 130853696225422) (lf 8265105220901695832128) (lf 130853696225422) (lf 130853696225422)) (node (lf 8929188018558074372242) (lf 675616913677795340) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445872513900345131196) (lf 15973351480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161191059) (lf 7822239221555506102288) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 1130538756333289492) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 891794094777696276) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 8707908152260916215888) (lf 3457325) (lf 3457325))) (node (node (lf 1279072873855746060) (lf 8265060162915189489688) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 55531042086981) (lf 17181925432) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 1153035863883120662) (lf 16443613413) (lf 16443613413)) (lf 3457393))) (node (node (node (lf 4764917767) (lf 954855490918711336) (lf 4764917767) (lf 4764917767)) (node (lf 792726454291169416) (lf 7527136372163099492404) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724033677) (lf 792724803009429512) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549875) (lf 1062946280089419812) (lf 16980549875) (lf 16980549875))) (node (node (lf 918828891447050372) (lf 1135019267223158860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 1130480481410842632) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 96766418944012) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 1099005864239333480) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283283) (lf 7896125277042280857616) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 138002668584992) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 1062946279015677972) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 53328528744465) (lf 7527082322370501181480) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 1130531063778312272) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1044926379994693664) (lf 15638257831) (lf 15638257831)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 878300893047848976) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 8265060171711282511912) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101532530700077023240) (lf 5460866824533992112136) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040943819) (lf 134148203675680) (lf 16040943819) (lf 16040943819))) (node (node (lf 79791760605869320014209030) (lf 819754099167117364) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532865973856059404) (lf 7822284278442500816950) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223437) (lf 1098953083654176776) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 1153030367264423972) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361882121) (lf 7822104113566684741648) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 138000521592844) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843415) (lf 675618011578810382) (lf 1843415) (lf 1843415)) (node (lf 3522833) (lf 140753058463800) (lf 3522833) (lf 3522833))) (node (node (lf 100615582834823) (lf 7527046284777389129752) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091053) (lf 137999849816102) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 140753461477396) (lf 1990885) (lf 1990885)) (lf 3408215))) (node (node (node (lf 872488965) (lf 878294296514854936) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 7527091331768779194412) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 8559955857719852957704) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 130855843004448) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7379382255801213173892) (lf 1008906378532118582) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879669927) (lf 7527172407557188288576) (lf 11879669927) (lf 11879669927)) (node (lf 114912724066449) (lf 140753461379080) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056435) (lf 1044926379994841126) (lf 2056435) (lf 2056435))) (node (node (lf 114910844559501) (lf 9297933711458680799248) (lf 114910844559501) (lf 114910844559501)) (node (lf 100617327796375) (lf 138004682358798) (lf 100617327796375) (lf 100617327796375)) (node (lf 190221686292554) (lf 9002749776382260445198) (lf 190221686292554) (lf 190221686292554)) (node (lf 3260709) (lf 9076861041537218084932) (lf 3260709) (lf 3260709))) (node (node (lf 31337759285257) (lf 9297978751853001097240) (lf 31337759285257) (lf 31337759285257)) (node (lf 17181450416) (lf 16846274736) (lf 17181450416) (lf 17181450416)) (node (lf 7047258181) (lf 7305649325995941199894) (lf 7047258181) (lf 7047258181)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 1008889885857701912) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 7896161321232462676012) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 1062924286098145288) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 792724804888477732) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000834017446539126980612) (lf 954873083104755784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 8265060189303468556360) (lf 11879686289) (lf 11879686289)) (node (lf 51132995510293) (lf 76969572302860) (lf 51132995510293) (lf 51132995510293)) (node (lf 3129462) (lf 1044942877501489220) (lf 3129462) (lf 3129462))) (node (node (lf 945853788350218387) (lf 7379562399781945344016) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11511056563710617616408) (lf 137998776074262) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794717) (lf 1098959680723746836) (lf 794717) (lf 794717)) (node (lf 3178809) (lf 9003074071839315427408) (lf 3178809) (lf 3178809))) (node (node (lf 1228942) (lf 9298113859841822457880) (lf 1228942) (lf 1228942)) (node (lf 97926681115943859833552900) (lf 1130533261996294212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 90163711868960) (lf 16443547813) (lf 16443547813)) (lf 3228021))) (node (node (node (lf 11208302727) (lf 1134999476013858856) (lf 11208302727) (lf 11208302727)) (node (lf 1044931881915957384) (lf 9298023803242437673012) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886822541) (lf 1071947979906400264) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549861) (lf 882795691481956388) (lf 16980549861) (lf 16980549861))) (node (node (lf 1215980696489771014) (lf 1008922877850550356) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16308920467) (lf 1130494775062216712) (lf 16308920467) (lf 16308920467)) (node (lf 1540278906820018198) (lf 130853696012300) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3350935) (lf 17181819056) (lf 3350935) (lf 3350935))) (node (node (lf 810731505810817156) (lf 8265096187314162008080) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548349) (lf 138005084799008) (lf 1548349) (lf 1548349)) (node (lf 1585320401323032608) (lf 891794094777892884) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3260741)) (node (node (lf 319523) (lf 7379517376979811090472) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 1130538760359821392) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 11811618848) (lf 16577781959) (lf 16577781959)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 900809545336029200) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 8265105207707556298792) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 8559919828922833928200) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 936856480001851424) (lf 7315742765) (lf 7315742765))) (node (node (lf 92919001325703) (lf 878307492533633076) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390243469) (lf 7527172402059630149686) (lf 97318390243469) (lf 97318390243469)) (node (lf 663625) (lf 1153029265873731592) (lf 663625) (lf 663625)) (node (lf 17249001717) (lf 9002947946860493013028) (lf 17249001717) (lf 17249001717))) (node (node (lf 10035389073414974177288) (lf 6715371526736136437776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098977826827436180) (lf 1130531059214909452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843413) (lf 891790796242812942) (lf 1843413) (lf 1843413)) (node (lf 3277079) (lf 17181818936) (lf 3277079) (lf 3277079))) (node (node (lf 14429642887) (lf 9297933715856727310360) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 1130531060959739942) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 82467130441750) (lf 1990887) (lf 1990887)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 878300893584719896) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 9297978762848117375020) (lf 12282290311) (lf 12282290311)) (node (lf 15638012041) (lf 675614714654539784) (lf 15638012041) (lf 15638012041)) (node (lf 1067481769849749676) (lf 1062977062656868384) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7379454317793767399556) (lf 918841539252813888) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468647) (lf 9298059838636526469184) (lf 16040468647) (lf 16040468647)) (node (lf 123159329734800) (lf 8707502790911056789516) (lf 123159329734800) (lf 123159329734800)) (node (lf 1711436585663037500) (lf 8707800042780114944038) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7674638247921714299016) (lf 7527082309176361648144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135252212498582) (lf 137998641856532) (lf 135252212498582) (lf 135252212498582)) (node (lf 2056413) (lf 9076861011850404134926) (lf 2056413) (lf 2056413)) (node (lf 3211559) (lf 9002947965552190685254) (lf 3211559) (lf 3211559))) (node (node (lf 10330428900450345582600) (lf 7896071238244798824472) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 614467) (lf 138001863180344) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 882787994900561942) (lf 7315693605) (lf 7315693605)) (lf 3342691))) (node (node (node (lf 1006706695) (lf 774711505823563816) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 9298167914032467279916) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 140746615422984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743109) (lf 963880284506996808) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766697) (lf 7896161338824648720460) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726246480931749908) (lf 1098955282677235724) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 25636552766) (lf 1044943977013116998) (lf 25636552766) (lf 25636552766))) (node (node (lf 3556974613) (lf 8265006115321614434320) (lf 3556974613) (lf 3556974613)) (node (lf 499755) (lf 1130538756467507222) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 7305649324896429572116) (lf 8389369933) (lf 8389369933)) (node (lf 3359035) (lf 1153055658985029712) (lf 3359035) (lf 3359035))) (node (node (lf 14899396750) (lf 6641602578033813061672) (lf 14899396750) (lf 14899396750)) (node (lf 125908377247941) (lf 140754334285892) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 130852889853984) (lf 7047274567) (lf 7047274567)) (lf 3162487))) (node (node (node (lf 13355835527) (lf 864785697394393132) (lf 13355835527) (lf 13355835527)) (node (lf 10994736873683535806474) (lf 7822338320538517733428) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707800064226900869260) (lf 891809492369981448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443416757) (lf 1062939679261130788) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731956871) (lf 1008923970718318659) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 1130512367248523272) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134423) (lf 1044912086343680012) (lf 14430134423) (lf 14430134423)) (node (lf 3514795) (lf 1044942872669356088) (lf 3514795) (lf 3514795))) (node (node (lf 954862087049461892) (lf 9298167898639304491024) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 138000521789476) (lf 8389140541) (lf 8389140541)) (node (lf 15101321425) (lf 7305793440084505690132) (lf 15101321425) (lf 15101321425)) (lf 3293511)) (node (node (lf 1400995) (lf 8264961092519480180776) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 1130537662458789992) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274537) (lf 127555160834080) (lf 7047274537) (lf 7047274537)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 954870333050617872) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 7379508371979579588652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 8707502788712033533960) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 140750642249760) (lf 8389500973) (lf 8389500973))) (node (node (lf 110510650499205) (lf 954870335466537012) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 9298059833138968330294) (lf 130304812884133) (lf 130304812884133)) (node (lf 663569) (lf 1153030365385375752) (lf 663569) (lf 663569)) (node (lf 2105591) (lf 1153049058962374692) (lf 2105591) (lf 2105591))) (node (node (lf 79724190736521) (lf 9297915697060171284496) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 140754333827084) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843401) (lf 6125057700878335901710) (lf 1843401) (lf 1843401)) (node (lf 3375389) (lf 1153030369411907652) (lf 3375389) (lf 3375389))) (node (node (lf 18143619768341) (lf 7527082313574408159256) (lf 18143619768341) (lf 18143619768341)) (node (lf 11806208975238779568160) (lf 1130538757541249062) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 1044917583901622294) (lf 1925315) (lf 1925315)) (lf 3539291))) (node (node (node (lf 4630814725) (lf 878307490654584856) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 7896071249239915102252) (lf 31338833174565) (lf 31338833174565)) (node (lf 876619) (lf 738665108095631368) (lf 876619) (lf 876619)) (node (lf 16040935654) (lf 140753058463776) (lf 16040935654) (lf 16040935654))) (node (node (lf 909820592747806859) (lf 963877535526600768) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16040386703) (lf 9298077853035035983936) (lf 16040386703) (lf 16040386703)) (node (lf 14430150867) (lf 7231790286609372577804) (lf 14430150867) (lf 14430150867)) (node (lf 141304224719085) (lf 9076861025044543668262) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1204243) (lf 9297969740255699828752) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 1130531059751780372) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 747678904554356756) (lf 1728715) (lf 1728715)) (node (lf 3162411) (lf 9003056051943247773766) (lf 3162411) (lf 3162411))) (node (node (lf 10268876937) (lf 8265042148516679974936) (lf 10268876937) (lf 10268876937)) (node (lf 1663171) (lf 138004547862584) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 8560172038198548529174) (lf 15906709733) (lf 15906709733)) (lf 3342697))) (node (node (node (lf 1543626759) (lf 900812295390167080) (lf 1543626759) (lf 1543626759)) (node (lf 97318121808009) (lf 7822239241346715402292) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871749) (lf 7305649318299359805448) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 882802294994272292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774698310208405636) (lf 954875284275494988) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 864788446778294416) (lf 9298122895628379537484) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14295802005) (lf 7305649320498383061004) (lf 14295802005) (lf 14295802005)) (node (lf 17248821441) (lf 130855843790928) (lf 17248821441) (lf 17248821441))) (node (node (lf 5704687637) (lf 7896107262643771342864) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371881738282) (lf 16845766688) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980386013) (lf 9002758786880050085908) (lf 16980386013) (lf 16980386013)) (node (lf 3375425) (lf 9076897092324469669996) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 9297933724652820332584) (lf 4362346513) (lf 4362346513)) (node (lf 7822338331541218279556) (lf 138004682817606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 91263223513120) (lf 6912794663) (lf 6912794663)) (lf 3187075))) (node (node (node (lf 1122313) (lf 918841537910636588) (lf 1122313) (lf 1122313)) (node (lf 1400971) (lf 7896161325630509187124) (lf 1400971) (lf 1400971)) (node (lf 5436432455) (lf 1098975075229401096) (lf 5436432455) (lf 5436432455)) (node (lf 9298262528114529304756) (lf 7305793448880598712356) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1187857) (lf 1135030264486920288) (lf 1187857) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 138004682309640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430036119) (lf 8707800028486463782924) (lf 14430036119) (lf 14430036119)) (node (lf 3211529) (lf 1107994367903711288) (lf 3211529) (lf 3211529))) (node (node (lf 10256632912558071889926) (lf 7084306412609045069848) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 499757) (lf 1130517866685792292) (lf 499757) (lf 499757)) (node (lf 17248821457) (lf 8560181044298291658772) (lf 17248821457) (lf 17248821457)) (lf 3490125)) (node (node (lf 55528894341157) (lf 7896071247040891846696) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1130537662727225452) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 135251742343200) (lf 15638257833) (lf 15638257833)) (lf 116561319460899))))) (node (node (node (node (node (lf 155653) (lf 774708755769425936) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 8265042157312772997160) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 1130538762775740532) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742795) (lf 127550328602656) (lf 7315742795) (lf 7315742795))) (node (node (lf 79790579942186610048679940) (lf 1008913530458210348) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068316684945203691532) (lf 9298167918430513791028) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 183623811121166) (lf 1044909887320424456) (lf 183623811121166) (lf 183623811121166)) (node (lf 7986667575) (lf 8707755005684329529380) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361898505) (lf 7084234350616960499728) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 1130485979237498892) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 1153051256375050252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375377) (lf 140751447654456) (lf 3375377) (lf 3375377))) (node (node (lf 10268893319) (lf 6641602569237720039448) (lf 10268893319) (lf 10268893319)) (node (lf 16980123837) (lf 1130538757407031332) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 9003056024455457079316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391829))) (node (node (node (lf 1597587) (lf 1134996725959720976) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 9297969755648862617644) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 7231790284410349322248) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 140750776483872) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110512261177481) (lf 878307492667850806) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709976289488486540) (lf 8265096208204882935862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223433) (lf 1071984263790657544) (lf 6510223433) (lf 6510223433)) (node (lf 2105577) (lf 1044931881714122790) (lf 2105577) (lf 2105577))) (node (node (lf 114910844559503) (lf 7822194185559232315408) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104703966975552176150) (lf 1130517865209397262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 7674584203072756809742) (lf 761939) (lf 761939)) (node (lf 3522845) (lf 1071984267817189444) (lf 3522845) (lf 3522845))) (node (node (lf 31337759301641) (lf 7379517368183718068248) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953551024) (lf 138002669371472) (lf 12953551024) (lf 12953551024)) (node (lf 1876069) (lf 792723704437309462) (lf 1876069) (lf 1876069)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 954852741401444376) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 7896125292435443646508) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 891787497707929608) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986913395) (lf 1108019656671526944) (lf 7986913395) (lf 7986913395))) (node (node (lf 42334217707533) (lf 1135012670153392192) (lf 42334217707533) (lf 42334217707533)) (node (lf 130853293572238) (lf 9298122889031309770816) (lf 130853293572238) (lf 130853293572238)) (node (lf 1744981) (lf 738667307118886924) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345000124) (lf 134152230699064) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013723795) (lf 7896026197850478526480) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 140754333892628) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 936830091722489876) (lf 6510321749) (lf 6510321749)) (node (lf 3391797) (lf 9003056057440805912656) (lf 3391797) (lf 3391797))) (node (node (lf 1279072875734892564) (lf 9298077831044803428376) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 46734412128261) (lf 1130512371275055172) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 9076861016248450646038) (lf 15906676933) (lf 15906676933)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 954870334661230632) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881915957412) (lf 7822284277342989189172) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306155323533) (lf 747672308692598792) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662517) (lf 130853696208932) (lf 16443662517) (lf 16443662517))) (node (node (lf 918828891648401540) (lf 1135019269370642508) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308936883) (lf 1130484879457419272) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003847) (lf 891809492638416908) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 140753059053672) (lf 3219847) (lf 3219847))) (node (node (lf 99516071190661) (lf 8265060158517142978576) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056371) (lf 138004279394336) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 130853696077844) (lf 1827031) (lf 1827031)) (lf 3178821)) (node (node (lf 53330676293657) (lf 7822230227550390878248) (lf 53330676293657) (lf 53330676293657)) (node (lf 5839069255) (lf 1130533262801600592) (lf 5839069255) (lf 5839069255)) (node (lf 16577847527) (lf 130853024088096) (lf 16577847527) (lf 16577847527)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 819744752043212816) (lf 1138821) (lf 1138821)) (node (lf 125905424130181) (lf 9298077839840896450600) (lf 125905424130181) (lf 125905424130181)) (node (lf 12101532530700077006856) (lf 630578716770140168) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9224444023324234301610) (lf 135247849521184) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760605869320014209028) (lf 819754092724666420) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11068532865973856010252) (lf 7896071254737473241142) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 663629) (lf 140746615619592) (lf 663629) (lf 663629)) (node (lf 16577650871) (lf 8560226089090658467876) (lf 16577650871) (lf 16577650871))) (node (node (lf 44532435656717) (lf 7895891089861657165840) (lf 44532435656717) (lf 44532435656717)) (node (lf 846776247694688404) (lf 137998104985612) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761481) (lf 6051207674188580175886) (lf 1761481) (lf 1761481)) (node (lf 3277077) (lf 130857722282040) (lf 3277077) (lf 3277077))) (node (node (lf 12282159251) (lf 7822194189957278826520) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898681516) (lf 1130511269750145062) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 1153055654958497812) (lf 1876163) (lf 1876163)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 774708756306296856) (lf 1409359877) (lf 1409359877)) (node (lf 15503532199) (lf 7822239236948668891180) (lf 15503532199) (lf 15503532199)) (node (lf 15638077641) (lf 8707529810309797806088) (lf 15638077641) (lf 15638077641)) (node (lf 139104127393965) (lf 1098992666072973344) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7379454313395251101828) (lf 1008913531129298998) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879669903) (lf 7822320312737077985344) (lf 11879669903) (lf 11879669903)) (node (lf 123709085556881) (lf 639588115048153100) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056427) (lf 1062940778772758566) (lf 2056427) (lf 2056427))) (node (node (lf 114910844559497) (lf 6715425569931664982032) (lf 114910844559497) (lf 114910844559497)) (node (lf 100617260679318) (lf 137998641659924) (lf 100617260679318) (lf 100617260679318)) (node (lf 1827037) (lf 936845489046421518) (lf 1827037) (lf 1827037)) (node (lf 3309861) (lf 140753461870660) (lf 3309861) (lf 3309861))) (node (node (lf 31338296188937) (lf 7379562404179991855128) (lf 31338296188937) (lf 31338296188937)) (node (lf 1597507) (lf 138005085290612) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 7674584207470803320854) (lf 7047258149) (lf 7047258149)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 1008913529116033048) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 8265096202707324796972) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 130851010773000) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 747687701855387684) (lf 16577880275) (lf 16577880275))) (node (node (lf 95117487743115) (lf 954873077803057219) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953460905) (lf 8265096218100487585864) (lf 12953460905) (lf 12953460905)) (node (lf 64327135043605) (lf 936825693675978764) (lf 64327135043605) (lf 64327135043605)) (node (lf 25636552766) (lf 130855038484548) (lf 25636552766) (lf 25636552766))) (node (node (lf 1220629) (lf 7527136352371890192400) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 1130517865746268182) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241820749) (lf 1107966880112705556) (lf 6241820749) (lf 6241820749)) (node (lf 3211577) (lf 9076861048134287851600) (lf 3211577) (lf 3211577))) (node (node (lf 14899396750) (lf 8265105198911463276568) (lf 14899396750) (lf 14899396750)) (node (lf 117111747322053) (lf 138004682801220) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 891802890870751264) (lf 15369543845) (lf 15369543845)) (lf 3277173))) (node (node (node (lf 13355786375) (lf 810742501865848876) (lf 13355786375) (lf 13355786375)) (node (lf 1044931881915941000) (lf 7822320306140008218676) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306960629901) (lf 1153012773199069192) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980549845) (lf 891802890870915108) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731956875) (lf 1135023665269669972) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 138000521560072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1540295949585891350) (lf 1098975075497836556) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3416479) (lf 140753998577782) (lf 3416479) (lf 3416479))) (node (node (lf 954846693886673028) (lf 9298113855443775946768) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362575925) (lf 138005219033120) (lf 4362575925) (lf 4362575925)) (node (lf 193520556802080) (lf 936830091722686484) (lf 193520556802080) (lf 193520556802080)) (lf 3293509)) (node (node (lf 352291) (lf 7527091329569755938856) (lf 352291) (lf 352291)) (node (lf 963880284776317062) (lf 140754334384208) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503777959) (lf 107763951239200) (lf 15503777959) (lf 15503777959)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 900827137522073616) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 9298167911833444024360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 8707493781512778776584) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 1044942872669356064) (lf 8389501029) (lf 8389501029))) (node (node (lf 110512261111943) (lf 900818892459933748) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 7822320307239519846454) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416017) (lf 7674737322161552801800) (lf 5436416017) (lf 5436416017)) (node (lf 16577896681) (lf 9076734923155465437220) (lf 16577896681) (lf 16577896681))) (node (node (lf 10035389081661512728588) (lf 7527028265980833103888) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9002857884217955877012) (lf 1130533258238197772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745097) (lf 936826793187606542) (lf 1745097) (lf 1745097)) (node (lf 3326231) (lf 7674737355146901635140) (lf 3326231) (lf 3326231))) (node (node (lf 14429905047) (lf 6715425574329711493144) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 1130533259983028262) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 882787994900365334) (lf 1892547) (lf 1892547)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 819738699561877528) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 7379562415175108132908) (lf 15503646887) (lf 15503646887)) (node (lf 8560226109437932765320) (lf 7231799291609604079624) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930401964) (lf 130857453813792) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1006739467) (lf 954868685058244672) (lf 1006739467) (lf 1006739467)) (node (lf 16040468623) (lf 7822338327135587500096) (lf 16040468623) (lf 16040468623)) (node (lf 123159329702032) (lf 666609712812425228) (lf 123159329702032) (lf 123159329702032)) (node (lf 1711436585662906428) (lf 1153035864956862502) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 936845489248256140) (lf 7822230214356251344912) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737953558581) (lf 1130511268542185492) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 675621310113693716) (lf 1827027) (lf 1827027)) (node (lf 3260711) (lf 9076734941847163109446) (lf 3260711) (lf 3260711))) (node (node (lf 84122774184073) (lf 8265006119719660945432) (lf 84122774184073) (lf 84122774184073)) (node (lf 680003) (lf 138001997414456) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 891795194289520662) (lf 7852564549) (lf 7852564549)) (lf 3178857))) (node (node (node (lf 1543577607) (lf 810740302842593320) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824393) (lf 7084369478396991160372) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114897932) (lf 6125057697579801018376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727329415253) (lf 1071947981785448484) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112709673787525) (lf 1008916280780783688) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390276241) (lf 8265096220299510841420) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916741) (lf 1107962482066194444) (lf 14295916741) (lf 14295916741)) (node (lf 17249050849) (lf 140750777352262) (lf 17249050849) (lf 17249050849))) (node (node (lf 5704458261) (lf 9298023783451228373008) (lf 5704458261) (lf 5704458261)) (node (lf 516147) (lf 140754333909014) (lf 516147) (lf 516147)) (node (lf 761933) (lf 7674584206371291693076) (lf 761933) (lf 761933)) (node (lf 3391803) (lf 1153056758496673872) (lf 3391803) (lf 3391803))) (node (node (lf 2214797329) (lf 7379472340983537303592) (lf 2214797329) (lf 2214797329)) (node (lf 117111747289221) (lf 1130517868967493702) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1098968476816801824) (lf 7047274535) (lf 7047274535)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 878307491996762156) (lf 11208417415) (lf 11208417415)) (node (lf 1417387) (lf 7896125296833490157620) (lf 1417387) (lf 1417387)) (node (lf 8707854109071898132620) (lf 936845488643768328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664461525) (lf 130852890017828) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1187983) (lf 1008923977362178134) (lf 1187983) (lf 1187983)) (node (lf 64325255864357) (lf 1130517864806744072) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967038151) (lf 140746884055052) (lf 14967038151) (lf 14967038151)) (node (lf 3547567) (lf 936857579513495608) (lf 3547567) (lf 3547567))) (node (node (lf 954862087250813060) (lf 6346436649659320827928) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4094074925) (lf 137999715598372) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 7674728321559367811092) (lf 17248821471) (lf 17248821471)) (lf 3457353)) (node (node (lf 1466531) (lf 9297978760649094119464) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1130538761970434152) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 129754184122400) (lf 7047028777) (lf 7047028777)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 1008895936393117712) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 7527082324569524437036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 5534689829625983565832) (lf 13490512009) (lf 13490512009)) (node (lf 7315497005) (lf 936857579513495584) (lf 7315497005) (lf 7315497005))) (node (node (lf 92919001325701) (lf 1008905283517022260) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 7822338321638029361206) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 8560226073697495678984) (lf 5436448841) (lf 5436448841)) (node (lf 2023657) (lf 9076861023945032040484) (lf 2023657) (lf 2023657))) (node (node (lf 97316511015053) (lf 6641602564839673528336) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508519) (lf 137998239006734) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101141145) (lf 792723703900438542) (lf 15101141145) (lf 15101141145)) (node (lf 3391773) (lf 8560226106682844512324) (lf 3391773) (lf 3391773))) (node (node (lf 13745439023113) (lf 7896017195049270280216) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702560) (lf 140754334040102) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925283) (lf 1098960780235374614) (lf 1925283) (lf 1925283)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 900809545872900120) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8265006130714777223212) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 747672307484590088) (lf 15772262603) (lf 15772262603)) (node (lf 7315726417) (lf 1108015258624950304) (lf 7315726417) (lf 7315726417))) (node (node (lf 1155085) (lf 1008911876090232867) (lf 1155085) (lf 1155085)) (node (lf 96768433111182) (lf 7896161332227578953792) (lf 96768433111182) (lf 96768433111182)) (node (lf 16309199059) (lf 7305577262904345001996) (lf 16309199059) (lf 16309199059)) (node (lf 141304224653533) (lf 140753461624870) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1543675923) (lf 7084369458605781860368) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 1130533258775068692) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 96766955618324) (lf 2056403) (lf 2056403)) (node (lf 3244331) (lf 1153049061244076102) (lf 3244331) (lf 3244331))) (node (node (lf 84122707067016) (lf 9298059816646293913624) (lf 84122707067016) (lf 84122707067016)) (node (lf 1728707) (lf 16846274616) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 7674737329858134196246) (lf 16443580645) (lf 16443580645)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 900827139132686376) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289445) (lf 8264961099116549947444) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 7674584199774221926408) (lf 112713566560397) (lf 112713566560397)) (node (lf 64328208916533) (lf 891809494249029668) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 918813498284261508) (lf 1008918477656555596) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 9298167931624653324364) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 7674584201973245181964) (lf 16443416725) (lf 16443416725)) (node (lf 141304157438144) (lf 1107999869354557520) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 83418980840614172431630340) (lf 8265042144118633463824) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548467) (lf 16844783648) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 96766955814932) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 1153055660864077932) (lf 3408193) (lf 3408193))) (node (node (lf 6509830161) (lf 6715425583125804515368) (lf 6509830161) (lf 6509830161)) (node (lf 8412634141899923931268) (lf 1130537660177088582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 882796790993436704) (lf 16040927463) (lf 16040927463)) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 954870334929666092) (lf 22541666230281) (lf 22541666230281)) (node (lf 1925291) (lf 8265096207105371308084) (lf 1925291) (lf 1925291)) (node (lf 5436399631) (lf 140749300629512) (lf 5436399631) (lf 5436399631)) (node (lf 2023543) (lf 7674728330355460833316) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 6198790635077291409424) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 1130537656016338952) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650839) (lf 1071971069919363084) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 140750776483896) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 7379454317788934766616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107757) (lf 1130531060825522212) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 1153030366190682132) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359055)) (node (node (lf 88255274414894044227608610) (lf 8265006128515753967656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874311) (lf 140754334613612) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 17181311008) (lf 15638241481) (lf 15638241481)) (lf 734170311808974864))))) (node (node (node (node (node (lf 548875) (lf 878296495001272336) (lf 548875) (lf 548875)) (node (lf 125905692598437) (lf 9298059825442386935848) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 140754334679156) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 129749620293664) (lf 16040960235) (lf 16040960235))) (node (node (lf 79791760605864921497911300) (lf 1135001675037114412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865973856059428) (lf 7379562420672666271798) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 1062924286098341896) (lf 1712209) (lf 1712209)) (node (lf 13798700558169410289718) (lf 1071965573971755044) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 44532435656719) (lf 7379382255796850196496) (lf 44532435656719) (lf 44532435656719)) (node (lf 103915996881045) (lf 137998104789004) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761493) (lf 140753461411852) (lf 1761493) (lf 1761493)) (node (lf 3408145) (lf 1062977062656868408) (lf 3408145) (lf 3408145))) (node (node (lf 12282175639) (lf 6715389545532692463640) (lf 12282175639) (lf 12282175639)) (node (lf 12685058221) (lf 140754334023716) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 9076861015148939018260) (lf 1892581) (lf 1892581)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 1135014318145765392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 7084369473998944649260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 7305577260705321746440) (lf 15638012101) (lf 15638012101)) (node (lf 139104127590605) (lf 1044949469739221024) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110512261243017) (lf 900827140072210486) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709974640019669132) (lf 8265105215404137693238) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416017) (lf 1153049057083326472) (lf 5436416017) (lf 5436416017)) (node (lf 140753999134952) (lf 140749300875302) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 97316510998665) (lf 7895981161854204739600) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 1130531059349127182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 8560027918612425900046) (lf 761931) (lf 761931)) (node (lf 3178789) (lf 9003056050843736145988) (lf 3178789) (lf 3178789))) (node (node (lf 18143619751945) (lf 7896026202248525037592) (lf 18143619751945) (lf 18143619751945)) (node (lf 17181450428) (lf 138004279984232) (lf 17181450428) (lf 17181450428)) (node (lf 7315726437) (lf 738672806019235862) (lf 7315726437) (lf 7315726437)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 954870333587488792) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 8265060173910305767468) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 936823494652723208) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 140753863868448) (lf 7852679219) (lf 7852679219))) (node (node (lf 3020005381) (lf 1135014321366990912) (lf 3020005381) (lf 3020005381)) (node (lf 11879686313) (lf 9298167925027583557696) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 747674506507845644) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513899808129212) (lf 17181311032) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161207443) (lf 8264961079325340647440) (lf 14161207443) (lf 14161207443)) (node (lf 35737953443865) (lf 137998775877654) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 1044916484389994516) (lf 6510321741) (lf 6510321741)) (node (lf 3424565) (lf 1153049061915164752) (lf 3424565) (lf 3424565))) (node (node (lf 1279072875734892556) (lf 7896161310237346398232) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 97926681079912863791333380) (lf 1130517868833275972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 747687700647411744) (lf 15906676901) (lf 15906676901)) (lf 3178869))) (node (node (node (lf 9597689991) (lf 963862690173468712) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 7896071253637961613364) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629957) (lf 8560036922513145774088) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664576181) (lf 1098975077108449316) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171471) (lf 963886874261880899) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 137997836353544) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 936845488912203788) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 1108015262517346412) (lf 3318163) (lf 3318163))) (node (node (lf 117110136316053) (lf 9298077826646756917264) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056363) (lf 138004547862560) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1107982275289464852) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 53330676293649) (lf 8264952085320225423400) (lf 53330676293649) (lf 53330676293649)) (node (lf 6912794631) (lf 138004682899536) (lf 6912794631) (lf 6912794631)) (node (lf 16040911047) (lf 1107976775717404704) (lf 16040911047) (lf 16040911047)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 864780748316999696) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 8265096200508301541416) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 792710509358055432) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 17180327968) (lf 1941613) (lf 1941613))) (node (node (lf 92918464454791) (lf 864790088797028387) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292645) (lf 8265006136212335362102) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448785) (lf 7674728314962298044424) (lf 5436448785) (lf 5436448785)) (node (lf 135805189939383) (lf 8707800041680603316260) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 44532435656713) (lf 8264825971336519286800) (lf 44532435656713) (lf 44532435656713)) (node (lf 1098981675319574692) (lf 1130512367516958732) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761433) (lf 738668406630514702) (lf 1761433) (lf 1761433)) (node (lf 3162391) (lf 1108015258624950328) (lf 3162391) (lf 3162391))) (node (node (lf 14429642899) (lf 7895981166252251250712) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 1130512369261789222) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 747680004065984534) (lf 1876131) (lf 1876131)) (lf 3473751))) (node (node (node (lf 2483101701) (lf 878296495538143256) (lf 2483101701) (lf 2483101701)) (node (lf 127005875314855) (lf 7896026213243641315372) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399305) (lf 9002677715489687502856) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598604) (lf 1107999865461932064) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7379454317793297612932) (lf 1135007172595253302) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040468651) (lf 7896107289032050409536) (lf 16040468651) (lf 16040468651)) (node (lf 123159329734856) (lf 6051171644292049518604) (lf 123159329734856) (lf 123159329734856)) (node (lf 2072701) (lf 140748628885542) (lf 2072701) (lf 2072701))) (node (node (lf 792713258540826760) (lf 7084360451406527102992) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135252212596902) (lf 1130493676355878932) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810643) (lf 140749300678670) (lf 1810643) (lf 1810643)) (node (lf 3326245) (lf 8560226107782356140102) (lf 3326245) (lf 3326245))) (node (node (lf 84626873552489231146975240) (lf 7527136356769936703512) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 565315) (lf 138005219508342) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 8560027923010472411158) (lf 7852630117) (lf 7852630117)) (lf 3228003))) (node (node (node (lf 13221798021) (lf 1134996726496591896) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 8265105209906579554348) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344237589254090412032012) (lf 1098953083653980168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16309182643) (lf 7305658340891777351716) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787531) (lf 954873085252239432) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879653521) (lf 8265105225299742343240) (lf 11879653521) (lf 11879653521)) (node (lf 12544200348022960848916) (lf 1044912086343483404) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25636552766) (lf 140750643134532) (lf 25636552766) (lf 25636552766))) (node (node (lf 3556941843) (lf 7822284257551779889168) (lf 3556941843) (lf 3556941843)) (node (lf 11511056563710483300376) (lf 1130531059885998102) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8389369941) (lf 140747420729364) (lf 8389369941) (lf 8389369941)) (node (lf 3277113) (lf 1153051260938453072) (lf 3277113) (lf 3277113))) (node (node (lf 1818774) (lf 9298122867041077215256) (lf 1818774) (lf 1818774)) (node (lf 125907840344261) (lf 1130537660042870852) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 936838887815544864) (lf 1892455) (lf 1892455)) (lf 3309941))) (node (node (node (lf 10134610055) (lf 878300894926897196) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 8265042163909842763828) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 96766150508552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980549813) (lf 936838887815708708) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956875) (lf 1135023662652096579) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 137997836550152) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 1107982274752593932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 891820483057057848) (lf 3449251) (lf 3449251))) (node (node (lf 954862087250813074) (lf 8265105194513416765456) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362575917) (lf 17181925408) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323032608) (lf 1062930883168108564) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3342661)) (node (node (lf 1351843) (lf 7822239234749645635624) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 1130533264412213352) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 108863462883360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 918841536031588368) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 6715425585324827770924) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035271) (lf 639585916024897544) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693613) (lf 1098986069003108384) (lf 7315693613) (lf 7315693613))) (node (node (lf 84122371432581) (lf 918841538447507508) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915728511117) (lf 7896107283534492270646) (lf 103915728511117) (lf 103915728511117)) (node (lf 794705) (lf 8560181037701221892104) (lf 794705) (lf 794705)) (node (lf 2023669) (lf 1153035864822644772) (lf 2023669) (lf 2023669))) (node (node (lf 10035389081661512728584) (lf 7822176171160722800656) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1098981675319459988) (lf 138004682342412) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14295834777) (lf 1107963581577822222) (lf 14295834777) (lf 14295834777)) (node (lf 3408153) (lf 1071965576119238724) (lf 3408153) (lf 3408153))) (node (node (lf 7896026202252887867526) (lf 7084360455804573614104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806208975238779568160) (lf 138004682555430) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 891795194289324054) (lf 1892515) (lf 1892515)) (lf 3440987))) (node (node (node (lf 2483200005) (lf 864780748853870616) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 7527136367765052981292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 7674521149379438624776) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 1099005860212703264) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 954868679756505152) (lf 9597722763) (lf 9597722763)) (node (lf 11476983951) (lf 7896125303430559924288) (lf 11476983951) (lf 11476983951)) (node (lf 1008921229187940496) (lf 792714907673067532) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1711436585126035516) (lf 8707908129171172032550) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 936845489248256136) (lf 7896017190651223769104) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339772813353) (lf 1130512368053829652) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 675621311724306452) (lf 1827019) (lf 1827019)) (node (lf 3309863) (lf 1153035867104346182) (lf 3309863) (lf 3309863))) (node (node (lf 10268893333) (lf 9298023787849274884120) (lf 10268893333) (lf 10268893333)) (node (lf 1614019) (lf 138002668585016) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 936831191234314262) (lf 7852564517) (lf 7852564517)) (lf 3211625))) (node (node (node (lf 2617319431) (lf 819747502097350696) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289447) (lf 7379517383576880857140) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082885) (lf 792723703497785352) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727329415221) (lf 1153012775078117412) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112711552868493) (lf 1135017068199903304) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 9298113888429124780108) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 140746883858444) (lf 14832804037) (lf 14832804037)) (node (lf 17249050817) (lf 1044949474571255888) (lf 17249050817) (lf 17249050817))) (node (node (lf 46732801155093) (lf 7527172381168909221904) (lf 46732801155093) (lf 46732801155093)) (node (lf 516139) (lf 137999715434528) (lf 516139) (lf 516139)) (node (lf 1024093) (lf 1071946881200062484) (lf 1024093) (lf 1024093)) (node (lf 3522875) (lf 9076861061328427384936) (lf 3522875) (lf 3522875))) (node (node (lf 4362346521) (lf 7822194198753371848744) (lf 4362346521) (lf 4362346521)) (node (lf 125907840311429) (lf 1130531063107223622) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798663) (lf 1107975676205760544) (lf 7986798663) (lf 7986798663)) (lf 3342711))) (node (node (node (lf 13355901063) (lf 900814494413422636) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 8265060178308352278580) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1044931879700856840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664461493) (lf 1107975676205924388) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171595) (lf 1135030262339436640) (lf 1171595) (lf 1171595)) (node (lf 64325255864341) (lf 1130531058946473992) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967038103) (lf 9076680866765797359628) (lf 14967038103) (lf 14967038103)) (node (lf 3383707) (lf 1044943972181000248) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 6641584554839210524696) (lf 1237015) (lf 1237015)) (node (lf 499765) (lf 1130511269615927332) (lf 499765) (lf 499765)) (node (lf 15101305041) (lf 8560172037099036901396) (lf 15101305041) (lf 15101305041)) (lf 3391821)) (node (node (lf 1351717) (lf 7379562412976084877352) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 140754334580840) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 15973351456) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 1008885487811190800) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7822230229749414133804) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 666607513789169672) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1044943972181000224) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261111941) (lf 1008905279020490804) (lf 110512261111941) (lf 110512261111941)) (node (lf 6936768500368374268044) (lf 8265060179407863906358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 8707800026287440527368) (lf 6510223437) (lf 6510223437)) (node (lf 17248985321) (lf 1153051257985663012) (lf 17248985321) (lf 17248985321))) (node (node (lf 114908697059469) (lf 6715389541134645952528) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508503) (lf 1130494775464869902) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843353) (lf 738668407972724750) (lf 1843353) (lf 1843353)) (node (lf 3440925) (lf 8707800059272789360708) (lf 3440925) (lf 3440925))) (node (node (lf 31337759301653) (lf 8264952076524132401176) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187619047669792) (lf 16845766712) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990851) (lf 1107967979624333334) (lf 1990851) (lf 1990851)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 900803493190197272) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 9298023798844391161900) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 96766150311944) (lf 13758980235) (lf 13758980235)) (node (lf 24696946792) (lf 140753326932000) (lf 24696946792) (lf 24696946792))) (node (node (lf 1140957195) (lf 1008911880586788928) (lf 1140957195) (lf 1140957195)) (node (lf 130853696258214) (lf 8265096213702441074752) (lf 130853696258214) (lf 130853696258214)) (node (lf 14295916691) (lf 7674512144379207122956) (lf 14295916691) (lf 14295916691)) (node (lf 139104664527037) (lf 114361021104184) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10134659219) (lf 7379517363785671557136) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 138004682407956) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 81367618813972) (lf 2056395) (lf 2056395)) (node (lf 3375405) (lf 9076861042636729712710) (lf 3375405) (lf 3375405))) (node (node (lf 2214764557) (lf 7822338305145354944536) (lf 2214764557) (lf 2214764557)) (node (lf 1613893) (lf 138005084799032) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1153030366324899862) (lf 15638241477) (lf 15638241477)) (lf 3375473))) (node (node (node (lf 4764852231) (lf 918826688060915747) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 9297978767246163886132) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301381) (lf 8560027915313891016712) (lf 121510062301381) (lf 121510062301381)) (node (lf 13724936101522781798452) (lf 936845490522816548) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7527046280383705464964) (lf 1008918473160097859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 9298167936022699835476) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 747674507715854348) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162371) (lf 140751448440912) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190675) (lf 9298059812248247402512) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 138001863180320) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 891809493175287828) (lf 16980353237) (lf 16980353237)) (node (lf 3506497) (lf 1153056760375722092) (lf 3506497) (lf 3506497))) (node (node (lf 6510092321) (lf 7084360464600666636328) (lf 6510092321) (lf 6510092321)) (node (lf 8412670170696942895236) (lf 1130538759688732742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 891803990382395424) (lf 16577798375) (lf 16577798375)) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 1008900880973791267) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 9298113875234985246772) (lf 1417261) (lf 1417261)) (node (lf 183623811153990) (lf 882780298319167496) (lf 183623811153990) (lf 183623811153990)) (node (lf 7986896983) (lf 8560172045895129923620) (lf 7986896983) (lf 7986896983))) (node (node (lf 18143082831885) (lf 6346364587667236257808) (lf 18143082831885) (lf 18143082831885)) (node (lf 93091568025196665124454420) (lf 1130538755527983112) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116164759) (lf 9076734909961325903884) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326217) (lf 1044949469739221048) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044238889312262) (lf 7527028270378879615000) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1024061) (lf 1130533259848810532) (lf 1024061) (lf 1024061)) (node (lf 843877) (lf 8560226080294565445652) (lf 843877) (lf 843877)) (lf 3408207)) (node (node (lf 88255274378863047984037892) (lf 7527172394363048755240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 138005085798516) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241449) (lf 107756703383584) (lf 15638241449) (lf 15638241449)) (lf 878285499884830736))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810737552788455440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 7822338313941447966760) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874249) (lf 140754334695542) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 15972368416) (lf 15906726059) (lf 15906726059))) (node (node (lf 79791760605869319544422404) (lf 1135014320024813612) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532857727317475340) (lf 7527136373262611120182) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436448841) (lf 130851010969608) (lf 5436448841) (lf 5436448841)) (node (lf 16577880247) (lf 9002902910864219226148) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143082815497) (lf 7526956208386795044880) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702859460773) (lf 1130494775330652172) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150809) (lf 6051198666989325418510) (lf 14430150809) (lf 14430150809)) (node (lf 3457297) (lf 130857453813816) (lf 3457297) (lf 3457297))) (node (node (lf 14429659287) (lf 7084324427007554584600) (lf 14429659287) (lf 14429659287)) (node (lf 16980091061) (lf 138000521805862) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1153051256911921172) (lf 1925349) (lf 1925349)) (lf 3359063))) (node (node (node (lf 1089541) (lf 756694357796782104) (lf 1089541) (lf 1089541)) (node (lf 12282306727) (lf 7379517379178834346028) (lf 12282306727) (lf 12282306727)) (node (lf 13490495625) (lf 7674512142180183867400) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 1062963868517138464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6198790635083801870468) (lf 954870335600754742) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709976289488437388) (lf 9298167919530025418806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223377) (lf 9076861008551869251592) (lf 6510223377) (lf 6510223377)) (node (lf 2072827) (lf 891803990382542886) (lf 2072827) (lf 2072827))) (node (node (lf 114908697043081) (lf 8264916043329066860560) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730988573316399126) (lf 1130533258372415502) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 680011) (lf 1071946880797409294) (lf 680011) (lf 680011)) (node (lf 3195173) (lf 1153049061109858372) (lf 3195173) (lf 3195173))) (node (node (lf 31338296188949) (lf 8264961083723387158552) (lf 31338296188949) (lf 31338296188949)) (node (lf 140750441906352) (lf 138004548419692) (lf 140750441906352) (lf 140750441906352)) (node (lf 7852597349) (lf 7231862349700968775702) (lf 7852597349) (lf 7852597349)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 963877532842246168) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 9298077842039919706156) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 1044909887320227848) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 140753998102560) (lf 16443662547) (lf 16443662547))) (node (node (lf 5167751181) (lf 918844288233209928) (lf 5167751181) (lf 5167751181)) (node (lf 12953460909) (lf 7822338331533634011208) (lf 12953460909) (lf 12953460909)) (node (lf 64327135158293) (lf 96766418747404) (lf 64327135158293) (lf 64327135158293)) (node (lf 9335178535360133824700) (lf 891820490170613828) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161436819) (lf 9297978747454954586128) (lf 14161436819) (lf 14161436819)) (node (lf 11511056563710617616424) (lf 138000521674774) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8389402717) (lf 1062930883167911956) (lf 8389402717) (lf 8389402717)) (node (lf 3424567) (lf 1071986467645784144) (lf 3424567) (lf 3424567))) (node (node (lf 1279072875734794252) (lf 8265096191712208519192) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 97926681115941660810297348) (lf 1130531062973005892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 96768029392928) (lf 16443547845) (lf 16443547845)) (lf 3195253))) (node (node (node (lf 10134560903) (lf 1008913530189774888) (lf 10134560903) (lf 10134560903)) (node (lf 1044928033423917192) (lf 8265006135112823734324) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793800333) (lf 8707610875103090622472) (lf 121509793800333) (lf 121509793800333)) (node (lf 134706483601589) (lf 140749300858916) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140973575) (lf 1008922871206674499) (lf 1140973575) (lf 1140973575)) (node (lf 16308953267) (lf 1130493675550572552) (lf 16308953267) (lf 16308953267)) (node (lf 1540295949585891398) (lf 1062946278478807052) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3326211) (lf 140753327489132) (lf 3326211) (lf 3326211))) (node (node (lf 117110136283269) (lf 7896161305839299887120) (lf 117110136283269) (lf 117110136283269)) (node (lf 137451571396778) (lf 16846274592) (lf 137451571396778) (lf 137451571396778)) (node (lf 193520556802128) (lf 882786895388934164) (lf 193520556802128) (lf 193520556802128)) (lf 3227973)) (node (node (lf 303139) (lf 7084369471799921393704) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1130537660848177232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 140748628738080) (lf 16040911015) (lf 16040911015)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 878307490117713936) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 9298113868637915480104) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 630578718380752904) (lf 13490512069) (lf 13490512069)) (node (lf 8389501035) (lf 891820483057057824) (lf 8389501035) (lf 8389501035))) (node (node (lf 110510650499207) (lf 864790095440904244) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 9298023804341949300790) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223433) (lf 1071964472581062664) (lf 6510223433) (lf 6510223433)) (node (lf 1112522164304265398) (lf 1071971071529975844) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10035172900632860393480) (lf 9297843639466133225488) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098981675319574676) (lf 1130517865075179532) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101239497) (lf 96766552965134) (lf 15101239497) (lf 15101239497)) (node (lf 3211543) (lf 140753326932024) (lf 3211543) (lf 3211543))) (node (node (lf 12282159239) (lf 8264916047727113371672) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 1130517866820010022) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 96767089836054) (lf 1925351) (lf 1925351)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 810737553325326360) (lf 4630585349) (lf 4630585349)) (node (lf 127004935774343) (lf 8264961094718503436332) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 675614713043927048) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598572) (lf 140751447654432) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7379454317793767399558) (lf 900827140743299136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879637135) (lf 8265042170506912530496) (lf 11879637135) (lf 11879637135)) (node (lf 114912656949392) (lf 792711609138135052) (lf 114912656949392) (lf 114912656949392)) (node (lf 1711436585663037532) (lf 7674737338654227218470) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 936828446616682632) (lf 7379508356586416799760) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135252212596886) (lf 1130494775867523092) (lf 135252212596886) (lf 135252212596886)) (node (lf 1810635) (lf 8707800029585975410702) (lf 1810635) (lf 1810635)) (node (lf 3162407) (lf 8707800060372300988486) (lf 3162407) (lf 3162407))) (node (node (lf 10330428900450345598996) (lf 7822284261949826400280) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581699) (lf 17181925552) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 9076536757075279380502) (lf 7315693637) (lf 7315693637)) (lf 3309923))) (node (node (node (lf 1105927) (lf 1135014318682636312) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 9298122878036193493036) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827885064449117683724) (lf 1107960283042938888) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224480056519836713138) (lf 7674593222366639472676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552835723) (lf 963880277192015939) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953460881) (lf 9298167929425630068808) (lf 12953460881) (lf 12953460881)) (node (lf 12544308438262509879316) (lf 1062926485121400844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3129406) (lf 936857585956028486) (lf 3129406) (lf 3129406))) (node (node (lf 1677893637) (lf 7896071233846752313360) (lf 1677893637) (lf 1677893637)) (node (lf 516157) (lf 138004682424342) (lf 516157) (lf 516157)) (node (lf 761941) (lf 792723704303091732) (lf 761941) (lf 761941)) (node (lf 3326265) (lf 140753461968976) (lf 3326265) (lf 3326265))) (node (node (lf 1818766) (lf 9298167903037351002136) (lf 1818766) (lf 1818766)) (node (lf 112713432342661) (lf 1130538759554515012) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 1044925280483049504) (lf 7986815079) (lf 7986815079)) (lf 3342709))) (node (node (node (lf 11208351879) (lf 819749701120606252) (lf 11208351879) (lf 11208351879)) (node (lf 7181017131) (lf 9298059832039456702516) (lf 7181017131) (lf 7181017131)) (node (lf 8117504253868195217548) (lf 882802293115224072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443547829) (lf 1044925280483213348) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956871) (lf 1135023667417153620) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 1130511267736879112) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134471) (lf 140749300662284) (lf 14430134471) (lf 14430134471)) (node (lf 3482023) (lf 936856480001851448) (lf 3482023) (lf 3482023))) (node (node (lf 7822230218758660702340) (lf 9298122862643030704144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 532541) (lf 1130494776941264932) (lf 532541) (lf 532541)) (node (lf 193520556703776) (lf 130851816275988) (lf 193520556703776) (lf 193520556703776)) (lf 3162439)) (node (node (lf 1368227) (lf 7896026211044618059816) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 138004683096168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 114361021104160) (lf 1908841) (lf 1908841)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 954852740864573456) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 7084360466799689891884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614601) (lf 792711608869699592) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501005) (lf 1107993268392067104) (lf 8389501005) (lf 8389501005))) (node (node (lf 92918464454789) (lf 954862087988478004) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304007577741) (lf 8265042165009354391606) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223377) (lf 1071965572092706824) (lf 6510223377) (lf 6510223377)) (node (lf 17249001705) (lf 1071984265669705764) (lf 17249001705) (lf 17249001705))) (node (node (lf 10035389081661512712200) (lf 8264898028930557345808) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1499191) (lf 1130537656284774412) (lf 1499191) (lf 1499191)) (node (lf 1745049) (lf 140747018076174) (lf 1745049) (lf 1745049)) (node (lf 3424537) (lf 9002902928456405270596) (lf 3424537) (lf 3424537))) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702584) (lf 1130537658029604902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 936831191234117654) (lf 1990891) (lf 1990891)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 864774695835664408) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 7822284272944942678060) (lf 1384489) (lf 1384489)) (node (lf 630859) (lf 8559964864919107715080) (lf 630859) (lf 630859)) (node (lf 1135037413527748780) (lf 1108013059601661984) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13624254603) (lf 954870336271843392) (lf 13624254603) (lf 13624254603)) (node (lf 16040419471) (lf 8265060184905422045248) (lf 16040419471) (lf 16040419471)) (node (lf 5839167571) (lf 666609714423037964) (lf 5839167571) (lf 5839167571)) (node (lf 14020088509751603462204) (lf 1153049059096592422) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 936845489248239752) (lf 8264952072126085890064) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772813337) (lf 1130517865612050452) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 738671705165398036) (lf 2056415) (lf 2056415)) (node (lf 3326247) (lf 1071984267951407174) (lf 3326247) (lf 3326247))) (node (node (lf 10268893321) (lf 7822320290746845429784) (lf 10268893321) (lf 10268893321)) (node (lf 1630403) (lf 138004279394360) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 7674728322658879438870) (lf 6778560549) (lf 6778560549)) (lf 3309929))) (node (node (node (lf 4764803079) (lf 864783498371137576) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 7527091336166825705524) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082829) (lf 738665109437841416) (lf 114912724082829) (lf 114912724082829)) (node (lf 64329148440629) (lf 96768029556772) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 112711552835717) (lf 1135017070347386952) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751733905) (lf 8265105227498765598796) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443416773) (lf 792723703766220812) (lf 16443416773) (lf 16443416773)) (node (lf 141304224555201) (lf 1062963873080770640) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3556941829) (lf 7822320286348798918672) (lf 3556941829) (lf 3556941829)) (node (lf 417835) (lf 137999849668640) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 9002749779680795328532) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1108016366055506028) (lf 3350935) (lf 3350935))) (node (node (lf 6509830169) (lf 8264916056523206393896) (lf 6509830169) (lf 6509830169)) (node (lf 8412670172896167502018) (lf 1130533262130511942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 140748494503968) (lf 7986798631) (lf 7986798631)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 900827139401121836) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 9298077846437966217268) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 130853695979528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664330421) (lf 140748494667812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1171591) (lf 1135030259721961539) (lf 1171591) (lf 1171591)) (node (lf 64324987297813) (lf 1130533257969762312) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650887) (lf 1153029266142167052) (lf 16577650887) (lf 16577650887)) (node (lf 3178761) (lf 1098987168514752568) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 6715371531134182948888) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107765) (lf 1130512369127571492) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 7674737328758622568468) (lf 17248821469) (lf 17248821469)) (lf 3457357)) (node (node (lf 29140078370853) (lf 7822284270745919422504) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 138004683128940) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 134152230699040) (lf 15638257865) (lf 15638257865)) (lf 3539327)))) (node (node (node (node (lf 1597579) (lf 1008913528579162128) (lf 1597579) (lf 1597579)) (node (lf 10846928731713944436742) (lf 7896017206044386557996) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14027399365) (lf 6051198663690790535176) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639757) (lf 1098987168514752544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 92919001391241) (lf 1008913530995081268) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488486564) (lf 9298077847537477845046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395921) (lf 1153035862943596552) (lf 53331750395921) (lf 53331750395921)) (node (lf 2105589) (lf 140753461608484) (lf 2105589) (lf 2105589))) (node (node (lf 97316511015049) (lf 7084324422609508073488) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424633159703) (lf 1130511268139532302) (lf 65424633159703) (lf 65424633159703)) (node (lf 1646745) (lf 7231862345302922264590) (lf 1646745) (lf 1646745)) (node (lf 3473693) (lf 9002947964452679057476) (lf 3473693) (lf 3473693))) (node (node (lf 18143619768329) (lf 9297969744653746339864) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187618913452064) (lf 138001864065092) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990819) (lf 140747554947094) (lf 1990819) (lf 1990819)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 900827138058944536) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 7527172396562072010796) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053954476615417994) (lf 74770549047304) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 24696946768) (lf 135255903092768) (lf 24696946768) (lf 24696946768))) (node (node (lf 3020038157) (lf 1008911876090257472) (lf 3020038157) (lf 3020038157)) (node (lf 130853696258190) (lf 9298113881832055013440) (lf 130853696258190) (lf 130853696258190)) (node (lf 16309182611) (lf 8559955859918876213260) (lf 16309182611) (lf 16309182611)) (node (lf 9445872513900345131228) (lf 127555160834104) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013707411) (lf 7527091316375616405520) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 1130537656821645332) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126021967398977738) (lf 882786895388737556) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3391789) (lf 140753461887046) (lf 3391789) (lf 3391789))) (node (node (lf 1279055281669701644) (lf 7896125281440327368728) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 46734412161093) (lf 138005219033144) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 8560226081394077073430) (lf 15638241445) (lf 15638241445)) (lf 3408241))) (node (node (node (lf 2617434119) (lf 918841537642201128) (lf 2617434119) (lf 2617434119)) (node (lf 128104984289417) (lf 7379562419573154644020) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 1153011673687425032) (lf 130306155323589) (lf 130306155323589)) (node (lf 13724904574675183108148) (lf 1044931881579905060) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 918828891648401546) (lf 1008918479804039244) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282405043) (lf 9298167937122211463254) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 8560036924712169029644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 130857454403688) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235091) (lf 7822338300747308433424) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056381) (lf 138001997414432) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 936845489449074708) (lf 16980353229) (lf 16980353229)) (lf 3522881)) (node (node (lf 35736342700049) (lf 7379508369780556333096) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172895966150788) (lf 140754334302278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 936839987327189024) (lf 15638257863) (lf 15638257863)) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 1008900885470511148) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 8265105214304626065460) (lf 24741897609229) (lf 24741897609229)) (node (lf 1504246260973486094) (lf 891787497708126216) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986896951) (lf 7674737337554715590692) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361898509) (lf 6641512492847125954576) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593222676) (lf 140754333794312) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976533143) (lf 1153035863212032012) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 1062963868517138488) (lf 3244301) (lf 3244301))) (node (node (lf 10268893331) (lf 8264898033328603856920) (lf 10268893331) (lf 10268893331)) (node (lf 12953559221) (lf 138004682539044) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 9002947938064399990804) (lf 942181) (lf 942181)) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 7822320299542938452008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 138005220016246) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 108856349229088) (lf 15638012073) (lf 15638012073)) (lf 756694357259911184))))))
set_option maxRecDepth 524288 in
private def p31341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4352746ce8d0b520a5c73d90d588d2037227ac5a50be913c627a84f10a7d2de682887b2852b373407c802b1aa604f40178e7b076a431c0138b790202397469180b5004a07cc0f88367052a425a82cc3b708224162869c0771fe943460d08dcca19f171c26b905a9efb0ed47be50cd80a605ec0018086a1970c7c85850c987e6103c2fa85a91cf5431e016802919b543162ea84e507cd430e84e805721831edc85fc087217b1e6c37d50bb836e019c05650b98bd201ac1f750b780760464842504983ce4122858c1e9216142d627c83eea16707a411f822320d6021a858c5d300be08921f4c3b707d142be39987bb0e2142b603883ec862b081c0b38311862a0d6c1884fe380ee3f8a855c4f707d142a601d80a700260372853d0a72152373c1228e02a15309241258dc8a14f311c61f82471871429660e8c4d05ee30e2851c1ed008a084a850c343066a0cfc4d04637827a05a2319c6370b0e18ca84fc7e50e831f0c3a0509d8ba217d284dc5cb04351bd624c86f4a13312647d95097816a036284ac561039d424e0618cf8a123170c2348636a11f1ecc3ec908d8e5e088a845c7750fc21df2844c5c31f993abe2e885d31d5d07f60f38031050207f2843c13d02dd421605a80dca1070b447d64f999f3214fa840c563032941fe3fb875586b21d843aa4321864241f63f887478fae1d1a362c1db0d8941ee05a80da897712ec32747c78fb61f1a83cc1f104ea009283bc31b044941d600b85a0a0e70ebc03183e68f971eec3e5507185be0d9a837c1b7205d41b60f785e70b4141ae7bc86f6a0d3051427884c08e4f1c9c833c7db0df141967bc87b2a0c7101c1fd8af0a0c309cc15d505f977a0bc459f505d8fc61e163eb8784a0b70ed4213905980820f7282bc5a10d52192c29f47df892a25fa375c7df0dd641563cf856a8d5f151c3575053875a0f12828c7d90edd413e18d89e8a09b079c0fe410d820e04346724d35834a067c0d58d348c8f1aa4323504b875a16a420083c48c8f191c29f504985e216ac01a81fea08f0d2c822c72f0fb21d22821c6770d85410609e816a889b10dc2a2844c81c7158c0e840df81be002c071503fa07215aa81ec37b0c3a1ad281dc56d20730e6c229c7a30f4a1d72227c44f0a4a114a81bc5430acd40d6353855d0cd61b1a819c5510c2e3dca818c52b039d1b160e981d9136505ce2af86c482db12547a740b182da00340b940af81620024057502f80ce02ba371c04b07b11b8600386e30dc102de05b845701b9409603a9024a05b15b4815c6cf20533dbc3ce5027858e3eb238bc7d70e2d40961db85010bd20fc2811c5bd07ad40862df82510c01407e2d581fc8e5b0edc396457f8d0a15fc2fa501d85ce0d9a80dc55b08e5406616f832c9bbb012c0b7474ba01a1d2a6c6c7d90f6534461b68f648e9b1eec3a64d09820e014c02a80511a2240646848d8d055e363a688c10700aa015c0288d111bda0abc6ee5019a0320154083804f0212377c804c3b720114066083810900a240646f782af1a2540662f5804f0826400280bc45f095d404e80985f48dcb1b943e65015965214fa809d00d0f6940462e5804d07b5403e3cd876aa01b1f6c393500b866625d2804c4f908260faa803c5df20011cb627c841307dd04fe09f83668dd31ba4396500585520d9a801c3b707d540061db83ec9fff17942f582bc9feb0edc7fa4ffd8606172432486789ff715542a48a509ff317143184f7789061b3c3bfcf770efd3fde30286389feb17ac1f64ff384e60b1415f477b8ef61fb43ce4ff18bd23fbe1db83f09fdb3f742b64feb876e1da62f583f0897312e426f46ff8fa61bfa385c7ed0ef5056e0ad87690f761c2a7f4c55708dd3f9e35386c49fcb1f6c3b24fe38bd608d27f0c79d0f0f1fb43c34fdf8e361e7a377c6ef0efd1cfe3f0873e9fbb3dc43cf478f8f4a1e3a376c6ed0f153f6e3b5879b0e553f662af84749faf0e047d24fd58e8a1f5c38e4fd38bea3f463b287db0f693f3e7de8fcd8c0a18ba7e5c2cb07451fae3f5863e9f931d143eb87e29f8f1bb43a383209f8b178c31c4fc384e60af27e0c2730c52081414f4fbf8b22165c31c4fbd8b0a161c31c4fbb8de21f9a7dcc0bb0c1a3e927dbc6c91f6b19043f5c7eb0fda1ef27d9cf8b0c321f947d8c63f0f831bbc3e04f8b86f23e2a7d7cf6f0fb93eb61c083a29f570d841614fa983e207cc1b34fa7871e3e8c1cc4fa584e60a8a7d1c7210d9d3e8635383890c561b1a7cfc23d1ba91ce63ad871b8fc21c6a36fc6df0e7209c27cec201070a0a727cdc0f7039d3e660a281cc8e871f843a14f9787720eec29f4f95896e133a7c9c4b709d53e4606b820d05493e3e03a83ec9f1b18641444f8b8aaa186435a4f8985be3e1e139838506cd3e162aa81c29ed73dc43ad46f586f6186431f87bd0f7e1bd4375877b0fbe3daa7c1c1d503b224127c0c5550d653dfe0c281cc9efb171c1ee4f7b8e4a3de63ec872e8ebf1fdc1cb86f38de61d7a3d4c6df0f52160a7bbc7c30fe53dd609e80249ee718fc35a87bf1ee31f843ef47038e063dbe3f687ea9edb0e8c1ad832c9ed71ad429284809ed30dfc1d14f67870a0a7a7b2c38f0d9e0e6c390c7eb0fda1d62378c6f10e413d8e05f81c502261c1638d87e10e090e7e24a856c873b0e7c1a7839c9ec315241b781dd03853d7e19d838d0739) (ReplayFast.packedGroup 6 0x90438843ed83d20ebc397876f044a0f9c18b83c789c206520bdc3c71cfe39b474585d10eca0fcc1fb8e7b09b2000c8678e9107da393c0dc87ab1b5600f412083190e221cbc3ec874906960bb474a816f0d3204e40bd8e928f5700f482043ed800606e401e83ec8ed310f42394765a22e393c73687138e26000c0dc8e8b0ba209042fa87b30fb21cbc3888dab00ce04f4871471380063a2c2d185a921891326020842721750f1e7368d531d1639fc2e88003078e0fdc73d90cf1d2213240db8dab027605ec88845d78482435a0bdc643063a13940bd86850f561c4a264cd531cda000c7458e7f07ee39ec8678e9105ea0c4402083f30bde1324727824121ae25d46d5826300ce02a40928cdb037a3732264c00307e63a2c73f83f71cf601041f6c0690bae02b21e3ce6d1aa63a2c73f85d100060fb46d581b70ed239ec2d491171c9e09043dc83c5a13a00dc1d787b50f661f6c3ec87650ede0f141e383e70992131421b878b8a521e2c27547b98482022c3cdd0650be91e0e2eb80028ed3000c867842721d10fb67368d531cfe0fb439bd1171c9d0fb6745824107d9175e1298e5c87db3a2c3b890d722263a4a14ac31d09ca2a52001ce8b18b6000c1258e6c8007316c745829507e610141ff8e7b1cfe0ed4001804f00aa014c7278dab0bd642d21eec5e92155000e62d8e8b052a101473d83b507fe39fc1f9873709b2012c1ee85851f1e316c7458295080a39ec1da873709b20fcc02583dd0b8e3a442c283ff1cfe39b400184e109ee3a4c18e85d707da393a001cc5b1cda068c7458295080a39ec1da873709b20fcc02583dd0b0a168c1ff8e7f07de01dc7578e4f0ba61c4439787d91b9a1bdc0418003215d1cde14a83f318b63a2c2028e7b07fe39fc1da873709f2443a39bce6d18b6354c0d482951d160ffc73f8dab02761cdc27084f71d26173c18e817b0e261d5c3ea86850c86442239bc29507e63a2c62d83ff1cfe39b46a981a9080a39ec6d5910d076a17bc1f785e90bd63a4c1988267063a06ec4bb46fd8fc21e0a1cac7390729191e323853f028a13022bfc29721210fc603b8fea852b316c745829507e2138427b84f91d2636ac736831d034615fc3ab90cc8aff173c2bf46fb875a0f1a1f8c295076e316c3b48e8b1cda1bec74985cf052a0fc42f58e4f01161cdc74a87570f7217d42d3869f1d211bee72e8c5b0df60a542f483f187e2316c8468295076e397462d8e8b0112021c07c802f218e39ec2078e8d07dd0fc672e8c5b07e21bee02a80511c9e0abc69143f1852a0edc72e8e8b0dfa1bec3ab879b0f721cd41f8807520d63a4c2e7808b2192393c2f583eea0d73a2c2f490ed2192174c74782b11c9d1eee0f4822487e31bec3cd87350dfa1d5c3dc8295076e3a2c6d587111c9e01dc2f583f107de440c749471183d2174c86d43f187e20a5673f91171c9e316c02b87bb1cda316c8468e6d222e393c3888dab18b6015c14a8089010e445486347bb83d23a2c2e886fb0f361cd4111471198b6015c0d1906b063243c400187330f761c440bc511981f6021214ac0570529445e72e82b11d1d445607c8e5d1d163a367468eaea2271a54748457f8f721f542bf50cd8dfa1c4c866429581120a5404343f18bd20edc1f84769809e01543b48e4ea2233a4c34c8e94a21f01d41f5510d9d1601dc8608e4f21ae3a421f8c07707e11e2e3c587d70f29442e0388feea2133a4434f8e94a20f169c84e51059fa24272881c5cf219144061f99000883301d420c4f8f9f1e36aa876c3b700ea14041f745d7847e01542eb90ec87db0edc03b83eca1ff176c30050fd84be180287dc1a905ea411a87cc5b30996197a823c23f0636411c04547018fb21c0287bc1b9007a02b2847c5bd211d43d639b865f0eae1f3a871c06321c5423e26c908e8ea31fb43a88358a18b431482d8e7aa0d7068c83550f38996278a835c23f010e41ac878c31921b143be0dc803d01513f8e0f78fe2a1db022c32186850f561cda875c1b3015943a66a98e6d1d220c4417a8996a1cf0ed41ee50e59aa6069c6e650e3a1b2022c18b90e31d254386195835b07451c363ec870ca1b70c641124467876a011c23350c589b2136c8708e7a811707a404544198bbe0edc20c90b48ee30ebc18f90c521b2436c3b8446788d20f6a22dc46708b614fa871c4fb032943862d98e908f571d5c3ea476b8fb61eac2c1423583de08d2372c6e50ed51f463ec87d0a0ef07a402a808b8bae41da044c0890002022a86fc3ad005e0f1a847c3b5211d42c613d8366a0cf419c3b24e8ba1623a2a847c04b211d43660f485d9044942c63518e94a11f10941ee508d83563732757d08f1b9a3abc8468c5b00d2393c7368241219e3a440348e4f00ce36ac00480150632068486b90b11aa61cbc0dc84d90fb205bc3a482ed0695423608083ff1a4601c473f4eaf809e437c62d806b00d2393c75790d9211a1f643d985f4a1bf37340808d231cba0acc747508d83d2423286ec7b70be9435e18c82f5208e42c2860c0090032171c26b83dca11f013c73d908f18b600bc2028dcd0202348c037807100da393c7578e7f1b56090c86b819f218142be0f481a1063209040bc90af0449436e3cd8734a11f013c73d806b1cfe01a47578e4f211e43661208e6ca11f07a484790d787ee17d2746c0090026169474650d5852e)) (q (ReplayFast.packedGroup 6 0x4e680f800701d3396c0358fef0bca398a02ec44520950166261816a800f03a4218800701d2000c81781391a323494690805d084e347c1f9851f0b5210447bb8cad07d61ecc7bc805900ce342c3888d1c88233f943da83eba012427209cd02f000e03a400184271c9a11ec6d783f31d0239e473585a9048217d43da87b31fca04e47bb8067036e016466c43c59f7e1a3a09cc05b1ef21c446d2409380be1c4202cc03b07d5001e07485ff000e03a4001841b1ec5001e0748003000e349423d8e8101263a5a003c007046e03a41f980591a32347402f8319044a169c2d48d29219e347a02cc00701d2000c02c8e4d0126394a02cc42700b239a42d48093046e0fcc39b8e7508f63fc4735405980b208dc1f9831908f6106c09c8e78800f03a404980a5046e0fcc0038d0b1a32349468e85d30836348402e84271a3e16a43dc8225062e065409e83c51a0d001e0748003000e369404983f308223fc46d0400781d20fcc001902f000e3a4c0018e4d1b5e016c11b800304463de43d9847b1cf202762d485f4800f40bc00380e900063a4c0018e4d0126029411b83f3000615fc18b809d032915fe02d82251d06169c23d8e870afe1ae4744409d8146027400d90d5000611ec7474e8380b608942d2847b1d05410e18b82249ca73fbc2f28e52800f03a404980a5046e000c8178e93084e336472681e908f6001c1d68e78800f02cc02d8daf08f639e40198006a05f106c0744e979fde179474b41398b520892003cf770ec63de400387bb02720c5c0ca502382c20522810c5a70be93dde0198f76a03f11ec00146fb8b661bea808c1a11b8d40261208d1c9feb13648734e4d88f63932746c5350af536be2e985d91d0136b6245904a81d303a40e44da99d1a395a66cc47b19b1369e29c846e9b4b11ec6d44da19b5a36946d38daf1b4216a402d87b8839715840e54fc18b4e0892742c47b1d093e8626e8f7c9f1f01ac8014f8d80d61f82749c47b1d0139f621e80b89a4f111c82947018b721802074c0e91d2600f402081b7039e14cc29585610a421a8426f40e99d26000c73e8f8d036e02bc07487011a42343669382b11a351c0623d8e850562396a074c0f9007a00ec0208027000603a46568d07037a3432074c47b1d02336473c8e4d01663ddc02d87630e0203a273ece9300760104013800d00ce000c11b809b032a0c5c7c68e7d1a4a34846568d1f1eee1d8c7bc8e7b1a32094c68d4e7d9f1a000c0338e93008200ec04d8e7d012e00f423d8cd91aa203fc482815102a624bc4ab867106293e3603390029cfb400c73e8e81080239e27c0c5e507dd3dde223904a9cfb0fec1fa8e7c8bfb17f434d86a10c9e1682749d0bb1d26000c03390031ec7396c23d8d1a9d5f1fbc7b88f8a9d2b1b641d44e93859a3a4603381b701513a3e31d8e829a4f11ec6934e8d9cbe09047244e8b8d46399a3f6c5eb07dd1f862ef83ee8fb715242b546479f2e191a3ecc05521651f5e1ff90c28fa70de47b147b98ba61ee23e1c055208d1ec624a8f768f5f0dec7c642a7876a0a9a3d6c06f0fb51e962ed90fc8f47015487d477180c61dc23ccc06321e1079e0f3901e8f2f1a9c821444d891211320fdc1e703f507fe0f381fe87930eb41e4421f83d2087a1f3c3af07cd088e0f48222844307a41104761858a3f02391c7610e451c263b087088e771e9439d47798f4a1e8a3abc7a50ef11b9e3ab86e68e9f1d5c3a747778f861dda3b9c7c30ee51c1e3e187068e8b1f5c3a246dd8fc21b721acc7e106b11dd63f087748ea71fb43a942718fa609c2003c7d9000d160e3d885828f2b1ebc2c147938f5a160a294c7990a511e463ca85288ea71e44294473b8f2e14a236ec7930a510d663a9835884e31cec13840078dba001a373c6e7000d39fe2cb862e9cf7018c86c4e6d876e42b22d8c1ed213512ee35484ba83fb16c40fe4e5d877641a20b9c6a702e5393e12390488dc70ed43714dcd80ea40226c6c3b520451cb603a872c9aa71784810464f8d52193a21fc3b9087d086e0f6821a843307b410c421583da085210bc1ed042d0f661da83d887bf0ed41ef460b8d56182a361c6a70d851b0635386c08d7f1a9c35f43ef876e0fba175c1f305d513061dd84c0842707b410946c78d4e1b1a691c37d1f010f6e1da83da87af0ed41eb4cdb8bd243b23c1c3b520211cbe2af8fa080bb01740318d18854f11841ed417b86c20cb2001c003054e39fc0bd805d1a461cbc08f8e5c8e5f1cbc1538e7f02f6018c3c18e4e8e5f37346c680030e5e019c053803d0076354c0de8cda9b57094c08f902e9b1b000c0db872e98b705fc01247db84a6047c05543eb824a029a153c2a7076e000c397806709f20faa3eac66b0db50a9e20d8002844b174c0f4879b04490a86150835d054d1cbe3ed80030e5e01a46d580610faa39fa3edc0030e5e01a40bd87d58bd6106c800472f9b56393c02f872f07e6393c001805f02f601ac3a48e8e8f5705a400d80d88edf01ac3a4c5e520011cde2e7879b21951cbe745800302f61c4c74985cf08361cbc0358e6d0f723fd4727471388360edc27b90b887db17441f68d8d2139119e2e1846682f705ec73f8e8b1cda1c4c1fb8e7b21ca000c736819709b21eac3a447138e6e39b40bd8e7f0e2643923b2c5e70c711d268688daa8e5f000c74585a70b523a448678e7a8e23) (ReplayFast.packedGroup 6 0x20c0da81c882fb34c40bc8ca71d2e3d5c0bc8ca70e223ca42028f550bb60fe479e83f307d2138420c8dc31a523ae4698805109e61bdc3868e3b033e05f418c8f0c89e71c447948179194e0fe479e84051eaa10646e1802f1a6201442794711810634a475c8179194e34c402887111a021f6484784d91eaa347c74d802d1b0a431404283f3080e37743714d8580a21bdc7bc84769a3f020c02584d90e22340469885cb21223fd42308d1e8fb334a475c8179194e08fc78647118e223d54041804b0fb23e847ac8d291d72174c0bc8ca7048634c402884d921ce172c74d8d850e62088a6c2c179194e00a48068ff11e191f666948eb902f2329c3888f550ba634c412183f320fe1bdc7bc80510f7642f43db8f0d1a523ae42e98179194e090c041804b0632370c2fa813d0b56169c74d8f5909bb0c2426e81708e23423c041457d8ba63cf420c8f54882b011410b40839b0a05e46538f0d035234a475c823f005634c402887110afa10547a581030106336437b44158e2215f46c28179194e3c340d48d291d7200ac3ec8d850e2205e46538f0d1a523ae411f802b1a62400420a8f54a0030fcc2d185a90b56169c7948e9b20d23d62388cd8502f2329c78681a91a523ae411f802b1a6201443888e9701051c466948eb920023d542e98d8502f2329c78681a9047e00ac69880510dee42f47bc87b70e22370c80387d71e79401e7ab85e500ea44042fa5001a1923d2c6c28179194e3c346948eb9047e00ac6988415a0021bdc7bc8414a00305e465380511d2e401a20acd291d7205e4653823f1a620144111821f0bb20c6479e8dc3082a4002864cf0d1a523ae40bc8ca7047e36140158d3100a206a408180830dee3de48648f55043e0c646e1847b08323cf2864c179194e36140158d291d723c3411f8d3100a206a40818083217a1edc2e984070be9431e8628d30a093172c82450c582f23a5c65350c3a17a0212694cd291dc942e62b181cea16b19241754daf8b9601346d750b39f1208d2857c0490b920c2410c50ad8f12139a855c04707b13fd62078ff4a137169c01581a90fad13fe27f8feea123172c02683dea11b00bc04341418282130283fc02900a24462835c4f9081e1fb2834c4d7209301348734e939fa2414a279ce93010513be27984ef0a7d411e85e90dca05f136437150138b96107c153500980963e82153c047054d3fc61798ff0a00f05e465380850106068c0d48dc31b0a10648478f3d07f23ca2800c075200d3fc62da81fe9fd70bc44ef4d278b6e349a305c43b0c153e0616f832e9ec71d2c1a54f5d8bbe180274bc1011c753a4e0cf8e3a9d1f01a40564e89806e0bc40ff4e8780be0c643dd4e8589f23e3a741c7850f2139a601c83f71cd207fa6d0cda10f690fae1f580aa9d0316148004e79870a3e9273ac0d508e139ae2df82169cd340343da909c82f305e47724e5385e2393c726c74b069937762308f4a9b5f08d410c8f89042d36962e582188d9741fc365417982f23ae4694c2b11ead34960208423015534862e582169a1b0a4410b41799a1a34c40bc841b085a347e6d28f3c9a3b00fc10941799a4a36146948d0d02f202bc387c1b7039105e678681791a4a361411b825f04b23d5474d85d30dc3393c2d5901282f33434698805b1a4a36141f98daf1e9604ac7868d1d1e5200dc3708e9b0b6e08e417881ff0e4a3de40bc80af04be3d5438883f71b863cf439685e51ead05e63708e9b1a3a3ca42db8f0d047234946c2803705e207fc392870d1a1a34c402d81b71b860c640bc46e19a4a361468e8f29006e0eb41f98daf1e9604ac7868d0d1a62016c0f4803f04b202ac85d806b1b863cf409d831907ee05e47aa870f0b7e1b8410b80b30522340268ec3f31b5e3d2c6928d851a3a3a6c3c184611a4134766928d8507e636bc7a5812b1e1a433c7ac82f500823434698805b006a16d411c81ff0e4a3de468e8f550b7a347c1538d009a3b347438880671b8536be6928d851b5e37747aa86a31eb937761f983fb08023cf4794806b0082433c26480ad1eb2370c0cb85d71e1936be1f98d251b0a097c7aa8f0d07f6100479e8f2900d63474694c1251a4134966868d31007a06e46d78f3d00d6106c87780ad0256049411b825f04a609647a58d011eaa3ae47868e9b00b616ac0188d2908023ca47d084d91eb20bcc82081ff1a4a370a694cdaf1e7a01ac01e81b9083602b478690ef1c763d5c7c084f91b8606846944daf9a1a34c46d781b9007a393475c8ddd21de02bc033823704be096478683311b863d5474d87990b561cc48068e5307f60fdc7a58f291f4213647ac83d905e611840ff80311a01394e18c89a3034238ea726c06904a6029a6eec42d1e96343423d8d309b5f04ac6d2c47b1e95368680681fe9a5305d4129809f01463ae41988f0d0632268a692cf7b0e21347602080a9032e433c87781b71a3934866808d1f837a38ea26dc4db02dd34766e18d850bae3d6268cc29101b1343677282b31ead11de2e98243044511c6238852f08ed342e2ec806319b33de41114cad8b5244147bb47378f6a3f94246904a82f304ec0ce8178827319842d04007827240bc69080071a1a000a2bfc13d1bb9104613d85a080b306e402c4139a03e04e21f5c51f014d04e600380690272000c00382b1205e3a1209ccfeb1cb5001e09c80071a35))) (q (q (ReplayFast.packedGroup 6 0x331a90dc2e306cd47ee8fd8312a4330d9c7d482770b41485e00d8194a42b185c71e521389322adc25880c11bde0a5c665521185b237ea907c4b1093238ba906c371229d482e2468450a4131bcc1cc5207858a37ea686c0451a19453e30b914ea40b15548b552039f1615547dd916aa4030d141ce51ff8b42474c119832ca3fb186471e51fb86c20a928fcc6191dcd474e34386890b413a6e1bc8e9a9cd316dc7344cad87f632b28e4c07723a5461e2da91c8a0bb0ddc82e516981e245a28bec48922f9436e0eb9186a0030dd48004d27870a436a36fc0311a4d07ae0f586de84e307ac13845d7833a175a8c4c379231147de1c88f54a3c30e1c8f051db86fa476a380c2550e011c36031870ca227153488944f3806e13ca27fc5e509fd3fd60258ff4a0d701d483543dd876e0f7214dc5c5053534860268d20a2a30e0c8a84d1f84ba347a3f6c0770fd916c602685b0a3eb151424e856ca313154c8c451f38aa60e6439c9188a3e312543f550d786fa155438d8f710386435c69151ef8a9a054c1be81c2a3db089c19551eb8a9e45aa8eac55323a90e9e16a83a6a3d315ac8f3d0290d99479621b854b0a51114e229856ca3c7061419551e18cda1b028efc38322b547761b0835b04020a7a8edc555038947662508112a3af18ac0b951d581820712232c06904a602aa22cc03f04b246da14dc0450536086a192c45908ca14fa191c32506a60c8a8e9c5eb1fde158c0e6447f896e11fc27451d1805a16ac3eb447780aa11da8e7c067027a06cc0ca51cd8c0a472e2f28638a3930bdc0ff51c7863208928e2c5b70072471283ac01920e947168298fdb209942fe74481a9217e1caa744c5b71d11470e0ac815311fd467e2d49052881b10348cf51c1881a47027f6cfed0d69470622f8782a37301148dc51bf809a46da8dec46301bd1b9637290f8a37706cc05351b98b8a0a6c10b4f5d8b723d728dbc29322a546d62df825b0c011c9e3938e4ea367246c0638930a363010c06c51af824e00ec05551978aaa0df435a44238b8601042119196a35b1b541d351ab8b16166431847018bc21c028d4c68b065d41760aa905c8cc3198436151a783520bc44cb51838092460a8d2c5db0c71027685e87b70139468e02b83e6a3431814836519f8b86465a8cec58f0c61466e106829ca333170c20f919788be0f6a8cac2f10636276a8c9c4130e914646225840520a5463e27b832ea31b411c04247978aba0e1c3cb4daf8bd601dc6d7518b845208ac7f75189818e071274dc4890a8a031c0e28e9b22f9461e2a49000a30b152436e51838612459a8c0c279057d45fe1da83b908d945f62a284508ccb199433a85a0a2f701ec08b51798ac6064c0e651778a92076c8b5478d830a072223fc47f0dde1e328bac563030e07328b9c18f039145c67ef856aa2df125c8b6c54903b61c268b583519fbe15b2145c7090f4d0a1e1458351050d45ae1bc80bf03893c6e0ed880c99373c6c64d83f91e5941762a686590d6e41747ca5169811a3f26166813485ff3f2417f51678b92086a81ec545219240f28b2c2270661458e30d9161891644928afc7210d993b0e7618e971cad45462ac9150a2bb196417d515b8daa0e928acc6d90749455e1c18fe6a2ab336c3f6832ca247448c3f151538b8a085a86bc14b21ad44ce1bc8f4b0cb21c8c3f49132a2a31b5c7f3514f8aa21ad28a6c37f0749452e336830ca293171410a5147865a451633d86c8a2873e2c8a0c7dd227f3dbc89ec3910d9d44ee142823d0c7944e61aa86cea26f0e0c36a8f56a26b0b3c7b451338c3a154435b51318c324492897c551207944b63f3912b8ef244a624a856688a310dc22851278da63dd2892c38f0fd5439635a90e50fb9448e3c284cea24305d4275511f9f460e5a88ec2310655446e3288d22a2330e3c3665117895638ea88ac4890acd444e1bb86590d651e3e3c784eaa2231b541d4510d81a24432887c33f072d44360658024a2130b7c18751058a6a11ca881c5c321cd440616e90e8a1f73dac35a50f18a7211ca876c3890da61564361507da0fa1b32874c6591f5f0ddc7d786b2a1cb3dbc36750e3897a052286ec23b1d45436e100830ca1b30e0416383a6a1af194418750d5886e1202868c14b062143362509032a1931f9c3bc85668fd71fac36743c58bc60f12863c5611efd1b2e34182dd0d9543161c183a4a0d317a41f4477f8efe11f2803c4371f4140060a881c29f5f3f2417d4fa18d9e1dfc2404f8d8f1e1b423abc7570fe93dd633686c29ec71cec3fa4f598cd61b0a7abc2cf074d3d5634186cc9e970dcc2a580c71e7b05640e34f2981e64252786c2d707513b962288e9b038d3ae67d786cc8e2b03cc15f41ad8e2a06b274dc7770e3d1e3e3c787f49d2f172410a4e3b887e14fa6eec7e50eee114238ac71b0e29370e02482129b0b089c15d4d318b7e0852694c0752005347e2df8d01807e085a653c41d1f191f667f882f31ec51c460368f748df7176c7de860081073d5c04182b31dc915f6038874889e7132c37d417d805e1f5a041c7d9010505e62e985f4810705f40bc8ca71a6201443888f29005e431c04286f71ef234a475c8083062e0cc43dd8e7b0af9020e0e484f3039e020c09e817d02f2329c69880510e223ca401790c7010a1bdc7bc8d291d72158c0ca80751e7a1c362ec822289e7) (ReplayFast.packedGroup 6 0x275c95c833d187e2d6c70382b3055a073c0e483670ac64ab2934d17526720a34934933323ee3dbc9955339a2ea0dfc1d182cb051a28bc4eb8a4d0d0612647db85f30a3e290299bd321007e0c2a99ad28d05b237a2946d28d151a26cc19e89faa1cb15348725333a4062932998c53303a14b2e0c291e3055e4b2c8024c6b848231aa997c3912635434632890d0a65b347c188532b8e324812994d25b147544760c7911c9d8b1b6c76253278b8218ba992c07305814c8e0f881ef05794c861859303042d4c7e2e2862ea63b0b7c337866323fd42c635590b0a63712643f553198b1e18ba93dc51724f54c5e0c7818b00494c56987807305754c4e16f9264a4371aa490d531180860114188527386c209e406c804324e54c3e15f82bb261b179c11a530b988e30ec11e8c38a61302fc0608a44a5ef4bdc4e752b9931e01ec4eb4c17a572305c07d810319c918f62f9863c8e431c84983c36d073506be38b81ae91b7236c46f8024a60b1a0c8fb84b702ee1e3a20ad303082a0c2a97cd12f213e4be2981c30b0b920c3a980c07503294bfe33d86a4a5fb0c341b381f504da0a1297dc30d0b8a48ca97cc0c30c3a0a1a97bc07b1425493e9278288a4e3058c93852f5871e0e6a979cf6b07354bc636d8dfaa4f7481493d52ef9ed6348a976c61b19f14b862ad846ca5bf129408b52c38ac6064c0e852af8de21fd2934d203145d490e1238ea298cb1c8c961410f817e043a631c0bf14a1314e6318c53048e3192913c0bf0e3e1d041435213a55e30fc6ec82431c050a3614692270c4e4b84397926901f2484c1c2827304020b1414e8d27062a0b8c83d80db25be3fca909d269058a0e141398201053a4b8490982011a4e490c1885227851a4b849099269070a1b1c2ae8201070a349c188923b05c2489c15252e7896a38ba96ec273058a0a7a96ac5ef04cd4b3e2a792e6a1bb4b3c72f90dd18e94b3e96e824304923922934c28d25aa484c967828d01f219b43979268a59f4bac94689fb13664b3c975c6a71f11484e96a828d24f222f446086a7070a03e4336872f24a6484c92a86c7247240c2974c54f06de4b9e0a981c2a5cb08f46ec52e380ca01a415d52e18cda0a320c4c18922394b7e15d801f23414b7662a823d18c14b6e1ef9091008e0a7296cc5930b3218e2951c385041a4a8a96bc011004605aa96ac28d0daa0e141d252d381820702968c37d23a94b3e19e8a8ca53b0df47c2428da04e49e445e88c12502409c93c8a8d07220a34967929ca59714dc0e8428da4f2409c14688bd11824a0436d82c513f60ac407c8a8d09323d3c78884b3067a147c4d9428da4f2409c46088bd051a3f0c94e8fbd259e0e4454682df065a178c96552cf8d9e4a3e73c87eea237379c18d8e0c851b4b3493c9027058a27ec1c280f9259e446c16f92c51f12478c947828d16b5446e8139279058a27ec94e8a8d07223efc24c86cf0fde1fcc7b887c1223619042f785f30d4a2abc2859276a59f3904966d0270db53ec63068fb0a5973e2435486ab0b414b269608d22a58f0fdc6494e7986fa39e2962c2df06550c4e1be8312a5871fa435b52c18fba4afe7b791f69a5714cc0e64caf8076029a60bcc17195e042469552bd95d64aee5ce824b17494ae660b8c0d01fe31ca734c2471cd14ade1b0829ca56b00ec0545293a52631aa959cbc117ea091c5c2410fa3b61c14087428da5620a341b38ae5047e2d5a958d2b1048a08fc6e252b1987608e461c52afa55e090411f8c46a55f37841258c3aa55b0b8495241ad86fa06b47c2430186020d9a955c2e106cd4a3e1c28067251e029a954cead18d6091472a52a7848e3712947c20d251d4a960338194a54700ec14e529da4f22b141c2929d07454a8615f82bb0bce4a7e0348234a53b0b1c562529b87e617d294cc03d06214a5e425834510cd1a2e3458193065d4a562a884490d694a4e62f823d19494a462498114a5030b7c1078f890d524a02189cf851a46052c189432382ee1a0c191528f807a0c2a946d28d068a0cec4f8528d934e0ce44bf52078db6481a945c2e1027a0c2a944c36f07354a1e1b886b2a50b47548b58a44a5070ce44eb528185be3e2435591fea4ff3484188527d8ce20594188527ba3d62b7293cc36f1ec949de2f1868ea4630db4918524ba4964752890c67b224149d624c87d2a4e7081c1855271840e0c42937c6250d8d49b605f8286a4d7052c0b281c3037e153c05f8a4aa4d312c424c8e00a4cf1a7c7175265844e478a931c27906cd4986296853908e9497e0f9922aa4bb3eec8ed4e799ee21c6c2aa91db0d6a02ec3068e78a20b14ac882525b86e23d92920c6ab2481083e1c2820f0cde0c3262dc18318b5496603280aaa4af4814517525585c23e1a928c55506fa49440e1523981ee48e2929c20d02c60c42928cfbb1a45493e3a0871ea49b190c372524b8e720e6a924c75b0739491e11a82c2a48b01cc0e8524385c2489a920c27706cd48fe7bc8220a47b0d841ae8410a4770d841ae830ca47303d4012523782ba00927ccc1cd1f320652372c6e509e548d601581a904961f5a919c30d061e012410b5231871a0e6a917c87f11061682916c619148948ae1708024a45322ac19c8866a44f010c0b543138ca20c4a912c22901ee0b02208cfa908220d9a911c0451cd548860229096a43f1ce41ce521d8212)) (q (ReplayFast.packedGroup 6 0x3f0c8e685e30ee21aec29f85631bbe386c6cb8e2d09ca0c7c55247719eb23d4c7598dc11e8a3cd496d877107ee3c82324c2c504e6089c6c282e526523f0a175c28d04e64dd416282eb1fe60aec11586490c4218e2324c2730d4e0d9c32490310d8d19269bf90b485d703e49ba82730d4e0d9c162828d0c923f0c7df82eb001a41ec8eb864d8d3e1cba324c28d04e61a9c1b3936f1f520b1407c822b26f64b7431586210c4e12c424c907b0b4219240018047008619347a886bb09be350c71593831c213d467ac8f511e4236049c1c4cb05ee29ea9bac6a71f5209cc1b382c5044e36141728fc326ea4ca29c0c22b0c714df6141937ca6f703dc07a8273040a080c06d802526f24dea9bfc14303914df69038112a6f709cc11582b90b42188c30553798d520ba41b35377871e420c3675375840600ec13053738b2a4dc62cd8638a6df167401182eaa6b3006c06d5329a5b248e2976c14303993ebe32c854d02aa3eba324c649216a4ca4006907a85f30cdc17c524b86de492a96ac66b0e5d48269ab8fbb2225420e1be9082a3d70d041ca9000a1071fbc3fb935524113ec60f681ef04c53d662ae8f588dcf3eb4089448d886e123424045258406035c1504283a106044a0abc1770641044e0899359051a28ec510811786ea3d92089d35923d64d6408b81128273126423e41179a224d6407c80bf02721b9c24c81170abe1aec06f84b125da2ada08bc499051a299c11380bf06f2055c1aa8525136605440df871f0e0e1d043e081170506190403c81f525a91496113818523c645941ad867b0d221b243638fb10fe5055e24c80bf06f24c6c36786150fde1fcc38d87070dde1f048b581bf022e1904292815102ae1f5c23e413982724d648f5c3791eca27ea09cc13926b2044e089917523d54d9e28f84b2a3d7145c8f54113817e0de47b2828d26d62a344d98391093205440df87190e3e3dbc38386d102261a0c07290b915814d3e1f984b2a55f157c9b351eb9a222a345608abd07221a0c8f592af0da104e607c813901be02fc07c934ea6db12c4665536982b232ca942c263250a09a209cc0f926b2089c05f83790dce0a349b4813926d633543d58d4d02a23d944d94139830a478c8b281f302714dae7b28a6682730d6c3448138a6d33d9446053678c4a19a435f41398abe05cc361861f0c4a04e29b2c5df0b414d761ad832ea6b3477c373527b8bfe09a2703cd8506c247b20d7c1af0e391b9e7038a510dce49ea3d5c0430f554d561be935ca1c30b948f64e079c0e1b9e9ac86e7051a438455382cb26aa45d456f86831bf20f146fa53559506273c19b8de8a1c30a34541837518c60b2c1138f6d21c219ec4e78151037e1c648a3cf6f0d911b9e9ac86e72406451a7b6c22705963db2942c03f22cd451e1468a210596089c87093550e323dbc1d1835b228d43860c290e08dcf4d6414682cb240628bc51083910d9e3dbc942432187221a0c19091f6829b05340ab86e68d631d543f486b0a6b34d644eb536385ca0d9a942c7dd22261c641bb828d0aaa480c9b18f8523b64a1469186b51496052c05d865105ee183429c85b11cad399e154817a99df33bc8518e66a6c70df414687190fba48147c28d2305ea28829b0c28d240628829afc60d08e14d7638d8f711f0a0bd4691515d82b245729aac55526a94d6e17b8d22a6b3480c509535786ea153c0ac81c2a1d315540ac90e89f730df42aa871b1ee23ee29aad001240a263a9a1d2d11f76453a7dcd1db1f721ad292bd13f0e3133ce67990a31ced489e1468a5b145e495c30c81f7244d36960268da4a5cb1c743a282f898cb186463252b9a572296c19f8a8ca5730cd419c8a66a103003400a80a698cb15541be8c6523b53dd600e800f01b521fe9728e02851b420416f92b9044e0cb434c887f070e0a342af8f74a4e70e1c7ba51b18cda157c99e428d90fe0e1c84080f9051a1a9c16f91b124e54ae607c828d10fe1a9c1c3908105be46c4931828d01f20b6493c934d198d46c695c91b0a4d70114021830aa10349ac840887f070e19b4939855f0d8e18349a19350a6a70e7499ac75926133dbc9a35273851a03e4984526ba4c621fa840c87f01f20a341c386a70cda498c935933524e64c441b380d9212e0b8400981cf210207229a8d32f151949ae43f92630cda45d493c8a8d24d62b02984d309269f12c424c8ccaa69b02fc51d534b820630f29a4c1531839498e1c3915aa363498c8d85347871e1b3a9a2c36d05094d0e24c9124a68316ac0ff42898e7e0a22935c28d24f228ec1bc80bf10fe0e1c8fb87ef0e361cfc93591eb06222af40fa90350c1a0a1a99fc00902d54cf61c392fb0d8d4cee8209320a6730c3c024830ca36346c420a532b807a0982994c2bb057e4b6483652f78026002406e52cb803e004406c52b9a4e60d9a956c3870cee15743634c4b8076119229cc55b08ea14e426f487f851a21fc5288c4b24f734445624c4b90fe0dfc1d182cb11f223d414680f924f60e4455382df223a4b2c85892f7189549ee36787f30e0e1fbc38d887f06fe0e8c24c82cb051a2944631811724f64bda43fc87f051a381e901932890ff0dfc1d182cb1c0e0b7c965920305be42c488e828d01f2220c43f92b918974c74919830f061a3ef402480a7189549a603381c89c0f49a4901837f07460b2c146898f145e) (ReplayFast.packedGroup 6 0x4de29c2c37b0d654e0e1bc81c4947b0de451e53818a3e14341f7537f872a0712970c4d925c14df62e383dea6f7135c187537980ea0fba9bac013001203629b7c5eb0b413b4663e83f718fd3b2676483f91da131b663683d898eb1ad47b8838f0eb60e5a638c36f207531be63a8c6f07ee31c290cd21909bd4dae1c386c6a3cf479c2b65361871e40ea9adc38f20594c86988907a947b0df451e4d01801a0b840b09320897b12f468044bb85c612ea9a8c16b06214d361b781c4a5eb0dc497a534b8a8a150c4af53438f060f5c37185c706214ca62dd85bf06194bce2de90e6a4b3012c18851f383b624ea751c38f25e531ce8fb8a8898db01347514c0d86f247ca332c3870cca1b1a086cc6d18e604340858c0ca46f07b40f782669c9707b472552198f060c42811c0d30049340617090228ccf171468044bb8cce12ea43fc87f1b913aa60ee81db129139be1c292189ca3028c09a4e4b83de09822e1c5c307ad344e01e9237015930562258a3e981730546058ccb01f63112605c0ff0206302a655c06b007e02aa60acd131956042460a4d0f9a1e4d2c6f74c5d807e496262bca2522de24ea629cc5d1c96315c11e824918a5392e62e824b0482314a62bcc570486392a62ecc5d1ca208e41228c529ca33aa411d8c8298bb39bc728823f18b948762b281dd0d8a075c4814ea3870a011c02591fa98db37bc90e8c3c98c331b47508ea304963182636d32918ea09046365329848608fc75f53238b221302989c36d06e22212915cfa924560d9a979c37125e64a1a90bc013242d08b604f85f904594ae68c48739260d3f2604f8fc8a50b07dc6a751d79a4245248518470a37b186482e422d845a09a22dcc5b91f9942fe01790be82f7089c0bd8d84a11718cc7a64fd58b62086c2e2846c9eb34ae44f889e5066627ea639c10d18e53d560ec88bc9d8b07644604ea58cb205646164cf3a1024a92674c03f014d1ac631386690d81113e2588cf8822733cc76281130d6233a43628389216a2adc06085531faa2a341c884a11eb22af48458f3d14ce47843068f550fde1dd422783bf1d493cf61ba8f3ca1170e4438c8f6f1eab3d5483ec50d15813f563c68f7f01ca14ac7f3860d2416422c2464ce99d8a28ec358811301f21b149a6837922ea12645608ce9151a0e447aa87ef0e3641f41c38a671faa3cf62a78f3ca0fb3b1408986c501f21ac49a6849919d228ec991935099d328ec3c6907d06b60e1c9328a6705b227ec0fb91e3057233a49108e62a0fb3dfc2958a3b117a23047f386c320fa475c4fd866d14ce45240fb8cd7237a000a8ebc1852626089c8b28693250941f63c6818505b20abc83e833124721a4c04d91d703754c8e306861b02e62ada762d0c50d613aee3f784b70db934b61b6911e98c70e3c1b8911e8d631ac40898c6303b22b12631cc6319e707640894c6398c645d43588ac1093233cc4fd8d2d151a1a0c7db85f31d4b147c5574d2d830a1e3475d8ec51dd20ae47528d2d06613aee15782b31d760cc47888d2d848219ec7db4cf399e6044c24c8c63058a03e47748edd0966029463d81011a5a0ae42158268a0fb06048704cf38d62044c67981d920f91d7e3af91f6a0fb28ec30c935099e7044c3588c630f1a03940ec86f51475318e08986c50d63436483e914d07521ac45288a8318c62a9c1658a1303ee0cd467946b1a0fa1ac48a691752646296c53f920f14414c8e1d4907d0d6245d4916909913ae28bc526833505ba3c4419082b30c9148b616583a8a41f4b047c5507d8d620e941d4835b25c91ac6358811285130a243df46b18d6242640e9898e8d63074c4e7411382261ac483e828d216a29d48ef8a67071e492a83ec28d02262a0c358837d21b24daa089c6b1022642d407c920e822748b4089932326520cfc83e5329822e4c8c07c922d158a12649048f03157a14542595323a45a044c706833f068626ca916d0d90d631ac491680f907264842677ce972292428c2d88dc30a711ac61468cef0d62299a913c1531a991ac6146936123be2a0a177c37304fe0bcc17786b099df48b414680f90226489c16c8a3b269a07dc6775227a64643140898a512652489c19a8e0ca653044c1d28dfb1c1a0d6c1a192e5131d4c8e9168113051a07dc99183831bae3a5c8a486c0a647044c0fb828d1bae4c8c8a491fd18c54c8e66a90a31bad4b968f182af0f194b6e1c18f58a45b08dc089520786e21ad282bc5e920ad3e560aa8f948d6f0ddc35b51d7a306099a17dc33705f5473628584b4a35b457456d861b14a1457630b922ca16b0e248eb46e784061b9a330c3890cc1420e1c483669f0b4d6c7c2507d958a48247ea4fc38ab611d47e184729fe717143164fd58a2e2af27e1c3cb09653d4e7ea90009ea30dd40a892e520013ace1be93428dcf035c14e414786ea4d5c7ea915c8227051c373811313f60a3408b89e48227044c3b8c2c7071246b2373c14714261b9c14689e513f60e3c841934713f51b9e08982c70dcd1aee173832c897f12fc327464982ea0722193c39120fa0c9a141c4b31c5d051e0898283028e0e2490342eb8b2a166c31c9322828f044c162827326fa1a9c1b38fa905d63e9414e8621040619240a38ff327020aea0a3c28d04e61a9c1b3936f0c4e18843158fa9058a03e407a9239087e12c424c9379028e050c2d0822b0bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c5e18055044a41dc7bc87b30a02101c6e68bc48a03174c27ac4f5263e2f22112cbc30d522f3c84d85010bd2336c2d1868f07e6410a044d3e5279e08dc2d4840501122c741128fe50f6a17d40bc93c7204a2e62112c237279e4f940448b1d080a16a486f84c3044a42f43db85f502f216045cb9085276e2cba112c237279e4f940448b1d080a46449f88225172e13cc5974225880a16a43548055044a423418b81a927aa2cd28c8c5a9080a437c2618237279e4f940448b1d027a421402a8225211a0c5c0cb81ab16be13e49805085827a0124355853d0a6e14c40f68b8d17320edc66d90570a3e08240b74b1d880a16a41b1867b0b9e0cb42fa87b50f663f947bc9077171a2e5c03a84f3165e13e4184c13d036a0652044c4050b5200bc11b86ab0d521a9c2e493f30b9e17d43da87b30f6e3f947bc90bd21be414c83b84c3088219e41038201061218d45978b93035246440438089160e014407c908516394fce2e484050b521aac29e86a90a6e14c435381ed27e60edc2d090570b9a17d43da87b71fca42f486f93f109860c2433c53f38d2a2f729f8cb991682015487ac1a92119426e355853d0a6e14c45e78bc3076e415a5a3cb4721ea0ffc1ed85ef04d24f9411b909b172a4fc45cb869f17354fc69e485e3173217342d390210c861ed43e393f12092107c5c7847b05662c729f8c4c309b2197c17a8b2ea13743d45a393c927ca4f3c9f885e309f61a5411b93f317fa426c59e53f3a792173409e81b509b2412420f8be507fe4fcc3d9902117f94fce7bc8e7b08f60c5c0ca806d16514fc65a390f507fe015c9e485cd07b617bc13493e5046e4fc49f98c0327d240829f9c69f180d4fc61ff80570f7216942d3931f17f20b142d8918305da2cec0d487c2a1eb2d1c1ed93e515d243d434f8afea1eb018c9e483db046e2bec2d393f32092130c26c8ae305ea4fc457e808b0c8643d29f9c06307e61ee457e93f18bc62be226ec04d09b92d1e9e483db168e2bc49f7c5e515f12d1e9f283db0bde09a49e4931f168e2e345eb80550b4a2f642f18bdd0f720fcc82484d909ae2cd43d18bda968f4f242e583b50d5614f429b853103da415c2f28bff279217945fb8b950b4a01543dc83f320922d1c26b8b3d0f462ff29f6c029021202129f5c05527d333643d953e587b64f941348bb70d4e4c7c5dc863b17822ed42bc93e785961b6a9f2c25b1739464601485a523214f8e2259052a7c301543dc531f8d561a9c98f53df8d56472a98fc293263d4236202908c96a301541db86ab0d5207b49e485a10b464f7c9f084f7238e2d429f0c6a927c14f7e35493df27c313dc5f953df8d5210145e784f789ee1a3a9eec3ff080a2f0a5bccb79277105f62d4817ca7b72f441fc8afe96930c6c18f8b48a7af0e8c36d53d397ba0fdc5e74b478b963fd21edd3cf168e0fcc1ed868989f234a21edc259049e2d1c9eb823707e600fc34493d320923a4427d84d907b54f4e1f993c517d23a42344c3f3007e0d8c344832d239e3a441ed8be9278b4f141fd840117854f165e983f717892fa629b93d887b74f1c1f9803f06ca0d7c1b185cb20920f6c86784c3061e086c06a82a30c1a108c5d083fb17d24f6c9e293d3171e2cdc5f3831b0c861eec17a90f48d131a2434c8bde8d130fcc1fb83fb0d124f2434c8bd08d131a242c2803f06ca0d7c1b191cf0d2a0c3c10d8b9f1746108c15382a2a7b716942d393c117ce108c5fc53d98242073a9ebc25d04b22e925a3c25d04b22d1c5d253cf8a6e07325a3c237049e09645a393cea7ab17a4280868ea7a72e3c0318bd2a7a314dc0e74b479ef22e1c5ce8093168e4f445d6831b1cf62e84742c41b1d094f467bc87130e1a2e829e7c259049e097411b87b3174a2e1c2e99021175617d42d490cf173d4f362f28ba8a7971a645fa53c98d561aa40f683b50b9616829e3c5d10ba62e329e2cbb908462ed29e1cbd5178e0fe457a53c18b52169c5e653bf80d200fc12780aaa77b127430b8feca777186c30c8964a77316a41fb909ca76f0bd43724da78ab6369c26f4dc5a61609241218dc4835f054c0d792cea76b0dec30c8feca7670e047dc5127870e156489353b18ef21f6a9d7c15303ae4a749d6cfdf0fb54eae2b081cca1d7019c01e90eaa55303e42574c5fa55208fc11c8c5ea753132c52c4d8b85e20bcc6c553a780ca02a29d2c12309654e8e1488d20a4470a4491150fd885e43f2839c5d920e54e8618b929ea73f0bdc6b5539d9b92376411d8c3ea7370f8c776515f871e457c97a53998ab611d29cbc44b0502286a4aac4a3094e255299fc015267d07061a881c08d830e0c36051fb870a08048fd4fdd8aaa159c7ee8d22a6bf1e7c38d8f7123b6465c05d935ea72b0b740ab50fb86e2186487d9306a2af1b548ab53938cda4daa9c8c495073e4e3e31f87c10f41447e1c7911ea71b0ccc1cb52db8daa4b6a9c5c1f70005177e2ef83e8a713187c30546738c4a19cc3635123a22619648914ec986ea070a763cec9080a0ffc763421584260854004858504694b4e379839ca3a3154c96951878492474251ec36f14791ac61c486b09897049462550db806a461a1d3c381074d12fe1ba90da85d30ba425f44ff80ea13fa1f6c06307d91b2e1c886ca8bfb17e42fe4fed8a8e3fb28aac07522a94dfe1b7937ea05740ac2b5538789f2) (ReplayFast.packedGroup 6 0x90457d8b970baa2eaa3b2ca0513fe19644ef45d5885a04ac9df4295809a1aac8e082950baa2f2c34f93c10eca4dba2eac29523821754026835f0d4e1d344f685790db60e8c1588ae917122bb412193eb27712ba62d4934f26ca2ba24f6c5a916cd1d3629b808908ef488c0e6429588ee19ec74083e1009a022429b83630a762fbc5db874d24462d34281832f05291d365db867b06c62bd45a38b910e670cb411f904e88ef470433d8e8101121a9c1b185790d3e10b436d8513072611dc5f78bf115ea2edc5a38b91065a08fc809831b0e6627cc4f6874d0cb20d1a23bd1c1085a1a7c35593c108ee4dec3b28bcaa6f71aac3b28b6795f22eec3eb8b6688ef470434f93c1085a013423b936f97164d3c5d8447788ee2ba45c493658fae2d5a23bd34f15da11dc1218f790f664ee29a7c0630f714cde07c8519088212c2911c03f085a42ea8e0ce8117ea30045e88baf23822fec7de85a9009a02249118d0d1632112c8cf8fe50f6a427499b82b117354cde1208bc0a44702240138033042e0a4458c51c1a63e2eba87fc42d037202b283bc1b503991f5e125802f03561f5a740c42b1d01404e11f90769d0302242df90ff1d022ea48cc84ae9d0302242df90ff27a2048c5d44af3811210bc68f8af3015e14742594af386ca0d7c74043db8bee1682109c21307fa0fe45e2421395e60fd4577404d809a084c0448da507e641248479012842701341ed8b1d009a084c35193daa333022429e8531263e488c23a5191811214f4298846f237211b2809c35f06c619c4187404d809a084c1ed83f327862bd45ea904907fa2f8480984d916222ce40de8b62809b0f6c109906307e64124288804ca0c74f7457883f715dd013602683db04264d3c7e850578d8a487448681d512a13f468318af307fe2f4a026c3db0426418c29b8fd107fe0fdc577804d15e53f461ed821320c614dc5788bd3080a2f0c026c04d0246073a740c12702560a8a5f4c4eb0f05084e10980650a6e2e7e03381d0809b02240268d20842700fc1ed80890426162c10c83f301560ed45f483f306be0d8c9e2918f0d421f265ea8bc707ea2f82109c3f301120d7c1b182130f923692109c08907e600fc0558b9f00360d7c1b181ed21ee3a04886841504253a06044803f07e614f41b280ab173e3a0487b86ab06be14c43538363017211bc08f9057266e4c0c31682a29d0346bc09080b8973f022401f83f306c614ec0f68e8087b70fcc04483650a7a0d8c29d81ed076e0f6c7e8803f195601ac5cf8125023e02e4740ce810049415e044836506be084c10c85c505453a0685d90f702912e7e7408b9f17334f349e447c9a19e463a275c0890a7a14c48df93a308e50f6e1ed82251d022f1c5cc93c8800b1f143e487a90dfe001406443db9d020fcc20384eb0be60f6a5fec07723250f6e1db80890d5614f429b853103da46442e58da5279241241ed905705da17942618b9517ca2ffc26b8bfd0c86197c3e28f79219637345a75191a7be2f2a275ce8107c20fcc27593c10d3e2f42275c0891b4a412433884ea9fa33a0457793ef27913a061db86ab0d5207b47e884051d0216842f2919100d62be28c8cfd1080a07b474083f30802464435486ab076e4fbc2d0519183da0edc04483650a7a0d8c29d803f1956085c85d90f70292009488680b9023e04845d1518fa1ee0c3a740cfd1080a0fcc740806b22cf4f7c57c4fd19fa208960f685bf04493f469ef8bee89ef1aa42f484f682fb3f8c8c787ec811302240be8fd1049a2e8284dc053034642327e8c0890bd609343558639175113ce7e884f2a04b190c9db405d805e01721edc6ab0d520edc9b7417d87b605f4044824d15d53a0e82484d926f505f6044824d04a205f45d24b9da7962fca5a3c6ab0ec9082e8368ba882fb02240be86ab0d52172c1da906d049a2ea20bec089049a2e745a383ff0ba208dc812802f02fa06a49dc87b50f663f94828820b233e468c2a584b7099e10dc7415085a772410e7e8820aa04b02241268b9e96b31a545e74b47811209345cf823701120ffc02b824d220e1edc85e908d173a022412681ab16b114061fb84f2841716a420290de809b01341b2835f041513ae2d285a717f22f9c8e08bda8417404c8cc82a281130d8c9e793e5011213ac2808b9127960cb45a38bd5076e4f2c35586a903da082c1028bad8b422e662f28bee841701d45f986a90d4e2eb459c87a317322fc40068207041619e428b850503292eb609e84f9036a4c025ccc1a90f461f0c5f882ed22cd2d1e11b93e5011214045c884eb07b64f2c5f990770e6a42f402a83e1168e2f1c9e1802f17312d1e280808909d64f941ed826917224f2c1628bf30b620bb45a387c29733021c5a3c1ab16c514062fc81ed0b7e089412d84eb27ca1aac35493c90b4214045d04b1d8d462f7a280c36309ea0fe434d832d175a17fc452831b0d462e6a27ac6a317a113ae04483db15ea096c57542258d561aa41db936481134f3c1ed8b4701122ba4577822515e213e403a83db27de3fba112c2372772018c2e993e881132d1c1ed85ef04d24f949e78175046e02242e8805707fe089401785a927721f5c3da87b303563f947bc905121be414c1f3854b096e10dc3c886ed09d641dc5ab422587fe17445c584f500ae17449f44089968e0f6c2f7826927ca4f3c11b81ed0112)) (q (ReplayFast.packedGroup 6 0x5f60be84310d56472c5fb4431819212148c8878a82fb05f414a8bef0a6e106c2be81ce852b18ec064417d819218ec57a40c9816603241e1860d02fa10c427a8bd5052a2bd227ac22515e62bc2218c17d016610c45ea80b309ea17dc0598bb30b7e0f0c35586a903da16842d28ba10b7e02cc5e180892332343442f844b1619169604481ed0d521aac2df85a1002239ac0598bc3047e2e845c69199055e34345908b0d0592112c07d881489eb013404484f5236a2e8227acbb306c617742f08bdd0e662e32218c0c90a6e37340e6417d819205f421880b30e9a2bc2279c067237510c614a916682fb02cc0be8bd907861694059804d17be2e841588b8d00aa2ecc3dc869917b905f606483c30b4a4f7c20985ef009a02241b18bbb049610c4396817d06562d3c5ca89e9063a2d42218c5eb0bd22e549f08bfe852b022429b8294878702cc1e18bd7263e2e821e1c6ab23962ea498f8bf68783105c0958caa852b105c9ec8caa819302cc5e980c9076e1aac35481ed0b4217945f240c99f7a2f92059c295078202cc0648be117462f941588b8f04822ed2064c4f301671aac05991a501660f0c5d282b301910f0e05983c305620a548c8878b078218ec5c9824117710f0e14a91910f1618ec5d340ff8d560d9431c85e70575032623d8b2481670a541e183c1232213d45f78ba90b7e1e2c5fb84450b5e01340448d0d162a00cc3eb87670dfe02cc57c847b16520abc5ca823f177502ce04485bf1a1a2c5429e85370a6214ec68f827d0862405407f80b3019110c6044811f0862317227ac29523221e2c31d8bf687870f0c27a8bc687b71aac35385c5052618d21e1c295178a0f0423d8bcb163e0ae45c5824117610f0614a83c123221aac35383c31fe62f221e1c29507822f141e1863b178d0f0e2df83c10d561aa40f68bcb0bb64b642d043c1852a464402680890d561aa40f683c3078216fc2e4844507b627f22e4c3c109e70a5458143c187860f040a582952322022429886a70a7613cc2e484df0b9a18ec5f384cb13c117365f08bf1088a132c50344f3878616bc1e08037052a46441d7804d01121aac35486a703da13cc5f084451416217c42e90530c1e16843b185cd1ef22fbc3d4906d0bc62e445f9867f1cf513ce1e1863b078616bc14a804d011213cc6868b0f0baa1f5a279c29517450f0e14a91910d561a9c1e18ff317c50f0e1e082952322274c57084f30eca1e2c1e18bec8ecb02242238a0709961d945f844f387822b840268cad277213cc58b4ae18d3e1a845fa8cad17f602248dc8b1893a70a548c8804d01122c2c044804d0912144c2888a028bab3f943da93b887830a548c8804d01120f044e985d5088e2c2a2eac9d3011217541e08295232201345838089215e2c5c58984c315c2144c57d4ae195c22bdc8428bec95c3013404491b915c22bf45884b1781122fe48dc8b1696270f0c0268089160f111458549d38112175414a83c1232201343c58be317462c4c58789d303722c1a589c44b1617144c4fe4b07852204948544afda086441a1e0c0890baa012414a919107c201341e08afd160e2c3c581843313fa112c5f191b717450f6e42f83da960f022414a91b917c6274c5d14b038d462faa4e9c29523220f8402680890d4e343414885bf086628144fe861d13a52bf61e0829523222e8c57e8b0f05222c0609280de95fb0f0414a91910baa1e2c5f18089215e2f9c2d9804d08961f5c4fe8fe50f6a10c49dc8be093c3283c30b8a068faf00cc9f1478b8d561a9c7f943c18baa0a548c8878b088a111c1e083c3811216fc1e191b91a1a2e9a1e1c5bf0d561a9c3168b128783111c2228089009a27844ff83c107862bec3eb8b1115c2015c9dc87b70e6e430a3ebc08923722ee45f68af70fae2d9257dc0890a6e2bbe87581cc93c311142238089215e012414a83e1009a10cc0dc904102d642045778b0b162e2c4458185b300c2471c4f08b0705722c52577c0892372046423d8b2695d301945cf49e188f62c023c5c295232202245038295232202243538a0b009a27f428c851f14124ebc4be4765977a022442f86ab0d520d8c0f685bf0b4217842ee832d172e300c18d89ea8bab175414a8b37232214c429d84df0b921a8459c86ab0d4e18ec3168b3a8bab0a548c88b370baa1d9434f8b428ecb0a541f0804d01121aac354835f0d4e0d8c0f68b3f061e1d9410c8011007e168421985db16791756044835f0a621a9c1b1853b0b8a17249818b3b167e137c2228a07141619644f044778d222e6a14ad1c115d210b423b85d50b4e0a540268699179e2efc5778afd27721ed43d987b71fca414485e878a95d3175414a8485009a022435391c10af22ba434c8aef977e092c3a68afc95d32814501854713db159c8a3879c8bab0a547408b9c88ef0a54740847717e21a545f94477852a11dc2d48b59278111de14a804d011214dc4f687b50f661edc7f29051217a2ba45de8bcd0baa1e2c23b8afa8f17174401790df2136468c82984b7086e152c3c54ae9852a013404481ed0b9242bc5748b47179e2ec45998b67085a2bbc015c057005606a40434b678d561aa442d85a10bc62f2a5a3c089215e14dc34a8bbf16822d1c23b8afc93db174402689ed15d217d25a3c05721e92ba614a8ae90d2a2efa574c24b0e9a1a5457e49ed809a2ef42fa85d58496) (ReplayFast.packedGroup 6 0x16601983b5076e383c073825d1c260ffc62082ed241223a409d80591a7d04ee0118011037205a202cc1510a2e212a019c0e709ea09741f9801900b20fe41fb8e25188e380c01980bb024e476c877871b0e4635143cf87e90ade348c17a867e8067039c02c83f709ea09741f983f9188e380c35680230032004400f8ccd006616bc2d290ef1d2202a46a28d99032e04ec0ad879f0ade19fc40f88db24120eac474415b8bd24d540ad83c88b4b039c27a825d00b20fdc1fc8c470b4a38921e4cf710bd2348c2d983c88b5f16642c58441089618b471845a5825637c202cc0e707e60edc27a8e1b04ba3874711840518860edc00c80110d321a7c7108dff1c3e0164055812b1bd9016632185a9076e08dc02c8dcb04b237b202cc3b70046004401c82f31fe21ca43e590f90cbe01646a0425d876e09743518e2284bb16941f985930b160fe43518c510d361a847238e450c02383411b825d04ae375c6f3911b007239ec7bd8ff08b4b0ed43518e1889eb039c22186a3088f0edc1da84471c1e0fec709444787ea100470e4443876e0ed470c83f51c4510ae20292c687570eac34f811287570ee41da83bb0ab6137c23a814b0c1a0536302929c81cf053407383ab088e16fc21584431a86147c96b444391d2054c28f884a8857039c1d5814d11d2482433f842b0b7e0df42aa80230032004400f84a911b610dc8a787dd0fce1bc494e83e5898a1d4a1d5c44703d717545b0874d1c5d053628985be81cf111c2aa856d09ea110c21584470b7e0eac1dc83b50f3a1e7c3d3870b0e363dc42f4929d23b6348c8cb814b01760424328860d0ec61db429c847108ea1fe425485311032480c30780bd01ce1954322889910f60df40f5820b1f121d5445b838d114d039e2d986e50f52053407383e5090513d621584f50f3e1c6c7b891db0896465a27ac4470aaa15b2221c4470ade10ac2df879f0bd21cca215c5bf0a2610ac221844709ea1694474442b8eca16fc2548443088e0df42aa85930046006400883b9076a10b4215851f0a261cb42b7816b108a20643cf92031fda3f7438d887b0c1a19448ed90010176226423a91fb0a6216bc43144438eca111c27a85bf0aaa164c00c83b9076a482422184a90cfe15b43cf871b1ee24a748ed91ef1a46465c0a580bb0ca2183423a8531085a10ac28f88310ffa480c41691fb105216be85992128887111c2df85550ece15b43ce879f0e363dc494e91db1a46465c2638753088616ba2d2c5a511b11d9e2df837d0aaa1cb22d2c37d277913d627a85a48ecb111c2d2c3b51c21111e2df837d0aaa111c2d2872d8a16146428f851311e6212c47484b70e591d362bb85731f2d1cb696781530dff1c743c284cc8b4b155437f85a520a91bfe2aa9055090a0ed438d91db01763dc48cb860d08e21ccc2d7d1ef0a3e2102223c5bf088e121437f872d0b5e15541cf879f1ee2465c1da871b23b602ec30684710e67144c46c472d890a143c39688d88b5f23a446f855b0b5d1bfe22385bf090a0df42aa85990b26162c2ce83b5241217a43cf85190a3e0e7c46f867f10961bfc967472d8aae16ba37fc7230fd2465c7c5860d1cea48ba33fc81f051a227a31ac4a7102916961be871b1ee24a548ed4447888e11142d246059f76465a2f4c71b1ee24a742658d228bbb15847cb45cd8ca2052c92845bf86fa004400f85bf118e173440980db0182475438d87230f3e1fa43ed919711a617742bb8573160a3e5a2eec3b519ee11142ea8cfe8b9b16fc463837d277a3ca446945c98e4647922dfc5550b9212142df85d511a615ac7ee85cd0f3e156c38d88cd09964a722eac5790ae215d45b68f968b9b15541da83bb0ad63f743cf86510e364a740a584cb09be23322dfc5bf0b9315541da85af0aae234c9af856a8b7f16fc46984f58af213d22dfc37d090a15bc3cf871b1fba194494e814b076a3dc48cb860d23b602ec29c88cd259e20fc28688d1077211d4295879d1ede3dfc8fb88a48b5f0ee41da917f08de183405d85a5a4ba465a27ac3b51c3113ae26583c88863181430382be884b16148ce43db93c6054c4ba405180a2040c20380848787014c01681a3048a021a14acec718dd08961bd86190a8e1ad2105c2c7276504262d787d6819311ec68a40b3806a1f62044ced5048e3af2014c089016636941af83630052107c7414029805204240648be6821300a434f8bea819300a405980891b4a0d7c1b18651061e136484884eb174501361c8902a805302cc0448da506be0d8c014804d219e1364187404d8166172c82d8029811202cc01480c9009a2f5c8df8ba0809b12140598225173202ca014c48501660a5435580b3076a1aa42e5820b15d6042402b80c901664f24044804d174e2e1c8dc8b0900520f0c95d80851a161bda1e1c5db17510426064808902122e9c8dc8b08852b13ac848851317d108962078be88193121405980c9044a18ec05980c9084a2e92112c4eb0a264242064c35f0166412426b80891b4a0d8c29e860d090a1e0c970830e816702cc11281ed01922fbc1db86ab0d5217940becfbd0b41032614a83c2816703242429191016605f45eb83db174105f60598bc308622f54064848502fa01e42199191009a022422289fd04862e845c682b117b110c60598b1c82fb05f40598225163905f606480b302fa2f54218863b17ad))) (q (q (ReplayFast.packedGroup 6 0x2092466c49d12a922ae1db83b51156326c1fb88c187fe3232455c3b7076a3c4c2158f2c914f008c00883b50776157433588a6913f1e742b34895818e3352441c52b09bd09fe0eb827e909722548c4886c903f10cc290478b8066231235ec54903b61af43cf871b097e4d5c41c8517116d13d62a3854511c509fe2b48fdf097d086e2ad84de827704ec10d88c0827713d4425827f113e1e2c09d850d0a2e23cc474854f096e133c3c08f6f23ee4464455867b0ff306147c0478b89ea1e2c47c88d10022008c00f801907263b1440f88830ff2236c2a9850d11e6145c47484371d764d1a441c78b11f209fc44f88d106de194444188df0abe147c9b588d30c1a1244892488391061434479813b0b32162c2208553018e18c40e3936b0e3214ac7b78f7f23ee22aa3c5c8d10a3e2344466865111a61e2c44183710aaa124446cc6191ee51e2e13f889f070a1e2c40f82c911a609fc44f813b076e00641da82950372027c8c78d5b05be48a2468c84b09e9233627a88cd1097075442548cd876e1434479851f11a60f8c35192d91e7d1e2e1c98ec509e909fe1c984f51d8a207c0ea884b05da09fc466833f06661e2a466c13b25b235ba453c79702d2137a452c6591a91219e32c8dd2905319ec7c044518916114240ac69f0d8d1d562588e26877f0efc70844f5843649e4460427f804600440b8851702d1086e10d83a9059e044c40f421b8b16004427a821b0432219c44f85990daa23e481388830c5e07dc7c586191cc21f94167874124da207a10dc4f5113e0dd409d85990b160044165875511560b741c886d5204e23e43178883043615547c586190fba1f9c3a886f1038e09fc73047558596162c00882270746409c1ad821b065a1a5c131467f86fe3f2a27ad14d0daa23e489a881f204e4264441413b8032004409d867f119a04ec4258151113e19fc433875509ea0edc1da88a70ce2234c45288148cff052c09d87551096054444f87d711a223e227ac67f105204ec00c801109ea233605688a78276233227ac13b109613d40a8889e89eb04ec0a588a70eaa1f5c27a4829829604ec3aa884b02a2227c3eb88f91052219c468c67f0066229e42581d51182218e16b8f688cff207c09d884b02a2074c33f482990c604ec42588a70d422294414808111a623362898754914b08dc09d884b02962292414c6a1076a32244148c7c914f229c4668c829053132c47485130a0a20a2466c13b1096069c62348a78276212c0d281a91c05218e09d884b076e218c64a81a91de9218e11b813b1096052c1db86a110c631fc452d29706860cf4460889f0f9622aa431c6a10276212c1db83b50352020477b8eed11a6132c28988e88f970dfc884478b9156219c0c2809f037504ee09d87cb063f03cc3c6413b915604ec28681750a2e23a447984b70a3e234c1f184e90dda1fc48fb413b91561f2c3c588c10296164c00c81bb013e48a411a814b027606ec28f88d30a1a23cc3e583b7076a06f4431939b0a2e23a428f88d30a1a23cc1db84cb07c63bdc7538695063e3be2431c3b7076a36c46d98cc107ea049c6da485f8cda21761c3830e902b3b441ff84051dd91f5e1da83bb0cee157426f413b8f96143428f851711e6234c47487d7036e217c223813b0996217440a413b876a04ec708485f876e0ed4350869b102a132c6c98e0f09ca385a3ebc51f11a6143447983b7076a1f5c1f18e0e8faf147c469851711d2132c3eb885d8d3e1d9a423c3f9188d1f5e1db83b5189a1f5c70f482991a60f8c47947cb903e1e2c3e58ec50cfd20561db83b51b36385470f83f709ca38d434d8e428faf0fe470a478b829600441da801f0fae207c089850d0a2e1b5434c869f11e623a447c81590066227c0de837f22120c4445583a30f161a0c2658d1919e91f2e0ac87ca8ff30ee41da862b01aa3f623ebc51711d2056489a889e8f97145c474478ba59223e239cc7390385112e790844b19fd1db6244903c8ecf0edc711825d07ee38e23b2c20106211d8e7ef856e8eab23a40a9884a8e9b23640a9884081cf039c7cb44c3806623ba073c36306be00a4261830d20ee00a45c283b517a20eec5a184df01cd130e1da8bd100520d7c1b1802300221d3426184cb16860c340b7474d876a008c00883bb0e9a137c0b4802906be0d8c186474d80520d7c1b1874d061a22623a6c029170a008c00882ed05ee05bc5a1474b87720eec602853e8e674ac49ce472d8b32162c1dc83b508da11bc14b862e8e531e7c7b891128dcb127c2b641c183ae054c0e046bd83b615a232ad0290acd191625b88b88c5b0754423460581fa040460945e99832041c65845dd858e3f5a2eac5590d4e17722dfc48b0c2e44922d7c6170c3221e22d2c0a91e1a02b227ac03311f10d1e045831b208a0d1a221c8b1077e22da1e4cff10e960d1a1d5c6bd0c5d056e0ed803281cf132c17b88988067039c019805980b2056c1db8b5f07ee09745b1415b8e9a110c0f54059876a2d743a68e188067039c1f983b7003200441da84f504ba00cc7078e111c260ffc6208059027602aa02cc3b500660edc70780e709ea097470980590ade1e7c38d929d07fe31041f98e111ee2348c0ad8dfd036e364c2eb8ddb04a637aa0adc3b50032004409d80a880b300cc1da83b71c1e039c27a825d1c260ffc6208e1100b219fc09dc12b1bd5) (ReplayFast.packedGroup 6 0x2bdc39683ea8887152481f43eb8aca006408e8af70066231440788a70a2619ac35188af11a645bc25a872f10e50eee07983b784e60b2415f43b586d60d041cc425d8ac62c1a08ec11d027611ac00c83b507761524261825d0a0a1d9c2b5869f0f3a1e7c7b7871b076e3d840a584df0aba1b6a1dbc0330032008c00883b5077622e446286a70aba137c0a5816923ee070c45183791f1221ca12ec11d0276130c2358019076e008c00883b502d60fac41c88b702a634fc6a083f704ba35121f5c11d08d604ec26187670d46111c109c58b0add047623583b70a12144422183eb023a15dc2ab85750ad21d3402c8213090e3cd22b4c059076e07541098841090e35da109c3e30c5904761f5844308d6158428483b700b23e5c316909507c62cd408e81bd1619047608e81190425110e23580191072144400c88b70ac214241f983b707d6054c2b484430aae3e5c4688b348ad30fcc00c83b7076a23446b8446b8ad211ac09d85190baa00cc46b446b8ad200643eb88af08d6006424284a9116215148fa8437205a1e743a9851313a622dc8bc86448faf15a4396c5490e1f0e3c81545999fbe1b022c5d3090f3915a62b484c3027515a600c8519115e075441f4213876e0ed410944f5988a38040d48d42898700640ee81d710710ee689587f485170b541d1427f85aa3eb20adc6d52169046e03d81148033409c00c401f851615a200cc0190276046c00f83b904fe056c2a484c30f3e1c6c25f84f5101220141bc81c3259e052c3eb881889eb006409d811b003e0ee42a484c30f3e1c6c3ce8f6f04fe056c8b584bf10da1524425887b0d9e1f5c1a7814b03850ee6416916f0ff909fe0eb88de82b7007c08d80190276056c019882522de221a0adc1d702b621e200fc11b003204ec13f801f03ae20b489b83b88987006409d8549003e12142b343b98276152424283b910f109fe00f8485003204ec13f92db0a9216642c5862f0066221c1a891892706238c05d8afa84ff006409d8549003e121427a870f109e130c2af86d504fe49cc44c470f803204ec2a4801f090a046c2b4879f0e361c3c396855f0daa49cc418484f803204ec2a4801f090a15a43cf871b0f3a3dbc425d2cf069e1b3a2d7c379259d13d600c813b0b32162c31885490236007c24285690f3e1c6c42588450ad21e7c7b8870f0b5e465c27a484b8e5a212a422c6d523c11cb625f935710890926949823b04923ada387c82d276a213a375cda9162e08e49214593855e1baa08dc51f0236007c00c84b28237046c16b92d91f960d7438a411b859e0ea436a851f003e121400c813b023621dc46b854707734324112411b8b16164c300801f076e0ed414a81210e1d007e00f88ef003e0ee442d88ab076e0ed4092811b0866073c29586a3218a1cb2455c01902764b6424a8ed890f3075c427446b892a11aa409c6a1086511ae96c8e288773007c2cc858b07720ed4235846d23be18ba235c81310ee007c42d801902764b64235855f11ae125430c8f469027164c2c588e9140e204c43c86009027204c4554a0791de007a474c01f11de007c42d85990b160ee41da8125023240c423688c7a22218ba43cc6a31e19216e1dc83b508de23a423848138032123c09d46eba6ba0e8a360c1d7259d112e37586b4803f006409d86c116121b042c9858b1026180422591ab1026007c12a8ed6803f112c8d58813003e097c76b401f90b60ed422591ab1e3a0edc79786c104c2327416b83f9003d216e22591ab1026096c76b48138b32162c318844b0d820edc1da8f2f1e3a3d041fb801f059e3b5a00fc8c710ee004400f80dd2126204a225c44b0596281a225c60d0b5e00442c582170daa112c00146c18b160edc00883b510f21b04219885b0006085c12c8a07a5b23b6242dc5990b1618c443c844b0daa0ed41db86c10b32162c31888790b5e281c7978f1d1e821a7c77f885b1e9120061408ed6889700441da801f1e9a0384225880119fd281e2cc858b0c62281a360c6a30b32162c31888790d82281e2d78f4c8d8316642c586310d421b0243cc019092a04ea42dc2f31cd12006140887880331b6400c40e786ca281a00cd22d01ce162c00883a9074a0e0410b8f29212a14642ba85930b160abc300801881cf1754073421384262f4c57884031785039e073859d8ac215ea073c5110b1616742b880e7229a19e21f5c02300221474288816a80330064008851907d6314c4008ae110b51d2e2a684b702aa448a073c0e70e952c76014829c962f3a8411e8ebe962b047c0034b138a3a04ea587c0590a32204a0adc15b0ff92c2e07992c28887110c4574b098912123c46349d3871e0e444514891872240b20e0c549116222dc41c80c103811af635e889089eb13d4471888703ae274a57ecc9115fa3262583c0f3039d2c0e8c38dd695fb0fdc65248e98b32162c47486308b5f16bc443861b11c52bee1dc83b527312be640781d310712bde0ed81dd101d2bce9c7856e95c312944554a0780520a7a4fec17920ca08824f1cf211e6a0fdc7a249e1a0c64f0a4e9c35123112556014836506be0b1c14f48f98c363a6a479c2c720c123be2cc858b07720ed4965846f08e223a62af862e91bf076c3fe4635893a18d246dc371207d234e22383b7076a384470d83f71c49234646888b88ecf0ed43b38e1891a30f8c45748258066)) (q (ReplayFast.packedGroup 6 0x24121e3c6df20ce4fb20ffc537078e07fc2228dab039d11160148b7b176e14dc5c8823907da003401e804116722f1c74487251ef2111495284fb17e6022c0318e8517a911165db802916f62e4411c8363062e0cb473d8cdb17a90fb603380a9023e073a0ffc3c700522dec5db806f06be0d8c5a683ed05da0c341859009007a2f1c22285b700722e4411c805f03fe1c947bc808b0d222fca1f6c3c700522dec5db853707da0bcc1788bf1167200f423280a9023e0742232c03d002a136a222c2531d1d0fb61e383ed05622fba1f6cb4d176e0d8c1958b910632264c0d08b62878f06dc9e743c3805216ac2d38b8084ab4f143e4422f9fa22f8457a83fd17a9024659183fb164101d65c88b8d07f62e3a037cbc101222bfc03a822f17ea01bc2328029170a16ac122802d07fe42743da900d078501be0148b85045e2fd42d5807500de2f040488aff048a301c2e7825521a62f7c1ff9187213a065c0d181a90f662d4c5a19051027a0f1c8d14255845e301c3528bf5178200a45c2809115fe09145cd8267202611243988405201a2f447279009168508be236801100ea01bc5e08029170a024457f8245005a1aac1b1853b0d4230147f887251ef2404c5cd81ef0bc217f411a407580ea08bc5ef87ed0bd60d8c9c391a8845f004403a81ef0d561aa41178bf50bc216842228255175d0f0e1f681fe845f00a45c2809115fe2f048c381ab16d901d618b8bc100522e140488aff048a00b41b18b9b065a0cac66d84f680df2f040148b8501222bfc122802d06c608bc18b83c300de2e6c195807509ef2f7c73d8731201a3fc4602869307da4d045fa406f8a6e01bc9224445978200a45c2809115fe09141af83630b7616f49948c0527b60bcc4ef43c386c60cb4039832e845f2f040148b8501222bfc12286ab0d5214dc29d83c300ee01cc5ef8b53034611146038503063a13944f78a95045e4f6c1ff90750b7a2fd2222c07717be2bfc0148b850d36461c5fa43c38786301c222846589ee2f7a222cb9b0bb20f0c6038bc100522e140488aff048a00b43548695180a3fc43928f791d0e2d4c27d868f0bc630021e1cb9b009e2f040148b8501222bfc122802d0d56022c398900d1fe230141e1807517be11942248c01234a099a1e1cbc100522e140488aff048a00b45cd804f01161cc48068ff1180a1cd485e8b53078611942228bde88cb43049ed44458a6e01c40e8409181222eba1f6c029170a0bcc34a8c04812302442b4825f17ea11945cd844507da04ac5e08029170a0d8c8778b431c9e1c947bc809316a606dc748800d00822f441fb8bdf0e2613e428dc32d032902462b4825f17ea11945cd851b088a2f040148b8506be0d8c00a8009012201ac0338bdf16a60fdc3cc8bd10e624304806830d1c9e2d0c2eac4d902dd15a629b8ae907da04ac8d78569015511961f6812b189611942b4cb19007a2d0c0de8b6c8a370fb40958bc100522e141b2853d06be14c41b182370ad24acc11c8b4306162e6c1788c4b00d21c0458c8d2517f60a9423a939717a111161f6812b178200a45c28445046e4acc11c8b9b189601a43808d250a3511161f6812b178200a45c2835f06c611145cd825308ca00f45a1830b1fd511161f6812b178208742228bf504be1752222cbc100522e142d585d30bea1ed43d9900d1ef2393c0498b4316a6106601e8067036602a21f6cbc100522e1420c844525662fd42d583ed180e173c2fa87b50f6640347bc8e4f1686162c5cd934f21962f7c7428b528b1701a412990f687db0fb42c58b9a87db00a45c285ab0ba617d43da87b3201a3de4727809316862d4c09e806719b606cc1f68bde888b10645e08029170a097c2228b9b04722e6c5e085d5889211b634d8c0688930d8c33d832d209d11166258701089110665f58bc100522e1429e853106c6162c5cd82390baa097c3168bd107ea2f7c20c87131eba2d4c1978c0717f611b418e844513d518b65f5858b0baa097c5e08029170a2e6c11c8bc100522e141af8363211e433c264869b0616362c5a9832f180e0c744ed45d597ea0fec2008bdf17a21c4c86786a48b170ac46004569846e00a45c28bc1048a08e457f8b9b00d243da28dcbd117f600a45c283650a7a0d7c2988b19054a11d41408c1488932fec5f58029170a0d9429e835f0a6211cc58c82a508920a0451f44c3892e15b2243c36106ba0c2a235c1f7050d111e00880cd204506660cc8d91187e066c69e41999a6a30840cc8c3087b705441ed43eb802217148d0413b86d6443a08ec64d2169016624b903a8023016408e813b0a9215ac00887a70de60e3c9444059802204740ee813a803309cc38a40118022147c00c8011115e143428e813b0a2e22dc45c8059094640dc3ce8f6f23ee0c7c45141eb8a8627b202cc0190022016457b8b1280b301640f5813a80b3004400c851b00b222ba0f5c3eb0d4e006440780110a92129c2b6879d0f3e3dbc38d917710e6143445c91f711463e2435e41c181824db208ec51d0023004409d81c1088e07ac08e801903b22be2223c49903810fae00c878a8383004409d811d0032203c3fe81d5161d00ce2a1903e80470e3c2a388da8023006408e8af70066008c00883eb02d6111c41c88b7118a203c0a9916f1a9a21cc34f872f0c6a0702223c36f0a92006408e8af7071e40fa1f5c019023a) (q (ReplayFast.packedGroup 6 0x170624590328b47044c40d45a1816a010c008457f82a2224a29ec58f05be16442c281fe8a77348433384708a630e2433086b11fce1884087450382a20d0490f81be89ef01c480144ed871e3e3427644db8a8615aa236c4b709d111261b186a706be00a41858678888b155c255857a802300443884411802239ba1f6c0110cc90f26008925e878f004491543c38022344a1e0c011262d0d1e0088c5a85af004498e426f802248e212ac01108210936008923c848b0044940422f802246820ffc01123fd07ee00891d283d30044886417d802241e2087c0110b41009600880248167174c02a85ab048a00b405987bb021e021c19b8da102f1043e2d590468167174c2d582450f350016002865e811704f40da84f9260241ac80c81e880eb09346d7406f84b20f0202dc06f03fe043c34c869f0116016c05993d280b7022c08781ff02fa016c03780750af207ec11780b320c508be222853704de2bbc33d8363065a00a41af830d088a08bc12a81dd13c909be014836306be0c34298853b177a2ec41fb8bb300d643dc26f822f21e62cc20fdc3c300ea15e422285ef00521a9c1b1826704c604ac34c84b50db60cb4220839303f609bc12a8b73177a2cc45d8803521b63f6c275426f8bde00a413382630a6e13dc0e6425580520d8c1af830d088a14c429d84df045e09545968b2f167e2ccc01c831b0791095601481a71ca62dbc5ba8b8106364ea20fdc029177e2e0c9e9806b21de17045a0408b83fe05f42f780290a6e07ec020825504c6022c0e6425583f613249e741fb80520d8c1af830d00de07fc0be810f00b601d42bc84450bde099c9e781e9045e27940ee86890a0507a626c81b50afd01d603a80b38d124f3a046c06b0a2e4e042c2905880eb11142f780290a6e0d8c03a8fd104aa01048678699065a07a4045808d032e06e426d83fb17662f7459a8bdb16ee2d24059408d8d323f442f78255219e010429e85310d4e07ec04680a9024a0b5c36d85110123440c23983d8811b00a41b1835f1fa217bc12a90cf061a0054032808d012211b426d822f07f604145d98bdd063624aa0fdc02906c60d7c1868fd10bde095402080ad002a05a426d822f07f6276c5a48bdc83d33f442f78255005214dc13184c90399022e0db83ec80b701bc34c805b021e07fc0be84450bde01bc014835f06c60cb4045826303d22d5c0fd806521ee0c2c5958b5516b646545b541fb95d6101c5d141e980de15e40be81ff021e016c045835f0d4e4f5a045c08b0af24e92045cb570d3e2d6c5b485a316c201c42038ae5023e3a148778b450bae2caa02dc1ff02fa01bc34f8699088a00a4045839316ae2d545ad8b1b16d60f1c02d834681171a7c1e1802906c60d7c1868699065a11143538b5716aa2d6c58d8b6b16d207a42e983c700b60c6c321808b14a6222c52e873125ea40343b5875b1fe207ec137873f00621eba087c17d03fe01bc2ec810f00522d5c5aa8b5b163616ac02d87b90bc5043e0ff817d088a17bc014810f04ce17640378b5716b611242f1c69916d5112e2a3844a821f07fc0be84450bde01bc014835f06c60194087826321ee178a087c06500f203942ec81ff02fa1114014835f0d4e0d8c08f90ef0616043c5ab8b5516b62cac2e98e4f05e240345378a5f0f6a15548108ea2821f00a41b1835f06161a9c5aa8b5b16560bc453789df125e0b440878a188bb305f40ff85ef005214dc0e781cd0bb2099c13181b7023e0b2c2fecf831356074c4a445d983fe05f4222806f0a6e07342ec8a030bfa06d40eb897a8bfb0d7c01483630bc70c2c4ef869f045d176628e897b03aa1b644fa4503805217641ff8bb316ee140c59a81ab1ca517660148ae715da2b8c2eac2470b83069c72945a396be0fec5b0417d82fa0abc9e8417d80de07fc86985ef06be1a9c0be83a30b464af436d802906c60d7c037869f061a07fc35385790a3a14242888fd112f628044ff89df0e9628122ddc4b70b6f153489145a386be0e8c0be806f06ca14dc2d182bf0d4e1b6c28e80f3015d168e15c81ce82fb2ea400886a90d5607bc115817c8ad301041ec450380522ecc1238b7689f700a45aa4445805213ec2228b7289f700a4123824116dd13de01e81b307d9136e5f38bb51696175c59b4465858a0b240554445848e08f45c443c796b60bcc5b441ff80de1a8c0ff422f805208bc5b98b8105ea2cb2117d05f05e60bdc59841ff974a00440148b7b176e01bc35586a906c607fc57a8245005a0f1c1338b9100aa1114117846517e60cb418d808b10aa1cc48068ff117e22eb435389f300522dec01685a30b82413430c8bec88cb2e440148b7b005a2edc1228cdb169a068c18c86910fb22fc2222cbb700de07fc1e38b9100522dec57a824504ce11245ce43c78a6e07341e384f90fd90f1e03981ef00522dec57a802d176e09145ea8057045e0f1c0cb80870df240347f8869f17e10f1e5db822f15ea11141e3422f80522dec57a802d048a1a9c11785790d3e2d8c36d8bf103560e4c1798e4d1fe11116014835f06c611942229009061a11b602585d4888b00a45bd8bb706be0d8c185844488cb00a45bd8bb706be4a2c09e8445a34e2ce21e3c01115ea2f5402b802916f6091429b8bc713c242fc59c813d078e2c440218025016a073a1e3c02916f609149e883c717c2048c5b181ab020e) (ReplayFast.packedGroup 6 0x3eba33cc547250d0e669778398872b0dbc1ca92e88b6b1d743bc84c28b4b353c65a82811ac1132e67582811cc90cae07982ba82df07dc0a88d4e82d30e0c7d441558a3a0eac2c6859f0656144433c8169001e00840b78155105e210c26588270596392a265c84d0cb207bc0f68ea502b2355c11d8d5882d3003c00b81690a3202b20b4c6d9001e005c786851901510556007851d07561b6400b85190b4a14740aa8511001e00840b7850902d21a6c28d8d3503320684130c1a7183505a691b832b0756144428486d903de07b41d28c53070221a4430885310ca46f442841558756098428c86d91e1a16d428e832b0b1a167c0f685110cf20554417884d1056210c3b3882682ab008400781690b1a167c33c81550fae1634007801707e6020405690e7099505562c6859f0cf221a4430815510a509862da851d0656163400780170042167c0b485110a3219e405487d721ce132c130807d1012208a130c00f003a03640108169105e1fec1309369108516d61d5838122b20eae28e832b0f760eac28888351186223c2c6800f0042167c33c816f02aa22ca1d5c74d0f761474195858d001e00842cf81690a2219e41d585b5112e0e2c97445b582a2352432c85b49013201c0aa88168a3707bc00b802103e6146a3a6c7bb00421474007816906561d34450884d02a234f23ddc8090f763ca4407481183aa230a407c1d5101920263dd851d100b3ca43fd44cb83da310460e90a5189a132c44b47d7801e00840b7858d0b3e19e441d88d5112623240aac15511491eee28e87d70f7603e40f7800f002e07b428c86a30152099c629882703be215a3ddc7d701f214740f7800f002e07b428c86a301521eec133885710a62164413834100fa30fa3ebc51d0fae1ff60e981d910691f5e288851d0042003c0b4832b0756489c45985b5112d0eae28e83ab10851f261c79335221d1eee6e2930b1bc208ec6e747b98b2a16340f781ed1bae379c11e823b1c7237ec87e8c508aff375c70682f10afd1e6e0ec8f648e731c6c7b893551f0a3722302c1ef03e60cb22f4c6050bd116d631a88ea828f0b740a343b5a2263dac1da457f85e649421d5c32b105e4824426432b8a22142419586d30b3e008426085590d4e166c00e859d0ae2445a195c5110b1a003c28c90e7004214740b786d3002e07b4054832b075620ec2bf881103a634fc6598c1d1a6e030405f807b23890eae369851d004214441958519001e005c05483ab0b2a14241f7858d21ce05bc0f685b5105e1fec0ac87390f360fe469f810719711e6e6a08107197516d60f685b502aa1ce43cd8d41035635a23cdc3f91a7e06ac6b34739984a308c60f83f718521a8461082f3185916d6403807d03a64d221d5c5110b3e008428484c1001e147428c86d30ab21a9c00b8843112e23242b086d70a7e22cc1a083ab0152205c03e81df187d0eae2cd801d088a10fa168c2d105390cae007801d01b242d47ba422186ea07548f5421f801e00840f981ed061a0c2c338816a82e303e40f7800f002e07cc0f6801d062e087c0b88237044219441d5832b0e720c4406c81b31986331405485b507e6331c12f8ccd0ba627f239cc1710e7207cc0f783ab23c603e40078017015212643cd8fb1085e37ba3cdc86b05963444447473981f2003c00e81ed043e088406c8cc305e6332220ec0d919910eae0b881ed03de099c0f9869b0659088611081ef03e61a54196422181f2003c00e821f01b233420b8c0f9043e05c41d5885082e3087c0f881f303da10741108b05198633240b8885706ce0e0c1bf886910a60bcc6324171843e08846648b05083a16542c6859f03e609540b8838710d248141c5c71b0eb64bd20b8c39303da330c007802110a60e2c17982f119a205c4659441d843e03e41d5c00f003a03640f781ed1986331411c8cc8844303e4007801d01b103ee07d8c50843f02fc0f6879b1b9200c40f78dd916b61ce4428859b0b2a16342cf81f3062e47b412a832d043e1cc480681fd209a38142da83ab1c11087e73d8221043e37fc2e98d0919b6380c20e8c3e8f371ce42cd858d03e607b405f88510f361ee4438862f0f7621ac1c3914a8f7707cc0f7834123c620aa3dcc59b0b1a0b2c463479b83de07cc8f18739017e214407c81ef001e005c0f6831710561e6c054887504ce01f46248c39187607f43928f791cf6310c8bc87e08f3707bc0f9832d017e1ce4428879b059617fc7d8479b8cf620ac0f881f310e20d04435915f110a1a9c1c383668f331864426478b9be61dae1408dc68e9b21344508341118505c633581708e731d3439c476783ee219a39cc0f9046e07bc007801703e607b439c939c8e9b08dc07c81ef001e005c0f981ed25621ce68f180a68e6b02fc4284261817e20aa101c48b21a9026e04d820304c11c4e11390188e234eec49086171251108625884b3084211d2105c2bf045e0aea08ac20b0f3d007e00f81148e030a344ad46d787061b5c1d246df849e4a7a222c56108891af6249848387c6120a358c27b2711199e07981c888f311e436e87ef0d9119962a481dd0ad51986952800d1d210fae13983ea8cbf09cc1db82c907d70aec7d283eb053919361b78739073919162b08f9a8c6b0e3c316c1d506d615548f540118ac2425400881cc8bc7149c2744299871e47a2147c28f05320d9a2ecc5db26e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38dc018805f8482382a01cc12b019100c60188dd50072020c22c8df8807300c46ea803f107e38dc0158e170c7637e4716825900de04ac71080ab00723f940848cd305224dd201cc7310e1900c641f8e37047a00c43da805e806300c47108df90056385c01c883f1c6e08f47f2900d233e079c220827d00ee38b47bb8b0119a501de20b8e3e80bf00ac70b85a902f100c60158e17107e38dc11e8b791bf200c40958842806341cc270883f1c6e08f40158e171c1600e401887311fca467c6d68441006b12bc7164031907e38dc73d8093062e3674016c1b70cc100ae0168e370056313c2148df8805b00b40158427189d00ae0158031211e38da018c0350062379201ac243005a0fcc0158e0b016637e46ea81ed00ee00d466982912306390c2d3805f1b3a168404584610252037a045cd151c5a11ec2078e2080ef174c01683f300561bdc85e8f790f6e024c8108d9d1c8604f426e403580aa0fcc9f6841f1c5900c641d8df8805b00ac8048e430b4e00d470580310116313c0b28dd5005a3fc480687b51c7e07f484e8e2100ee1d220fec3ff080e38845fe8e2c82cb00ac26c9048811700c4015858b1bf100c601590091c86382c2d38de509b241246ea803100be02cc6ce8c4f036601d2018c02b09b241246ea8de51c1600d48048e430062313c1ff802d1c423fc404587251b3a3de404940319bca00ac26c90491baa37e402591030106382c01a81b900ea36740498731201a07f40188cd3024a02ba018c02b037213648248dd51bf2012c88180830dc6382c01a90091c8607f40188cd301521184426403184b204946ea8cd300623fc203ac04b208100d670582370056012c12582470482313c6ea8de5105a172c8248165043100ae41f8e371bf2382c153802b046e092c1238241189e37546f280410b96085c034846480570a9c03a8d9d1c1637e441f8e371a9600ac72185d7050100ae15380351c42382c41f8e371a96433c26b8c4f20920ffc01587271ba90a9e01a8e21054e382c41f8e371a960fcc2138c4f049600ac85e87b72042390c34f8e4680eb382c41f8e37081a01d441c83ee881b20fc71b85ab0b4e37543d28e4287df00d47108e0b107e38dc6a580751baa393c39590bd07de390c8678c4f07fe00aa1f7ce0b107e38dc6a580751baa393c80687b5006a38841538df9246a408462783fb00823a440958e2c80eb00d47108e0b1bf220fc71b8d4b246a313c12c84c8806b382c6fc883f1c6e352c20780351baa01d48248de509ae390c2eb80b78d12367201ac40f1c1637e441f8e371a9600d412380b7189e433c72183ef1b3a175c0ce8de50fb217ac12993a087df4e1c2f28e3e816f0a9c705883f1c6e0fbc6f280b701650fbe20790d2854f37e441f8e370ba60a0641d8de4816f0fcc41f8e3700aa0ffc2038e211c5a02dc00491931c7d02de6fc8b6b081a020c427827d0502334c15384610252161485592f7016e135427783ee909f20fc71b823d1a9600d40f38cd90e4921360358e2d07f63882421c11f0193032471646e1848e1b82420d0d31bc91e9626b9048885316f421487a51c7d20fe3518e4690770ac471f4839848e375241ac5a11a950b9e34382e7065d133e2a78159099d20c60049002905f00340048194905b00fc747482b897e3f7c27548278296071a044c0890005197e13982bb04621a9c1c4865f26c607a232fc3890d4e09cc80e865e901345c49ab48019002339202fc05f101111263548448851f00a414744eb83ae1f6a03ac02900e900de01b84ea904b092c84d481b807a43fa215c40108551dbe19b939489e700f4279467383aa4ba21afc55f0ce5039e1af80e6882f105c3b7481980522df240bc02916fd20460148b7085df0a04177480f9f363e62404c241238d20162e18c6c849b0d94126464f85ce193a3ebc64d02aa1eea326c80d0042077440d43bf8d4e420a1b4c49b077d05a61b48169101a1f5c0ee864c8faf0da40b4927910191936326881a8ecf3e7c6f243698c9a05a43dd81f10d4e07cc1b3838902e20da43eb85490ece1d740e2871b0f3e130a3aec5490eba125c1c6903a8ff719b439747d78c9a05a43dd927911791eee7aa80f903ca3c6a3b5c33318191c262a487088ecf45bc438475d817e21ba390c37523a91b362608e3a89a7134c72e450386de140a326d12702a905a635381688b9b12749ad444583de07b46f18dd1047a38ca221c4850fd5107601088f48757223c010875d11360eac3ed879d1ede07bc0f991190cf60cb21d5c36f11120e342214399a75a4d5a010c50900410e2e1c28398843f1a54188402187260eac010851d043e0e141c5884d110a204419d88ad088a19ec1c787210d990e2e1c783930756147410f838503da0e2c9d5876b0ece146c8cb867b1d710e2e20e86510622052c1c5929c883b1554751439983e607b4185c30d0b9a0c2a010c51d0c9a0e4c1d5821f070a07b41cc888503da0e4c1d58399043e0e14007801d0f76107410f8385001e007401080e119911eee05f80c7104600844704399871e0dbc2aa83988c9b07540ec880487330e64868864c888b07bc28d83308043003c01081ed088a144434f93508f33151c261478b83de07cc8f1476b83aa20aa3b3c7990c3220423aec1dd11350ed63c583b5199d16d62a385b4876b1dac6634353876a0d4c7d7474d85ba) (ReplayFast.packedGroup 6 0x111e1d983b10ea510761d983af08390fb622385090a2223949d586d702ea0fb41e144478756144445a4429887602721e1c3b3075e0f0a1d5c51d0a3214442148491075510a621488ca888b1b4c85a43ab875e0ec41d54429881620f220ec2972159105e1d983b108233d8c8fb440f90620f621cac1d50729103634184ec88170eb41d9854f02a61bfc33943ef85be1a2a1f6c5550a9e23b21e1c2970f1213a209cc2970efa0ebc1d8813883db0b240f643c189323e821d5c77f268d0e2e30b9196836301ec1a181b0868f0dfc83842f781f60742175cf09194a08fc75b42d785ae3c9c1fc8f3a85af10141ff8f18854f0b7c42e423b84763f7c390429b8aa21b9214bc3b107661b72148c37d1fd90a062d3923484df010c9ac816a84a70b146c242498ac205540e64245a28a459211ec76323dd08ee2a286e484330db49b0420d8e0229b2102c12504f202e20ffc0f3058107f636784991f6907ee253870883e707cc0a88159136d07ce4cb815314d507c617b924c83df04646574051849e20b2007c00f00a107b6007865e83d3003c2d041e7801e14c2008c00f002105e6007853c82e3003c2234169801e0fb20b2c00f0785055600783c0821f003c1a34109801e0b5a07dc00f04dd03260078244816f003c0ff40b3801e07ea055c00f03d10276007810e804b003c01240938a560732045c1bd19c1003e00782ea80ff186424a85471ee5003e9b9807f001d021e1b781dd1ec901fe0f781f101e60b0a03bcc5f1d5a39dc11d8c8a804309249498e5504863a6200ec4a72769005e2a390c92225003e0078169003a005c03b88c30b36165416288690c7212649a387f30f8219042f7844500421eea03bc00f02d2007446180172626230c7b281e508390076007801702d2007447a82c722de221200ec6d9229a0552007c16900ee003c00e807f0db60e2c0aa407f80ee01fc00b40858eea1efc31f407f8f7614743fe401d801e01dc00b81690b3616542c6859f03e60074010807f0c721f5c600841080ff126471787b9058a215a00ec7bb03da2db42ca858d0b3e07cc208857f0755003e03b816905b2005c007801d01b201fc9f38021213221c2041c0bf1f161f943a087af06aa4c6a03fc08306e2008403f40838b1a166c31788710c3202fc681407f8b1a166c31781130f7605c471e8cd50c321d74438407780ee0e041bf83a1002e05a4165859b0b2a18e42c6862f001e007406c808309323d3c3dc81db00fd020e42887350c32340a03fc1550b4501de0b4858d0b360b1c31781ef1f5214dc03b81cf0566020a03bc537058e0b2c42881cf0c320acc5fb401782d2005c03b8823100618642c6859b0c5e203432680210db638f203bc077058a1ffa03bc1691046005c406837103da08dc16c8077070a1934403833f0e72492203bc169002e01dc7d4864d09f501de0b48017046e203416c80771f5219345ad407783de07cc0f6833f067208e4403880b061a181423b8f88802f05a403b83a1002e201c16587ff058e01fa041c817177608e45ca407f9046166c2c6862f100618640fb88191f51005e1d081691046166c2c681ef001e07c400b801d058e18bc4018619078e20645dc8b93047201fa03bd14d00ee01fe16587fe80ef201c0f781ed00ee3ab473b823d1e1217647884077846e07bc007801703da317c19a80a70f16202a037c20525b9017e68b80fb19a901762af86c680ab17cc03f840a80a708341e4405181ee03d401283c121c100e6134803f04c500d6194836680631a8c717402b8056385c41f8e3700620fcc1fb8401080a38847168c4f006a37e4869806f0ecd00d641f8e370056385c0188405189e100471683f71c4200d46ea806f1bf100d6705803107e600ac70b883f1c6e100471683f71c4200e42028c4f00d637e4869812b1bca43bc6a58e4f0e4a3de474380b6806300ac70b883f1c6e16a401a805f189e00bc6fc80771c5a382c01886f9217a3f9480687c70f6e467c02e8f770882020c6698e47052e18cc35686b91c863fc48108dd50b021974176829a806320fc015805f006201dc2198e2d1c2e313c01780351c6e014468a8071010a01546f285eb00a5021641f80310056017c03b8433189e382c70b8e37104a367427c802f006a38b40288d15010e4fb40cb81a919a6146c41a40778056385c01a883f1c6e16a403b8e210ba23f4c02f8c4f00ee388402b80350056385c017808b010a20fc71b8031266e467a045c83f1c6e01dc71085d10056385c01a809c80ef104c018405380a63fbc27c8d9c80bf37e4018805f1c7e00c420d8e2108f60acc68a405f885a38b201acdf9107e38dc41d805f1bc900c60188c4f006a20fc71b824b1c1500d603b80351c4200ac70b8031189e00bc41f8e370f6e42f4049808b1c59024e0498cd3107e38dc0158e170062313c01787b51fca467c2208df9025212ba049c83f1c6e00ac70b8031189e00bc3da8fe5233e11043db90bd006a38847bb907f1c5a345473685eb1bca01549548084806b00ac70b8031189e00bc41f8e3700ae4ee43da87b71fca42f48cf8085088203e439b80348117014468a857d1c7d01de0158e17107e38dc2d4909d0bea388401cc83f1c6e174c42040319bf220fc71b80311bca01dc71080391baa094c2e8806921ee352c3708e0a80734efc01f87ad007101de4208031907e)) (q (ReplayFast.packedGroup 6 0x1c1c14f85191559166e93c859a89db13b43d9459b88162ad4262801d0aa603042ac86d3224e2994390871f0eee482c306861b1fce0e2451c459587660aea2c0c0df0b023352262c40b098a2b040ec84c51582102c146811714fd131620581db0816129c109801d08161524384856d14721e7c1c4871b098a2ad4315872f206a19b455d935714c9131620584c5003907e630a81f9050d13162a484c30f3a1e7c38d87750a92030439091d122fa113421b8a650c1a1d4c95684c5157513061aa9306828b192c0a284c085370cec9bf41fb80e613ea0efc6270c42027208ac1db25a23f7c14d401d822a147400e8adf03be102c0ed81fa83bf077c2ca41c586ea07122cad027003a2b7c20584a715860794109458d8b1239fa2c5c60d24c1146e1be90cc803b00740efc51d0229007620581df003a12647d99027149900760ef83930a3600720efc1df0786102a0efc1df081607942da92f48a37076c20541df803a102c0ed8ac0803b007420581df204e4cca0efc40b204e125c0ef854709861e7c38d8f7106fa45dc8ed929d232e348c05d814b0c1a19442c58a1f24121ce428d85b10a71162e2a384c30f3a3dbc3e5913d14590076560840b0b16007451c458b822a2b0420584a70a8e15b43cf8f710b16151c06488911515162e53291130a2e2aea2c1c24b18d5160606080bf1485077e31987550c2e18645214115822a077c561840b139a074c93c41df822a077c4e6457f81be33522bec0af18a50456205811503b2496c08a45418a3212ba09cc1390f2514f609c87948a6304e42c144ed82721ea20d6c27502a9045608a840b035a26c436c909501ca436437a898c835b077c0d6407d80fa4a420efc1150816074c36c914d0a2202c46a6815102a629e20d6c1150816077c55a8297147214642b081cd02ea425407a864503a61554556805b00fa13ec5328151200206b4391833706861fa454589f9232e0924162860d0a490a7e03e92de83bf074c75941158816045414f8adf13962b040ef828d0c6a29fa274c55520010a7e08a840b0d8a0a7c2a384e909da26c2293c79f0f4e4d5496944e9822a0a7c274840a89f749547c4819489d3151c36286db16da1c3c24b84fb0a8e28e427484bf112229947c48a8a89db129c1d744e98a8e45c214fc11508161b14561854906de129c9b0429783a6480a08ac11513962b7c205855506fa074c901828d149a29fc1c08273058e400439187e90d6a18347d28955053e01141b381f505b63d441a1833714222a940078d84822b13a42058297094e151c0ed92030ada04544c64297881613a414b82c7070207847dc879f09d90a5e27d81e10a8e129c276823d0f3e292438d84bf253a287c0a58297112228b228dd16f1491143e1bb93bc89f7078490144ed83c21e62274c40b139a129c0f081fb058e15242b6879f0e3612fc7b48a8083f707ec52744dd9f721e7a240c2df21ad102e205851d09021b5c27d440b92da05cc20591df090313744b684810a3a242a240c481129e07540b944dd890213a44a7448189020b1c26e448192de2494240894f09d225b489884910a322562240c96f124a13b44b68561212a1b6428880e5229a259c2aa89350cb244cc4b085570af6121430c86b70fba1f8c3858785099e149c24044ed924a01fe1bd807e89bb13b428e84dc89db13b427dc94f02e6075448540b5849202d484a44ed9d2a1372274c1dd02e513764b68173081625b48ef896f1f5a24947b4893506ea01fa23dc619092a3dca205c1dd129d0c2e1c2820105be0c2a0b9c17312da102c36b9279129d102e4b7840b24b6253a205c17312da102c22cc6d921b1102e4b7892502e625b47c587e70de21f747b78561227a250c7bf890b23de3ecc2058966888f42d43ea872e882f0ca41d9c143082d05ce1d981730a921c3c36a894e882f01cc0ca43b3876624940b98565259905ce2a481730e1e253a1d7c37d26c105ce86c8173129e34444924173924a0ebc1d8896f070605cc206c60d0a924e421d7c3af1249102e248850f12b10ece4b783b18c320dec22543af92c2037c44a43ad858e3da21d5c5c707ad04e609c83b3076246143be847a852f19c43e54139852e04e420588e682730a5c1d588f70aaa103414b83af109204e445f83ab11ee075497a43ab852e0eb446e8139117e0ebc42481d5071e0eac335872f260e22021d5c7591ede0a5c09c83aa881b111c3ac440b852e04e445f83af081621221d7c297027222fc1b78f65052e04e445f83b3075e076440e825d0cce0c7c4788175081a22a21d6c297027222fc1d883b30aa61cec3fa934682730a5c1d688e7082e0a5c09c8555088e1f747c5827f110104e614b83ad11ce207409c8555082f4b6c47b43ad852e0eb422c8848875b153c14b8417113a477c47b84470cb21e041d6441786fe0a5c2a79175074623c420b88a909ab0b7c97244d1a11211ca1d6c3ad07660564268447b875e0ec424a847c88ef03bc075802488cb03ec0e4441d81de45ca1f6c38f0f610f0e36d811287574d1c45f429787560fb41d783b10a9e0a5c3be847c87570eac36c8485078615042ce43c387561b6424885090a32233c28e83ab07da119420e83c3074a19ec0ba935c88cb0eb41d983b10f2210743c28683099a054c41943ab8756119428e883688cb0fb422cc54f02a60eb41d984cd0f02) (ReplayFast.packedGroup 6 0x15ac3cf871b0efa12048008755075a29da240c56b0f3e140c1bf84808a073dc40e082250e36409c281477d8ad61e7c38d877d200244d453b477d8ad61e7c7b8871b044a09fc89a85028ecf2b6400e876700462ad23b3c39f07621e7c521838105aa3ee20fdd1f702ee07ea3b1c7f10dda3e4a3aec93f017e28a23aaca4722d625923a9c3010e9b09e4012474987c62a120d6c38505be442499c830d2482083c18080b303591cee30d8af28e7319c43b24737893a4322189cf710e360c4a39ac27920e11c9607d820a8b0303ec12941e1870a09cc58e8f86835b06b47c041c1838207822a2d0710c0e3fe491d4093a082024a153c66d054d07ee341878e83c307ec24e81e10a8a1c920f0c17d08160784205859b0b3e1602398c2cd228a05ea0fdc1fb0a8a1cbe24e87258ace1e743cf8f6f0e161b7621b86c908fa138c36e41fb8a8a05f4392849d03ae23e42b68a390f3e0b2438d80f3160e199c13990010a6e0aec0fd8a648e4b05f40eb91f50f3e1c6c2a288f920020b3c7b49027143d1c2607993150ccd1a2e047813082fb05f43458708881317cc04084088d171a2c0eb872c8ccb1c94332468b8d16159412e804f01be05f40eb894b146a02fc252936c8e5740045304727871a0e52151ca3505462aca392c38f20711a2e392868b02fa09740ed89068e4b075c345c17d0d161c2612e804f120e45bc4c4468b82fa125412e868b0a9215b43cf871b0f3a3dbc027916d0a060fbc89e8a288d17152434583790ada4ed43cf89650e364b6c967895e893f07dc14243c1931245b448343b785920edc05583891f7e0faa0bec17d04ba127c0be825d0ac6073c07283c122f210dc8b7890107223e821e0d179009e23f44c2843707220f022fdd2311201078e30d85fa82fb05f40e0c54503c61c3a0bec1d7092a05f20c6d13d144905f60be825d009e037c2b281c082fb063412e854511f21a9c027891f0ada1e743cf8f6f0e3605f4384870da27a2472384d2c3032606461a382b52589063612e818d0ac615140e780e509861e743858202831b013c31985650e221d520bed0011235038e2f380e3031a06441c48fbf02f917ee1b692b906aa17ea36fc6df02591c060fb8e608dff089c13346f7871e4c1a374c71326791b961668227014649ea370c133026a00ec07046b785aa444235ac1db11f9192e0ed890e8bf74624063924e8a7b1c6c2d7449f893e17ea281d00114350a8e26d8fdf0b5d09de807853c8423185c30d899082fb02ac0ef82a3054209dc0be82110139129624b864a847b075c11e423b83b608ea02ac4a500a90d4e1a08352860b075428142fb86ea0bea180c3050601167e027859e83df01940f7425384e6094a01bc5b3006d07961be873880b3079402c468d83b2492a1edc19707b51a2e02789208d0b125c483466b83ae26aa330ca8f225e289232fc5450a8626f2326c15314c5192e244894a809f409c0274645807e00f424392a28c4302c46a642f385e64e7a2d0c2330b4108c611888f28b431a34198458390fe160c12092a68b07373c11c8de085d70bac2c18c8b04863ab20f8ce111a86000c0f88e2a8a0f068c60e44f98a5614d423a448f9c02311411f8dde889b080491d8f9c86d3151c2a289c285f70b740a882fa8637188471c404f89f20c6c2d0804f0a92125444883ef1275013e02785a10a161594226404f8a0a0c6c2b285070a1613e4027894b129a0c6c2d085651292123c1b4404f894e142c027462f8ac6061c17b404f8aca0c6c36d866d0ff61ab40274629a7621fd2283c7fb0db512d6336850710bd013e18d82ed0b4213842b284b5091e38ac70885b30d321a8c0158e011c4a190c2e7804f0cb9171e1c28f9089f313e42d0850b050513e618d85650db61fec27c45b5861e141e99c90408507159424a828289f30bb42d084e10aca141428585b5096a233424786990d3e1a8c2b78e2b1c2200ac7008e250f3e190c2e7871b0a0e013e3e287cd0f8e41443e8900f0f6a013c3428e1b063a13e46cb4507a1f23d82247c3d70b8e2012226c497050505a62af816887cb1524060843723a20f94226431b8a160c6a1d7c549075d0c6e2d0831b0a9218a44a4892d091e15b43cf871b26ae12fc4a68507120518a624a831b0a9216842b6879f0e363d84282850d07cd18861fb8e22863714142d086210a1a047418d462384e60efa310c4970aca12cc2d086db1c5d16d62b285b48c2b4d5c49645b5919a4b9a280c5010b6a0fdc42345b59c3a101462145019c1e384c1ff8c40828f0ccc0a3431b8162159427088cd096a16d46a186990db61a8c34f81f300561ab47128e2b1c02173c2d3864305ea19743e287cf0fa21ba43428e4f063a0c6c0018d971bbe1e0c9df84f908550f9e8e1890902a224ca027c3f7277214041f391a3046e350c02790f718891816244895e8bf7122448345eb929a254c889892c8bb318a4311809c853b09cc162829c8b07160c17545d78d3e0c3a180c029060110ae64d842b11823c4a2e9c5f70bf6027216bc2d715f9172e17283be86d312d41b445b5a39a38ba2d5c563039e07340c680fa8b470cdc3a645a18aca45d481390568b3f00748ef84c48b37007436a84c5898a166c205851d03b2074c4d8459d8c3e02ca2cdd2790b36131428e840b003a131436990b5147202fc8938a6506e626c40a881bf0e3e))) (q (q (ReplayFast.packedGroup 6 0xe1c35386310cea1512040c09322f22b0420e89b31476299c1458ab70abe05440798b070cce14d40c5817103fe27ec3c181f70f26144c3448aaf09220f8c04080031aa2206c62c47938162355468384ff0a423544254901e851728ec53383731366186c21b848b051605442a98ee48e8f1a640154357a4ae4b3a191ca8d23ee1fcc3e087f10e8e1fbc39f89b302ee4a344fd832106460d5c89d4791a42e20bc1669225032a0f240b0885e8f1f03cc12e8667063e2b040ba818302fe2a34341817105ba0e4436885c90fe23d647e3415784ba055c5604789831605c23bfc627013904c605184a90261024e049836f0efe29143c48a2f0f1e263c0ea93351ebd1e3e07991750cce29340c1817f02e21724941875e8f131dfc1b7831f0f12263a0ffc0f303fd1dfe3bf878b86de1e260ea8f648f0318940f1477f86de0e4c116855f01e6097458386670a6a1dfc3c0818302fe05c42e480a10f124e4c30691250a2e1214097846f012a440a3c4c38f07263d6469647838b62452423a40a1814212a4097478187261a9c4d389cb242e20bc8fb875f0fde1fcc94683330e7e1f044ce8387272619b4306863f25fa12148b483c88eff199c0798393045a157c1b7878d071e1b3c3fb86f3072e1df41c382df216212d41af81e28efb03cc3c6899d067e25fc0ffc2cd044e172c0bd81ff0eef09ec7e244838922120a374cfc908c617220f1c66d05be02cc37441698c4a05a2049c393088208b40f1855303aa0e3c1108a21012628bc19d8f5f072a1d645258f6f0a0a47dc52640938cda0e1c0cb84410d4e0b7c83882a70a8a4ce414780930d8d1d9e29581d08e57154c11041e38726110411681d503c5110e1b082e304150ede0ae81ba845b050c11682d30e0a2adc56d83710c6646b48ba831f0db62b5c54e8ee70ebe0b3419c8a0885a708b455b81430e0a29141b6838f22ea2c1c18f80f315ae14ac54e875f06660ce453a8a0927263f243068442845b050c11682d3158a0df48a787dd1ede45d418f872a85a708b40a18705235a4582116c14305a608b41db89fb1476186c8ba831f15822a34341839105161b442a987ef06f21c6c39f81c708d60a1c0a58a6703ea1d9a3abc1f71cc508b616981430eae154c21b822d151a145c55e841120f914c63a785308eaf28ec30d828b0aa645d418f8ac1151a11443ab91f68e572a348fb8ac085a7050c169872a882312dc208475f871e1d7a395c38f06de4cd41cb831f1eb22c1c295872b27251d9e33683108d731ae497d47558672447a169c14301e61b0c7e4422d85a60e241168f7f030a14ac17381e703be2052395c60d22c11c1613982c90cce0c7c079817f03061c2405585c88d87147c25643b78cce03cc0bf8183076d172604f82cd025905760ae816300490a2e0638a3a8287050c145872b0a12144436b85c91386241c4de86d9229a266488987e70de23cf405f90d91311172628886d90dae172430b90d90d85172636c914d003a243c4e4899f096e03042e48f3c8d8718cc06f85bf1a050a2e0a1828b0d8626b479487048d87050c2b087550e56240c361851b13691b0e2ac86c28eab050c1c7848b212a0394803472b9e52050a382c1d9120d1b0e36985410af51a363f28f8a877f3d2c25b85c88287050c81389c1131e186c1df890d0942030c98d863f06aa0d3c14443bf9382263c30d81430aa60de406384510eee1f9489b914f139d0c4e22887770fca465a0a1c28b20ae1a3413989b313820b240798667057601cc1c786cf0fde3dc418983b702860efa346c9b31382458c4c7467793521a0c4e64627844e02cc35d45038a060ce4805450392ee0cfc4c9429393020ce44d4428b85160a4c28183830daa044c7ab890c8c0f0b247d24503852649e44d9429385161b5c14582930a05172e1668d848a07140c4c48f29120e02fc06f86d319a9140e79486d30a0515fe2df8cd48a0716fc2bf4293852649e44d6429385161b4c149406f8712189c037445984e6172a149c28b0a323ca41c485591fce1b0c3508dfb05260b1405790a711f6148c4bc43a7935e05644ca428b8a060e9c4e089cf0c2e0a2c319898f225e1f943a08df3059e243414680c3133a11ac165897e8517140c1c083a7139e2704759828b12190e9e28183a708b218cc30386d923fa2622303c50308b218cc1d386d9242916fe06080c711f90e9e36c83a7121e270c84a914d01ca267c06091d90e0a1c821d3c3a7138618cc1088e3c8a07140c4e189b5139e0e3c3468f29121d140e2df925b0a0626b22dfc5bf1e5226ca2dfc5bf1e522702291c38f0d19140e75989028627273c90689b28533427c23541c18a060a640eb81c102fa181c151872d150d0a8e1c8868303f6148c8f4429983ae140c18986a7038219dc1c382df20e24bac14782a30a9212d441482988cef07042a4856b0f3a1e7c7b7871b268e1caa303c72d15690a3e95686770c0e0c341478ff88e73157433b933c8a07477c189c1d7062512061dc91f688f70dec23d43138a9205f40e087670ad61e747b791f70f4e1bcc3cf871b0902140c1898023150d140e55c867320023d841c7930724022b5453b814b148e1ce450543139ee21c6c11280230e5628d416f8f89070a00a4189448182fa07043b3856b0f3a3dbc8fb879f1ee21c6c2408a9f23b63e2c8cb80bb145218342ee44818382) (ReplayFast.packedGroup 6 0x91e123824b1bae3144092853a8d8315943dc8a3d0d821f7a3e8c0491bf51ede98a81c88d1b05c43d4462585820aec2ed824c896b0d841ae84b48bc30d841ae9338896b4ca491940498aca012406481910db60b7c1c391b1096a47b20c8c2df06fe42c408487cb26720c348208029032207222d5c177014d13ee02784fa8a0f0964103830d062216ac17091cf08c9012602485650cfe1b6c2af840d881a4e4a169d2a5239e0b8442f40498aca01243338b070f5e0974417852b208208f689a86db0cda4e4c8a9831080931594024823d057b1fec16386da847b1a8c11e9081057a072423280f70d3e05da15ec0af0a1633ca11ec04905b2498c15e859b05a6072407282af24261a341db849704790b4e02482bd05b2498c1bf82d30d3e4bec1b082e1105e0ecc07d83ed9f9e0b0a169c04905b20dfc34f82bd105e485c1e687d101ee0b4a1e6c5650a410b4e0e785350a56485c41782d3079a036423a42d3905e085c16942bd85b2498c85c80e5055e484c3db868c809315947b486db070e157c3fd93930d72187c312836105c6027402485e10bb60af2024c5651ed21b6c336855f27261fec1c386b90c4a110c07b82e101f605dc1b0861f05c602747ff80e5102a07342b1804882ef33a494c40498b3615947b486db0cda157c9c987fb0c1a1a643ed802b0a0e0124853868d1b1e05dc27283ed13cd141e18881f50982066440b819d833a141a40bcd9b1b32365461782811a6520562b2882f0a1612cc24a8dee901b4ce499d45f78bee1bec2f082c285d31a5c2fc82e9013913063ce879f0f4e3dbc39f86f30c6e202c2609344901747dc4c2453d92122404482854309462242103c20725310ede1db853d0d064ebc4a04807900e435c48748078e3645dc86b8990876f15242b5879f1ee20edc4a38225123920167fe82548f6f125411ec7b70f7245bc11e89d88aff127406f857f0781172e2e58e069007037c3ffc3c10b7e332a3a6c74d261d14f629e89288ffb34ac26f47f19b823c0c0ce8d808f8b17ec47e45cb844e172c0c7818b04f21f1401247b187e21ec416046858d0a0df42da47d7a39e121a342c1c106d212542b6879f1ee216d48a783b1131116d60e083690e1e26d2147c387051e16d224ec49d0d091f461e4933a8f8b081c99584868f7747dc4884463826a118c096459586c216523dcca0f076227523dbc919047a245215ac0f701ea09ac13482b5040e0f1a346c8fb0d1a25ca3d8c2bb1f7e3ef42f2824c8f5f03cc1648273070a006406a921b07d51eb621893268f5309e473e468f8b12161434747a58b524ee40178e928f33129c4a347958bfe09aa3c9c987076226d23c8c0d505411e3e0e089b08f13151c11284a321911cde39b838a8f07129c2b692bf0f391e0632a91f68c5318a48fb477d8a0a102a00fc1a3003d1a362a481db0d191d8e06080bf14351d7e8b78a1680ef01dc69882ea8d1b129c3e945e3935617cc32045998b32136a2c5c5e308f9139e8ed91970176162a1dbc5490ad605dc3ce879f0f0e3dc47c9892301df3e2c4b540eb9ed2072407580ef023e0eda23cc549096e07ac23c84e6894b12942b346618f3a1e7c7b78f7123ee19845434675844a23f231bd1f7134114f63ed916f0f3e25ac29e890e8baf062c25e45b983ba31c22a8c683092a07aa13ac2751cf905860b085d68a8b1a0c3b191f686730ce43af420f893a083a1e7c38f00b1083e34191e680b315241b7805881670e1416f87f9041e490405942ff8abe49ca021c637008600f409642b1934e1a0c4e5408b9bd2022c6ad4021859e0082116d0a30f0504ae889865902b20bfa010c2c901e60f3c01082cd13f5008604083cf14ce28ec11686db158a186411b81f705622c1c12e852b0a6a15143c1812b00410ac60408ac50c3202ec2a8846a80433a7c74e82b10b7200822a8c7410d1915162a2812e879f0b241e78a2101022a0c214cf8b07a34c243ee43cf859a0f3c1a0877d1eb10f3e1b5911e86e711c480d83d1085108b61678081045a29d4533867522c108b6040822d0aa20b2416691ad13ae284c4fd8a09079e0dcc3c04551859e08dc040822d079e1e245418a7514ce0dc42a8867518e91e2611b822d079e1e2404082c9235a29445228a3b06ee1e023c4c2cf010209f48d68633046e08b436d83cf1e1d1e062a88c748ddb325c65183f7191d1ba66428e05034a35b2368c6d10dd209041258c668dd33ad411f8ca08da33c1464282431d5519d630b8a82879f19d41e789fa8d6f16141f4408f8132023c012467586860d14533463d8abe455a169d0410621038e417863681030b4c040863d059209cc0cb871501e6188c15d80e30766199a31ec08101e607b2169c081023a020435b82d282bf0b940af90e28a8b347458a43cf86822792099c41d03921e240994323a1463474096428b818e071a049c4a91ca102068ef80930102065c116855f051603cc18f866727262a340c1817f0c1a1ba489e817113f61fcc05087c10c7a2aba145c081032e08b4049878f14cd055e25483cf08dd02060498a3b01022a341c8815714ce03cc583825d0cce14ac560817527261a0c30686d10fe21bb47c98abd06f20c8c166879108623ef47df822f0c72082c2ed836104d2473c42f41578126020454689b3066e0b740ab40818d4e02041c39071160e09ec29593930f02)) (q (ReplayFast.packedGroup 6 0x119429a9217032a03640398fc325f60d841f641799ed2007c2b280dd02ef1b6c0b5c51305050586170816082af19c41e981672622144c2598da6827f0dfc16f911d0f960c3499c875281bb159409f801f25b60e1c28284c506be1574956861f03c6037416c86710c1a141c24a815702ee0b8c04e822b0bf205ac1334177870e007c1af855d255a187c0f192db0ce21414262860d061a05ae0fa84c10add055e00f83870ce2141c956861f06be0c542ae815706c20b8c170809d01f608ac2fc81cf04ce14cc18084df0a26405c27a4157870e14141af8671062a1e5c353816106ce40141868465055a096c9808699097617b412a40dd8aca04fc044c01f0aba4ab43cb83870ce20d7c30f81e30a0a02240b091b1070e1a9c1b382790ce20c5442f8465004a473c91281ef0c7102261c3835f0aba4ab4170844301ee03ec0ca83d302ce1ff200fc089003e055c16482cf0d0a0374353838720e2007c0448157092a0b3c164854901ff05f407f82130f1d055e00f81c1093a055c2cf83ad0192007c0e085490ada1e747b7935b0c6d055e00f8565027f12c40e0849d0382200a084c1c106d215b43cf8775078216fc108917c81bb02241398109059a0372084c01f0382127404482ab04f609cc00f81c102120d741b0866d02ae3fe4186410986d215b43cf827306ba0d8440340ff838215b43ce8f6f0322202a044c089003e03fc1398385243603cc00c83eb01a203240be82bb0bce18e4355924124aa0ecc23240ff811203cc07f8715003e05f40848239226a1a1415d85e70d4e0e1c1b383b303a218e429584312725042604480ff003e070424a810906d215b43cf87a11ee21f0409f82110c7d04fe4c48f8b1385042607986a7070e41c43db40ff84f60224079801f02fa159407f813f24760824318810902af0d849c9852b051e074209fc66f0cc609340f780a30a4103fe04480dd803e037407980ff021344d434240ff86ba0d8499e880d0ecd037613d86510cda042489a81c1092a0da42b6879f1ee2159436d87931c1a19e41494089803e070424e808901ba03fc1398385075a08047ce8f6725c6486c95a85ff04c608ac0ef83690ada1e7c7b881e10c1a194435785b481ff037400f81c1093a159425880ff216e1ffa07fc08901ba05dc971801f038212740be8157040e02a42ff8565057e0aec6c280ff078a093c7b486a506221b6c1c3813f02d5055e044801f0382194433683690ada1e747b781571b0a089c389800f0d2600e20bbc01f03821594258849d02ee0adc76c417784f6007c04481c1093a05f40bb923b041218c406e824f06ba0d8418782c10c7205e48e781d10a5615bc9c988070f3d05de13d801f03821944336810906d215b43ce8f6f02af007c0be801d0382202c7b4817681bb007c044815701ba11340f0c26f0ec9037600f817d0112159425880dd043207bc88581e10bfe14820f0c17d0aca078210cc01f01120aec6c2817d2316159425881c103c217fc687853c83c309ac848881e81bb007c04485650962055c1ae836504f6178491d820901ba03ec15a82e903c1037604481ef04f6007c0ab923b04121dfc2f08f6901b9055e0f7866f0cda198c04e86ab02ae1a8413541ef845617e413441e1838215fa0c8c56d0f3a3dbc10c863682ef07041b4856d0f3e3dc49c28219136903760e0849d04e609e406e8c172696240c47e84530bf5022600f817d0aca148400f81c1093a159404480f501ee12c40bb83c920f607841e085bf19c905de00f81c10112159425880f7093a06440f78ce90c8a05dc00186510cda0da4319856d10021e7c4c489911ee208443574191803e159404484b1038212740be81910bc2091c18c84330d463b7218ccfff2215091e84892588323007c0e08565093a12c493340898112064493480a68323007c0048645007e00f40bb84870cde19b49508449048d022600f81c1093a05f42b281910962022418c82bf05760fc476e86a30aca12c42198fbd07bd0c661398279096a48ec06e9091182e10cc47d83f118c10226337866326fa022415d83f110250226139827904f6085c06e85d3182e022447d4191803e070424e8565001212c40c885e126224c3c60b80c9120e1cec47e4191803e07040be856509621274337866d0cc60da400e856d0f3a3dbc0c880c902f2042412686ab048f0d1c34241918cc619b4004930f06c20d74139827b0f62202c93587ad0ba610cc40090910005055e33183071009018e4f482a312f5012629690f0803f01242b2801f01920b7c1f78179223a06447f78e2300c603cc3338b07031614ac29a81710f5205540ab852080c70c5c14183f3242208dc11387130bfe379c34a8e3900c63f047224239859a172a029d0b10211007e0248b6d229a0bfc00f805304e60e1416282010dce1d8492a921b0e4a4b72029c053059a37ea029c23708820a0c1f985ff1c72142c2628053092e38bc20f842d0826386462887a51c45014e2a4856b0f4e0edc48186f30f89007e3e880491c1a2db41768549048e09cc3d78f87009e1b0407280f501ee0abc27d80531bce367c6eb8319047224444bb8495003d1b060e48cf3105e41041d98c511a9a379c16181a90f860f14015424780920bfc2a487d11c1a45342b282d90cce097441790410ad614843cf84a90e3638bc36082471c7239ac29dc6a10621) (ReplayFast.packedGroup 6 0xb3c0c1817f02e204b2039c01f22ea025433380f3063e023c0ba818302fe043c0b88099025e172424281dd006e298c4fb8abb15120b7419a8320806f227c7b78787227a055c545401f8a92007c06e803700e64872042c1c1092a05f43ce879f1ede1c2c0ee878f0dba26b2039c03700e6070406e801f092a07744d68987018e186c04284508193159c0be81c10f3e3dc40a480c880e700dc079808f0cce01cc0aa809904ba0f3433881088133034c2548099025d01ce00f803701ba09740ee849500e6159c3ce879f1ede3dc40c6816903ae18da039c01f006e159406e825d0cce20bc583852b272603cc078927300e605740b0851320810586417823c82bb159412e866701e62c1c295939324e60e1c0ee8d290cd614840b092a5025e11a4351842a80e7007c01b856501ba0974333882f160e14ac9c980f301e2454c939838703ba12a42908161032a4a9435180730ace314c3ce89f9257e279a078c2cd05a6118a01bc0dd003e00dc8ba8095160e199c079831f0a56060c0bf80f1011e05c40ae812f090a159c3ce879f1ede1cfc7b8816703ba06340b491f7044a2a3a0b4c2251585059e00f866d27260c4430681f503ba06348f88355069e0a120abc74908d903c62b2801f006e059c18f917501ba077424a856702ae19840788ac282cf199c0c18b070a560c7c079866d272610947fb86c31f924cf411a8faa82af07743308a38806f007c06e9175006e131424a878103ba315a06ed13501b905263ce879f1ede3dc440591f7044a26a206ec0dd003e498c0eb84950d6a076c7d9890e80c7023c03140dd803e03747b4913509aa11ec1dc80f6827f076c491413786f6236206ec37f003e45d41d183a5226a477c26a85170b36076c06e855112d503fe0ed892881ef076c38640f18eda2ad2076cf711f16037204fc3870d4e027c15340cb876225aa04fc2df03121cd40ae406d80da4c92044c4d70111007e00f809f0032199c0c1817f01e617240b88fc90aca1b0a04fc01f013e2c1c295840c813f006400f8095160e14dc333831f01e6032c0cb85650a3e06d434486db18a2388c04f86a101e22c0c71c409f9a9a383472280ed050200ac34d8e38812b199c0c1817f160e14d418f80f3012a027c08782050e9903c6183830306ce105409682ad1c8103b66a68e0d1c8a0c4432187a31a42379c70c8fe3276e0fe4711403785be06143fc81891efe1e3429980f502ba06ec0a48465007e087a00fc0190196007c2b2851f0db60a0a00fc6ad019600642b2866d0a1a007c01b85170962147c46682ed003208dc0cb8e011c5e38ac28f93431c2216cc34c86a300563894321865d0f9e1f1c3a787b506964ee418e8e1b1a52365a01bc4950aca12c416c8dee803f006428b849505da006433680cb003e49c411b838700ba0bfc22086ad032e159428f86990d461f6c259910300561e7c7008e251c2238ac321871b0b4e19743e787cd0e9e403c1a680371ec1007e1c3866d00ba007c17f80190a1a15948d882d906c20b8422180f501ee03ec18c815d0622348401f851f0d321a8c2598495005614047008d431c22409471540d1a3ee2a1a065c0191ed2135400c913522ea45342b291df01a2152424a84b101be18cc6658e270e22032c060875c81a3006489a9175229a15240658019226a145c8ef80dd01a21e7c26d83b1145503764a3879922da28c2068cf710e36006433f91350aca465c94e91db1a4618340a580bb0ca20c44690936708e1032e2cd8683072247a2064c9bf139a44bc4c640b989521a2a047c27901da10f406680b880c712a40478135026e03c40b8401f8b0a161c0b440198aca007c3388063019203740be81c100320b14164849d019603dc15784b10b56055c2478ccb12fa030447d40cb80c6007c06e80190592167c0e0849d058a05f406485650a9207240e7856d096220bc67992170a6e1e7406d8f871ede302c1d9848f0f7500661c28273243603fc079801907d603440658273057619c409f8d2704520f2209fc0c904e60aec2f38671261e4c547fb801505ee3d9c299852b0602144c90c40ff82fa0324338813f01fd055e83d8167105e011c0e68533110504fe1c282732642466c09f40ff82fa032433880fe81bb018c00f80dd0f5e159415e816a81bb018c3d7801f009e19c406480dd027f0e1413980ff01ea03dc07d83c7097a00a494540ff84e607243db85951a4d03762ad83d302ce12e426f882f1a55018e06e813f059a007c03191350a92125434280ff05be1ce209fc06301ba44d400f80f30ce21a149568431084a18c47fb85c524761c52044cd2109b20c42031c01f0ce20374079808902120b342898063096a1bec2fb82c3046a01cc33341098ab604241e9816709be14cc5834063803e144c06e8089059a14140798671027e018c85d866680c7007c33880dd01e6141409f851301120b3489a856502ae1b6c352868f07ba085c18884d9214e018a0abc01f0ce203740798505027e144c04482cd0ab615941c38797255a0d7c30f86b9047a46dc1b082e309b20274853806321a6179416140638a02018a044c0dd0aca44d404492f0827f156c1e98167105e4cc426f406380c62802084c0f305be175c88e868d0049037606e813f03821274084413f81ba007c2b28177003e15940ab85050ce205e406e82cb06fe340407d813f039e)))) (q (q (q (ReplayFast.packedGroup 6 0x111a0e0c7211359064600b916f130d05f630a894c82e7007c1d88a1e82d7125448d93b51271057e26c85208293006447f41338e3a1c5c0d840ff874e05443264071a00634a403881c8810f057407080ff0266267c0438995204e01fc4c1413382ba038407f8087226e265207fc0850f5e007a077c0ef09050386099815f01c203c40a4813301e20ddc2a382ed010a05744d7849507620e7c2ad8fed1122261c3cf860d13420354164871b1ee207fc150929d0d6636940a5865109ce137a070c15f02661ab407f8b070cce03840a4d02702d6151c356815d029244a20b5d0270d5a02140ae80c902da12a44c58789136d03860ae85650db612544d780e102d613fc79a83e30a2619aa0b6d027059e2c1c29a852b0cce023c20e83a3031605541ae817107a61c547e7847482d7159436d80e102d9057e0af8132826f035431583890c0d04ce09b813302ba1cb43ed879d0f3e1e847b7871b0f8218dc9ab81ff135e12544bc85130bc504ce099813785da1384042815d23be152424a80ed225219dc3d0827f03fe1f0404780f30cce0b3c4c883a913020c8c0aa804301a64a1431f808b0d3e0bd4265413383ba05744da815d092a03842a482ed010a159c076879d0d063dbc4d080f303da1cc40f291d7271604da070c15d0a92021424284a913560f8c2b3879d0cce1c2c3c381750b15032607982cf026502160be815d010a00640b382cf01c205cc0b5856d01921e7c88889991ee20e2c4cf417d82ba1524042801902ce05f44ca85cd133105f6079815d02ce05f44d681910a1e47d447c89b50f3a261c0f68f6f0c6d05f60ae854902ce05cc9ad4085810a0b3c0f0413783ba25e2042c085038205740b380c9222205f2064c15d02ce05cc0b59111026e409c0644085838205740b3816b010907060f080e182ba059c07092db02fb44d481381de81c3199c079815d02fa159496d9027026e20bc90b80e10dc204b421684ac826f05740b382ed204e18cc0b980f303fe0c8c2a48167038207ac09b89c283d70844380876d130107060b38989038226420f2c1dd130d078e0ee89b083c305742a48167010b02140b9856683bf267c4cc876d1305074655f839914d107062a48736832b1b6c774419182fa1e3a095c375025506362a6910083131624313418183aa3d7a0bcc49d028505ce24a814282d7197c0a14169819e09d20b3c197038105860ed83e482bf07749bb415d8e0a005a09fc11d002d03de1b580f681ff05642dd40f7871a4e32078c72909b503be3bd912881bb06040af40cb803e1d7a062c55f0d321a54957859d0d7d028649791771431016629c85b103c900ce0ee91f2802f145c8ba80a100b2005c01980c50a9245bc2618a490f3a3dbc8fb8a2b030a1e3401b867b01d903168b78a368067028402c8033002e248c4a691df019502861e780590066005c688892280b300cc00b854300b220248ba80dd018a06143c680370cf603bc050801c81df136c7f08478818b007c06280ef22de287a077c01f22de154450a40c5818a05ca06ec01f0ebe24b2050c59b2189016601980170a8620241c78059003e344448d40378b260cc2019c033002e007c8ba80950cce03cc18f818302fe152401b80dd059e028409a812d090a02ec2b68fdf038900de2a4801f006e02840778aa115a2292455d838f0ed503be2a480ef02d22aca077c5490fb61e743cf8f6f0e3647dc9a68a2b018e2a6a050ca5914f229c41c8820e80e712248f340378a9205c409784850ada1e747b7935b227a2a22019c543002e0254079803301ba03dc1678161026a4d5c24283508067199c0bf818302ea45d418f80f3012a150c00b803701e20e3c1b78032806f150c0b880a1025e121401b838f0b71005e0ae8017027e01cc0ed895f018e1524302843701de25ac897861d1bb903be00b815d03b607748ef894c802f05740ed80730a92059c8ba840b02d6477c24a80ef002e0efc07f416ba2ea102c25b801f126205642db91df12c9059e0ee81db003e247c496894b1e961c6c3cf84a482bb01cc2a4815d02ce45d456891750912159c3ce831f1ede44f4550416783ba057403985490e5e059a0b4c4890ace1e7418f8f6f18e5059e559809501e60c7c1678a9b026a47dc242865482bb01cc2a481dd01e203dc0ae8161a2ea007c5398a1f22ea1db48ef8a8081ef03dc0aec09501e60b3c09a812d090a02ec2b38fdf1e7903de25b801f012a199c079831f059e05d409a84850ace1e7c2a29185086e295a078c0f7003e05748ba8ab501e228e20aed17514c903de00f80f70cce0c7c0ba8545150e0efc51240f7863e154452940f19e961c6c3cf911480e7152403940ef803e44b407b40c58aa224aa039c1dd03b601cc062813f129a12542b3879f1ee2477c07740ed892a27b2062c44100e603c424a81db22ea102c00f81db0ace1e7c7b880f7096e1bf4267865b0cae005c07f871b1e7a03144108159099a1e743858f6f230a47dc076878d01ca07ac241843920a61a0413b40f792723e2c48d40ed8f3a3dbc3cf80ed01ed03c603991df03ba076c0788157a2ea1312078c01f125a157c25b80f123ee315c3c68185092a07ac33d810985ce0cc419782b904660d6c358809d0cd249ba039c0dd00e503c60ac87ef0fea1c6c37e91850ef23cf426684350ace02ec1de848508dd037604a866701e6) (ReplayFast.packedGroup 6 0x1449b801f12e10156343864e809f00141bb8a2f149619642a68022809b001408940338da6079a011d2c10d65007e8898968802f00140898950800b008c0198017000a075c043825d003e1524813847b131900ce0118017000a075c043825d03c5008e00281d7002e487481386b500fe007e00b801f000a075c12e808703c644dc4e6401f800a075c325800523be487200bc017204e057400281db002e013c2058549003e1204019401f800a05740ed8017009e102c2a4878d01ca03bc28f8ea880330d741d140058e5a001400c81eb0046151c026878300461594002801f00320eb435686db009a04542a3827302ba02cc1c28a87094e0a442b6860d0f3a1e7c2e38f6f0e363dc48ed8d2301761944152802924aa03ec0b4810f05ee14ac29a91050d92108497f404d800a007c00c815d016607ac1d686291275008e002801f003202cc0f583ad0a92008c0268783151d01360118549000a007c00c80b303d60eb43fd84a70ada1e743cf8f6f0e161b7406840238a92001400f801902ba02cc0f583ad12a624ec3fd83910d0601cc4a5400580aa0014813825d014201640b980a106fa016402a800504ba008c2cc86ad010a0a8c225860d0c32035c50e816d1429008e0ae8087133500160508055000a01f458580230a9201640268a5280fb152402c80ce800b02841be807d0b32152402a8085088203e402c84eb08961e743cf86190c26183c7b7871b1ee2070c8ed8d23029e1cb4364888d0d0219f4002407d8a9201540ae805900f9028602a80cb04ba0284042805901ba2a0415184eb14ba1e743cf8f6f0e3605b40a440dd80aa44dc065c54900b2032c3878a688197152402a805901962c2c24a870f1122294a067c70f14c9032e0508055010a04dc06583790b32152402c856b0f3a1e843d38f6f0ee61bcc37b8a6314ca44f424a8a530a2607fc52f89dd07c61022065c54900b21c3c50b40a180aa057402c808704ba266a03ec70f132900964aa802480ab03c407680e1022a037406785470196016425392030ada0a444c18a1b0f3e1e84306871b1ee21c1c3b9929d23b6348c0a580bb0ca214e41de83cb014201544e882cb00fa27b444880e50cf605ec50a40f181da064406740e1819e03b43568059032205aa06ec205019f03b42a386ad019601642b286db01ba0df406781610ad6112c3cf860d0e363dc494e91db1a46052c05d86510a720f2c14140dd81da03c408a837d03d6005c2a380cb00b2129c1e78fed0ada2984306879d0f3e1e847b7871b1ee21dcc8fb929d23b6348c070814b0176194406e85150a72297c1de83d300aa16044ee40f181da032c02c892d075e128c28a892e81db016407680f1127245bc8138a2281e3032c96d80ed8196016407680cf22de05840b381dd01e1059e1e78a1682c3059c1e7899481db032c02c87db0f3a1e7c06780ed01e30f3c53440ed8e163dbc0f580170a9201640ee84a7079e1b7453040cf80b21cb449640cb8196151c02c856b0f3e1c6c94e80cf0322005c1f3916f143a4ebc4c140cf81961ab402c80f1275e033c0f68994819f032c2a3856b0f3e1c6c1be844b253a3dc4691805901e2131c8c286030b5a1e747b781eb23ee12540b0849501e2194c9d785470d5a0f3c44680ed019e1a04298834882c3032c02c83af125903c649983cf14c5032e2a480590ad61e743cf8f6f0e3603c406581490ee215242b5879f0e361e747b7805902c245bc4258a1c82c3246c2d789328293212c53e40cb81e21cb42a4856b0f3e1c6c0b3805902fa29a408e80ca81e303c402c899f029245bc1e789830ee22652078c2050a9203c43878017023a0742078c5490ad61cb43cf87750e361e7402c817d14c6058453040e194a60f3c495405980b203c42a4856b0f3e1c6c25f804d02ba038412e89a481e30164042815d0a9215ac3cf871b097e4d5c078817701c209740b689c482ef1e7c38d84bf02ba038458589b10a4e2732078c0590a9215ac3cf871b097e1e9c3798085026e44dc0ae80e1161626c437b898c81af03542ee405982f2035c0bb80f10a920dd42b5879f0e363dc425f81c51d9202ec0a581c10322112c69185bf0c1a19440f0916f00b226220f0cf710e3612fc33a41c18a9215ac3cf871b097e243c8b7902713210646163838109ba1f6a0bbc17901ae15940bb417981ae4b6c07881790a9215ac3cf871b097e07041e78190838315242b5879f0e3612fc3d386f311fa1bdc481417981e2035c0ee81670a9215ac3cf871b02f20f3c0e0417982ce15242b587a70de607bc48140f18a2e035e07885490ad61e7c3d3871b0de60dd425f81c51d924d5c05d80d703ca0f9c2259355240a18341ce898b0bba0e9a06bc549040a1c3c07885490ad61e7c38d93571ee217ac55f9355092e033e2b286db26ce3c0a012c273070217741b380d7019e0b9407d8231004904fe12291211ed903c6078836b0cc903c6078882b073224244d7916f0ee2262a078c13f0a921c3c0bc85490ad61e7c38d80f1002e409c0f040f182ce07940788909047626f20bcc5490ad61e9c379817903df0e3c1b5839a82f315242b5879f0e36059c0f7820502f2444416383c10b7e0712102d027002d07be2a4856b0f3e1c6c0f0c17d073207820f6c0190046267a0f5c01702ba167a0f2d3571391078611d8ab283bf061419841dd8aca)) (q (ReplayFast.packedGroup 6 0x14e0a881d302664a7201ac6d9229900a61658045010e030c01482c7009a014c01a827b014e06440f681c1066a0b74874851702f100a604382c7059601140618053032200d413d8281009a0e8401482cf06fa15548ba84d50b36070406c86130c1e49f41c88083004644f40fe8179017a194432987ef0be20c3409c82db04e20d6206cc4d5265e0702029c03500520b3c02980d901fa07740fb8499000612cc085c51f03a103f630c80fd265e096a06cc053006a03640e881e501fb18648cb80bf0531036602680a78f1a061401bc699006d020e2aa91f700461fbc328871b104e0c42029c0350052013416780a700a618648ba84d50b3608f424c86831f6e17cc28f811280a7014c041932f0479029e0e8861900a6465c8a081d6806b074c01a407b8c7e0d541444035832e0b3c014804d00f603f41d080a701b200d2053c1c9055e1a8c2c14035832e02bc1f9804d19e6063c27980a7008200d42c186970d3a10bc015849903e100d615782a927a200d207ec19707422b9439982af200a072485c841681b31a8c28580af214d030e043804505960b1c0b5816101860a5c0bb40c38596021c02282c702d6058430c8029018605cc02982b681870b1c0b58619232e02fc3f385170de23cf40ae4087856a01168ef82cb059e00a404380c3022a0b1c0e1837b01b2052c02981e703ee01143ee87e51ede1d0489c828481b3052c13b8335067a079c09b927d04720e44872405386fe0b7c029830c81870b3c16381c3029600a406181e703ee03641d08e7681b3021c01482cf058e070c0a580c303ce07dc738915b05623fdc73940c3858e00a4043837f01860d8c35386ab17724c9c18640c386fe0b3c014914d0daa030c13b82df068e0c343488e6681870b1c16781152286070a043c2cf058e070c30682ad0c3218f408a40459f160452014c2c7008a021c02683a10052452474b80c31a3a370c69881f501b2186414781ed19de05e409586591d4a05641258d8281b3013406c86d5032103668a48e970186013468e8dc31a62428c36a81dd051a33bc05f822502b232fc65b824b1811030e0b5861b0c32053c02e81608053021c02682c7008a428c8a483a11b86347415380291a6203f474b82cf01b2058402e80c3029d03f636882af0bd23124702824b1c6100a68a48d1d1b8634c4014816b04f61b440dd8215055200d206cc6ad1a3a34c485191491a4207d497c80d90da2053c0bb84f91efe0a1a06cd1491a3a428c15785e92405021e16380451d2e4524167808703860ab430c811507060172043c045059e079c0a582c71d2e34746e18d31229200a436882150552021c7878d8705ea3d6a043c3a1054e00d40dd8136808b0af41678045022a0b1c0e1802903ea18641bd91970fba1f947b78741050a09b41a3913d04ed011614182bd049a0dfc1638d21005207d41678087008a13e407e81cf02d60584155861920e20a1a022c02926ea0114686922101b216142c382790e6a18e492340fd805211c425984f9039e0aac15782b301fa486c305803f0ba609040858cdf182208fc678410b855e042c125824319b9042e01480fd007e042c6074241805203f401f82ab06020acc14181070482042c6434241837a30a2085c24100520abc15980fd007e31a207ec2ab255603ea043c28d010e037c24c84b1021633e477f8d1f01fa3d0469782af04823ac215ec24d1089030e25084410c36030c227424d858e1714306802903ea0b3c931858d056209341a382bd04ee04548a09196857b0a1c0c88ffb06fa12647b94287817e0a1c39e87411ede1f947c5913d04790ade9978168856b1b5402642b18b0a4c62130c1990562098461742b1835234d469942ad8e224544134861b0385042e07c84b10932042c713810719f1042e6248c1302163272153c6e9054e31240d38c2a854f06a40d58d46854b0b740a882f885470a343198ed6852707640b3429186b64ada002c005056100860028020810300140404143800a050a106c00504190a3e002915c851b00148d64283800a0a32140c00510f909ee002898e84ef00144a24275800a2b6a137c00512a109a6002896284b7001452d4255800a2a72127c005152d091e0028a8c847b0014553423b800a2b2a11cc00512d108d60028ad2846700144e34231800a2a8a115c005157908960028adc843f00145264219800a2b3210bc0051581084e0028ade842300144d9420f800a22ea104c005158908160028ab683df001455741ed800a28820f5c00514e9079e002893683cb00144ce41e3800a29ea0f0c00514cd07760028a8283b700144e541d7800a269a0e8c005139d071600289b88387001449341c1800a28ba0c8c00514a105f60028a4482f7001451d4179800a292a0bbc00512fd05ce00289e482d700144eb4169800a27c20b3c00513f505860028a1282bb0014506414f800a28220a5c005122d05260028a02826f00144864115800a25c2089c005159d03d60028ac881e300144ad40ef800a29b2076c0051481038601c800e81bb03d412440d78aa6122c21b847d09c614a2068c4910855033e35486ab013900ce2ac8032819700144a88945066624da050c00503b22a32043c0051412284c28d8916810b00145178683149901fe00283c280fb00145108a512226292a039d0d304c50166002893712e225140c68968803f) (ReplayFast.packedGroup 6 0x66021806306e2011400c806d071e4d1c3f787f71ee21bcc906817d01120704047827b06760e5a047c08f01e6199c04c810e81130c7c3c5827a80db018c01080f300860b241dd870504e63ef47df832b045e179c073806d04a63e2404480950127079419f81768113075492d406d8592155403681d70c6a4d1c0ea928f04b501b61c7806d017603540a181d5053501b616486df0541018e022802101e6010c0bd82c904e6018c1238019227a1fbc7b8838b040a035405c8131261d018e010804502f603cc12981671616085c1dd82c904e60cac2f380430e0a084404086db00323ef47df8ff7019e3e240f083430e9608ac03182050c2e3c3a031c0d509520dca022c02101e6010c3338019008a018c123806d040a023c04c815480c7450c02140458852010e010808104120e3c36d804300324d1c3fb86f301263efc044819122c609d412e866700c6062c02240898102082438280892511024e01080810db6010c7744045847a084c93b86831dd5010e166802101020b24021823d063e034a021c2c9004202040b0820903220db43aa402181f2011400c8093014600840408043047a44f43f787431ed207741ba879503ea0a94085409381020084021823d07223da40ee82dd06ea44f43f7835904da1c22021c0190dca020401080931ed2077413f819102c203cc333831f0646010c0b781d0812703e4022402181f202ac010913501e60b3c05580191f16024c3ee913f04b5024e30c837b1f161f743f28f6f0e8201b489e82550d9e024c1aa849f02d101b62aa80c700d902ae0148f690156409c12e86670382087c0f68175010a0b741be86cb064e09b410e832a815702040148f69003209fc0f680f30cce0c7c021818b04f61b94031815102d60a3431983431ad9008605580211f161f9c37887e50e821f747b780190c3215541be83a306b61b3c36483550cf60cbc0c2818b01d6018c2e081ea81d7127c372817700c60544145814e81933c04785863b1e0d02f63048472812b318c108408b88363e3a03ac4d900e901c628190a1132901b630b831280a314bc7464019818602540368051092203cc0108667160e14d429590270102022c256808f00e210740c5815502e204b4020847508620ac431c80190e2901c6061805109220974813808100e217bc32087bd0f7e3dbc7b886cf0d920e440428f8b0479022e07980210cce010c58385350a56097481380811bde0a8c0648d5f105e3f540018ebd034e0bc40f2407180a2199c061806d004203cc12e8071012a010c813808101d6022c6f78ed9054603246af83c51db600140d38ebc81170084079825d00e203d43338043160e14d42959027010212b4093808f011611d421882b10c7202f2045c1270042108c02085b102aa022c1e280bc811703f404585a5010a359207ec02b076a0212045c1bd19da00140d3808a81eb04d414a812d08c212b2075c0211bda357476784ad01d6049c230829481d706f467140bd872637d476f83f707f60ffc7658ed918ee04840e48fad1d82010c2d88d630baa398a028c0810db601b401080f301ea3ef47df80eb04e60aec10590d3012a030c0288791095a124476e405180a2354c05e40eb80da03d404a808101a63ef47e686db004247e407540f580da008409540eb83da05ec31a827a81a708240c880891a2101b607c806d015701147b44089841207540e8406d81021b6c04a80c30156022403640cda27a091a036c0f30582434c79f9181057e199c12e806d019a04d40968ca9095a11841fc8f2a819b014406682270fad03360568165007604ba044c0ab0776020436d809501860b34333825d1a523cfc0448ca9024a43ac097408987f2022479540bd98f63b4c1ff8ee281573efc7de80f300b602ac16482731f0e3e2410591dd0e1102ae3338b0709fe14d42958fbd01021b6c04a80c31f9a02ac03380bd0df602b4020803b08ea12b424889e2817b020436d825d0cce3efc290867103fe49dc8e7932d0d4902ae3338b0709fe14cc12e8fbf1f7a03cc04086db012a030c05582cd026a04b42568461011e034c16b81550a42189433882290612086a055c667160e13fc04086db012a030c37d82d704ba02260448520812b030c28e8081019a0c7c0558705012a199c89a818302fe1b6c07a86fb261a0bac0b080bd02d502ae06680c30266047c055917510c6453407582d500e21a8c34f81b524fe03f2055c1330186147404086db0156048c2488f4e8157147404086db026603340618129001a00240b180ab025f39046c481bd1a0904a628e80810db604cc08f80c30cce060c0bf810f015604bc04784ac81570204094817101561244146908a823f06dc08f81c8826703347b48132819b025406641338a3a04ae0408194819b147401080cd095a03cc09a40cd8256034c066810f0ccd04ae28e802101e604b207ec6ed01fa0ffc1fc8f2281fb3cdc2028f1481eb03cc2e48fc902e212b206cc1d521f5030e79480c301da1c140e2902703de0b2402d808102260364127818103aa18d43ad8e7901dd036604081131f1218d407740c38102044c1bd86190186093c18f8b0b038a086406c81ef226a15547c580ef0fce41740a886f10476071c063816d01e903661c780c3049e0c7c0e28d2d068a07fc0a440c38102450c08940bd89223eca053c67326121c62043c51d0285))) (q (q (ReplayFast.packedGroup 6 0x1d60da807481d7165c0c440e789fa051206dd127006501de11b807681370d141a0833b13b501c6281807112f101ee03d809a81b3013400f40d78926006a06ac6bd0035034e381811081a304d400f40c58936006a019c0810065030e00d831b1c31030601785a9080a4632059c3e30035028e05980c5014502ce0e9828303da028c0269203014f1b540ee40a383a60a0c0f080a1811e3d92029c16b03da0644029827a812702cc04982108137075c19981e480c707840318216810710cc068801a806702ac00f828300430764006401b8066008404181ef0a3a0084041809b155a2aac4d5801b260a028a00dc0a7010600844d580c30bfa07bc2b08aab0a9e252484a80e501422ac42ac801b023a15ec51984850fa5028601080831556054c04d8aad018625243a592512406297c32880a0814f00840418aab1356054c04d80c30bfa2ab425b894903de1b4c34f81fb1562028c2db920314be02860d68a3281370084041850903dd00ce04180210a2207ba010c0210066026c06180a10dae007401080350a2207cc05389bb136e16ec4cb40a78066144401a80a10dae00740e9895712ba1d2c49740a18a1200cc010809b838a074c04d4033814200cc36c80210a2207cc31040a1806a00ce04d82b50226480c05340218a3a00cc36a80a10db245d401080a3014e483c10c40a7a04e03b2050c6d90225008636c902701da477c0898f8b0c321f943a0802900423da41d1801f01de0d6c05f846b24ca0522041c38f1f460dbc1c7839b0186020c1c9851d0bf9020e06180f103b2020a019c0c3009a03c200dd1270dae14740a181f30162029c52f8aab1552034c061854b03a61c84060871d0f0a028436b80d303a6449c52f90ed0066194400d8f9501462ab40c985a0814f14740a18511071e0e4c053872b06820e5456340a78a22449c53580a714bd034e0618948819f1d8c8d9401387d216442c790030026005436640cb833209840d0819c818f0cf452940b381660d141a181e08167059c1a0817280db01b40f28159046501b60a8806c8147030c127893d0146074c28e89a28147028c542824f01661b5c54c40b381462a1412780350a2229549048a928147031c051925b1531028e05180b3144d031e0ec893c816724f412786d7150a449c28e8a55134602fc18240a3927a093c22285231521026e06180f08107006408b820c80df006482b405d9e52006202cc283003f01740628059003e09dc02e826f00de079c9a387f70de603da037c26f06de026c0a5838500de0454100829d0176020c0ab409b8eaa09ba037c38504e6486c353866d24aa494c31780fb081601bc19c814a80df09cc1c28201058a01bc10592dc80b3007c13b813700b209bc82b836f06763e9c137405980ba01641d681e680b3007c13b813702a20cdc176809b0ede1df402c409b8ee2017200fc05d018e09bc00f92eb03ce0e3c04d813701461cac134409b818e09bc00f838f00ba4bac0f3836f01664d1c3fb86f30276052c12982270136003a059c2c50f92052a00fc0c704de017406580b3268e1fbc28b8f71003d032e08a80c704de017409b90570c6a079c0d686510ce249440a98238818f0174062c38100520e8a02ec0c7022a017405cc0292221017602e80c7022a070c13780c520ae02e2062c18522c609a43c6855f018a0422063c1c30c32155406381e7015609bc1e89206818f070c02e861906f23e2c3ee87e51ede1d049a386cf0d9209bc1aa867b093e3db40a5405d838609dc02e80cb218a031a065c6d5018f450c08a405d84ee09bc1c681c300ba032c696405d84ee031c0559057038602ac137839122c64d1c13487ef1ee23e2c08a83870cda017430687eb0922147c07840c7838602ac05ccd1104dd02ae0148f688147056c3fd92d504de079c04f82388143037c659409f8a9e0882047c37506de078203fc0f90182023c0be401b9ea60bea00bc151017e34ec3d58cc6801b005c0bd807f023a01fc102800d0aa6005c0bd8389003209bc21b801b013e1b140c2824707224c6c3068187206a085c208822a80c71dbc123400d840a003403f801702f6006413780c10036018c362809f85061c840f0406380c60784336925308c9006e00c826f0e321c8c7b7870b227a1b24246824701ae03949618216801b005c0bd807f003209bc00d800d08b2091c24c809f0ac6085c341811d040a12c406d80c119fa0f1467d409f802e05ec03f92ed0c4501fe00c807f04dd026615d87770581008616780210751025630c81dc80431b64010408f817e031c1344089846e15f203dc33b0682096a036c15303c501160f0822b2412082200bc01904de005c1088045048e415c1bc80bf050607840a89257037d011600c9179098a006413780170422083c82b8379017e0a0c0f08151037e1c6438f8f6f0e0e1d043e0829f03f2126436486410c7e45ec340867d0bea18442764017a2ea006413780bf06f2126400b807b2635005e00c804503c209bc05f807f002e186c102855f00da1f54348822b1e7a1c647b7913d048e0614084878c80db0064137807f0c3608142af860d008a078405f827d0d8e0d6c036926525ca3dfc3c6816723c614d415c822d0ead01b600c84c5048e47dc3f7871b00c73cf428b822a808b0064137807f070e19b4141809f01424cbc306861b00ba0812021c55501b1) (ReplayFast.packedGroup 6 0x164058806d22f2016406c83170a421a64351869f1a7a00ac6a28d490126173c2d382372536089c3d9923f1a7100860c281c922f2006406c859b0042061401291c9055e37b46c784e50e8d009634c81de8043003c00c8021003d003e0078019003e074c8bc80050f1a061401b80d8801f006400f8059001e061481381c901ca477c0128225240605e2012c54f004a49d40c84025a40648240f6400f8032036436a809b001e00e40e8400f8032036436a80250136153c96180e500b2007c051837524124b3c38c871f0e46126438587070fd21f4c101811b00fa09d400781608137007c1129203204e05e2012c01900b2036436a806d003e001400e809b044a3acc901814d046a05e430680248137006400f80a306ea482496784b70e321c747b787870e2e06c409f816080af026c02b40e18aae1da2068cc211ad203cc6b340c7828606ac0d38c931aee00f49d3406b80d63c82060cc4101fa311a05ccc2901ea3092056c0b9015a042407e8c8281733bbc640810f1df902b663e80ed1de102966df81091b71027e04f80ef01ee324204fcc9902123c62039c073013e384c0778e1c813f03f407a8e0e81330544051408d8a3e0352040cefd1dde03c4779407b844e3db404c869701c10116040804500f6023404ac1d30035023603681d7046607940e883910aaa0dd416e818d0cb2444c19a87dd0fc61f9c0bb87510e8a1bc413682fd038e07d417780bb04f60e04168407b810201ec11981e52412074203dc07b0146006a03dc08100f6482411e837506ad01ee112823103c6495c274404580de011403d808d012a089411881e3071a18b204ac0950e4e096a04ac353047a0e3404f408d83ae08cc0f2814703a10206040801f009a1b54047806f016201b4040801f009a1b540468f6504210236040801f009a1b540348d3c80e7386c70880f11c4901ae64f80f31e6900e602c920903c9006e00c801e800b000400293aa800300040eb80b903a2409c8a1827a800300a47b4902704f602e40e88eaf204e02e40e881e504f6050c014801b02ee07dc0008cef046619640008d311a3a3a5c7618c7904963b8200dc245000b001400d81da800b001402e86d70039001600286d90037001436a8019003e12640e890271f6609ea002c00500ba146406c4005816634a4085803900ba1b6425986990d463ccc796800500363db40bb40399a5202cc02e80d91e7e42541598ed2801f0b1412980eb044e003c29280390bf21762034c07b048e0cdc0f0406185e235fa02bc07100ae279c19b89dc80af4284063403b9f7a439a003c0071882311c0788c42805f00ec01f8290800f001c70980f31c39001e07d810f1c1d0006034851f1d16397c0348001085a315420f8e590826396c02b8007005e174403080c0805f00bc2d4908d02861be4220811280c301a4000842d18aa371c0838101034a067c66b811d1a35001e0348001085a31547458e5f0496395a000c0690a3201a474580011cb6106c62a80071cae09ac0358072800f01a40008e5b083631540018e8b21ba029468d810301a100060468e8b07c2020c04a800700020184052c2b91cc5018674586ea8003000c0468e591d16397c0008cad19ad000604a8003011a396474583e10106001c000803b0232007c6e39097204e0a4a000ce8b1cbe17440348237014a02b43da87b31fca3de40008e630572088c72440019eee335c00080612096368c22081e90286353c0938e56815b08dc74593b91cbd02562858068811b01a47458e5f084e31540358e5704d6092c039c12102ed01ae28f80699d16397c03480731cb201ac00180f501da396c0468c5480d701a428e80731cb201ac22f8e6108c20a8466b80691d16397c0568e5b01f631540dc90cf012902b603580731cb2117422a881109de02b435b8ff4815b01cc72c806b08c2048a039c0690a1a3a2c72f810f18aa03c4074406b9d16397c0358c5500e639640788e5b00d21434045407380d201ac62a85170ad101ae0348e8b1cbe03ec0878e5b1cb201ac286840e80d7145c034ce8b1cbe01a462a80fb1cb602b40348e8b00d6099486e8e5f18aa03b4001810f1cb201cc2308cd7023e067c6e3411f82ee12ac6e3810711f501ce7458e5f00d231540878e59028640bc08f406b9d16397c0348c5501f604aa034ce571d16397c034806b000501a60398e8b1cbe01a472c80f11cb604b4869813080d304a40398e8b0082108c2308e61054204bc6d1901104f604c403480a901020492098c6eb04c605da097c45d08aa118440884f102be048a094ce8b1cbe050c0968e5b01e239648178128825b4044056c6891b4501ce7458e5f00e6000c6e380ad028606840d38da31a9e40bc8758e5904c603c4095d0d31cb502b672f84ab015e098c03490d30152396c02080f11cb101ce7458e5f00d703f407a8e591cb601040358073015904a66a78127834e371a092c61903a1025672b8d4f1cca0c4417a81ed017e007c04080948247335c6a781bd1b8d04860d58dc682273f94089411f8336353a004c00921cd04766a781e91b45008e32c8022822f17949bc411581ea03c478f411387e6414a00dc5f30035043e202801a8217124400d41098806006a07ec401003503ee1ff801a81ef0ff400d40f587f6006a079c3f9003503c61fb801a81df0fd400d40ed880e006a06ec0dd2129)) (q (ReplayFast.packedGroup 6 0x76341890080130114026803300110016002807c800f035c1f34005800e010c0298045000a00cc026801d006a02c4036807b075201ac1d2805d00ae003c1ad80af005a15a48aa825f00e60204047803c803b014c00380430066013401a805d0162012403840078086014c02280050066013402e83a900fa011c01a80b1009e0d6c1c08383003a015403d82af095e001c03b83da800f014c0198689005201640378045000e0cb4407845501a2018c0d580b31849018e69f8d4101e63072003c05900de00cc026869b01ce001c22a80a280ab010c916404f80860e92010c05d0041011e1d4805d059602ba003c0cb0d12034400381ab1852308c0788c24807702fc01d8ef301da3bd201dc0fb01ee3bf2006c045009a0034052804f008e00ea027c0a5099201740268075001a014c0318117209202ac34f831100e23efc7de8055009e02244ba88fb12f20dd43cd4063a3be010c1d2805100e20e0402b84d0801b014c02680a500ea4124006831107561a7c024c057017900360528689012201d402e84c90176018c34f8699001a01c4024808680ab042c02a40718286003c02ac0a701410126023847307aa012421d8055016e027419485ec801b013405d805d0b3601c402d80a50d12024403a84c90b86119c0e783251cba0034157810d07ce02d40598d788177029434484c9015502e629f864701ce1a9205ac0b9016a03b46bb4091808a02ec04880510d3e02ec0488051014a01348248053105e440c873804300ea3ef41888019019102ee052804d00ae0f64029882e812302ec052804d00a620bc04840bb814a013402390ab21ce162472e805b00da116a052c05d0149024e05d8092814b41bc344808281330264052810f01da36da055c0c70156031407b8ca4818f3d1479a80fb193d031607a80aa817f320463f80f5190502f6036806a8103020405e80ef01fa3bd205ecef101ea3bb204fc05700d500f604f803d1dfa027c0d090871b7d028664080a11889029e0538d6b0356350a053c1a503523802005c05900de0f641eb800b0b12161c26980a68013400c1f485850011005680183e9002a4c8a05dc0bb01ea03f46b840bb9af203bc6ba40b98172309a05ac0fb01ea309a055cf3b01da3262053c43f014700a429f40a1834e309a04fcd7d034e3bf204dc47700f5025604a809b01fa03bc79c409b9e2e03d47924093812635f204ccc35186603f461b40959e860454798408f8286069c04780c6812735dc047c0f11ae50186179806080030384000408d9fd2000201ac035000101460288000810f03740004085816a000203fc24900010046008800080fb4eac000407ba12a000203cc1cb000101c62b9800080df15c4000406d8ac20002035c57b000101a62bc800080c715dc00040598aea000202bc5570001014e28e8000809f00042f38557045e02f404e404d8a220002022c5090001010e36c80008067146400040298002146402d402581061a8c00f40218a82000200dcdb71b7603c46df401980ae01c2007c0d7018a0062006c6870d75000600d800d008a0084000803305da003c0214021804a0034014800d009a1b54010804f00f203e4072810126ce343a027c0f9009e013437a823d22ea44f42cd87f30dde0232027c00d204e00cc17681c1227a1fbc7b8851700f90086029800d204e00cc02680f922ea166c02c8021032202140e0804f0d920e4424c932f0fe63e843068707086a3f0c05d8110804303e401086f5047a47dc24c80d280b3013407c800d22ea166c1d1835d204e00cc07281c902ea018c082806900b23ecc0e0406981ca0b743418327043a0aea031c04d01f200348ba859b204e00cc0318de9187a06cc3418d3b00560bd43488df680c708f490181c080a70034813828d0c6603e403f80df0052339a006c053001900ce02680330d5a1b6c055803300a6011402680f903c2079481381ed1f16003c8ba87dd04b64afc2cd403380c6014c01980ab0411018e029804d014e0782029c04d07261b6c0198393011e1e6a022c06b03a60a0c0228053001e018a029c1d3050601ac03481d3073a1d647b7806b00a501a60cb800f00d1014e007805280d703e406c86d501f201140e98029014603642cd806b09d21c643858283032e026469d80b1001e038c0e480e50a260352035c76f00b3003c11e404583a60112029d3470199011600781970506010e2828044804731140d08c80803f027c0354019803e00644a586d712ca008c0a180531262016449f91790086102a02cc0531262008c0a180191296007c36b89650a22168c4af4053803e006401a894a8047007c00c894b004600d44984023803e431c49f8019129645d420586d712ca15541be85110046257a00cc01f010e0064498834106d6007c2b081cd02ea07540d7805280871d2c0294019803e021c00c81d5071e4d4c19d8345127e244c18580431241014e288895e807306ac0d381a1193235ec20c8dbc806f4cfc8774021817e007a00cc0db12c9005e76980f11d99003e00c8037007200840298025001e4b6c282800500b2077400f83a30702005c0c84053805200da01cc037204e009401080370072017400792db00b20364014807b00a6007a01cc0192406007a01bc01900420164050800c804b145c0074021801e145c007850500de0254002400f8042003c00c801f0d8a) (q (ReplayFast.packedGroup 5 0x1bc2428033009a003c4d781cd00f605d400480e5086a0032007c003001e00cc0098069090a00041c786cf0fe61f043208017056601ea007c005008a017426280330166011401980030026002c0348001001d0046019800300ba01a400980391df5003e008800e802701bc34481cc80233cdc0878f14801f3cfc0458ca88017000c0228033000a177c005805d098a01a40598f3e801b02cc23f400b800e000c03780570bb618e421d80a300063efc037804d1cba0732001c0030d4601240034003800200cc00180830d1200cc02280010006020c27b80788007000c007800100660114045800b0102004402280330002022c040800f0016000c0068097003204f404d401188320062001c04501160014022800300ba1312001c0330166042c019800f0002002c006823700ce020402280531e6a0174767869f015200b412c8095004e0c5c3ec8002801f003c0328648801f014c019800f00ba4ad2007c00700020014019804500a60134046900300a201cc34f805d21de02bc0548093040e03fc0ec83e6800f0004019804500a6050c003801b001e004c02c8011011602b40d181a10182008a009c02900660114003804d00da004a00dc0330d12001a008c033008a001c3f08ca700a6013402c933f00ba01c2007c045001e00cc2ef8006801f001c0008033008a0134007809900de01640148012801f001c022808a800f0044019800100421a8c00f801100a6050c3518021000e00cc026805d006e003c3f84011804200040198073006600040108081000e014c0a181a10017042c00d40078042001a004c02900b201bc0348045009a02e2003c0530286000401980450016019c02e8e91015e00b420c92b5007e001c00c86a10d36097c0048257001e0cb40018011005e01840678cbc8033024c0d380728023014c0a18033034e00c403940078066014c0578001009a020400886a304be00240038edc802335ac6b380ef1ad1002e01980010049002634d853b04a24062000c001005201640378069006601140268009039a0044005845501710046014805900de00cc0268d8d0b7a115429f8e5d0b2203ac3004009800201bc019804500a60134004801125e50026029800100de0114008800100d200cc022804d21ce3df434786a48003014c022800100da0024008c82f039900260268053008a00cc008800100da00d402e8009209200147be83111f3602a401d801904ce09ac157807a802301b402d804b0dc6439c88185890022050422d401180ae1da4008400180da00d4019804d000100d6019804d0d46027c6c640018002010403681cd20921bfc0064001a2060f6403f80850001) (ReplayFast.packedGroup 2 0x330002000c034800b0012030c0018007008a00cc004800d08ae001402e84c500d2014c02687ed01161a2480184f720d24cfc198802b0196017c00e400d8012002c003800300de01a402b80010066011402680a3002a030a004c05d000a0114262803301660044001805300160014022805d098a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31341 : (runProg 6 (evenMask 217) (s31341,get4 s31341 0) p31341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h56 h63 h64 h79 h80 h87 h92 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u93 (R u87 (R u79 Z1593 79) 87) 93)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3988,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z5376,Z920,Z920⟩,⟨Z1830,(R (R Z6700 u55 55) u64 64),Z1830,Z1830⟩,⟨(R Z2677 u120 120),(R (R Z7436 u80 80) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z161,Z4351,Z161,Z161⟩,⟨Z1114,Z5641,Z1114,Z1114⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),(R Z6831 u92 92),(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨(R u63 Z3016 63),Z7533,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z358,Z4739,Z358,Z358⟩,⟨Z1341,Z6032,Z1341,Z1341⟩,⟨Z2235,Z7029,Z2235,Z2235⟩,⟨Z3382,(R (R Z7708 u55 55) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z541,Z4950,Z541,Z541⟩,⟨(R u93 Z1528 93),Z6392,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),(R Z7271 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z958 u23 23),Z5438,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1856,(R Z6753 u92 92),Z1856,Z1856⟩,⟨Z2769,(R Z7459 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z185,Z4462,Z185,Z185⟩,⟨Z1144,Z5687,Z1144,Z1144⟩,⟨(R u56 Z2046 56),Z6869,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7567 u24 24) u92 92),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z386,Z4804,Z386,Z386⟩,⟨Z1383,Z6136,Z1383,Z1383⟩,⟨(R u108 Z2290 108),Z7086,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3456,(R Z7747 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z571,Z4991,Z571,Z571⟩,⟨Z1647,(R Z6460 u24 24),Z1647,Z1647⟩,⟨(R u113 Z2521 113),Z7307,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z5468,Z998,Z998⟩,⟨Z1924,(R Z6783 u80 80),Z1924,Z1924⟩,⟨(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R (R Z7485 u55 55) u64 64) u80 80),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),Z4536,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R u87 Z1199 87) u95 95),Z5738,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2133,(R Z6921 u92 92),Z2133,Z2133⟩,⟨Z3206,(R (R (R Z7639 u24 24) u55 55) u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z441 65),Z4842,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,Z6228,Z1425,Z1425⟩,⟨Z2329,(R Z7193 u80 80),Z2329,Z2329⟩,⟨Z3531,Z7803,Z3531,Z3531⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z5024,(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨Z1729,(R (R Z6532 u64 64) u92 92),Z1729,Z1729⟩,⟨(R u113 Z2553 113),(R Z7376 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4286,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1036 u92 92),Z5599,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1963,(R Z6806 u24 24),Z1963,Z1963⟩,⟨(R u124 Z2973 124),(R Z7507 u24 24),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4614,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),Z5956,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R (R Z6971 u24 24) u92 92),Z2189,Z2189⟩,⟨Z3319,(R Z7675 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z495,Z4870,Z495,Z495⟩,⟨(R u93 Z1493 93),(R Z6320 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7233 u24 24),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3620⟩,⟨⟨Z795,Z5343,Z795,Z795⟩,⟨Z1765,Z6608,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z7417 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z5385,Z924,Z924⟩,⟨(R Z1843 u44 44),Z6714,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2719 113),(R (R Z7441 u80 80) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z166,Z4422,Z166,Z166⟩,⟨(R Z1119 u24 24),Z5656,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z2032 39),(R Z6836 u92 92),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3034 124),(R Z7538 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z366,Z4744,Z366,Z366⟩,⟨Z1353,(R Z6056 u24 24),Z1353,Z1353⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z7053 u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3399,(R (R Z7722 u64 64) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z546,Z4957,Z546,Z546⟩,⟨(R u93 Z1535 93),(R Z6408 u92 92),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R (R Z7289 u55 55) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4060,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z968 87),Z5445,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1860,Z6758,Z1860,Z1860⟩,⟨Z2779,(R (R Z7464 u55 55) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z189,Z4495,Z189,Z189⟩,⟨(R u87 Z1175 87),Z5708,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2069,(R (R Z6880 u55 55) u64 64),Z2069,Z2069⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7582 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z395,Z4811,Z395,Z395⟩,⟨Z1400,(R Z6156 u55 55),Z1400,Z1400⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z7092,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3493,Z7761,Z3493,Z3493⟩⟩,⟨⟨Z579,Z5000,Z579,Z579⟩,⟨(R (R (R Z1657 u80 80) u92 92) u95 95),(R (R Z6480 u24 24) u55 55),(R (R (R Z1657 u80 80) u92 92) u95 95),(R (R (R Z1657 u80 80) u92 92) u95 95)⟩,⟨(R u49 Z2525 49),Z7311,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,Z5488,Z1005,Z1005⟩,⟨Z1940,(R Z6788 u80 80),Z1940,Z1940⟩,⟨(R u113 Z2928 113),(R Z7489 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z270,Z4562,Z270,Z270⟩,⟨(R u87 Z1230 87),Z5756,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2154,(R (R Z6935 u80 80) u92 92),Z2154,Z2154⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R Z7646 u24 24),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z455 u77 77),Z4849,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1436 u60 60),(R Z6252 u92 92),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7199 u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3581,Z7809,Z3581,Z3581⟩⟩,⟨⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),Z5040,(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,⟨Z1737,Z6552,Z1737,Z1737⟩,⟨(R u113 Z2557 113),(R (R Z7400 u80 80) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4306,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1040 u92 92),Z5606,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1969,(R Z6814 u55 55),Z1969,Z1969⟩,⟨(R u124 Z2983 124),(R Z7512 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z4656,(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,⟨(R u93 Z1299 93),Z5980,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6978 u24 24) u55 55),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3328,(R (R (R Z7684 u24 24) u55 55) u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z506 u78 78),Z4884,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1500,(R Z6340 u80 80),Z1500,Z1500⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z7239 u92 92),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5353,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),Z6624,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R (R (R Z7423 u24 24) u80 80) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z5403,Z928,Z928⟩,⟨Z1848,Z6725,Z1848,Z1848⟩,⟨(R u56 Z2738 56),(R Z7445 u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z175,Z4428,Z175,Z175⟩,⟨Z1133,Z5663,Z1133,Z1133⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6847 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3079 124),Z7543,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z376 u24 24),Z4787,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1357 u92 92),Z6080,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7073 u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3427,(R (R (R Z7729 u55 55) u64 64) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z556 79),Z4964,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6428,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2512 113),(R (R Z7296 u80 80) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4072,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z979 87),Z5452,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u108 Z1864 108),(R Z6768 u92 92),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2783 u120 120),(R Z7474 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z193,Z4520,Z193,Z193⟩,⟨(R u87 Z1181 87),Z5715,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6896,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7607,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z402,Z4829,Z402,Z402⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z6192 u92 92),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u109 Z2316 109),Z7165,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3500,Z7773,Z3500,Z3500⟩⟩,⟨⟨(R Z591 u44 44),Z5006,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6496 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7343 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4254,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,Z5501,Z1019,Z1019⟩,⟨Z1948,(R (R Z6792 u64 64) u80 80),Z1948,Z1948⟩,⟨Z2946,Z7495,Z2946,Z2946⟩⟩,⟨⟨Z285,Z4568,Z285,Z285⟩,⟨Z1238,Z5796,Z1238,Z1238⟩,⟨Z2161,(R Z6943 u80 80),Z2161,Z2161⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7654 u24 24),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨(R u14 Z471 14),Z4854,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u29 Z1470 29),Z6288,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z7206,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3589,(R Z7816 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),Z5314,(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨Z1755,(R Z6568 u64 64),Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R (R Z7407 u55 55) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4326,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1065 u23 23),Z5618,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1973,(R Z6820 u24 24),Z1973,Z1973⟩,⟨(R u124 Z2988 124),(R Z7517 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u87 Z332 87),Z4675,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1321,Z5996,Z1321,Z1321⟩,⟨(R u108 Z2219 108),(R Z6986 u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3337,(R Z7691 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z510 u78 78),Z4896,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1504 29),(R Z6356 u24 24),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 Z2466 108),Z7248,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5358,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),Z6664,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2635 56),(R (R Z7428 u24 24) u80 80),(R u56 Z2635 56),(R u56 Z2635 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z5433,Z933,Z933⟩,⟨(R u108 Z1852 108),Z6743,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 Z2749 56),(R (R Z7452 u64 64) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z180,Z4444,Z180,Z180⟩,⟨Z1139,Z5670,Z1139,Z1139⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z6855 u64 64),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7556 u64 64),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z380,Z4797,Z380,Z380⟩,⟨Z1368,(R Z6100 u64 64),Z1368,Z1368⟩,⟨(R u124 (R u108 Z2285 108) 124),Z7082,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3451,(R Z7740 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z566,Z4982,Z566,Z566⟩,⟨(R Z1629 u64 64),Z6444,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2516 113),(R Z7301 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,Z5458,Z991,Z991⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6779 u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7478 u64 64) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z244 u77 77),Z4532,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u87 Z1193 87),Z5723,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2110 109),Z6907,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3195,Z7625,Z3195,Z3195⟩⟩,⟨⟨Z406,Z4836,Z406,Z406⟩,⟨Z1418,Z6212,Z1418,Z1418⟩,⟨(R u109 Z2322 109),(R Z7189 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3517,Z7784,Z3517,Z3517⟩⟩,⟨⟨(R u108 Z606 108),Z5016,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6516 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z7356,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4274,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1027,Z5591,Z1027,Z1027⟩,⟨Z1956,Z6797,Z1956,Z1956⟩,⟨Z2965,(R Z7502 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R Z294 u78 78),Z4596,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1253 u120 120),Z5805,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2177 108),Z6950,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3309 124),(R (R Z7663 u24 24) u55 55),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4862,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6304 u24 24) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2358 109),Z7224,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3614,Z7846,Z3614,Z3614⟩⟩,⟨⟨(R u14 Z791 14),Z5325,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨Z1760,(R Z6588 u55 55),Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R (R Z7412 u80 80) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4336,Z141,Z141⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5632,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u39 Z1978 39),(R Z6826 u24 24),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2997,Z7522,Z2997,Z2997⟩⟩,⟨⟨Z353,Z4704,Z353,Z353⟩,⟨Z1328,(R Z6016 u55 55),Z1328,Z1328⟩,⟨(R u108 Z2224 108),Z7011,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3352,(R Z7703 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z533 u15 15),Z4941,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6372,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u108 Z2478 108),Z7259,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3677⟩,⟨⟨Z901,Z5367,Z901,Z901⟩,⟨Z1822,Z6680,Z1822,Z1822⟩,⟨(R u124 Z2663 124),(R (R Z7432 u24 24) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z5377,Z921,Z921⟩,⟨Z1831,Z6704,Z1831,Z1831⟩,⟨(R u49 Z2687 49),(R (R Z7438 u80 80) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z162,Z4352,Z162,Z162⟩,⟨(R Z1116 u24 24),Z5645,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),(R Z6833 u92 92),(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,⟨(R u63 Z3018 63),Z7534,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z360,Z4740,Z360,Z360⟩,⟨Z1342,Z6040,Z1342,Z1342⟩,⟨Z2241,(R Z7030 u64 64),Z2241,Z2241⟩,⟨Z3392,(R (R Z7711 u64 64) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z543 79),Z4953,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1530 93),Z6396,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z7280,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z959 u23 23),Z5441,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1857,Z6754,Z1857,Z1857⟩,⟨Z2770,(R (R Z7460 u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z186,Z4472,Z186,Z186⟩,⟨Z1145,Z5688,Z1145,Z1145⟩,⟨(R u56 Z2047 56),(R Z6870 u55 55),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7572 u24 24),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z389,Z4806,Z389,Z389⟩,⟨Z1384,Z6140,Z1384,Z1384⟩,⟨(R u45 Z2298 45),Z7087,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3458,(R Z7755 u55 55),Z3458,Z3458⟩⟩,⟨⟨Z573,Z4992,Z573,Z573⟩,⟨(R (R (R Z1653 u80 80) u92 92) u95 95),(R Z6464 u24 24),(R (R (R Z1653 u80 80) u92 92) u95 95),(R (R (R Z1653 u80 80) u92 92) u95 95)⟩,⟨Z2522,(R Z7308 u24 24),Z2522,Z2522⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4094,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z5475,Z999,Z999⟩,⟨Z1934,(R Z6784 u80 80),Z1934,Z1934⟩,⟨(R u49 Z2895 49),(R Z7486 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z263,Z4546,Z263,Z263⟩,⟨(R (R u87 Z1200 87) u95 95),Z5741,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2136,(R Z6932 u80 80),Z2136,Z2136⟩,⟨Z3207,(R (R Z7640 u24 24) u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z446 65),Z4843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,(R Z6232 u64 64),Z1427,Z1427⟩,⟨(R u45 Z2330 45),(R Z7194 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3564,Z7805,Z3564,Z3564⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z5027,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨Z1730,Z6536,Z1730,Z1730⟩,⟨(R u113 Z2554 113),Z7390,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4288,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1037 u92 92),Z5601,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1966,(R Z6807 u92 92),Z1966,Z1966⟩,⟨(R u124 Z2976 124),(R (R Z7508 u24 24) u55 55),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z299 u78 78),Z4616,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),Z5964,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2203,(R Z6973 u24 24),Z2203,Z2203⟩,⟨Z3320,(R (R Z7677 u24 24) u64 64),Z3320,Z3320⟩⟩,⟨⟨Z499,Z4871,Z499,Z499⟩,⟨(R u93 Z1495 93),(R Z6328 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7234 u24 24) u55 55),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3632⟩,⟨⟨Z796,Z5345,Z796,Z796⟩,⟨(R u39 Z1770 39),Z6612,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2612 113),(R (R Z7419 u55 55) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z925,Z5388,Z925,Z925⟩,⟨(R Z1844 u44 44),(R Z6716 u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2731,(R (R Z7442 u80 80) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z167,Z4423,Z167,Z167⟩,⟨(R Z1121 u24 24),Z5657,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6838 u64 64) u92 92),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z3035 124),Z7540,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z368,Z4745,Z368,Z368⟩,⟨(R Z1354 u92 92),(R Z6060 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z7054,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3417,(R (R Z7723 u55 55) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z550 79),Z4959,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1552 u78 78),Z6412,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2509 113),(R Z7291 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z969 87),Z5447,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u108 Z1861 108),Z6759,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2780,(R Z7465 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z190,Z4496,Z190,Z190⟩,⟨(R u87 Z1177 87),Z5710,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2071,(R Z6886 u80 80),Z2071,Z2071⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7583 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z398,Z4826,Z398,Z398⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z6176 u80 80),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u109 Z2313 109),(R Z7110 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3495,(R (R Z7765 u55 55) u64 64),Z3495,Z3495⟩⟩,⟨⟨Z582,Z5002,Z582,Z582⟩,⟨Z1659,(R Z6484 u24 24),Z1659,Z1659⟩,⟨(R u49 Z2526 49),Z7312,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z5489,Z1009,Z1009⟩,⟨Z1943,(R (R Z6789 u55 55) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2933 113),(R Z7490 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z276,Z4563,Z276,Z276⟩,⟨(R u87 Z1232 87),Z5769,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2156,(R Z6938 u80 80),Z2156,Z2156⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z7648 u24 24) u55 55),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,Z4850,Z459,Z459⟩,⟨(R Z1437 u60 60),Z6264,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2334 45),(R Z7200 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3582,Z7810,Z3582,Z3582⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5042,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1749,(R Z6556 u55 55),Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R Z7402 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1041 u92 92),Z5610,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1970,(R Z6817 u64 64),Z1970,Z1970⟩,⟨(R u124 Z2984 124),(R Z7513 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4666,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,(R Z5984 u24 24),Z1304,Z1304⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6979 u24 24),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3331,(R (R Z7687 u24 24) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z507 u78 78),Z4887,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1501 29),(R Z6344 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z7240 u92 92),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5354,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1813 u103 103),(R Z6628 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7424 u24 24) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,Z5410,Z930,Z930⟩,⟨(R u108 Z1849 108),Z6726,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2745 56),(R Z7447 u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z177,Z4430,Z177,Z177⟩,⟨Z1134,Z5665,Z1134,Z1134⟩,⟨(R u39 Z2037 39),Z6848,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3080 124),Z7544,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z377 u24 24),Z4790,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1358,Z6084,Z1358,Z1358⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z7074 u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3430,Z7733,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z557 79),Z4979,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,Z6432,Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R Z7297 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4075,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z980 87),Z5454,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1867,Z6769,Z1867,Z1867⟩,⟨(R Z2784 u120 120),(R (R Z7475 u55 55) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4526,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1184 87),Z5718,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6902 u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7611 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z4831,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1414,Z6196,Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R Z7173 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3503,Z7774,Z3503,Z3503⟩⟩,⟨⟨Z593,Z5007,Z593,Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6500 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7344 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4262,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1021,Z5587,Z1021,Z1021⟩,⟨Z1950,Z6793,Z1950,Z1950⟩,⟨Z2952,(R Z7497 u55 55),Z2952,Z2952⟩⟩,⟨⟨Z286,Z4572,Z286,Z286⟩,⟨Z1239,Z5797,Z1239,Z1239⟩,⟨(R u108 Z2164 108),(R Z6944 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3302 124),(R (R Z7659 u24 24) u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u14 Z472 14),Z4857,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1473 29),(R Z6292 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7207,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3591,(R Z7817 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u14 Z788 14),Z5317,(R u14 Z788 14),(R u14 Z788 14)⟩,⟨Z1756,Z6572,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z7408 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4328,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5619,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1974,(R Z6821 u24 24),Z1974,Z1974⟩,⟨Z2989,(R (R Z7518 u55 55) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4676,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1322,Z6000,Z1322,Z1322⟩,⟨(R u108 Z2220 108),(R (R Z6991 u64 64) u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3339,(R Z7697 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R Z511 u78 78),Z4937,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 Z1505 29),(R Z6360 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2467 108),Z7249,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5361,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,Z6668,Z1818,Z1818⟩,⟨(R u56 Z2647 56),(R (R Z7429 u24 24) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z5434,Z934,Z934⟩,⟨(R u108 Z1853 108),Z6748,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2750 56),(R Z7453 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z181,Z4450,Z181,Z181⟩,⟨Z1140,Z5673,Z1140,Z1140⟩,⟨(R u56 Z2042 56),Z6857,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7559,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z382,Z4800,Z382,Z382⟩,⟨Z1369,(R Z6112 u80 80),Z1369,Z1369⟩,⟨(R u108 Z2286 108),(R Z7083 u24 24),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3452,Z7742,Z3452,Z3452⟩⟩,⟨⟨Z567,Z4985,Z567,Z567⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6448 u64 64),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7304 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z5459,Z992,Z992⟩,⟨(R u109 Z1905 109),(R Z6780 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2852 56),(R Z7481 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z247,Z4533,Z247,Z247⟩,⟨(R (R u87 Z1195 87) u95 95),Z5732,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u109 Z2115 109),Z6908,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3198,(R (R Z7629 u55 55) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z408 1),Z4838,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1419,Z6216,Z1419,Z1419⟩,⟨(R u109 Z2323 109),(R (R Z7190 u24 24) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3521,(R Z7786 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5019,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6520 u55 55) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z7362,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4276,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1028,Z5593,Z1028,Z1028⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,⟨Z2966,(R Z7503 u24 24),Z2966,Z2966⟩⟩,⟨⟨(R Z295 u78 78),Z4602,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,Z5809,Z1254,Z1254⟩,⟨(R u108 Z2178 108),Z6951,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7665 u24 24),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z483,Z4863,Z483,Z483⟩,⟨(R u93 Z1485 93),(R (R Z6308 u80 80) u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R (R Z7227 u24 24) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3615,(R Z7847 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u14 Z792 14),Z5340,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨Z1761,Z6592,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R Z7413 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3868⟩⟩,⟨⟨⟨Z158,Z4344,Z158,Z158⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5633,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u39 Z1984 39),(R (R Z6828 u24 24) u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2999,Z7523,Z2999,Z2999⟩⟩,⟨⟨Z354,Z4735,Z354,Z354⟩,⟨Z1330,Z6020,Z1330,Z1330⟩,⟨(R u108 Z2225 108),(R Z7012 u55 55),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3357,(R (R Z7704 u64 64) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z536,Z4942,Z536,Z536⟩,⟨(R u29 Z1509 29),Z6380,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2485 u80 80),(R Z7264 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3680⟩,⟨⟨Z905,Z5368,Z905,Z905⟩,⟨Z1824,(R Z6688 u64 64),Z1824,Z1824⟩,⟨(R u124 Z2668 124),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3992,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z922,Z5380,Z922,Z922⟩,⟨Z1834,(R Z6708 u64 64),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R Z7439 u80 80) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z164,Z4362,Z164,Z164⟩,⟨(R Z1117 u24 24),Z5653,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2030,(R Z6834 u92 92),Z2030,Z2030⟩,⟨(R Z3023 u60 60),(R Z7535 u55 55),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z362,Z4741,Z362,Z362⟩,⟨Z1350,(R Z6044 u80 80),Z1350,Z1350⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z7033 u55 55) u64 64),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3393,(R Z7718 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z544 79),Z4954,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1531 93),(R Z6400 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z7285,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,Z5443,Z960,Z960⟩,⟨(R u108 Z1858 108),Z6755,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2777,(R Z7462 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z187,Z4476,Z187,Z187⟩,⟨Z1146,Z5693,Z1146,Z1146⟩,⟨(R u56 Z2049 56),(R Z6873 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7577 u24 24) u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z391,Z4807,Z391,Z391⟩,⟨Z1385,Z6148,Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z7089,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3488,Z7756,Z3488,Z3488⟩⟩,⟨⟨Z576,Z4996,Z576,Z576⟩,⟨(R (R (R Z1655 u80 80) u92 92) u95 95),(R Z6472 u24 24),(R (R (R Z1655 u80 80) u92 92) u95 95),(R (R (R Z1655 u80 80) u92 92) u95 95)⟩,⟨(R u49 Z2523 49),(R Z7309 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4096,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,Z5476,Z1003,Z1003⟩,⟨Z1936,(R Z6785 u80 80),Z1936,Z1936⟩,⟨(R u49 Z2902 49),(R (R Z7487 u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 Z264 14),Z4548,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u87 Z1228 87),Z5745,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2145,(R Z6933 u80 80),Z2145,Z2145⟩,⟨Z3208,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z447 65),Z4844,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1430,(R Z6236 u80 80),Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R Z7196 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3566,(R Z7807 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z5036,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨Z1735,Z6540,Z1735,Z1735⟩,⟨(R u113 Z2555 113),(R Z7398 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4290,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,Z5602,Z1038,Z1038⟩,⟨Z1967,Z6812,Z1967,Z1967⟩,⟨Z2979,(R Z7509 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z300,Z4651,Z300,Z300⟩,⟨(R u93 Z1292 93),(R Z5972 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R Z6974 u24 24),Z2209,Z2209⟩,⟨Z3326,(R Z7680 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z501,Z4874,Z501,Z501⟩,⟨(R u93 Z1497 93),(R Z6332 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z7236 u24 24),Z2435,Z2435⟩,Z3633⟩,⟨⟨Z797,Z5347,Z797,Z797⟩,⟨(R u39 Z1784 39),(R Z6616 u55 55),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2613 113),(R Z7421 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z5398,Z926,Z926⟩,⟨Z1845,(R Z6719 u24 24),Z1845,Z1845⟩,⟨Z2734,(R (R (R Z7443 u64 64) u80 80) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z173,Z4425,Z173,Z173⟩,⟨Z1122,Z5658,Z1122,Z1122⟩,⟨(R u39 Z2034 39),Z6840,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3045,Z7541,Z3045,Z3045⟩⟩,⟨⟨Z371,Z4746,Z371,Z371⟩,⟨(R Z1355 u92 92),Z6068,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7068 u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3422,(R Z7725 u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z551 79),Z4960,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1554 29),Z6416,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z7294 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5448,Z971,Z971⟩,⟨(R u108 Z1862 108),Z6761,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2781 u120 120),(R Z7466 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z191,Z4506,Z191,Z191⟩,⟨(R u87 Z1178 87),Z5711,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6887,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3158,(R (R Z7587 u64 64) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R Z400 u80 80),Z4827,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1408 u92 92) u95 95),Z6180,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2314 109),(R (R Z7117 u24 24) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3496,Z7770,Z3496,Z3496⟩⟩,⟨⟨Z586,Z5003,Z586,Z586⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6488 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z7314,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z5494,Z1016,Z1016⟩,⟨Z1946,(R Z6790 u80 80),Z1946,Z1946⟩,⟨(R u113 Z2939 113),Z7492,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z277,Z4564,Z277,Z277⟩,⟨(R u87 Z1233 87),Z5774,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2158 u44 44),(R Z6940 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7651 u24 24) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4852,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1439 u60 60),Z6272,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2335 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3585,(R Z7811 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),Z5045,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,⟨Z1750,Z6560,Z1750,Z1750⟩,⟨Z2575,(R Z7403 u80 80),Z2575,Z2575⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4320,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,Z5612,Z1042,Z1042⟩,⟨Z1971,(R (R Z6818 u24 24) u92 92),Z1971,Z1971⟩,⟨(R u124 Z2985 124),(R Z7514 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u87 Z329 87),Z4667,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1307,(R Z5988 u92 92),Z1307,Z1307⟩,⟨(R Z2215 u47 47),(R Z6980 u24 24),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3333,(R Z7688 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z508 u78 78),Z4889,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1502 29),(R (R Z6348 u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u47 47) u64 64),(R Z7243 u92 92),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5356,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),Z6656,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2626,(R (R Z7425 u24 24) u80 80),Z2626,Z2626⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z5431,Z931,Z931⟩,⟨Z1850,(R Z6733 u80 80),Z1850,Z1850⟩,⟨(R u56 Z2747 56),(R Z7450 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z178,Z4436,Z178,Z178⟩,⟨Z1135,Z5666,Z1135,Z1135⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6850,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7545 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z378 u24 24),Z4792,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1359 u92 92),(R Z6088 u55 55),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u108 Z2283 108),(R Z7080 u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3433,(R Z7737 u55 55),Z3433,Z3433⟩⟩,⟨⟨Z562,Z4980,Z562,Z562⟩,⟨(R Z1627 u24 24),(R Z6436 u55 55),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2514 113),(R Z7298 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4078,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,Z5455,Z986,Z986⟩,⟨Z1871,Z6771,Z1871,Z1871⟩,⟨Z2785,(R Z7476 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),Z4527,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1186 87),Z5719,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2082 u120 120),(R Z6905 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7618,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z4832,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1415,Z6200,Z1415,Z1415⟩,⟨(R u109 Z2319 109),(R Z7177 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3505,(R Z7775 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u108 Z595 108),Z5010,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6504 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7345 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4266,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1022,Z5588,Z1022,Z1022⟩,⟨Z1951,(R Z6794 u24 24),Z1951,Z1951⟩,⟨Z2953,(R Z7500 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z289,Z4582,Z289,Z289⟩,⟨Z1241,Z5800,Z1241,Z1241⟩,⟨(R u108 Z2173 108),(R (R Z6945 u64 64) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3303 124),(R Z7661 u24 24),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z475,Z4859,Z475,Z475⟩,⟨(R u29 Z1474 29),(R Z6296 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7211 u55 55),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3596,Z7835,Z3596,Z3596⟩⟩,⟨⟨(R u14 Z789 14),Z5320,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1757,Z6580,Z1757,Z1757⟩,⟨(R u49 Z2589 49),(R Z7409 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4330,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z5620,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R Z6823 u24 24),Z1975,Z1975⟩,⟨Z2990,(R Z7520 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4702,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1323,Z6008,Z1323,Z1323⟩,⟨(R u108 Z2222 108),Z6999,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3341,(R Z7699 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z512,Z4939,Z512,Z512⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6364,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u108 Z2472 108),Z7251,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3672⟩,⟨⟨Z883,Z5363,Z883,Z883⟩,⟨Z1819,(R Z6672 u64 64),Z1819,Z1819⟩,⟨(R Z2652 u60 60),(R (R (R Z7430 u24 24) u55 55) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4031,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z5436,Z936,Z936⟩,⟨Z1854,(R Z6749 u80 80),Z1854,Z1854⟩,⟨Z2754,(R Z7455 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z183,Z4451,Z183,Z183⟩,⟨Z1142,Z5675,Z1142,Z1142⟩,⟨(R u56 Z2044 56),Z6858,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3089 124),(R Z7560 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z383,Z4801,Z383,Z383⟩,⟨Z1370,Z6120,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7084 u92 92),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3454,Z7743,Z3454,Z3454⟩⟩,⟨⟨Z568,Z4986,Z568,Z568⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z6452 u24 24) u92 92),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7305 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4083,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,Z5462,Z993,Z993⟩,⟨(R u109 Z1906 109),(R (R Z6781 u24 24) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R Z7482 u64 64) u80 80),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u14 Z249 14),Z4534,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R u87 Z1196 87) u95 95),Z5733,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R u109 Z2116 109),Z6909,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3202,(R (R Z7635 u24 24) u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z434 65),Z4839,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,(R Z6220 u55 55),Z1421,Z1421⟩,⟨(R u109 Z2325 109),(R (R Z7191 u80 80) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3527,Z7789,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z682 14),Z5022,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨Z1712,(R Z6524 u92 92),Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z7369 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4277,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,Z5596,Z1031,Z1031⟩,⟨Z1961,Z6800,Z1961,Z1961⟩,⟨(R Z2968 u60 60),(R Z7504 u24 24),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z296,Z4603,Z296,Z296⟩,⟨(R u29 Z1255 29),Z5845,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,(R Z6960 u92 92),Z2182,Z2182⟩,⟨Z3317,(R (R Z7666 u24 24) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z488,Z4866,Z488,Z488⟩,⟨(R u93 Z1486 93),(R Z6312 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z7229 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3618,(R Z7848 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u14 Z793 14),Z5341,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1762,Z6596,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R Z7414 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3873⟩⟩,⟨⟨⟨Z159,Z4349,Z159,Z159⟩,⟨Z1095,Z5636,Z1095,Z1095⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R Z6829 u92 92),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R u63 Z3011 63),Z7525,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z355,Z4736,Z355,Z355⟩,⟨Z1332,Z6024,Z1332,Z1332⟩,⟨Z2231,Z7014,Z2231,Z2231⟩,⟨Z3359,(R Z7706 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z537 u15 15),Z4943,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6384,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2490 49),Z7266,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3682⟩,⟨⟨Z906,Z5373,Z906,Z906⟩,⟨Z1825,(R Z6692 u55 55),Z1825,Z1825⟩,⟨(R u124 Z2669 124),(R (R Z7434 u80 80) u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,Z5383,Z923,Z923⟩,⟨Z1837,(R Z6712 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R (R (R Z7440 u55 55) u80 80) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z165,Z4364,Z165,Z165⟩,⟨(R Z1118 u24 24),Z5654,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z2031 39),(R (R Z6835 u55 55) u92 92),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3029 124),Z7536,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z364,Z4742,Z364,Z364⟩,⟨Z1351,Z6052,Z1351,Z1351⟩,⟨(R u108 Z2272 108),Z7039,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3395,(R (R Z7719 u55 55) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z545 79),Z4955,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1533 93),(R Z6404 u24 24),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z7286 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩⟩,⟨⟨⟨Z35,Z4058,Z35,Z35⟩,⟨(R u87 Z967 87),Z5444,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u108 Z1859 108),Z6756,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2778,(R Z7463 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z188,Z4488,Z188,Z188⟩,⟨Z1147,Z5700,Z1147,Z1147⟩,⟨(R u56 Z2050 56),Z6876,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7579 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z392,Z4808,Z392,Z392⟩,⟨Z1386,Z6152,Z1386,Z1386⟩,⟨(R u45 Z2306 45),(R Z7091 u55 55),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3489,(R Z7758 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z577,Z4997,Z577,Z577⟩,⟨(R (R Z1656 u80 80) u95 95),(R Z6476 u24 24),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u49 Z2524 49),Z7310,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,Z5479,Z1004,Z1004⟩,⟨Z1937,(R Z6787 u80 80),Z1937,Z1937⟩,⟨(R u113 Z2927 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4556,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u87 Z1229 87),Z5754,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2146,(R (R Z6934 u24 24) u80 80),Z2146,Z2146⟩,⟨Z3209,(R Z7643 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z452 65),Z4847,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1435 u60 60),(R Z6248 u24 24),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2332 45),(R Z7197 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3575,(R Z7808 u55 55),Z3575,Z3575⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5037,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1736,Z6548,Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4296,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1039 u92 92),Z5603,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1968,Z6813,Z1968,Z1968⟩,⟨Z2982,(R (R Z7511 u24 24) u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u39 Z307 39),Z4655,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u93 Z1293 93),Z5976,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6977 u24 24),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3327,(R (R Z7681 u24 24) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z505,Z4883,Z505,Z505⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R Z6336 u55 55) u80 80),(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z7238 u92 92),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5352,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,Z6620,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,Z5401,Z927,Z927⟩,⟨(R u108 Z1846 108),(R Z6720 u92 92),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2736 56),(R Z7444 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z174,Z4426,Z174,Z174⟩,⟨Z1128,Z5661,Z1128,Z1128⟩,⟨(R u39 Z2035 39),(R Z6844 u55 55),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3051 u127 127),(R Z7542 u55 55),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4749,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1356 u92 92),Z6072,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u108 Z2279 108),(R (R Z7070 u24 24) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3424,(R (R Z7726 u64 64) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z555 79),Z4961,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6420,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),(R (R Z7295 u24 24) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,Z5449,Z972,Z972⟩,⟨Z1863,(R Z6764 u80 80),Z1863,Z1863⟩,⟨(R Z2782 u120 120),(R (R Z7467 u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z192,Z4516,Z192,Z192⟩,⟨(R u87 Z1180 87),Z5712,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6889 u24 24),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7597,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z4828,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1409 u92 92) u95 95),Z6184,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u109 Z2315 109),Z7147,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3498,Z7771,Z3498,Z3498⟩⟩,⟨⟨(R Z588 u44 44),Z5005,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6492 u24 24) u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z7318,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3773⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,⟨Z1018,Z5497,Z1018,Z1018⟩,⟨Z1947,(R Z6791 u80 80),Z1947,Z1947⟩,⟨Z2942,Z7493,Z2942,Z2942⟩⟩,⟨⟨Z283,Z4567,Z283,Z283⟩,⟨(R u87 Z1235 87),Z5781,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2159 u44 44),(R Z6941 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7652 u24 24),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z470 14),Z4853,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u29 Z1468 29),(R Z6280 u55 55),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7203 u24 24),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3587,(R (R Z7814 u55 55) u64 64),Z3587,Z3587⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),Z5049,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,⟨Z1751,Z6564,Z1751,Z1751⟩,⟨(R u49 Z2577 49),(R Z7405 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4322,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1051 29),Z5615,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1972,(R Z6819 u24 24),Z1972,Z1972⟩,⟨(R u124 Z2987 124),(R Z7516 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4668,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1309,Z5992,Z1309,Z1309⟩,⟨(R u108 Z2217 108),(R (R Z6981 u24 24) u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3335,(R Z7689 u92 92),Z3335,Z3335⟩⟩,⟨⟨Z509,Z4892,Z509,Z509⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6352,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z7244 u55 55) u92 92),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5357,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R Z6660 u55 55),Z1815,Z1815⟩,⟨Z2628,(R (R Z7426 u24 24) u80 80),Z2628,Z2628⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,Z5432,Z932,Z932⟩,⟨Z1851,(R Z6736 u24 24),Z1851,Z1851⟩,⟨(R u56 Z2748 56),(R Z7451 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z179,Z4442,Z179,Z179⟩,⟨Z1137,Z5667,Z1137,Z1137⟩,⟨(R u39 Z2039 39),(R Z6852 u55 55),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3083 124),(R Z7553 u55 55),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z379 u24 24),Z4794,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1360,Z6092,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z7081 u64 64) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3434,Z7738,Z3434,Z3434⟩⟩,⟨⟨Z565,Z4981,Z565,Z565⟩,⟨(R (R Z1628 u24 24) u64 64),Z6440,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7299 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z5457,Z989,Z989⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6773,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2786 u120 120),(R Z7477 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4528,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1190 87),Z5720,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z2084 45),(R Z6906 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3183 u61 61),(R Z7622 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z405 u80 80),Z4833,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1416,Z6204,Z1416,Z1416⟩,⟨(R u109 Z2320 109),(R Z7188 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3506,(R Z7783 u55 55),Z3506,Z3506⟩⟩,⟨⟨(R u108 Z600 108),Z5014,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6512 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z7354,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4270,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,Z5589,Z1025,Z1025⟩,⟨Z1954,(R Z6795 u92 92),Z1954,Z1954⟩,⟨Z2956,(R (R Z7501 u24 24) u92 92),Z2956,Z2956⟩⟩,⟨⟨Z292,Z4584,Z292,Z292⟩,⟨Z1244,Z5802,Z1244,Z1244⟩,⟨(R u108 Z2176 108),(R Z6947 u24 24),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3306,(R Z7662 u24 24),Z3306,Z3306⟩⟩,⟨⟨(R u14 Z476 14),Z4861,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1477 29),(R Z6300 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z7212,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3613,(R Z7844 u55 55),Z3613,Z3613⟩⟩,⟨⟨(R u14 Z790 14),Z5322,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨Z1759,Z6584,Z1759,Z1759⟩,⟨(R u49 Z2590 49),(R (R Z7410 u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4332,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5623,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R (R Z6825 u24 24) u55 55),Z1976,Z1976⟩,⟨Z2991,(R (R Z7521 u64 64) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4703,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1327,Z6012,Z1327,Z1327⟩,⟨(R u108 Z2223 108),(R Z7000 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3351,(R Z7702 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z522,Z4940,Z522,Z522⟩,⟨(R u29 Z1507 29),Z6368,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 Z2473 108),Z7257,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3675⟩,⟨⟨Z894,Z5366,Z894,Z894⟩,⟨Z1821,(R Z6676 u55 55),Z1821,Z1821⟩,⟨(R u124 Z2662 124),(R (R Z7431 u24 24) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z957 u23 23),Z5437,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u108 Z1855 108),Z6750,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2768,(R Z7458 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z184,Z4452,Z184,Z184⟩,⟨Z1143,Z5678,Z1143,Z1143⟩,⟨Z2045,(R Z6862 u64 64),Z2045,Z2045⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7563 u55 55) u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z385,Z4802,Z385,Z385⟩,⟨Z1380,Z6132,Z1380,Z1380⟩,⟨(R u124 (R u108 Z2288 108) 124),Z7085,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3455,Z7745,Z3455,Z3455⟩⟩,⟨⟨Z570,Z4989,Z570,Z570⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z6456 u24 24),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,Z5464,Z997,Z997⟩,⟨(R Z1920 u103 103),(R (R Z6782 u80 80) u92 92),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R Z7484 u55 55) u80 80),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z4535,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R u87 Z1198 87) u95 95),Z5736,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u109 Z2128 109),Z6911,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3205,(R (R Z7637 u24 24) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z440 65),Z4840,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,Z6224,Z1424,Z1424⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7192 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3528,(R (R Z7793 u55 55) u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z5023,(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨Z1723,(R Z6528 u92 92),Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z7371,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4280,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1034,Z5598,Z1034,Z1034⟩,⟨Z1962,(R Z6805 u64 64),Z1962,Z1962⟩,⟨(R Z2970 u60 60),(R Z7506 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4604,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),Z5855,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,Z6965,Z2187,Z2187⟩,⟨Z3318,(R (R Z7674 u24 24) u55 55),Z3318,Z3318⟩⟩,⟨⟨Z489,Z4869,Z489,Z489⟩,⟨(R u93 Z1488 93),(R Z6316 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R Z7230 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3619⟩,⟨⟨Z794,Z5342,Z794,Z794⟩,⟨Z1763,(R Z6600 u64 64),Z1763,Z1763⟩,⟨(R u113 Z2604 113),(R Z7415 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3874⟩⟩,⟨⟨⟨Z160,Z4350,Z160,Z160⟩,⟨Z1101,Z5638,Z1101,Z1101⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6830 u92 92),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u63 Z3012 63),Z7531,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z357,Z4738,Z357,Z357⟩,⟨Z1333,(R Z6028 u64 64),Z1333,Z1333⟩,⟨Z2233,(R Z7015 u64 64),Z2233,Z2233⟩,⟨Z3375,(R Z7707 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z539 79),Z4947,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1527 93),(R Z6388 u55 55),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z7269,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3684⟩,⟨⟨Z907,Z5375,Z907,Z907⟩,⟨Z1828,(R Z6696 u55 55),Z1828,Z1828⟩,⟨(R u124 Z2674 124),(R (R Z7435 u80 80) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31341 ok31341)
