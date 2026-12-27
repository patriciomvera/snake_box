import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33066 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227973) (lf 127553281785876) (lf 155653)) (node (lf 972878684850651272) (lf 7822131135164449013776) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056347) (lf 7822239236948668891180) (lf 2056347) (lf 2056347)) (node (lf 23623114844) (lf 1130534357884059662) (lf 23623114844) (lf 23623114844))) (node (node (lf 84122371432583) (lf 3178869) (lf 134152767569976) (lf 84122371432583)) (node (lf 2617548809) (lf 94568200896536) (lf 2617548809) (lf 2617548809)) (node (lf 55531042086981) (lf 963865984212058158) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 16510050422) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783705509597364358) (lf 810734798842003486) (lf 1098969576328527910) (lf 783705509597364358)) (node (lf 1071961176664260774) (lf 7084324429206577840156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939107644646129676) (lf 12214829110) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177961) (lf 891820488761327684) (lf 16175177961) (lf 16175177961))) (node (node (lf 47830433718291) (lf 105559559266368) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633258007) (lf 94568603549726) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571222) (lf 1130480481410842632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 1153011673687425032) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3457359) (lf 6125057705276382412822) (lf 1335435)) (node (lf 990878240020267148) (lf 95667175669776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 963864884029259820) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1130531059751780372) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3539325) (lf 127557845188696) (lf 11476770955)) (node (lf 7046832137) (lf 810731504132325400) (lf 7046832137) (lf 7046832137)) (node (lf 5839052807) (lf 7822284277342989189172) (lf 5839052807) (lf 5839052807)) (node (lf 62129722466349) (lf 1071946881670430756) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731940489) (lf 783720897659125804) (lf 1062958370958917680) (lf 9731940489)) (node (lf 3288702993) (lf 7084360458003596869660) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 1080969471202164800) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300533) (lf 1071965573368102982) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 100615985504407) (lf 1335372) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 7084369466302363254814) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565912) (lf 891797947497889800) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3391763) (lf 7969876220142187741192) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 101166076067876) (lf 13221568645)) (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 11543740460) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 1130512368188047382) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321394720907) (lf 107212048171024) (lf 17181818990) (lf 86321394720907)) (node (lf 59926403964941) (lf 954846689524023320) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745221) (lf 116560312827956) (lf 57730333745221) (lf 57730333745221)) (node (lf 925807) (lf 1071947981182058534) (lf 925807) (lf 925807))) (node (node (lf 15944596496389) (lf 94566322036780) (lf 7969885260326791331908) (lf 15944596496389)) (node (lf 12282388627) (lf 864776895462899740) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 116554675683404) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 1130534363923857512) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 1597536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 954849988058906654) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 10403020812) (lf 1827037) (lf 1827037)) (node (lf 3473695) (lf 127552744914956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 17181229094) (lf 4765048839)) (node (lf 1026915284114751620) (lf 7895909108658213191704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140750441922748) (lf 7896071250339426730030) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 12349300792) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154255887) (lf 10201096216) (lf 140748494602276) (lf 3154255887)) (node (lf 1433647) (lf 1080947481775046680) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 109963377180726) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974385) (lf 129752774836272) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 107214464090164) (lf 1153056757825585222) (lf 117108525703317)) (node (lf 103916265447589) (lf 8855392004271011168284) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 963886876812034132) (lf 65426915254343) (lf 65426915254343)) (node (lf 210014640652350) (lf 9002686722688942260232) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10330573028832560971784) (lf 684626316519211024) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516123) (lf 783720898263105580) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 10403037198) (lf 6510321749) (lf 6510321749)) (node (lf 3424565) (lf 127552879132686) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 17181081620) (lf 548883)) (node (lf 221203) (lf 6641602564839673528336) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 819749698503360556) (lf 4362575917) (lf 4362575917)) (node (lf 876611) (lf 10403086356) (lf 876611) (lf 876611))) (node (node (lf 110511187370117) (lf 3252619) (lf 118760409858116) (lf 110511187370117)) (node (lf 7046832167) (lf 7084333434206809341976) (lf 7046832167) (lf 7046832167)) (node (lf 97926681115941660810297348) (lf 1080959575597514798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542600) (lf 2097403) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 107212987531294) (lf 1153022670817132582) (lf 1187857)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 183625824419910) (lf 963875879145537600) (lf 183625824419910) (lf 183625824419910)) (node (lf 1990771) (lf 1044942876092203076) (lf 1990771) (lf 1990771))) (node (node (lf 47832447000599) (lf 109964249628744) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 7379481342685233922078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 8560036922513145774088) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 9002749780780306956310) (lf 7158066364012550996100)) (node (lf 1302559) (lf 810727102864588816) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 94566322110508) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 140754333892628) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 17181638744) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 819738701508034584) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789314) (lf 105565196386356) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 110016824881924623630630956) (lf 137999849750566) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5570207763) (lf 900827139401121836) (lf 1108004263508508720) (lf 5570207763)) (node (lf 4362477585) (lf 810733701276532764) (lf 4362477585) (lf 4362477585)) (node (lf 14430134419) (lf 1080969472007602240) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 1130538759688732742) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782161559) (lf 8322121795) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 819742001921966110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441666201) (lf 1044920334828765192) (lf 119311441666201) (lf 119311441666201)) (node (lf 3277079) (lf 8560181037701221892104) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 129753378816036) (lf 11074183301)) (node (lf 1351843) (lf 116557896908816) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 98967723868206) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1130533258909286422) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 107212048400400) (lf 747687701318516772) (lf 95117487743109)) (node (lf 59926403915789) (lf 83571205832728) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 12080382004) (lf 13490512069) (lf 13490512069)) (node (lf 7449960495) (lf 1130538757541249062) (lf 7449960495) (lf 7449960495))) (node (node (lf 29139004465157) (lf 819750793317302307) (lf 9076770969544670511172) (lf 29139004465157)) (node (lf 31339638579221) (lf 8855301932278463594524) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510599237781) (lf 117654187327564) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805928259766) (lf 1071986464089030764) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48929945346069) (lf 131954482577520) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 86869740716062) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 85221546786828) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 7305649320498383061004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 14496235568) (lf 13355786375)) (node (lf 3691372583) (lf 6420178589958019465240) (lf 3691372583) (lf 3691372583)) (node (lf 565315) (lf 864786794288775214) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 13288128539) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080497671) (lf 783712100156727324) (lf 8707755005684329529380) (lf 2080497671)) (node (lf 61026184060943) (lf 6715326497336932417564) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906121) (lf 12214435894) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722695729) (lf 138005084799024) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339626117) (lf 107214464319540) (lf 1153055659521900632) (lf 99516339626117)) (node (lf 103915996881045) (lf 8855401011470265925660) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 1080980467123880020) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248944320) (lf 101164197019656) (lf 17248944320) (lf 17248944320))) (node (node (lf 101715094462601) (lf 6641530507245635469328) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 1130494775464869902) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 17181032462) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 91269531746326) (lf 1204357)) (node (lf 1269899) (lf 7822194185559232315408) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 864785692898099244) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 85222083657748) (lf 1990885) (lf 1990885))) (node (node (lf 900799099506311300) (lf 3187075) (lf 135253084520516) (lf 900799099506311300)) (node (lf 3825606693) (lf 783709904489005080) (lf 3825606693) (lf 3825606693)) (node (lf 1026937276696404162) (lf 1080959576402952238) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040960235) (lf 828752501791981604) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 1080971123556745246) (lf 1153049059096592422) (lf 26939175837705)) (node (lf 62125695688749) (lf 7084333436405832597532) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174882961) (lf 7896161332227578953792) (lf 16174882961) (lf 16174882961)) (node (lf 16577896691) (lf 1130538759554515012) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 13423370312) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 8855220868584682405918) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 747682759421771784) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 891787497708060680) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 140747555078166) (lf 1409392645)) (node (lf 10551816850382935736334) (lf 7084369458605781860368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 954857687324721196) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 738675561106538518) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217674763) (lf 131954482479139) (lf 135255500439656) (lf 42334217674763)) (node (lf 15772000427) (lf 864774696439644184) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 954862082686812212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957302051044) (lf 1130511269750145062) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12013707411) (lf 107213927055404) (lf 140753461166128) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 7084369465202851627036) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 64327135158293) (lf 7896161336625625464904) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706416484532) (lf 1130533263338471512) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 100615985488007) (lf 14227767363) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 864777996316704798) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311374647448) (lf 1071941932593037320) (lf 119311374647448) (lf 119311374647448)) (node (lf 3391773) (lf 9003056017858387312648) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3318163) (lf 17181212708) (lf 1105927)) (node (lf 1351717) (lf 79173159485456) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 7822239238048180518958) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9003074085041038983332) (lf 11006148635) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 702640716170477700) (lf 878297595049787416) (lf 9002758795676143108132) (lf 702640716170477700)) (node (lf 103915460010125) (lf 954846692208443416) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 12080611380) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090799) (lf 107762541953072) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657363) (lf 11677319203) (lf 1153052359644790852) (lf 86321931657363)) (node (lf 64324987297813) (lf 900805695703154716) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 131948912312396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056435) (lf 1130538762775740532) (lf 2056435) (lf 2056435))) (node (node (lf 31337759285257) (lf 1597564) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 963857189998084126) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 1130512367516958732) (lf 1826971) (lf 1826971)) (node (lf 3457325) (lf 9076770938758344933388) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 16375513136) (lf 11208417415)) (node (lf 127005338427527) (lf 711652312329994264) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 95663954690094) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 14496784472) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 10940022812) (lf 9003056033251550101540) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 7822131141761518780444) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772246155) (lf 116560447045686) (lf 15772246155) (lf 15772246155)) (node (lf 1657386792527921200) (lf 1130511270958104632) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 6641530511650192507012) (lf 107214598307894) (lf 1153052362329145452) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 131951865233436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788950) (lf 131955757547606) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3187075) (lf 127552476479496) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 8855139796094808195088) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564843) (lf 7822230229749414133804) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 882790748645785614) (lf 6241755165) (lf 6241755165)) (node (lf 3375425) (lf 828740400520232974) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 127553416003606) (lf 1204359)) (node (lf 10478164998020038606868) (lf 6715398548333900709904) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 7896107278036934131756) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1130512368053829652) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3416479) (lf 129755660517446) (lf 1006739467)) (node (lf 7046897701) (lf 810731500911099928) (lf 7046897701) (lf 7046897701)) (node (lf 1026937276495052932) (lf 7822239241346715402292) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930667) (lf 972867689868099620) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225005488064806920) (lf 89620801880094) (lf 891820483057057840) (lf 1225005488064806920)) (node (lf 35737416622097) (lf 783712103512260636) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 963875879816708160) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1130522267014070342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 10939531340) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 810734799445983262) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 828747552714588168) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408145) (lf 1098953083654111240) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 9076770944255903072278) (lf 4630814725)) (node (lf 999886538786652302) (lf 864770298393133072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516143) (lf 1080958476085887020) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 137998776008726) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888517) (lf 774698305241579536) (lf 135255768875116) (lf 24740957888517)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 12080218164) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307833233580) (lf 1130522264866586662) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 15944596496403) (lf 11543085091) (lf 1153029269094957112) (lf 15944596496403)) (node (lf 92487031301390908245950482) (lf 7896026204447548293148) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 13422559304) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 140754334449752) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 900806791993557022) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 1130538755527983112) (lf 761939) (lf 761939)) (node (lf 3522845) (lf 78074720927756) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 127554489745446) (lf 1543626759)) (node (lf 125906229502117) (lf 6420169582758764707864) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 819750798014988334) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 16845684774) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907479523460) (lf 83567984533528) (lf 972867685371478052) (lf 774704907479523460)) (node (lf 1062952877763674276) (lf 963853891463200792) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012101) (lf 864791190456238134) (lf 15638012101) (lf 15638012101)) (node (lf 1080995317913796782) (lf 118757658394672) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525670547) (lf 107214061666350) (lf 1153040265150922822) (lf 117108525670547)) (node (lf 93091568025198314593222676) (lf 10469605404) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 131949717749836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088509751603462204) (lf 639585917098639368) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10330428896601853558792) (lf 6715299469142098378768) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516157) (lf 10604216350) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1130533258238197772) (lf 2056395) (lf 2056395)) (node (lf 3178801) (lf 91268994875406) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3375473) (lf 108863999754296) (lf 1122313)) (node (lf 1035927981061849222) (lf 774702703892070424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 7896161322331974303790) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 15838961772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 1153055656032239652) (lf 96217938911371)) (node (lf 105015105872015) (lf 711654511353249820) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 963870384137617462) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363561) (lf 1071957876786708536) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822230220957683957892) (lf 12214362166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 6715389548831227346974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 131949717749856) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 738665108900970504) (lf 3293443) (lf 3293443))) (node (node (lf 972861642219094152) (lf 6641539514444890226704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 14967029918) (lf 1044920335231418382) (lf 14967029918) (lf 14967029918)) (node (lf 3522881) (lf 9932505108) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 130851816718356) (lf 286725)) (node (lf 1269787) (lf 86871082516496) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 7896026213243641315372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 23623114840) (lf 1107970730014720014) (lf 23623114840) (lf 23623114840))) (node (node (lf 110510650499207) (lf 3195253) (lf 135252279214136) (lf 110510650499207)) (node (lf 7046750245) (lf 774702707113295896) (lf 7046750245) (lf 7046750245)) (node (lf 46734412128261) (lf 8855401021365870575662) (lf 46734412128261) (lf 46734412128261)) (node (lf 1080992019110461640) (lf 16846340214) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206245908618) (lf 819744752982736926) (lf 1107976775717486630) (lf 783713206245908618)) (node (lf 1071952929991475342) (lf 774704902915325980) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449698375) (lf 7822320312737077985344) (lf 7449698375) (lf 7449698375)) (node (lf 17248952557) (lf 1130512371275055172) (lf 17248952557) (lf 17248952557))) (node (node (lf 17044108140551) (lf 12886237248) (lf 17044108140551) (lf 17044108140551)) (node (lf 65424633159703) (lf 774706005648179230) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 1130481580922486792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 747672308155727880) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3539279) (lf 738672805482364950) (lf 1597579)) (node (lf 990895282651873428) (lf 783705508321542160) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 94564443062316) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 1130533258775068692) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3359103) (lf 130856380121176) (lf 13624254603)) (node (lf 7046897673) (lf 7084369463003828371480) (lf 7046897673) (lf 7046897673)) (node (lf 98531217821732469624815622) (lf 7896071253637961613364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792429645) (lf 1130534359360454692) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 79724123619464) (lf 878297596391964716) (lf 140750776483888) (lf 79724123619464)) (node (lf 7583703085) (lf 7379508363183486566428) (lf 7583703085) (lf 7583703085)) (node (lf 16309199059) (lf 12885688384) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171548823) (lf 622659) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 819741998700740638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691760790363645214744) (lf 1130512367248523272) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178773) (lf 8560172030501967134728) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 108862657576996) (lf 10000375941)) (node (lf 319523) (lf 954842291477512208) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 6715425586424339398702) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 1130522263792844822) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 13087408144) (lf 135256305746036) (lf 95117487743115)) (node (lf 26941055082509) (lf 963853888912982040) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 963869282746941492) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584210991) (lf 1130534359494672422) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004497941) (lf 107213927448620) (lf 8560181070686570725444) (lf 29139004497941)) (node (lf 16308953267) (lf 7822284264148849655836) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 1080980466318344268) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13798700558169410289718) (lf 1130537662458789992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1253401) (lf 8322285635) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 963857187447865374) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 738675560435449868) (lf 1810643) (lf 1810643)) (node (lf 3490079) (lf 130851279847436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 12348489776) (lf 9597689991)) (node (lf 1026919682161262724) (lf 702645111196188696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140750441922744) (lf 864786792409727022) (lf 140750441922744) (lf 140750441922744)) (node (lf 6912794663) (lf 13153894427) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 13087473688) (lf 8560118002699601379364) (lf 25840603750411)) (node (lf 26941189349391) (lf 10201563160) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638143177) (lf 963870381587398710) (lf 15638143177) (lf 15638143177)) (node (lf 62129856946281) (lf 138004547862576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 12080930868) (lf 9003056061838852423768) (lf 99516071190661)) (node (lf 101716973625493) (lf 116558702215196) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 14227865684) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105584) (lf 90169080578056) (lf 2105584) (lf 2105584))) (node (node (lf 84122774184073) (lf 5829873768000938803216) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 7822203208151649861676) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321741) (lf 16845488142) (lf 6510321741) (lf 6510321741)) (node (lf 3506485) (lf 129751902421006) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 140747420860436) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 6715389541134645952528) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 864785691555921964) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 16845537300) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3277175) (lf 127556503011396) (lf 110511187435657)) (node (lf 3825524745) (lf 783709903146827800) (lf 3825524745) (lf 3825524745)) (node (lf 97926681115943859833552900) (lf 11677728814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957033582792) (lf 747687708499165220) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9346855575561) (lf 954849988058832926) (lf 8560181054193896308774) (lf 9346855575561)) (node (lf 3288719405) (lf 774704906136551452) (lf 3288719405) (lf 3288719405)) (node (lf 183623408467982) (lf 105559559340096) (lf 183623408467982) (lf 183623408467982)) (node (lf 7986913395) (lf 1130531062973005892) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327059) (lf 954873085252239432) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104703966975552176150) (lf 783713201681711134) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 10402988040) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 9002758780282980319240) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3342675) (lf 747680004737122326) (lf 1089541)) (node (lf 1288046537603203086) (lf 810727104206766096) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362592303) (lf 7896161321232462676012) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 10066550806) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3473791) (lf 129757942218856) (lf 1155085)) (node (lf 7181033515) (lf 8855256894083166552088) (lf 7181033515) (lf 7181033515)) (node (lf 963880284776317062) (lf 864790092823658548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 110016382146554406048989228) (lf 828753601303609382) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570224147) (lf 94563100622883) (lf 140751984590896) (lf 5570224147)) (node (lf 7583834161) (lf 8855247889082935050268) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 12885917760) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 140754334302278) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 13087244364) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307448473) (lf 1130531058946473992) (lf 119311307448473) (lf 119311307448473)) (node (lf 3326231) (lf 1153030365385375752) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 130852890460196) (lf 13221666949)) (node (lf 1368227) (lf 954842294161932304) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 810743598760230958) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 1071941933532561430) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 711652308504789016) (lf 6789149506826970382372) (lf 95118293082253)) (node (lf 90673421238059478307651596) (lf 7896161310237346398232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125765) (lf 98964368785460) (lf 119310502125765) (lf 119310502125765)) (node (lf 909415) (lf 140754334040102) (lf 909415) (lf 909415))) (node (node (lf 46731190509573) (lf 95662612439086) (lf 1153040265016705092) (lf 46731190509573)) (node (lf 64324987412517) (lf 105563585773596) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 1080981565829988428) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928128694) (lf 1130537662727225452) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31337759301641) (lf 1015843) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 116558836432926) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 137998104920076) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 8560027917512914272268) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 15570108464) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 6641539518842936737816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 900815588086579246) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 13288824902) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154370575) (lf 878297595318222876) (lf 8560262117887677497380) (lf 3154370575)) (node (lf 61026049777679) (lf 7084261378811794538524) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 100063880249398) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1657386792662171752) (lf 138005219033136) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117108525670533) (lf 100060658950198) (lf 1153056759033544792) (lf 117108525670533)) (node (lf 134702859460773) (lf 117658213859356) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 14228095060) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248944320) (lf 107761266884616) (lf 17248944320) (lf 17248944320))) (node (node (lf 119307280507017) (lf 6715317483540607893520) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548443) (lf 6715425585324827770924) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 85221681004558) (lf 8389369941) (lf 8389369941)) (node (lf 3506491) (lf 738668407435853838) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 10066722838) (lf 1335429)) (node (lf 1286173) (lf 774698307187736592) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 8855301941074556616748) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 137998641790996) (lf 1876163) (lf 1876163))) (node (node (lf 900803497552822404) (lf 3219847) (lf 17181474884) (lf 900803497552822404)) (node (lf 3288637449) (lf 8855220865286147522584) (lf 3288637449) (lf 3288637449)) (node (lf 954873085387358340) (lf 11677958190) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726059) (lf 882795697320525860) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035244958226898321416) (lf 10940039198) (lf 9076897053841562697766) (lf 10035244958226898321416)) (node (lf 4362477615) (lf 783712102170083356) (lf 4362477615) (lf 4362477615)) (node (lf 1966280) (lf 954868680561950784) (lf 1966280) (lf 1966280)) (node (lf 16443662515) (lf 140750642962500) (lf 16443662515) (lf 16443662515))) (node (node (lf 84022336846697872777953286) (lf 109964250021960) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 95668115193886) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 1130494775062216712) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 972852292208689160) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 7969885235038023893014) (lf 4630618117)) (node (lf 105014031999119) (lf 8855256889685120040976) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 963864884700430380) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 747682760361295894) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 1597475) (lf 17181769832) (lf 24740957921293)) (node (lf 11745452171) (lf 7822284261949826400280) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 963869282075770932) (lf 1646665) (lf 1646665)) (node (lf 1080994218402152620) (lf 891803996086911014) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013723795) (lf 954857684640227372) (lf 1108019656671526960) (lf 12013723795)) (node (lf 1466419) (lf 7379517370382741323804) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 116561655005256) (lf 64327403610181) (lf 64327403610181)) (node (lf 1103514964915290292) (lf 1130534362850115672) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532423) (lf 14228676692) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 8855301933377975222302) (lf 3825655861) (lf 3825655861)) (node (lf 977398781112287384) (lf 1130534357481406472) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3440925) (lf 1153049057083326472) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 11140464678) (lf 1006706695)) (node (lf 3557138469) (lf 131951059927056) (lf 3557138469) (lf 3557138469)) (node (lf 1441187619047669808) (lf 7896026214343152943150) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892455) (lf 11007123492) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 819738699561877528) (lf 1153012775078117412) (lf 774698310208405636)) (node (lf 130304812884133) (lf 963853889584152600) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 864791189114060854) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507192058031) (lf 138001863180336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190675) (lf 11678277678) (lf 1153055658179723332) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 954848888547278876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 786508) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056427) (lf 140754334679156) (lf 2056427) (lf 2056427))) (node (node (lf 48929945329673) (lf 5756068777307456864272) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717040857240) (lf 10603986974) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728715) (lf 1044920335097200652) (lf 1728715) (lf 1728715)) (node (lf 3506477) (lf 6051207674188580175886) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 16509747248) (lf 13355901063)) (node (lf 819750800901554310) (lf 6420241640352802766872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 1080959575597350958) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 16846094424) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365063) (lf 10469531676) (lf 1153049058962374692) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 7895918118056491204636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128656485138570) (lf 963870382258569270) (lf 128656485138570) (lf 128656485138570)) (node (lf 132507192107241) (lf 1130512370469748792) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822122132367603810436) (lf 1080963977066709046) (lf 1153055660998295662) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 1080949680798302236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1080981566635507798) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 130851011411976) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 85771570872336) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564827) (lf 7896017206044386557996) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 891797947900542990) (lf 8389369885) (lf 8389369885)) (node (lf 3408193) (lf 1044913185855242254) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 130851950936086) (lf 1335431)) (node (lf 10478164998020038606860) (lf 7084333429808762830864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 109962706092076) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 972862741596012564) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3441021) (lf 130855172161606) (lf 5033271307)) (node (lf 7046733833) (lf 810731502253277208) (lf 7046733833) (lf 7046733833)) (node (lf 1630279) (lf 819754094670823476) (lf 1630279) (lf 1630279)) (node (lf 68726792478797) (lf 1044925283906158628) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79724190736521) (lf 86869740642334) (lf 1044942872669356080) (lf 79724190736521)) (node (lf 62126769446959) (lf 95667980976156) (lf 62126769446959) (lf 62126769446959)) (node (lf 7718232147) (lf 8855401031261475225664) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 1044943975603830854) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 6443073603) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 810734800788160542) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 1130504670667014152) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457297) (lf 140746615554056) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3473751) (lf 9003056025554968707094) (lf 9463472261)) (node (lf 999903581552459926) (lf 7822284257551779889168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516127) (lf 11543511084) (lf 516127) (lf 516127)) (node (lf 6778560549) (lf 1130504671606538262) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932933) (lf 878301992559493136) (lf 17181802604) (lf 42333143932933)) (node (lf 26941055131685) (lf 864774699660869656) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745223) (lf 98964368621620) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957302001836) (lf 1044926383417786406) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 29138736029715) (lf 11544059948) (lf 1153030368606601272) (lf 29138736029715)) (node (lf 12282405043) (lf 819740900531290140) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 131954818023496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986896983) (lf 1062977065811017832) (lf 7986896983) (lf 7986896983))) (node (node (lf 7895918115861830975622) (lf 14362894422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 7822320294045380313118) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 140754333794312) (lf 761931) (lf 761931)) (node (lf 3359007) (lf 666609713886167052) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 129753513033766) (lf 2617368583)) (node (lf 125906229436549) (lf 6641530511643681980440) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304824) (lf 7379562416274619760686) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 393243) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 107212584878104) (lf 1044925280483147812) (lf 1171471)) (node (lf 1062944631225090188) (lf 10201333784) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13490495625) (lf 8855301946572114755638) (lf 13490495625) (lf 13490495625)) (node (lf 131957436268718) (lf 138003205521456) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117110136283283) (lf 98961147322420) (lf 1153049061244076102) (lf 117110136283283)) (node (lf 101716973740197) (lf 85770229088284) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 1015884) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25636552814) (lf 81372987424776) (lf 25636552814) (lf 25636552814))) (node (node (lf 10330573028832560988180) (lf 7084234350616960499728) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499739) (lf 6641611587432091074604) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1098963530625744908) (lf 1663131) (lf 1663131)) (node (lf 3326257) (lf 9529851918) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1677860873) (lf 3408241) (lf 118759604551736) (lf 1677860873)) (node (lf 8486322024707295297670) (lf 7895981166252251250712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 954858784957300782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 15973179502) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 774706001822973982) (lf 828753594659766310) (lf 96217938911367)) (node (lf 131404458746023) (lf 6420241642551826022428) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601153092) (lf 12214599734) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194345) (lf 1130537659237564472) (lf 16175194345) (lf 16175194345))) (node (node (lf 7822230220957885309060) (lf 13087719478) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 7084324430306089467934) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1015904) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 6789140484234552836104) (lf 3318163) (lf 3318163))) (node (node (lf 972878684850667668) (lf 6715326490739862650896) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056371) (lf 810742499248603180) (lf 2056371) (lf 2056371)) (node (lf 193520556802136) (lf 1130531059349127182) (lf 193520556802136) (lf 193520556802136)) (node (lf 3547567) (lf 101165002326036) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3293509) (lf 134150351650836) (lf 548871)) (node (lf 237595) (lf 711647914283483152) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 819749696624312364) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 1130538755930636302) (lf 827459) (lf 827459))) (node (node (lf 110511187370119) (lf 3309941) (lf 17181376568) (lf 110511187370119)) (node (lf 3825606695) (lf 6641611576436974796824) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115943860034904130) (lf 117659421818926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 131957033582820) (lf 2097179) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 783713206245908614) (lf 878301993499017246) (lf 140748628820006) (lf 783713206245908614)) (node (lf 1071961176664260750) (lf 7822194192156302082076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449698319) (lf 109964048269376) (lf 7449698319) (lf 7449698319)) (node (lf 17248952553) (lf 972885282054144068) (lf 17248952553) (lf 17248952553))) (node (node (lf 30238650343447) (lf 12885450816) (lf 30238650343447) (lf 30238650343447)) (node (lf 93694038668630720082395158) (lf 6641611579735509680158) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 698139315229851656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 7231871349203642138632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3162451) (lf 8560027923010472411158) (lf 1335443)) (node (lf 990895282651873420) (lf 6715425569931664982032) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 1080958476085723180) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 1098963531162615828) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3383707) (lf 134154915053656) (lf 11476787339)) (node (lf 10920940896786177097736) (lf 819738700165857304) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 118210990497927) (lf 864790090944610356) (lf 118210990497927) (lf 118210990497927)) (node (lf 59930162339885) (lf 1107975678689460260) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1204243) (lf 810742495423397932) (lf 1044953867785797680) (lf 1204243)) (node (lf 35737416605713) (lf 7822230220953321111580) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 105561438552128) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781798484) (lf 1130537660177088582) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 100615582834823) (lf 1597516) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 819742000042917918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 972862740790706184) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277077) (lf 1153029265873731592) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 118758262374436) (lf 11074117765)) (node (lf 352291) (lf 9664299024) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 7896017207143898185774) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 1044920335768289302) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 89619862355984) (lf 17181868148) (lf 95118293049483)) (node (lf 59926672416805) (lf 1080947480969445400) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 8855401024664405458996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 1098969578946330662) (lf 7584210991) (lf 7584210991))) (node (node (lf 46731190542357) (lf 810743593928343587) (lf 1153030369411907652) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 7896071240443822080028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530389) (lf 14227767372) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805189939383) (lf 1130538761970434152) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13745439023113) (lf 16107044899) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 86867861667870) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130493675819008012) (lf 1810635) (lf 1810635)) (node (lf 3522847) (lf 135249326424076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 13153894448) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 8855139800492854706200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441906360) (lf 8855301942174068244526) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 13154607172) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080497675) (lf 107212585271320) (lf 1153022670682914852) (lf 2080497675)) (node (lf 26941189316623) (lf 6346391615862070296604) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564270217) (lf 100062001201206) (lf 14564270217) (lf 14564270217)) (node (lf 62129856946225) (lf 130852286480432) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235077) (lf 12080144436) (lf 9076870059731589120088) (lf 117108257235077)) (node (lf 134702591025317) (lf 954848891231698972) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 116556554829908) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248944320) (lf 91268592222216) (lf 17248944320) (lf 17248944320))) (node (node (lf 101715094462613) (lf 6346382602065745772560) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 7895990184446622285868) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 1130493675953225742) (lf 8389402717) (lf 8389402717)) (node (lf 3424567) (lf 130851414065166) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 9002983966861419020308) (lf 1106053)) (node (lf 1302683) (lf 7084324422609508073488) (lf 1302683) (lf 1302683)) (node (lf 8389140541) (lf 7822284272944942678060) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 3342711) (lf 130855037943876) (lf 684626317392527492)) (node (lf 7046897703) (lf 7822203197156533583896) (lf 7046897703) (lf 7046897703)) (node (lf 117111478853765) (lf 95665833902126) (lf 117111478853765) (lf 117111478853765)) (node (lf 131957033566408) (lf 90170355744804) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 26939175854093) (lf 963877533244899358) (lf 8560262118987189125158) (lf 26939175854093)) (node (lf 35737416622125) (lf 6641611578635998052380) (lf 35737416622125) (lf 35737416622125)) (node (lf 183625824419854) (lf 12885524544) (lf 183625824419854) (lf 183625824419854)) (node (lf 7852679251) (lf 1130533261996294212) (lf 7852679251) (lf 7852679251))) (node (node (lf 47830836371475) (lf 963880284506996808) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407757334) (lf 7822203200455068467230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 16845438984) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 1153012773199069192) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 891795194289455126) (lf 1409359877)) (node (lf 1288063580369010710) (lf 98965710602256) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592287) (lf 954857685445673004) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 10403102742) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3506559) (lf 130857453863016) (lf 24740957888523)) (node (lf 11745468587) (lf 100065759117336) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 7896107282434980642868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057873069) (lf 1130504672680280102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82814444134824463330082835) (lf 94568939356204) (lf 140753058463792) (lf 82814444134824463330082835)) (node (lf 7583703057) (lf 98966515908636) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 1080973869248512072) (lf 48933972369477) (lf 48933972369477)) (node (lf 134706416615636) (lf 1044953871208480856) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 118208171532435) (lf 963886881576763476) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 864777994974527518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647496) (lf 1062934733338279944) (lf 119311374647496) (lf 119311374647496)) (node (lf 3424537) (lf 8560262102494514708488) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 134151425392676) (lf 13221798021)) (node (lf 1400995) (lf 117657408552976) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 7084369475098456277038) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 1130537656955863062) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 878296495538143256) (lf 7969741127546529169444) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 954846690329395224) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 131953475846196) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 101165472088112) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 95663954616366) (lf 1153049061109858372) (lf 46732801187861)) (node (lf 64324987412501) (lf 8855337961075482624028) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307415701) (lf 14362001484) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 140754334613612) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945346057) (lf 1335420) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 963857188119035934) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 828747552983023628) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 891789696731316236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 15838576688) (lf 11208351879)) (node (lf 100617059360903) (lf 711652310450946072) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 109962840309806) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 16845946950) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 107212853313564) (lf 9002983975657512042532) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 7379409283991684235292) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 630859) (lf 7896161326730020814902) (lf 630859) (lf 630859)) (node (lf 1657386792662171696) (lf 17181925424) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117110136348821) (lf 954863182198366262) (lf 1153051262549065832) (lf 117110136348821)) (node (lf 134702322458773) (lf 963856090486456348) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419557713788998) (lf 14362083414) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17248944320) (lf 108860778528776) (lf 17248944320) (lf 17248944320))) (node (node (lf 119309428007063) (lf 7084252365015470014480) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056381) (lf 7084360466799689891884) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 137998239137806) (lf 6241820701) (lf 6241820701)) (node (lf 3522875) (lf 747675606690611214) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 108861718052886) (lf 1597573)) (node (lf 10478020865789331144716) (lf 94567664025616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 105564659515436) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1130504671472320532) (lf 1876131) (lf 1876131))) (node (node (lf 900803498022609030) (lf 3375485) (lf 118760544075846) (lf 900803498022609030)) (node (lf 7046832165) (lf 95667712540696) (lf 7046832165) (lf 7046832165)) (node (lf 1026930679425286276) (lf 7084369478396991160372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 891802896575283236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224988445433233416) (lf 10603749406) (lf 1044936275599491120) (lf 1224988445433233416)) (node (lf 3288719377) (lf 7822203199355556839452) (lf 3288719377) (lf 3288719377)) (node (lf 1638544) (lf 8855392024062220468288) (lf 1638544) (lf 1638544)) (node (lf 16577880275) (lf 140754334285892) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 116553870311491) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 783713204902936606) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 85221278351368) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 1044909887320358920) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 8781623039076013375510) (lf 2483200005)) (node (lf 122606218043535) (lf 100065222246416) (lf 122606218043535) (lf 122606218043535)) (node (lf 516151) (lf 117659287601196) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 1130494776001740822) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 878285499884830736) (lf 130857722298476) (lf 42333143965709)) (node (lf 15772016811) (lf 7896071238244798824472) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 98962489573428) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994218402152620) (lf 1130512369261789222) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 94564442988588) (lf 140753863868464) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 819740899189112860) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 8855401035659521736776) (lf 48933972254741) (lf 48933972254741)) (node (lf 1103514964915290292) (lf 1130537661385048152) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782210711) (lf 116556554731587) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 105563719991326) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311374549144) (lf 1130537656016338952) (lf 119311374549144) (lf 119311374549144)) (node (lf 3473693) (lf 1153052355618258952) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 101166210285606) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 9664692240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187618913452080) (lf 819750796135940142) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7449944167) (lf 16845668388) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907479523466) (lf 864774695634100248) (lf 828752495148138532) (lf 774704907479523466)) (node (lf 130303739076749) (lf 8855401009271242670104) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 7822284278442500816950) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957436268774) (lf 108862053597232) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108257235091) (lf 13087653934) (lf 1153056757691367492) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 963856087936237596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 8322285644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585662906428) (lf 76974940848136) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 48932092846101) (lf 5829855753602429288464) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532897432) (lf 86869740879902) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056403) (lf 1130531059214909452) (lf 2056403) (lf 2056403)) (node (lf 3457327) (lf 675618012652552206) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 2097200) (lf 13356032135)) (node (lf 1035927981531652258) (lf 6715389545532692463640) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 11677564974) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 15570526312) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 13087506460) (lf 1153051257985663012) (lf 96216999387271)) (node (lf 96218744414351) (lf 711654509474201628) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 8855401025763917086774) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363565) (lf 1130522266074546232) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230220957885309074) (lf 12214255651) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 10469998620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 14362312790) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 135249057988616) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007049) (lf 702640715028725776) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056383) (lf 810742497369554988) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1130512367651176462) (lf 14832803997) (lf 14832803997)) (node (lf 3473729) (lf 140747018207246) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 135249997512726) (lf 1597575)) (node (lf 85837127663780156267462668) (lf 7379481334988652527632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 900814491796176940) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 1130522263658627092) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 3473789) (lf 135253218738246) (lf 5033287691)) (node (lf 3825606665) (lf 8855247886883911794712) (lf 3825606665) (lf 3825606665)) (node (lf 5839069255) (lf 100067638165556) (lf 5839069255) (lf 5839069255)) (node (lf 68727060930637) (lf 1062939682415673380) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956877) (lf 107212987924510) (lf 140750642249776) (lf 9731956877)) (node (lf 62125695688721) (lf 783712105391308828) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839151123) (lf 117660629778496) (lf 5839151123) (lf 5839151123)) (node (lf 68727329415253) (lf 1130531063107223622) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118207768879251) (lf 13087014988) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 98966650126366) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287234073) (lf 882790748243132424) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490065) (lf 1153022668803866632) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 91270471270436) (lf 10000343173)) (node (lf 999903581552459918) (lf 105562780467216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 94566322274348) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 1130511268676403222) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 79169938022416) (lf 134156391448686) (lf 42334217805837)) (node (lf 26941055131661) (lf 7822320290746845429784) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964745) (lf 7896161325630509187124) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1130531060959739942) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 11543273516) (lf 1153049060304551992) (lf 29139004465171)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 1080973870054113352) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896951) (lf 1130533264412213352) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026205551489900690) (lf 786467) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543157) (lf 109961766567966) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 698136016963354636) (lf 761883) (lf 761883)) (node (lf 3408159) (lf 9395634188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 130853024677926) (lf 4764852231)) (node (lf 810742502000967812) (lf 7084252369413516525592) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151800) (lf 864786791067549742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 1269808) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603766799) (lf 10200834072) (lf 1062939679261065252) (lf 25840603766799)) (node (lf 1062952877763674252) (lf 83571205996568) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906181) (lf 105565330604086) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957436235950) (lf 127553751547952) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657349) (lf 98962489376803) (lf 1153052359779008582) (lf 86321931657349)) (node (lf 99517816152213) (lf 7896161312436369653788) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 8855401042256591503444) (lf 1761367) (lf 1761367)) (node (lf 25636552766) (lf 6789068426640514777096) (lf 25636552766) (lf 25636552766))) (node (node (lf 84628054252196339615170568) (lf 684626313297985552) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516147) (lf 6715398563727063498796) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 140747891376140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326259) (lf 101164599672846) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4899151881) (lf 3457393) (lf 127555697705016) (lf 4899151881)) (node (lf 3288653861) (lf 774702705234247704) (lf 3288653861) (lf 3288653861)) (node (lf 55530505183301) (lf 116559910174766) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584161865) (lf 16846274670) (lf 7584161865) (lf 7584161865))) (node (node (lf 6420178585566483398790) (lf 878296495940796446) (lf 972868784883105830) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 6641602571436743295004) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052438445024641036) (lf 131953610063926) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17248952559) (lf 1130538758749208632) (lf 17248952559) (lf 17248952559))) (node (node (lf 1237015) (lf 100063880175670) (lf 1237015) (lf 1237015)) (node (lf 65424767508531) (lf 774706002426953758) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571270) (lf 16107143280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 7969732104954111623176) (lf 3326211) (lf 3326211))) (node (node (lf 7969822186296669536392) (lf 7084261372214724771856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1400987) (lf 7084369473998944649260) (lf 1400987) (lf 1400987)) (node (lf 193520556802136) (lf 1130533258372415502) (lf 193520556802136) (lf 193520556802136)) (node (lf 3178821) (lf 107762072190996) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286739) (lf 3342661) (lf 135249863294996) (lf 286739)) (node (lf 253979) (lf 6420241635954756255760) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 100067101294636) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 9932333076) (lf 942183) (lf 942183))) (node (node (lf 84122371432581) (lf 3211639) (lf 108864805060676) (lf 84122371432581)) (node (lf 3288653833) (lf 6715398552731947221016) (lf 3288653833) (lf 3288653833)) (node (lf 97926681079912863791333380) (lf 963865986091106350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 2097307) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 86866519416862) (lf 8560118003799113007142) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 7895981168451274506268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449665551) (lf 954868679756578880) (lf 7449665551) (lf 7449665551)) (node (lf 1153054011731837160) (lf 1130522266879852612) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 47830836387863) (lf 13087801408) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855654) (lf 6715398556030482104350) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1130484879457419272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 7969741112153366380552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3277139) (lf 8707601875600417259542) (lf 1597587)) (node (lf 8117414155484147122316) (lf 7084360451406527102992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 11543347244) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 1130537656821645332) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3408255) (lf 135254426697816) (lf 13624270987)) (node (lf 1400875) (lf 7896026202248525037592) (lf 1400875) (lf 1400875)) (node (lf 127008023044231) (lf 8855301945472603127860) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792233005) (lf 91269867372582) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 864785690951942188) (lf 1098997064119550000) (lf 1543675923)) (node (lf 62126769446957) (lf 7896017197248293535772) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 131954281152576) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 1107994370387132486) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118207768879239) (lf 8322121763) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 100066161770526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764505) (lf 1130522262853320712) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211543) (lf 7969885227341442498568) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 127554355527716) (lf 13221601413)) (node (lf 417827) (lf 79173159321616) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 810743596881182766) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 1130531059885998102) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 79173159247888) (lf 17181884534) (lf 86321394720901)) (node (lf 59926672416781) (lf 10201169944) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 117659824472116) (lf 57730333745161) (lf 57730333745161)) (node (lf 909419) (lf 1130537658029604902) (lf 909419) (lf 909419))) (node (node (lf 46732801155093) (lf 878300895061114926) (lf 8560262135479863541828) (lf 46732801155093)) (node (lf 1482805) (lf 864776896805077020) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 116556554731596) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805928259798) (lf 140754334580840) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301653) (lf 16107724912) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 10603823134) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 747682759690207244) (lf 2056413) (lf 2056413)) (node (lf 3195173) (lf 17181016076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 13288128560) (lf 11208302727)) (node (lf 1368103) (lf 85772107743256) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 105564793733166) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 16845930564) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 734173611149213724) (lf 8560181053094384680996) (lf 25840603750407)) (node (lf 61026184060967) (lf 6420178592157042720796) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012041) (lf 1080963973643862070) (lf 15638012041) (lf 15638012041)) (node (lf 62129856913457) (lf 138004682096688) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136316053) (lf 13087703092) (lf 9076897081329353392216) (lf 117110136316053)) (node (lf 134702591025301) (lf 963856088607408156) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 131955623329876) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105536) (lf 9127198728) (lf 2105536) (lf 2105536))) (node (node (lf 119307280507029) (lf 6420169578360718196752) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548467) (lf 783720899605282860) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 747682759824424974) (lf 6510321693) (lf 6510321693)) (node (lf 3359035) (lf 135249460641806) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1153051256911921172) (lf 1138821)) (node (lf 1269907) (lf 774698305845559312) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 7896071249239915102252) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 747682760227078164) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 134153572876356) (lf 7379382255801213173892)) (node (lf 7046750217) (lf 7895990173451506008088) (lf 7046750217) (lf 7046750217)) (node (lf 125908377182341) (lf 131953073193006) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449976939) (lf 137999715532836) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 86867861594142) (lf 9003056034351061729318) (lf 26939175854089)) (node (lf 26941189365777) (lf 6715398554930970476572) (lf 26941189365777) (lf 26941189365777)) (node (lf 1504262753647902734) (lf 105561438388288) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7986896979) (lf 1130537660042870852) (lf 7986896979) (lf 7986896979))) (node (node (lf 30238650327047) (lf 13422362659) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107957927) (lf 783713203023888414) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 738675560167014408) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 882780298319101960) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 1098960780235505686) (lf 4630585349)) (node (lf 1288063580369010702) (lf 810727106085814288) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 532543) (lf 116559775957036) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 16845553686) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932939) (lf 3539327) (lf 134155988795496) (lf 42333143932939)) (node (lf 11611234443) (lf 819738703387082776) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 109963242962996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823917) (lf 882796796832153638) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 94563100811308) (lf 140753326932016) (lf 10134659219)) (node (lf 62126769446929) (lf 810733703155580956) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 13422395464) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416615604) (lf 1130531064315183192) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782145171) (lf 116554675683395) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 7896071241543333707806) (lf 1515577) (lf 1515577)) (node (lf 977398781112287384) (lf 1130533257969762312) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3375389) (lf 9002983960264349253640) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 135250937036836) (lf 7231862348606289805445)) (node (lf 1466531) (lf 9664462864) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 819750794793762862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 1130538756467507222) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 783709901133471768) (lf 8560036937906308562980) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 116558433779736) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012103) (lf 1080962874937835572) (lf 15638012103) (lf 15638012103)) (node (lf 909359) (lf 138001057775664) (lf 909359) (lf 909359))) (node (node (lf 83418980840614172431630340) (lf 107214061436974) (lf 1153051260133146692) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 109961632350236) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 117656066375756) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805122822326) (lf 140754334629998) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48932092846103) (lf 1015875) (lf 48932092846103) (lf 48932092846103)) (node (lf 105565532897460) (lf 117658348077086) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 882790748511567884) (lf 2056415) (lf 2056415)) (node (lf 3457321) (lf 8707754992490189996044) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 15972810800) (lf 13355835527)) (node (lf 127005875364007) (lf 86871619387416) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 954858784151928878) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 14496235547) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 10469269532) (lf 8707908128071660404772) (lf 87420906365067)) (node (lf 91277957880799342247591950) (lf 711654508132024348) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 876619) (lf 954863183003811894) (lf 876619) (lf 876619)) (node (lf 1657386792662138928) (lf 882806692436803640) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136283269) (lf 963877534855512118) (lf 1153055660595642472) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 10469769244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12617969311018801217558) (lf 117656066457686) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3162371) (lf 118756383326216) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 702640711807500304) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 810742496027377708) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 828747553117241358) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 1153012773601722382) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 118757322850326) (lf 1138823)) (node (lf 10478164980977407000588) (lf 774698309066784784) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107757) (lf 864785694777147436) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1130511268542185492) (lf 1925351) (lf 1925351))) (node (node (lf 900803498022609028) (lf 3391869) (lf 127556637229126) (lf 900803498022609028)) (node (lf 3825508361) (lf 783709906368053272) (lf 3825508361) (lf 3825508361)) (node (lf 8412670170696942895236) (lf 819754093328646196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 1130512369127571492) (lf 1941613) (lf 1941613))) (node (node (lf 1225005488064806924) (lf 13087522846) (lf 140749836845104) (lf 1225005488064806924)) (node (lf 7583703087) (lf 7895990175650529263644) (lf 7583703087) (lf 7583703087)) (node (lf 1966224) (lf 116561118134336) (lf 1966224) (lf 1966224)) (node (lf 16309182643) (lf 972886381565771846) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546408279781031942) (lf 116561319460940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 7084360459103108497438) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 137997836484616) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375377) (lf 1062924286098276360) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 9002983967960930648086) (lf 4630683653)) (node (lf 855771350710796430) (lf 819734305340571664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 963864886579478572) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 85222217875478) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 734173610343907344) (lf 134156257230956) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 864774697781821464) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 1080962874132234292) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957302050988) (lf 972868789379727398) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 140753998102576) (lf 1220629)) (node (lf 3557187603) (lf 7822239228152575868956) (lf 3557187603) (lf 3557187603)) (node (lf 64327403610133) (lf 117661166649416) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705476960436) (lf 1130538760896692312) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 118209782145159) (lf 1080981571400237142) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 864777998195752990) (lf 4362543159) (lf 4362543159)) (node (lf 119311240331416) (lf 1107970729612066824) (lf 119311240331416) (lf 119311240331416)) (node (lf 3490077) (lf 1153055654153191432) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 118758396592166) (lf 4764803079)) (node (lf 99517413499013) (lf 6346382606463792283672) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 100067235512366) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986815079) (lf 11141341222) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907278172292) (lf 864774695835664408) (lf 891802890870849572) (lf 774704907278172292)) (node (lf 846771849111306380) (lf 117657945423896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564270277) (lf 7896071254737473241142) (lf 14564270277) (lf 14564270277)) (node (lf 1080995317913796782) (lf 138001997414448) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626131) (lf 95665833664558) (lf 8560262136579375169606) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 85768350040092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 16107044940) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436585126035516) (lf 78074452492296) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 48932092846089) (lf 6346364587667236257808) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565532881048) (lf 131951999451166) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728667) (lf 1062934733606715404) (lf 1728667) (lf 1728667)) (node (lf 3522863) (lf 7969669057857863204878) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 107764488110136) (lf 7305658333200028598407)) (node (lf 1035923583015338118) (lf 7084324427007554584600) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 95665833738286) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 16846225512) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 107212853706780) (lf 9076897052742051069988) (lf 96217938927759)) (node (lf 131403384971431) (lf 86871887822876) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710733) (lf 117659958689846) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 1130531062167699512) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230218758660702340) (lf 12215148598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 6641602572536254922782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 16107044960) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 17180983304) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 6346391609265000529936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 8855247897879028072492) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 972862741193359374) (lf 14967038111) (lf 14967038111)) (node (lf 3506497) (lf 1153022669206519822) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 17181098006) (lf 1204363)) (node (lf 846763051944411276) (lf 7822203192758487072784) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 954857684640301100) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 1044920335634071572) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3506557) (lf 17181491270) (lf 9597722763)) (node (lf 7046897713) (lf 98966247473176) (lf 7046897713) (lf 7046897713)) (node (lf 6912925767) (lf 864790089602433076) (lf 6912925767) (lf 6912925767)) (node (lf 68727060930605) (lf 1130533259848810532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956873) (lf 783720904101576748) (lf 1044943972181000240) (lf 9731956873)) (node (lf 4362477613) (lf 6715425576528734748700) (lf 4362477613) (lf 4362477613)) (node (lf 102158438002440724053245970) (lf 963875881695756352) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415221) (lf 1130533262130511942) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 87421443301511) (lf 131954482479180) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015642742935) (lf 810734802667208734) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565960) (lf 1130511267736879112) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3522833) (lf 7305793433487435923464) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11006246948) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 864770301614358544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 131952938975276) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 891797948437413910) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 963877532305375248) (lf 135255903092846) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 109961363914776) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259986953) (lf 954862083492184116) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211051) (lf 1062940781927301158) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190509587) (lf 13087637548) (lf 1153051259327840312) (lf 46731190509587)) (node (lf 16308936883) (lf 819740902410338332) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 13422788680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 1071984265065775208) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 786499) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 900806795214782494) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558296054108602394) (lf 698139315498287116) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3440927) (lf 101164465455116) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 135251071254566) (lf 4764917767)) (node (lf 1026919682631049378) (lf 702645109854011416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 7822284274044454305838) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 2056240) (lf 7449927751) (lf 7449927751))) (node (node (lf 2080514063) (lf 10939990040) (lf 1098968476816900132) (lf 2080514063)) (node (lf 1062952877763625100) (lf 131951596797976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502109321) (lf 864791192335286326) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407344877742) (lf 138004279394352) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339658901) (lf 98962489499700) (lf 1153055658313941062) (lf 99516339658901)) (node (lf 134702322573477) (lf 954848889352650780) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587207) (lf 117661971955796) (lf 48934106587207) (lf 48934106587207)) (node (lf 25636487230) (lf 82472499068936) (lf 25636487230) (lf 25636487230))) (node (node (lf 10330573028832560988168) (lf 83572547584016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516139) (lf 7084333445201925619756) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 698140415144149006) (lf 1810525) (lf 1810525)) (node (lf 3391797) (lf 107761669537806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 130854232637496) (lf 79791760533807327459983364)) (node (lf 3825524773) (lf 8855211858086892765208) (lf 3825524773) (lf 3825524773)) (node (lf 42336097181701) (lf 954858786836348974) (lf 42336097181701) (lf 42336097181701)) (node (lf 13282160193960349040712) (lf 16846323828) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 711647915559436422) (lf 878297595452440606) (lf 1044926379994775590) (lf 711647915559436422)) (node (lf 855780147877691534) (lf 6715389547731715719196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124504285601153036) (lf 1080963974449463350) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 141303419347177) (lf 140754334187576) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 17044108140563) (lf 105558217089088) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424767508503) (lf 774706003769131038) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 698134917183275016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 9002749773083725561864) (lf 3416479) (lf 3416479))) (node (node (lf 972878684850667656) (lf 711647911062257680) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056363) (lf 819749695282135084) (lf 2056363) (lf 2056363)) (node (lf 193520556802136) (lf 1071941932995690510) (lf 193520556802136) (lf 193520556802136)) (node (lf 3195205) (lf 118757188632596) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p33066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac602b929aa55f224c430860a900b092c13c477b8ef62012956c6410d114aae1cb8278a55311a40178488a43b079490e52a78de6199436c52a58de6482a26ec47109b94a8e3d887bca5430ad4201529f805e161226ec04b09b94a76335922889bb137424b529b88d619842b084a2a533187c36f458588d218dc29984888b07160c2e58584a41301d490452978b4e14842c044df8c96152c26f52958cc215ac251529383d60eae032809287530ea41f783aaa52300ec08d874e911318fc344479591121e52947c011001a06e2254c47309511ea643b87a886f301bc256437586f20f9c1ba51ef80ea47ba83dc1a30bee16027ffc1610bea15520ebc40d080e10245fd41c183823fec0e9907a838307440eb8ffe837b070400c81bca51b0ef4398528ba5164a34823829720f94a3614d82a320814a2e7b88f6905323d8a944d0c520a20d4480452878492011412e4737885a48d2398ca9f078632a235dc72316c51ade39b86110e61183e35d860f0d6d4a162f780b724721a9c165889d0fa321fc3e852838c9e09922a3c5470bb94a0634886d6a4ff1c44325872ea4fb110c1d1527b8c1a183c36b51a1a3420bc293cc0b716ad49de0978176a4eb027c080474f813e034a3a5c74b0c321d3a936c15924d909ee33a827a95271b3c5495273887e47ea3f6c8af07c61fec3f65271871249be45487e5911e1f92936c5f508a949ae3a48747074215fa934c3990afd08961058224a4cf027c06852658422082c06845238a461c62441c8931105498e04f80fea4c309341578028a4bf10fc22d525d803618a292dc46b00c2128a92cc33b0805495e12586710c514956338806704ed1e2640488910f11494e00c801f01fd494615682fea49f14ec926c89b1063223c41844df88e2137c02084968e2b18a43a887150bb9492e3328684a3cb09048f28254912f10ac226477f912e1dfc924c8550bfd121e2348486a48f22444045245a48a491c82c827d208d491e14a82892079491681f906b0506414a921c065011d490615680a501f948fe097817281b313b42f184fc81ab035400780d8a32311148c85235a46a17fa91ec20708660614116523b840e10dc075822ea43f10ac90f5239882e1a9c3ab52378c0248d6228923390b2216c3fb423b841a08ea8ccc5e10b2e17ea232c5ef0d3a46620bdc2050bfe14dc10c417582ea00440bd4463849200fc326836504c5025e23283e508c5025604b800d012948c602584928eeb007c00c85f701fd1dce00587750ee548be300922d8ebe48ae8c688528f5b223c3d644918c821242914c24b072a09e23a6c3a10e99489e31f8684a44b0d0c201522386760e92910c04b02ed487e2068450a2f345e45ac80b71611487609781bea43711c4124804d005148663238490910b0ab416b477b8ef622126ffce011bfe177290bc64f009a1252420c85110091f1e42088930f8d1d36388874c957b14d455e48438262100a054c211015120f643b88428f7720f43dd44ab88e612aa90ac4730959484e33786770601482623992088f0f1f14300878710b948461f48304a3ff47fc3dd520f8d7a0c12906c7830f81467e42986009043467c410520b8d221b52904c6770959481e33a8278a40b092c13d5203826606e2900c425044547fe4528852a3fb05ac0ac802882cb05540b28028a3f70ab418242238bea088a258c473096147e68f58600a3ef11cc33b84b0a3eb092c33b827aa3e7107c23051f190021e464448790a3cf082c8f3481d914a2072401c14f10061e9643b87a490e3222443847ff91261ffa8f7c67704f120d64528834a3db1ec442a47838f0620828f5d19710a947a641a883d914a225241cc85b10791e063c08838a3cf107c11251e5900a21443e451e3883a470a8f0c7e1111e1eca8efc7ff112621aa8eec20d042203fa43cc8790dd9476e3f0888f1135476615683008d1b18343a4468b8d16183434651d78c32187c36a51d58c1a183c36a51d3a2fa227a451c0ab0d2e470a43dc66d0e911bc644b869f0efe21ec37848799146229443c51d180f63d9a43ec78310f946de20a91b6a39f463444a51cd8d821d6a8e5c41d08b547261e59188a38f0eb41fb8308a38b09341278402a3870ab416e51c1835207e28c1c6c1230546fe8d6844ea37b1fcc3d8c8990f611e768d6844c8f0b1e143ce4c1d881a102460e47df91321f7a8ddc47508ee17722b8c5190ae146e609b871b0aa946de2f9869f0ead46d619d91b3855a108420151b1840a17cc10c51af826e076a8d6d1970fe546ae211815f08a946a61128221084605da8d3c26920a546962f98754a347059c1005191841a068411d47cb8c7e1a0a36ec8910f951b6e36d86170db9041606f91908207040c00b810490bf22bc22687f98f0e1fe23ebc7870fad1dc63b8885f0c1546868ce875ea33f21fc455519d91561f5643f87d4a33704bc014423d841a08f28ccc6ed0eae21ec8cbc899112d46563f89193914a1eea8c8c2070d8210ec3af822f231f22b43e1c85b0f85463645288a2a31702ac16e51898836116a8c3c2ad230b108416c5183885e1d7c8c0c45122ff228c45287f0a2fb1e143db517b822e1ec444c8798a2f345e461380b5142945e605980bd1489088e105816104451156105822288a711541ec8452a2ef08142f3840b043145d6103842d04591a5634a83fd0bb9) (ReplayFast.packedGroup 6 0x4dee08b93798f361f029bbc64326eb00fc130485b89aa216a8cdc06b233504c60988344a36b01bc8da53738df61a1a981c53926054aee32784d7257515260368548a6e3107c22d402d805a130c99a536f808a098224bc64f092d4d76024935ca6db17dc11e536b801a098a914c07124510db6024864d06da098a9b4c8370ad94d9e0238492a6cb193c0268498a6c710f48e45361825e0d8c0bb4497809a125a918c54d24614d7e32084d925754d76321935b86c6098a9a9c66926a54d6619d83a6a6af190c344535589c61a2a9a9c4cf06f1134e33484d30d114d463358688a69f01c4999534d8cee09da9a5c4b30d111e263c4807e85a30d84168534980ce024a921c76f0f1e02fa0f5c1eb24854d1e3268262a68b0cec22183a6a68715449a0c5c10b014cfe3069214a67b10848e1533b833a04d299cc06503d2024a99bc03f00ce4cca99ac53509110b46168825ca66719ac3219331900a09dc13187b704c14cbe3278262a65b107422d932b87e20b72994c64f04c14c9e970856310111dce093809900621dca992c06503d202323b9c46b0ee64b82991c03f04b94b4603492d0a6432934527858b1491152617e88648a8b15242a252e180be4b823a6c6750e994c7e1e4845aa63b10f422e531b8ace4c662ff87e910a94c5e19d836ea62b19d413b53138b262932291c3430a454c4615a8628a61f21ac33f51dfa3be19fa986c44108c14c2e29585b0a3e318d404c8033058e02fc8f88486a497475492552a58cca4a92984c63d0d094c1e3d89176a60b0fa41124391872206fa1b3c3670aa1056e0ad8134a60718dc24453018082024a97fc6670d114bf620f8454a5f7110411b52eb853e40fa95cc33d02694a560338090a1c7092c338880500520d0409a486790ce438c865828921a94a36434867ea50b01a4255485b80d2216a935c0410c8212528e3c443238d46a65d383b31739229631e868291330af41a483e29123191c24a488f89e618a2445c443074921fe060802890ef475c975486790ce436c14290ce90cf0a3414f90c890cb19c413b47a58f4a002a431c677095d216e33484ae82f7179c0bd48458392211242cc67524d5214610591a8909f105c94246958ea61a52426c6e52571212e23592948ff711249464219840a0862117c207045d095612082548437081410d421d840a087210ac2050429085e1028216890b11a4242448b88d2122a118c207046108b6103822c8457081c115426b848609aa251c46b09451f163fd87c48f731fec3dc479f8ff61e7a412c85b1049206642d88588fdf216c40c43398fde0ce23bec7ef0ef91f6e3f787da8f1b1fbc3c647a190a21e823bcc8510ef1204642888108f2721443c9481790fe205a3e7c87f0f9d1e6e43f879a8fc3223c3f047e991321fa21f1c89907c504b644c812c902b226440a4827914a209a3bbc8770eed212643b888a8fbb22443ee476f91221dba305c8670c15211e432860a9057218c30545bf909e16fa414c84b0b7d209e42385be904b21342df47e9909216fa28fc82b0a3d1f76412851e8f4320a428f4777904e147a1f1c7e907c50ce63ee8338825b1e84096400b8eee002a3b7c76f00151de63bc800a8efb1df400552c984164b2297cc66f09514ac625e92b086f311cc1bc528384924a0a291c7510a4548c62389230a43310fc8e5471988e24862248c471092104d6107813489e71d4438c42b7849a0ada13bc24b04ed09d6125827488eb11d4279421f8416087a110c20b0441089e105822684cb092413242638492098a12fc24904bd0986124826084e7092c139449388e2124a24cc471093112be23984ae868b093c1a2425d8492097211cc20d047108fe106823e846f083411b51a58832469224ac4710929481e0389206a53b01c494e51f580ea47d290bc471242d4bde1fb83f107494bd60cc802885bf17d40bb42db85b60fa416f52f38dc619fa92ac069236b19bc90a47eb8c8e4aea3dbc44323690bee3db83e310b61faa13cc0670496495433882f705f609e2978c06725551f363f787cca59b170c966427984f24bbe1c78402a5db0c6454a52eb8cda1d1a974c08d001e0402903c24b0742481a3b9c77310154b9e12583970cea09d2955c24b25554b9642a882f913220ba971d1bd08954b8623592e08a9f01d48fb45478a9e151a244c469091109ee038824b074209ea96fc24b25bd4b862b184a2a3df092c1cb91eea5bf0e548f752dd81461772955c6752555224e34886b0911b049c0e481948af707bc96b45798af615e2430c7cd0c161fbc43345458a8a1772256c47300d212b23d5c597159d001e32e868f0e86221c44688930fde21843d5860b000e0652437c89310dd4b6e31b85390e4d4ae6163863509f24ae296cc1f125af00f404944dd8c82153426e47e7914a1f9c1f145a383a614dc2d152d58e221d1a969c1f1007a023a404c809112220fc2d152d188e619a426a84aca59f092c8f7455b83c6024a2abc5570b86156a966c5c10af94b2e20e82d6908b049c29a81950b461eac3f78844901b1be4925449788e2125a3cac79510194b262fa8220a58f199c34252c587ee0bfa961c6850c520ad43688304a58310f41d183e708b54afe33592ad89c24ab295ec399037d4aee238804709294ae634786aaa56f14942ee52b58c36187401452b38722100a2bcc5790bb9)) (q (ReplayFast.packedGroup 6 0x8346ce8635109a13e4439887516062df43c988410fb6122c07f809b8bda036c1708109017e0cc404d842d081608bc3de87b10fd214bc10c4e9d87fa0fcc4968305023e084410683fd07e624b407f83049bff14e41a88bf09b1f37fc02680411b1d37fe6ce803f1d2524b64968e531bfe24b47458293052a09dc3358da89bff370440683eb07fa0b744968e7b1bae01046ff8e9d1d2537fe020829504fa37fc27c8f091b8e3aba496c92d1cf5371e3358276925b0844107921b101a00fc1f583fd05ba24b46bf82871b8e09dc33582a11ba524b6163892d1d3b13e46ffc6cf17c124b66ce82871d5e09dc335891f85423c22406c3eb07fa0b7447c880d07d60ff416e820f07e608444968dd7123e0c04125893f0051247e6eb820f0422247c6ff8f4905ce3afc12580290c3609da6ffc91f04220834083820f042237fc125802908e251ea6ebce9d28fa375a74ec2c3058e3a726ffcdff05d20b947604dff8bb617442e485d71bce0b9c6ff4dad84220834083492d87d60ff416e8ee1125a3722406c3eb07fa0b744068ee11b9236b4496ce8d0592083c108892d09f23b44238802904961854753849509b636561408d949b5b0fac1fe82dd11f3083c1089480901b36b41f583fd05ba083c108880d058a0b1ca408dc2901b36b41f583fd05ba203410782111e2623e46ee8e8b290309841248613005151fe2058dbd885a113a496c20f042224b4498802891f30ff410783f30422083417f891f28f600a447c8dbd125951ee106893111fa36f60758df109f236f2789c3eb07fa0b74406820f0422486c7898f3b09c23a2e745827d05263642745ce8b050e363a79dcf3b052a0a247454f3b9d3609f475d4f138422083c23880290c2a12526eec11f23b936b61f583fd05ba203410782111d7e377401482491b5937761f583fd05ba203475f947b1b5b09f474e480d841e084412580290c2620346d682611d3936b63098671052a3cec37d82930d0e139c6d6480da8fe0b144988f13101a0a546e9480d858a24c47898613101a3772789c61308e213e414a8f09101a3c4aa3fc61308e251fc163893109f20984749547f84c2370a48fc20f0422248c48f8028a8fb0b146e1547b8c260982404c56110124a6aa3cc36504bd51de05e821aa8eb165c52054738bca46fc3ab40a78bea029c04f85dd07da0892a38c5e7276951be0d681b3005151b610285e70fd151ae2c185870a4216daa34c5210b4a154aa33c2b3060951962f193a6a8b30aa40709458a8c711142fb81b504751cce30c860d0e6551862f39442a8bf11140d08236a8bb17dc0d182389077142c3c1883aa8b717dc0d1823aa8b30c3ca2bc4390d9e4682a2ac445036208daa29c5e7288651468f685fea89f179ca21944da3da1802a25c0df045e47fc301479f8c06045c3cf885ca89308bca23d1ff0bfd51162d39432a8871054059821aa71b17bc9c69408a883057c1ba543b88120c34a1d4359a3b60d62183c61f0e690c0e18383f1060550fe0b092c88a1b108c286543d8bc648e63bf9238a8770aa416554398a32209aa1bc5331a6550d635b91348463036c118543382c2154aa18c52d104d50be0d381fea85b22a43ae542b8cea09d2a14c0ab043d509e0a894258a5204d2a11c41f263d504e21d87412825508620d83cb08bd507e036827285db0aa413482ec8a7f14fc44d541d8d861f5e21d875e8a1b057c10f42f181d60bc43eb850ca79304dc9e4541b887e4722a0cc5ef0ead505e13683d2a82b106c9cf541383221d848c78230a41f036c907541180e209caa07c64904bd50368ed8354a8170cd41298354a8131a9c2f78758906317bc91c453f906214faa03c26d24f950163bc8846a8071adc8b446ad8d5e1ab43145401885e1d729ffc3bd112d4c7e21e931ea7fb104c3918754a7f71094065821f02a20574040926127ad4fce06493f2a7f310ec9ec53f7877a0cac22653f58d861d7a9f9c0c300514e2e055938aa7e30cec1b953ef8f3a1d529f6c73902fa0ea29f5c44d27d346b43ab4389871249bc3ae53e789da13ea9d9c41327661d529f2c7e50f7d4f8e3258494a7c319c413a53df8a4a04d29eec28121fd4f6e13680f505fd4f66360875ea7af032c10f82dd05ae05749e953d585ae4f4e3248262a7a310642f986970ead4f3e0af8372a79b10749cf53cb8a4215fa9e4c71b06e50e1e1348386a78f032c10f43578be60d5a9e2c4ed0a194f0e036802890f31b0c43c53c1903217ea43cc8790ebd4efe906850c8fdb1d0419a87eca77b10ec3ae93bba31e08ba9dcc67309511f8e276882086af0cd42098723029a0d5c3f187e122fa226c10e875901561a5c16e53b78d9e1d7a9dac14304314ece8ed835690431d7c410850ca7630fdc16c53af87e20b629d6c479242e13f405582daa7571a9c91c93a9913a205c9d3c4ed09fd4e960b6845496e71a9c5b953a38fde22b2412c82511594e86418853a8fdb1fb43b0539f887e11829cec43f06090d2e3a0875c859b0d2c166539b881e17a405e9399829a08729cbc0f70609208e33582748faf1f5c4114839907222b29cac7ef113d4e4e326825ea72313b42f7938f8d4e48e405e938d913a4e2e40b84fea713032c11253878c8a1cbc30f86b0a31310f41e29188a70b012412e538382fa1ce41d353818c86097a9bfc07309554df621e83c908bd) (ReplayFast.packedGroup 6 0x224932802a873318f40f485d10bae07d42bf83fd07e60fe497f83ad09c2021c3e588a50de60bfc1cc44e189c20242406c08303d207d4042806300ce01a46d685d10bae15fc1fe83f307f218f495292ff06120eb41ccc1bb1cae0e646f98f271e423c5c17583830aca314a1ccce7b0a0e37dc701856307061b3c62941bb9bbe0e6471f4083810606ec031806700d201947198e371bbe38fc1448e45254a0e662838e4a8377020c107820d005600ec04987cb11f22b2c71681bb03720e644064acb899248a47188e37052a391247cc2d511f120362e885d709aa13a42be408381060034270c03b0055132679d8edd101a3a9a0b9c4e124d5020e0b981210056020c03384c91b591dce5658e6482e7191c0be85d10b92175c04a808d0966139427384d100a2018c033857f02e6154c6f78df10c92098416a87731e12387c78d8acb1e591dce121865b051237ac6e48ed91daa1dcc7084df18bae17242a985d102fa15fc6f88dff1c1a2b2c74c82831e59383678d82831d2937fe74982831e1137c670f82831c1937be2eb85c90aa617440be857f1d6e3acc7578e0f1597158c29a81c9159537861fe83eb0416084406880d5008a0b626edc12100760242269c64309a5283e1078211141d375e1b185549ba700340834dcf8be610643ab4dcd9dca0a1c7604dc3a32a113a6e0c075269936fe3f9844a9b63362c72e82a11ce936b672e8e750512395a6d4cda91d4e0a8475d4da9850e0a3c76e4da5853a3aaa3d2c7a5029d1ad63808684899f00ac72e8dc1021a04446f080631b1500ae01584cf0c8e1ad26d0cda51b4212dc2608f169b4b3c0478484bb1e0936866d48f1a8c8f191c02084db09291ad66d08e5d0d6a09241258f3a8d6b133c35a803f1b4a397414a8e528d6b36942678e5d041e0844014829f052a0a2435a808d0c2636b235acda51cba08441078029053e184c267802b07fa0fac6d884e50d6a0b5c1318e651cc217242eb846306c615446df8e710a6a26ca6dfce1b1c4a36de29989b29b630a2414a829f012636b63e58e531cae398413183c710091ad631086130a221ad26d4c4b51e59369673a8da1899e00ac3808d9d89ce1a2a6ccc63d0d11364672982911cc1361634892a69aff083c1088471008200a2507c249007e00a247cc03f11f124b697f8580899f24b473a8a0f1cba00ac1fe83eb0c7a1c046bf82d7099e1a146d88211041e486c1fe83f30cd619a433387cb1b220c0402482e726aa36146db8da11b3a17442e485d71b4a15f42a985350ac231e2267ce5d1b32283c267866b0cd236a2267ce5d1b320ff450783f3060a00ac380863d099e09dc6d4c2871d823acc2838de6899f133c3434d9980561c0431e8a0f04220ff41f9820d020e30941804d8f8a6a20226bfc02b0e0218f435a86170d0930963358684941f24b45078e749843491c2ae891e983f1bdc9054a0fa54a00aa496ce5d0542362a495c5a7095d247e02b84a290eb1a4492b480d85063a321b3c47108e613aa0b9c20f041617242eb817306ce05c23c4c78910951f6e12b82d689af191c26b84948d071c0434147cb841e084495a46958e024d52264c7010d15080e31e870109c61a0a015ce5d005639e204dc099021a02fa015c3eb07fa0b74406802b0136362c26480411cca0b1c10144c99afe010401f803d1bae370c14a8dd30992199427386fb0f9513266df8dc31b9e0fac2e483f90bae376c1bb85591bfd026e6e0802b101a0fac1fe82dd0136132434a82a11bf236b417e82871d751a5615086951e120134384c2931d351a5608884b90bb5132626482a11e35132608882c70cde485425984c90d2a1c248ee8511123e13e461286e91ce91c261638df11bf213e43748a0f0a22309234ac1110bb6247a04dc2930135080e27c8c268137026c03c8e8b058e20341f583fd05ba083c2e485d70422486c0248643053a080ca3c8559050e3abc7078ec509f214e460f4203850e3aaa04dc29d0056199408882c7101a004c00a83eb07fa0b741f9854904ee080c321809b0c3e4b0a2edc4f923e1080e1f583fd05ba17442eb8e91253a4aac7188ea50df64d5474c85810aca30d204dc5490cca005410782112436190c92b809b1bde3bbc27c934b23e1026e1fc85d7255636a2015c80d002600541f583fd05ba176c2e883f30b920fe42eb8695125a0c046c7829305420a74101802b1d423cfc04d8ef884070fe42eb8dc31ba6373404dc6430cd64aac74e402b8b92176c40685d10bae1a541fe83f3125a0c046c7829305420a746cc83050056004c00a83eb05ba04443848e75013613e49a98f0081370b1c2e885d7141e026c7498eef1e02190c96f92ab23ee134c2c0409b858e08345be820b16061b941018635109a21cc43a879310821f6c04d848a8e131c247848635109a13e425c848790e6210424347098cbe11ac163868f0cd630847488eef0c8618d442684f90c5221b449587090ee1308633583f90bae4a749558c210c863a763148da9a8f213ca610c5d10936175c2c38e931c623a9427c856b18413666009801507f2175c0268e9b1da23a426c7c3fd07e624b418085c90ba2176c2eb8695101a004c00a83f91d3a3afc23c8d8f052a0a446d48d991da319ac32092ab0c5213cc26c88889d7f3a746bf82c707d60ff416e880d07e624b41828e7b0dca00ac101820b0422))) (q (q (ReplayFast.packedGroup 6 0x3413954a5a85647d413980710b05528e21483b9089d3cfe8d891a5026e3cfaa50c1b30471527e3b39074a93b10343aa549b87862b6aa4cc7672109525e3b38e88a92b1dac84254939d6e037c9bd5491a5460e32a47c0b31f793b86a0f8ee0a91b102c1c6548b8ece52261949074a90f011c2a9548580c601ac0fc548383da08eaa40c42d1d6d51f674a88aea8f7069c2528582a8f3463c11653839b924e0c11654778f620c94a39c7f308a13fae1278feaa88b09bc8ec53fd885e4ff2907c7d7241e08baa19d1d307b950668cb87b10be60f743ab80ab0d2e4cf2a04c7530562100a9fec89511424fee6d28e94a5eb067c97a53f580c602429e7c19927bd3ffe2d385211ffd4f262f98756a787083c19e91b2a76b16a40ff521f81f6487a9d8c831272a3a6a7f8cff1283e43ea9d2c7d10f694b1e3f89193258d4e261db8cfaa69b2cec1c68ce4a697095c93353358e161dea994c23d013e3b12988c07104ed4c0e6b6858f1ac54c0620192f3847a029476252e38e5a0dca96dc15702d200a2963cba51e4208ba961d1bd08a14ad61ba8e090aad4aae8ca822e9d3717bc3538e9aa54f10ac2168b8ea53f51bc11d528388420fdc1ae82d6a4d702341b3526584d20edc87d525d87ee0fa41fe8f2c95a72b4c0c88a6ca43f03e4014521b82a600a2679caa919e6061c5d2477b8ef6387a8fbcc05077229f28f8c69f184547762f785f316ad3fae19e8028867f10848d991c5067e18a27a4d193045d3cfe38d83768f0b1e143fb4f3b86023c4c1824f0988aa3c241124f2da38a4c442014f2781be35fa790c0df17493c6e0708c549e2f3be46454f1380da2012784c04301a53c16112845500861d3a780d1bd08a5213e192884e9df309a418a90529ddf0cfc2014ee581ba08ba447c24906ca09644474eaf88423aba770cfdb1dbb038406f8b8e9db3096416d4ed580f62b6a768cdc324793b3615781009d8b08ec11e806b02013b0600f81be9d7f09a47b390531d77019c1394eb781be08ba759ce870f6d3abe16c8eab86b6100a753c16d044d3a961b182da9d430c6490f4e9d81c204626eec5f51bb93a6e05b93a69d3310a48df4e958ff2113a749c5ab28653a46216822e909f1034418884f11420f7c3fc84509d1b11142014e8b8fa250ea73cc17d03f51d36211874c9ceb06441164e718d3a5062735c5f328851fbe1e184528fa71fbc3e94e6588461152730c42104b20ab416c4e538da21b4c3144e4b9b424fea264c4c30991029e10580a69c8b1034a394e3f88724fd23e5c6550f9538de29094448bb704342ed4e3388464f3a718c41127691f7601b9334872304cc1c847a188de1e823bbc46f0fb9147e2378776841311bc28f412d841204b219cc247067137ae20a8dea869710d41a543dd88320f72406c069101938b62f593fc9c4b130c94f4e1f806e4c0a70dc4172811384621293888e9b17d49d245778aee1d32707c64304c50b4602282d09097017c4254e0d883e088a704c04d2651380e02692829bff10ec8c9918d1be137e69fc8df7a45618026f9c44128b537c66e4822d0e7205f42c04def8bc618026f5c5f128ed379e2f892e328ed377e2f8844f237a51da3f5d2170fd60b5a6eec455044a027c8fe4dcd82d6089a6e4c43b0eb936b620c85f30f62465c10c93c9234936a62f58145083208626d2d193231a08b41bf875c871b17c41c64da1819614326cac18522e936462f385fe9b1f0edc2294d7f845e4de408c4c1f8846088a3d2c09900621e92565c601245e214c35e919324e6036c1174abd8bfe283e915875c925b162c2b848f989da17a42df48a5834211141d1486386020c1404f93c2908b10849d8837087bb17cc10d438d816a086a1c5c38d07ba0e2a41dc519107615ba406c4d11bb50b4e32482d304c11f2e31692f28ee7136c980470980ca04bc0f181be8d6b0c547f58fed05023d622e8c18703122e9a1fcc20f04220fe22e4c01d24b913260e98abc87f30924022802885ab47e43ab41bb9cf2020e0dd80831b520fe416a802b00ea06ec04183f905aa00ac6d4806d0b920a846fc8f1b0a0e132479f45c98376020c6d483f905aa00ac0368ed51bd6141c77284c98ce2307a1fcc3f91dba0a6c74643f985421c22041c0831b150fce2599216837706ec31e8701258d06ee0dd808309920b546c5802b00e201cc03592a51b9a0fcc2838ed5050e3aca1f9cdeb050e379a0ddc08309920b546c5802b07e638dc1438e33254a01d403681ba87e71a5435a83f907e619ac1d685d1099218f416a802b001a098c0418d8b0f960d949ae85d70cd2161c2e48555101a0f2c9b28def050e3b5470887731db120360fc83d48f971f2c6d28ea68f970a1c1458ecc85ab011416a44c9810613243e546b58c7a1ad23e5ce8b1d4e3654746477b8ef64b6a270c1a903f50e660f1808c85ab192416a826081070e6472b80670106397401588f91b210e660418e61050a3972041c5d10bae020c0e181ef03ea07a4406839904964aac6bf8581099213844318da11c5a39ac7388e091cca3a0402f8d8e89c3092c6bf81e903ea07bc1078211096602243e58029100a11cc1bd8e2d1cd6382402f8e651ce2158c42244c98c7a19ac35a4399810607a40fa85d10bae0e64264863d09aa24b442d44c9901a0e642398a0f09910e664068ddd101a020c6d683990116) (ReplayFast.packedGroup 6 0x2adc1928a7c979b06240c28bcca9ef1af406d8302a9eb0c8461d54f38c8a1aca12dc25b06e953c60388302a8fb51f43af54ef849a092c18054ed88463a9c0b6936ea7cb4f941c253bb8fae10ec9dd54eb86de533413052a18ea64a82a74d18d29d21af43eb54e98866081c8c9918d045e0e0406d87e7054e0c12a73c1b1035600a2a72d4e100e20bfaa71c4331d6d0e0621a8dc9070208b2777c7511ddd0cb6190832d1871538618282ff0ce22012a6bc00d020149e67de92791875033e7f9803b002e033a554c07b155149e60599278a3ef47dc608499d881211424ccc999133a00a29b7d4cd26de0dbaa69c1131916516461d53838876464c8c69382a99b0dbc3268372a9931ce42c34e8d86763a320ecc7bf0f5a0762a10ce3307de50829d2d18d1b910b2e9d282caa98b10bc22854c180d606e2a5cc07b03c152de2fb823ea96b46b422854b3888208f2a54c5f7036a08faa4dc113187551e622091c8a1ff0a6487f46b58f721ad2a0cd4d3074d50262e08552a80f17542e38552a7bb1ebc21c91931dc94d36a668f6920aa0a3c83e530181c2045a43cd1bd089d0c7618e843910f13b862198ee0a5e70ca41968d20a5d33fcc01d94b69ef33de486d93dd1f293de67bc828f05364322952c5ed0816051410c528f834a501a920d49b1a4547469d7845c8cf33e6c882828121c10d6e210835b0cf13de67bc82831f054046210825729513fb630d86210da93d66210825729813c6ea648cfa9e2f005c1394235862a0cb46444113a96608d4089843f1a453b863d791931d6d3b762e680c5015135fe20c838c9903369444a47db883246c2089d4b31a4608d421e844119160c547708235087a044c1e58c8b23a2044c1e58235088210f41f8810900f21f6c6408cfa822708d421e811308823aec7ac4113846a110421e84271af6108478b8c55174a0c5406e8ee50f7a1f043d8879b1dba35fc0af821f20c6414c055828b022535fe2138aa900f635fa76ecb3b08324d326d8c763012d363621d94790fad08d611a94c4867f3ecc14a8f80846b363476e8f1b049608d415684211d9a0cfc30d86712482218c16b8363043d36368088edd07963c6c11a82ad1af6042419f867104e219ac93987db01b636c403d8d8b1b1936c67f68a6c867f108411a8edd08c20f1478d824b055a201479d801d00ce1d8c19f86f91b6149060ab93c32367171c7325011846a3c6c76e820d078a0f2c1568109202209c433587db1daa36367b38d8d1ee246cc14a835b1ec51f6e2108ff30fb540469148f13046d3fb621d822f0f7a3cfc5b74fd5887652d27afcf8d1f360a247d94f3f883250623edc7db01193c6e11a91d90842118437e87629dbb486411a494f86760e8a11ad4b329ae08d469183cb078a3aec139941f00e252e44a7831519f62b6c76e8bd3030a3f5211ad4b3046a348a77cc4191e7d32066458edd062a09a464080631fd9320618a82691f051ad645087588cf30b3c2014235a9ae08d433c842108c20f141e586b5190231545488b8f030a404c808832d05123224382901899030c548e880631fb6037477c8ba48d6b118403292f28cf3108423083c50796042435a867919020b5c16d9241111e3c6c62a8a91171e32240c2832d20253c6e18a94dd254a4912640c1091fe647444a7cc5515222e3c03d81851ebd19e621083cb078a118408482570cf11ad62308109251e19e604692f2846b108423094d7078a0f2c11a92750bee1d8c4a786b506b619e24a7c10925d2474462a8a91190201ec0c48f5e8d6b01940358c8b1df23c6c35a488f8e060b6a33cd27508420834a0483c50bee1d2c2e5894f08c20f2c084888f0cf24ba4979d30123a33be418a91d1155119e603987050dfa19e293ac23b00d608f2766c42102d2033410f4971811a3fcc01e821e846b1084084823512e208dc93a8ecd05ad25c6645823529ae0f141e58971062a4bcaa6fc89529b746341a552f3a0a63d9c140903e92e31084084808d1fe6004416b81bf0bee4bca11ac971041a535c1e2894f084211841e5810904ae0d8c046930129b6100c9308235026a172c11d42358842535c23081090796095c0469301046a1d8c37e831529b91f8e36787e2a9bb414c7ed82eb20dd4c06548807b1eca3d9c144832d1ee21c146444235846a04244b8820d0842118498094db9cbe39643b182e70dfa39f24b8d4d7078a10841e5810907ee0cf41ad82d712e249d693a823692e304240df85f72651253e4a78ef912e13fce01d808c9fe30a8c6cd829f1b550a8e6cb8ecf05463b7a7acc26704ea507c3358c8b062a3b747ac8ff105463fcaa6cc269077643eaa6bd4b30842116c69154d58076023a77fceff1e8e0a8c6dd54d38cea01b413b54d1a51e019404654cf88760d2c0c89478a99b5334146828b1ee1533682c82a31ec9532e1ae8402a9930eec56d52e9846e018c97454c7a2123e3414b90d2a98b52cc69154c380ca06faa60c03b05ad52d615682ff23b2036c35e94b5045d211612c8844a97f09bc18054bd860a0bfc33894bb80ce201219fce610da21b4c19f8e52a97309cca0f8071046d0cfe3a8833ea96f005c06854b5a31e1f5aa59c449291552c629b8754a95f4a3c99254ad888e46ca730c6af1cc152ae2f78d52a953033416b45718b1e15c22cdcd390b36358a753c5f51d4d4a363b8928ca94f)) (q (ReplayFast.packedGroup 6 0x4ceaa23d447045556ee2f285e70bc62d6a523c5e50bc6291a971d2e30b26167469b5313a626277a5b2c5e50bce17845b255b99a1a30546f58b4aa437010c90d55b78f6237aaadac03d2436024aad9c33d06ed563eac78bb4ab63066c4a74f55821e04347aa55af881610242068b0aab5b01a4ad5c03f012147fe8ff822cab53511c11655a7816e02cc57752ab885a4aaa755c03f27e90d861b08eaa9efb569c7be828305363e1a7becf7d051e4332ad3d0eb1f5a0a0488655a5ab0a2b5c2c58aceab17562c68e55a38b32167469955a1834616a42bf559f80d601b44a74bc98bca178c5e455838bca178c6ad557dab0655f2acec5e50bc6343a82ec2e905ca4172acdc8190c0151d6a3a8a48aafb55f45ef83211435560e1949582ab331864306872ca96b1034a5a949cab2f29bc2cc8bcaab2b10b4ac9c60123fe08baac8cd170b2e3412ac7c3b7174d247655c85991a2d23f648488fd106224721c3c431070d56362f285e30bc2351aac5c58b1a2d56262e18134ab0f10b4a2452e395ae164455f471186e61c44a6692e2ab0b164c2cc8d5eab070c4c18f8a06ab0310242068a16aaff164c68e4ec1802e3b029c6c6a7082e4e32abec31506162832907d18d23260ab4221920eaaf717d470855799bd646f44ce554385ba01249e942ed86461b0c17653c988321ec48cb83dd279202acaa155779c7e473c7385575a39e1d5aa7ac5f329ea46daab9c3352a9555c69439385043d55be201838f05fd33ce0b0822695a72b4c67954c18c9a1cba71bc5f51c6d4e662fa8224979b551c9cc862881fb03f4a604ad3979a2b4aab6c5f50aa555ae066956982ba087a085cfbd1ece042c7ed54d7801e535aab3c1e904755596007800d01fd558e13180190c220d12ab0d4eb2985557e01f808c81fb007c00c80fca733172401180fc8bdb10442f69398aabb09cc75d807103ed556e102820715e9556621e8460a35b036ca2f485f90be0d2a8ced1ad112d0bbe8ce82eeaa9f0f2404b54ff832249c294fc5f7253d0bce20e843f05e508d6067823519914bce1de8d22846b08d49798d23080e53fa6e6c28f22090cb62fa8425019a373211ac32d279a08d2901c071240508d611a954e9dcb10e47724b5f82862d7a906d20d27890cb61969074aaaf110ca885555803205da0ecc1d90459554e129903eaaa30bac882554f8db654ac898554d881a1d5a38ac6730e29552e154840f07c5542e2098758a3e3003c00f81769aa3107c9864c399872355461e86a11af130e661c869d23e130e66a88c38a923524475b51b1aa1646c2aa4c6490d61551e010801b01f9551600f80190201550e34b82daaa8304dc2ac47138e261cbaa7dc411028653ec71847178e2e14a41a253a79a464e9c67d553f826e0d4aa9ec43b1da10d5619a8354aa771bdc16d547d885e51f2a9cc01f00220342a9bd193231a483a9d9c7230bd6051c9d955358ec64f32a99c3b506a52d7e0a38b5eaa63051c804552f882639c28e9d50923a638b2a96c3bf10f238c274ad50d1d2954ae36786c119110c7634e831c8daf183436b5529831249c2a93c341074d54962209523883a11829d3c3b1199147862f893a6842b478410a55218cd218a2a8fc3e7074d52a622294a88e671c443998748aa1b1064a86551d87d2116a960c1a1258149c621a874124e20d2aa0cc13d02921df2452d45f03425064452551385ae1924a89551b84da0bfaa8cc2ad2386545e16c9515808a383aa89c03f04c554468c9918d27060fdc90742f3855a228c45387bd241d0bbe17983df05dd543e32182daaa1b1ec48cb91b1069e4692789c66b1e25542e1a891a4aa1310442f6814d0431541e214844e914710642f987b1232e228a907c43b241d541601e81709ceb10cc73a55038c1a1cba451c3dd11461d5aa80c43527b153fe6bb91831a4553f63d88218a65f013499754fb8f661f841a954f9887e1172a7ac89f22fa38c2a75c0110032023235ac5f308321ad41ee54d385ba0b64a57c045268d526e23b84710aa1523e022804306dd4e9667d87411ad94b1e9d287f0a4f30dcc0248370a3ef0c14180806d24c5404ea7487ae9b4b10d46d287ae9dab10ec1164aa988763692536c43b045d25c62238460819f526c554901329a629b4084841b079647dc06781131daa3d9a089c44712e1033e8fb90130796044c0848adb00f63d9c0679278a3ef044ca7a50139af6526c809832529f6527a809d49b29f64ec4685497192e203ec0328236990353ac01f836e94db35ec0898a6d19013c862118f2094db46245364f2182be4dbc2864a6d94da044c640459b8b362b6a640cc3b155353f4a4f4a6d94da0f2c20d8113021230eca7a8c8115523d9c809897100c63c847ed501395523d9c0848b3b019e523a640c113079653d45e98adb0212061403d9013295e3d9a536cc8129f647dc5d28bb114da0ee4a4c51f7a9f6044c8fb8c0519b2105c2178325258e53128fbcc8129f6044c8fb841729f248f43de9193232e1fc441894fd298a342aa7ec3251a4553e62198ab729f2418ca628da50fe147de2198c1123ee29f42068ed0a9f7534c735c41b24bd32060898e6b2916304466c8bb11a1610cc3b39085190220c2770c60f217539ae735842324be534a735c1131cd64724a698113087e39aea458c1119b22ec45a38ee11cd535463538d50a9f3) (q (ReplayFast.packedGroup 6 0xfb41fd8eb91d6207c426f47cd87da0fec38a81f503e23bc426fc4df06e51c5603984b30b8e175478c9625092e118c6eb43f380b6018c1f98e770cca1a0e6f1865b8a0e39f22eccebd050a3bda1f9c3f507fe016c031806705fe020400e87530ea20924314864304b23b7c8e4957c80b700fc03984b307fe0fb402d84710c26186c13082631bb60b741f98f190d063cbc78e84b51e150fce25980930c360fb41fd87cd111239dcb1084711ccd016e259803f01220ffc2ec805b1bb64cfa02dc03f0966024c0e1809100e60ffc1f683f507f617541248029024a0fcc6ed811f094e0d1cada813503d2066c64094e105ba5574323805b1db63bd41428eb880b7196c75a8dd11bea3c0c70c824300b611a429a87a48cb712d47588ed3050a3bc2253c3ff07da0974131864905b90fce94992d9026901ce03983f31ccd01ce239875307fe17643a884010b9e0fd42e383fb049211a4b198631098a196c7ab87150c52194c33792bb00a201cc0378069094e36241d683091b06364c6dc8db307060bac1218c5304d61b1c39d8860a57758cc26282490cb63d5c25984c12576364c1448d96a57709242398f5707fe17641fd85d5007e56b413092bb25264b6409a802927e64cfe08f80a8a5773b6c1448eb88f9b4b640fa83728cb758cc26084c5096615ce32686490c1a18c42348379267e0144039807500d236246c98da71b5e36d46c1865b257636cc34782eb0f9a15cc6dc47cd84861c2c1c1860b0f9a09aab1ac47307fe17641f68249101a024c05482dd00522bec12e5633aa4239dab18c243068e024c0e1846907fe17641fd85d5023e04846fd8dd50152016c01495b5024a04d471087a5252614d479755218492190ca904f578ea61d442398f5680071a6c00192aeac5f1d4433a8746a6c301249b045738ea215cab16c4b71c3d15ce33985730e8d135e31884c52551013602683ff07da135ab15c75106ca530295dc75307fe0fd433791b505fe1b7a26bd2bb09ae0b72a90c7530ea211cca905629897e13147815623870615acb1156279e2a12e46dd56259dea12ec779562385ce314ab10c4b71cd93c6678c84b709763c1a78ccf1909823c0ab0fce6d096612dc90b8e66ac3b3bcc0308eaca4ef078c93b561b8cb2196c75a56199e3a3c2c25c8daaac2f18c43178f0eab57019cad556158d3a0b52b09c41f043d0d762b086610e8504c61ae81308cd319a43445611869e1deab07c6c3245d58362169236ac17105c34f82d4a3cb037caca417b8fe61fdc3d89197103205ec8d24639805e18d424442558c76479201ac0350c720952a57c365295d156e032803d0ab5531ea63828b04fe3e02b04c27f2209496e331925a890f13e401984871099581e9619176ac0b18049158dc8ac07094c1e090d4ac03107c9cc55ffa79614842e08550a3cb479424555e580ce09da8e8c41d23a1117e20d95e508bd4b9697285fca53f110494f55fd830a10ccad451eb8be617ec8f591a4a5471f6c951822caa530cd4a9455fb864e2672afcc3cb1b6157de20e931eabeb179c4f955f387621132af8c0eb277d14fe71687230a7d57be2088218abdb01b46e3511988722af27d0cfa1098a12fc88c536b84ea09cc306936aa5830f24960542187965082749c5f51d2526b620589aca79f05549e751dd8bca47729dbc439276d18fe31f8c24a8e31044a3843eb87fa06ec34b83eb05b92b2e21d8aca90c753bc43147ed886a1fb29ebc42527ad379e20a8de685ab179416a51b384160d8c8d98360989b10d46264879881621e2422c63f108957ae21c88fea45b48b42ff55d59502164c61a47ab8b3a1eaaae2c4170ea923de2f285e711ed3a9e20a821a935b1054753498d86962e824c5c9ad131a162c4c551ff802e003406b49ad8b22165c4d6518b969e16445b5511b881610bc43cc87904352bee0a98afa9f7336b41ee83f723153eb64188a0c9f4f47fc3004f578cee18a27aac8550c01042e0858f551eae04447dc4fa1a23612e488f4f91a2823e427cac40b246d3e467d08fa71f593e1eaea8fad05123e1a2e9c5d30b8a57127c7cf951f1e12dc7c855c5ab8a1562af4c60d095d283e5078600abcf3ef483684f920c957961f783e506e14e3605b938cabb70924aed534b88420b649a582dcabc70a3c7544ff1885e48ba151cff105450296052840296a317942f38b50ab7f0fdc19d8f3a9d4f106460b4a4188463a9a292d5bf1481056e292815aa0a73d9c835828f20a53a361068e8c9fe33fc414e82a11ded578623b86250c361d242be55dfa5b61152aeec4770c4a186c3a48586a2af02ac8a3c40b043545068a091470972455aaedc24d05b13e9e25b8fa6a28312fc262914098df178c2f08c6ea98b1034a62533b82fa160a57dc52926750c3e1878b0106322bea187c325061e2c42aecc5e30bc2290aaebc63f0c860dc2aeac28705424432ae9d5cb092557463a08d1c956b46544ce4ab3956a2acc2c98d10956b16642c58ab495a3574456885931ac157462cc858b15b1573e1a58cd4ab9b2f2c2c58bce932f178c2f089969bbf10546ef55cb884605a4023821eab93108c7f5837306e2092496d55c7ab5e36f213dc27b0af9570eae189f6ab8b485c1ba55c393c637ac4ff55c1816a2b92adfc59d13bd0cf65bd8deb15d5056e19e815aab7b185431186b8a6eb19249ba533b867a) (ReplayFast.packedGroup 6 0x1984039805b11061a0c0f9862b1baa308443588690ffe491c954884b0a564d847174dd58d0618ac0f987390936016c2e785d51baa161c723884b10161ffc98592a89bab1a0c30692291d7a247e1438ede910717245c384d70b6658ac330807300b6171c2ea855911063d0c7108e1f0ffa491c425891f1c8e15740f685b0910758ac3308631184221ac3ff805b0542220c70f8ee891070a8470945b380b658ac0398f0b2c2e1984370867f10d2491c4258e3d03da13946cf891f0aba171c2ea88830ab216c226bcb870b921b84330807300b6171c2ea8dd52c56135c78596170cfe21a4923884b1c7a1c546cf891f0b661564441c6830c1a48a41478eb08b6715740f685b289af58ac37080731bae07b426b852b26c2220c73f4c218dc2016c33f48838a72382a26bcde30c6201cc3708dd703da1c54b15866108d6016c2e385d5090a1a0c2ac84d71b6a361c392d1df1c3d135e95485af18421ff2242c05b0c1a192491480031b6a0a3c76340038c621c2c33f886b0ffe220c26b8489090a1c940018dae9bc701cc3708dd703da1c54b15866108d6016c2e385d51e8636ac31b870b1bc61ff4923891f0aba16bc2ac86830c1a19249148f3d1d7a090c3b8868f1e821bf47a34de38c6e016c70f92a91c4214ac9b04dd79cee016c33086310cfe21a4923884b1c5d37562e486e100e63cbc5c389b71ba3369c1508eda970f01cc5c38f2f1b773bd414f8eda9b6f3cd41c1c64d070536ce2438dd4970f2e1c69ac0731ced2e1e5c385c90c621b84330807300b619fc434924710960a8c38a8e2e970f01cc78589c59de20a7c76945c98ec617224dbc03f1e0e18c4330805b0b8e175423185511e6a19fc43588690ffe491cb16884b1c3a390c1b1927690c318c47694715807e139494945c98b9201cc3a98f471e9e3bb436a867105123b2a31cc7532a91172631c87630b921b9c77645c980e6172430686390ec63ce402d87152c5634ec2728efe8e2b1984039805b2c2e34ec33f84e510d63bfc3ff86831ea63c54b168e288d0701249ad463980e61c522e4c7530ea2092431c86830c521724b15807300b60a8c27289908b9309243a887530c52005413185c900e60fb41fd8861136e0dcc45882a2936f0d1c1b189c700b61b9c7098ed3266a3ba2430c75310c21ac479e48b189ca07c40494861938e1b9476f468380e61924341871d0dc61c5238ec7631e991a0e03986390c9a1924309862b0cc2016c1f685c704921a0c79e8f0d1e9619fc43588690ffe491cb16884b0a0e388c7248dfd0092079c097806b0052027c6ec8033091214ac112923e8d071a3c03986390c9a18ac330846b00b61a0c3b18d3b138a35f42d28d671e8e3d4c38e928c8d071934315863900e6016c34187158ec63d1a341c68f0cc211ac33f8869248e27143b8870b0e7634d448f84e51b6918e6330873900e6126c235805b0b9e17547978f070afa18c431c86490c9a3cc479a86e30d1e1c2c33f886b138a4aba31cc63100b61d4c3a882490c5218e43588f308c731b8c34788b1136e1cec94645a38d8226da039c68309c601cc321805b10c20e0c6c185a31e0e3cd431c8e1d26ba0a7477a46399c3e1ff4923884b170e390a2d1c68309c6218403986430706360c02d85612562202c40787ff107a0a7431c8e250b463bc49ae8e168c7301cc430868309c61ce432183831b060a74958880b0ffe016c7878efb0c724d7429a8e268c7318e432d87149b0717542e385510b9e126c39c857d1da63b6c3e68ee8970f0a1c14e8eb9253a3bd2430c68309c601cc430849b0ea2173c2ea8ed31e2221641438eb090c31a0c27185d50b8e190c1c1855100e6126c3a987510b9e0924430866710b218a45c38db71d8e0a1c7744b879db60a1c75c48618d06138c2ea85c70c860e0c2a8807304923bac79b8f510a6621843a98751136618a2430c66b050e3b2238ac5d50b8e15442e7849b0afa3d2c7868f310f9a42e21c1c75106da0e0a341c0730d161c149ab866b1d960a1c77640738c86196c039864309ce4ddc2ec84df1d561a0a26fc3ff07da137a039c6430936173c2e385d51b3e01cc38a8db50d161a1427186670aa2369c2be8db90f9b14cc2b08d5e8e2b190c3a8836d26aa0e0ea03872c80e71c146dd405b8966016c1c1921700e6129cb13465b8ea61c04358407380e60e0c2538f2a8bb319949b944a78e0a1d8a1c1c3831ced0fceb148da3096e367a1c1c0732c3d016e03984b307fe0fb401f805b0706383c12e932f04c619241f98f1d1e32129c04a84df82420b72253c0671d6a07d41468ef287e70e0c997803f1c1e016c03384b3094e048404a8e67096e12d476f8f2f03ea17621c1c07309660ffc1f68383012a048473683f3096e399c704864705b901360268e0887e701cc02d806300ce01941c184b3012a048473683ff003a0fb41f98e4726ee0b743238e3d096a1a5472143f39cb239b41fa83ff05fe1d4c3a885cf07f6175412483f31bf637b432186290cce19941d685871c0a588c70043f39cda1d4c3a882491cee190c31486650cb50e0e1fa805b00c6173c032823f00ce0074039875307fe1d441fd824901020fcc6fa8eb51c82137c78e86430c520bfc76b866705ca0eb479483831432037c5c344df80b601cc0338eb5051a3bcc0fa871487e7016c03383f3097612dc3e683af051a))))) (q (q (q (ReplayFast.packedGroup 6 0x419a121c243202a159484e42438ac6158480e4197832e3ff42999004832f14dc29a908e8123154c9f1855480e701cc835829920c501ce14a829120f9016e34886d70d61013601c848880030004997804d06ca016a026c001009a01cc32786830b8e17542aa936480e7000402dc05b09b2136c151404d809a000202fc419237e373a02dd2170001000e0fa80928003000402d80730d2e000c02f80911e3a3c2c6d586351cbe20346d982ea8123190ca908da309ce4ddc2ec84df01223c8a02fc00300e6000402d805f1e063c7423486350c86065c9ae962b1c323c9470f87fd04863cac38286848487194c33286670cd63c8c7948eb50d1e1c2c1218770832f00047798001053a3b5a02fc0032a423b7c03c82a3050e0a3475e4003800601cc0cb805f0dd209ac1758d9684d701cc135805e83a701941cc405f8cf6000402f8e6d05d60a8a02fc05f05d6365c14681d285d7134492a8e7c80bf01cc316800100b6368c02f87ff10d619fc32b961b25e23ca20cbc001032e0d72135c0010dd23b5a0cbc197051a0a84af1419780f209aa001c0031cbd024601f86bd00b60ffc2e783f52b564fd40488eb51bea0c2403282eb143a08fc06f8b88800701cc34b8197000600fc03484d12b5a047c26f96352bd20982001c0030542367a146c5cf0baa19dc967807525be0e5c90a84b1099a1602001c1970caa01cc371862d0d2e016c243826b05423604a578db523be11a432a805b1c3e361c341828d0a66000c6dc828923de364a146cda7099a15ca135c67b0545065e0008e6c80bf000478180730d2e016c2e385d508c63c9470f8e1900be07bc1b185510b924e12039c00100b6065c7818f1f0c923b5c1358f1d06da368c01f8263068e0a3479186e7053e3bcc23183631e4a01cc70c436d84d63c741aec2a11dad0a3637b863884d7192432d4197849211cca9081971e163cf43248f571dbe3af41438dab007e01a426895ad2c62098a0cbc24904d63d5c324920909a2065a135ce5f03a70a2472c40738c62387c3bd87ff0c0e4c3a000c26b0b1201cc24d805b0ea20004275828d1e1636ac02b835d0c9a0db4a038e210e6a13240e9853506ca07f44048ef71e8a0a2c9038ebc86bb01cc1468f0b000209ac2c4849b09d6016c2e385d50aa250dc7a1428d80020a346cf82a11da50a36039826b0b1200043a882a3051a19341b68365280e1cd2146c26b0b1217542e3855100e6000424d84eb00b650dc6da82a11dd1065e6d782a11dc500061358589070601cc73b826b0b1217542e38551007e016c1ff83f50cb2585c0008f0f032e4b84726828d0aee16ca146c00110b1065e02d880b0ffe1f74713885900bf1a0c1b184d70c92137c9c2400184d616242ea85c70aa2126c2e7800100be05f42b1857f032e09ac02d8659051a3ab475885330909017e000805f051a3ab414f8ea8851b0a341448ece80bf017c71a82891c71017e01f83ff07ea01940f493250126144408f82ff0db61b746f485071d85000613586590b1217542e3855100b6000402f92e1101e21242c285330a6e3c4470b870b06ba0dec1bf94bb1de2183434145858ac6173c24d85890baa15f46af405f8b9e126c13585890baa171c2a880010afa00fc1ff83f500be15dc7278561032d15de0339325072a047ca708eba832f35d46af87230a6614dc66383631c2d017e13585890baa171c2a88001032e0a7c02f41978b9e126c2c485d50afa3bf43e68ef080bf360c77540018cb209ac02d92f1240e00049708576800319d4a5d837b0baa126c2e7826b0b12481c2bf92f10e72016c405880f0ffe1ea441e859f00be271429985850002065a2cfd20725e215de71d829f1c71065e2b1859f1ac2065c2f29604890b073c993426b84d634d46dd848509ca09ac03982a28a07140c41344859a6a15dc242805b1a7234fc317865908d617942fd885310aa46348cb875d0eb60f641f087570d1e1f2c4348503104e1c344c787708aef34d413585770c62218414f8ef08aef36dc135885906da193432c826b090a016c3a888771dfa3bc470a80370e5a14ac24487fd248e1c542bb962f1c76157402f84a28e2b196424d805b07ea0fecb0e8ead09460a3c2ae8d9b0e961c541d14877853e397a42ccefb053e3ba2135c48500e658ac1358f431ea221642d9cec705123ba2135c4851d0616cc039805b10b221dc75e826b1c421a0c1b181f3270a19242e4891f1b5509ae1358f0a90ef1b7472c88598ea21c9633a83970e911b761448e5e84d7387c3fe86dd248e1c9432986750cda3af47a0806124b61574135874a8e4b1d443a387490aba0e5c92d8ebc8b93139426f80948b671214039849b00b61d442e785d51e5e3c1c79b86592c563cd42d985c91c3a1a0c306874724d21d222e4c49b0ea217542e788591d72018470f87fd0dba491c92d855d10ee1d2c799826b86f61b3c13545b39e5e16cc6e88f0700b6171c2ea803f08c6154479a85c91c3a15ec1b181ef2aa9172637086310e4916ce3708f071e5e18c402d85c70baa144427584630aa23cd426b87251c39135e01f836303de53ac0bb448580e6126c2e486e1170e135c2428f2f136e13aa242c4d7170e1724370866100e611ac02d962b09ca16cc4418dab1b6a18c433f886b10d21ffc923962d1096361c6c4868303e64d842958484910717245c384d70b66) (ReplayFast.packedGroup 6 0x1c148388295215d0d9e1e59440806723d41b38033138113261b384c9138200cc47a44c98c260054130862111061acc3b194210c9e263c87a40338bce00cca2688c886ef54dc8cf43678ac2184c4e0861b1312022c1b3899f126e2724a1e858918410d9e32789c112c2188430986b3002a098431284c906ce16242d585fb0e5a21541bb9197127e0c8c14c90dd04a625a24c4c5610a2524a649489891062264a6fdc6b90e0d26ce0fa81e90b05158628889c1132215842c489a5127e50f44e8496793a2259c39189b286ef106c6d983769beb11044a3861b01ee0c1497d830307d248a422d4dedaa3e4c7a6f4c635090d379647185991365247e21d9448898f251c30d8473004e007431287490372160c263891e8e3b1d8c230465389da129e21c86cf01c220821f9c3ed07ea116c38e86210c261ae42538de50ca637a42398471023e14441f9898912521a9c4c94de9928e0ffc2e783f50c36007401180ff020208ec91483009bcb0fb41fa870508c1194e32987051e99248e00a8023023a034a38ec6210c261ae4327871c894f188430986b9124637a42538ded0a0e37926f6c001128e3a8c7a082951dcd248e2398f1f08e6000474b8df5128e3c8c1ff83f5060a3b5c16282e9124537960008de5094e37ec14a8dec9c171dfc3ab4d8387fe360a702c5071fcd38064bd8741137537f68e788309bd30fd41f684609bc70a4c13e82951f11251e4a389c09baf000416b4dd5a19643541438f7a9ba343ec14191149b770ab4a704db988820834309801511ca0ab416c8eaf04c536de3eb95eb0ebd36d61e492189b670fbc8e44daf8b82161a407c41b101d251e6d78fed0dfa258435e922f0876245c6a8834e91a3251c4684daf8d7a26944c385e31fe136ae87090f30512434a6d3c41d275e548a6d1c5111321202e238847702c2202a6cfc3211f7526ae7d289ab1f55366e06d93ba83d703dc0f54d97aaea1f5a6c9c3e9072a0bfa6c4c42d2bf5361e1d79358935712dc7d9464f8c9e27244a186a1135507ce0f985589b07000416c4d8187d2497a1f9c3f32c313586a268dea9a6b1054163821a98431a141b34b8790a621548c691970fae23f2472c00107fe0fb416c48db8bea526a466c08b0a2522d645a88e511b64ec4466496f881a48d2482c5e71261131e263896f030e24124c5cf7d06ce262a4acc5e7081658322e4c4710b92424a475c8eb006625624e2c4b31389287618f899c938b16dc2b049b7a466113a464c8c928c2250a4ccd5b710a9263e4b38253127d251e4759471128d25862f285e3135524c62fe91ed28e1247e81a90330a0e3f5a486c8e30b2626ea460c0cb10b2087a441c6130c4a1cbc3a6872c90ef0004998486b88e617dc0d194632bb921a6129831f21a921860138015084a032cabd8177043d2166752932c9093184c312872e907b11c423b956c901f0f1498e480b8bea15623bdc41b0ef5202625c8f7090071dac11a4801a1be43441438f7e8fbb0f2c04b47cd881a4fba3cec4130f3a38b23e5c5f72b411e4604582008f1346f410c477b86760f141b94771881a528a1d1c33b078a10f41d145c988e6427c2e484b721651cd68f686028e2b215440a93e68dc710e4916437786ee07cc1b846dd82fa1ce42c146d7a32608aa349d0a9212614d480446918e72500233fd22b0bf5196e3dc88f88cb31edc1eb434f869e274232bc34f1191194e0008e9f1e7a0a54771464f8c9e267c35389368c9f1a7434f89308c5b0a5413e910c8ac3158431684bb096a12cc30d861308e21a24845464d88824db231cd12121ae0b247e6462f887e4942316c4710c5a11cc843462d8ac212d426084730b92425a303c2e712a91766223945a8aef170422a456188e64254259861b0c261a2423890a1096e4222263c18503122432258d141097a131c261914284ab12d425d8fa2807300e412a448b89823ea2244c4331f4d0d3e01988f483d7111c11e408f8e060b62019c03308e211cc84385610b92422c25d9089097e3dac259801d002a4194049847103ea0a7c83b40338ac21724259801d0aee12e425a84b721423dc42ec907d006602ac09083dd25a61ec43dc900110aa228430191a5069e12c2019c5610aee12dc2e484b3096a428425c8f710bb241f48598027003a00540118fc10066181c31792d303d6023c80090190386049c31684892a1a200c245462f8ac217242bb84b71f8242cc310861320d618bc15c82c721561c0c359462f8ac215dc25b85c909723dc408f8fe120d642cc7e08607006612d4013801d002a008c04d87911002122c316c8550c062662245d1970912469431b848a8c0f188430984f921561c0c35845d9803a005400145778ac211cc2e490970982270430188550aee26922e4c4b30c36184c34445b3848a091c1f1459f81be29b22c2c41b0b030cec1e28dac8aef1ec48cb83dd09f2373a2b0c9c1132215dc2b08511134a15cc4e34577938217cca2683dc8ac315844614573883258522b0c0b51349137e20d846089af10bc22744c98c36184c34244b19182033c4b044898f62465c3ed853923491216a198dce873314e4245439387264bba1c1c1211fe50db6348869306090d96033857a86bb1484a0493ca80ab01543c44309a08a41a41498f6e85d7107c9cf42a39f423e3a14cc4170d3e17943ab428d883e3772135d097052a)) (q (ReplayFast.packedGroup 6 0x1326197923688ef005422182ad06761edc9e1821107d6523c014959f2a3511ce1fb83e906dd11c600a80c710fd0d9e559836688cf0054324887487f300541fc802a86cf344c68c858f156d0d3e829834f1ee20a1c82c434f85420a247b24309877a0c7c2294015802a13220c6d3b7231e48ea0b6c3af2aad02761948452802b00544e0836702da11cc288818d0c02214c8c9918d013a16a436e8624813b0d9c4e0862522ea02748f288be813b0d9c4e09401085e1594a2588c2802b27040b6847108ee027400a418d938205b42388477013b265c74988f6802b27041b3834f0c02214c8c9918d013a17241b389c10c02214c8c69401232618948ba80150aca26ea00ac09d002a0c2204ec36713821804429918d1fe205b42c484e50b52138c31285a306ce2704ac3842f2b52016410394010cba00543b5847308ce11c439d818d0ad615a445989c7228a456c7d593190d7e18c4017809d280918961a789168c27101c9fb4561864a26721a7c34f0ac2184a30dc44503420f1c9ac4613869e05b4435801502da186c30986250e8e1d9c39690c7218a38044b3833b078e38ca397c0f728bd15863a6816d0c261894397880a8a0714642f085fb10a6463441a875d0eb615b41f0850282db270445d88f50ac216240b688db1bc905b62b08589109237940b6883c8ac300542b0898691c71fe43b848d1885e17944b745618ac2230c4e888c9885e17942068329246922ee109834e916b179c2ff92330c0d220e983885490cf03dc430c44723f51f7620387dc8dbb464c8c691750dba50023eec3bf089d1ace367922c8caf111c9cb464f8ff2110c6de83af2a2118deac3873705d248b2310c5f703d51726217847328021ce42c1817d22ea4f6448845618ac213264c884c90b91181e20584d68ac3132428889470c36184c34290c12166271c3739074899300543b34367802a261a184c76b21510a8e20c821c804f036c184401586ce270400a860110a620748c682a3004e251c26489091c7e23fc93980db090d13261b389c1002a180442982a309920d9c4e08acb004d13268c686c11b6d0d9e1b380271382177c2f385e31c2223b2263c6b105b500561b389c1002a23dc3008853231a4edc6fa8954802b005431086130d6211040138367083a116c30980cb2c26122634182da890f1b049e24367802a145a151c015138d07ce1e29222806710e4b0740239fea5544898401d887e476200ac0270c36184c00e80150c4a00cc0f982a30e92481401184411be64724700884904c60d9c4b39201069d008e011861b0c4207cc3128613179a00741519205128e121c1848954890f007430d81f3054648144a38fd91fca181c7ed42a3806657dc01341f38066009c20e89470c36007421f91d9263e2012011c033004e10744a3861b263e008c21f82ad1e75008e4e0861b0c4a009c20e8033263e1d24309801d002a11c423b9205004611046f9845b239238041318849054617041b3896703e615421b3d11321ee09f489942a38c36184c238823b2ace520c0f285110aae1a244c54023854600cc013801d00460d9c08380cb2c26048c38181ef26590d9e0138033083a4c7c1b3801d0046041c4a38fe50d9e23aa1b3c01d0c36481406d894711d60c2682e94dc854700cc013841d0c36184c00e80150fba4e7c13b826320ea418413e905084cb032c16b41dd830a1222019c1dd0066009c20e843d08b6548c8c489c104ca23dc32b860110a621548c9918d0f62167c9db891711a21c0c6dc42659382077400e80150066009c20e843d08b602348c4861304c60ebca9189470c36008c4b0860110ae1eb4132946301fe49cc13b8705248909964e08027083a243418485b10bea115409b88e32972230a019c265138216241b3803284cb27044b0860110a646349db895511c6009c156897b1382251c30d95fd122e110479d41dd9382009c4a3861b08e61894238834f0196479c4418861231255ec2e08749138a00cc0ee95e11c0245948a4912922ce45ac7e88637090e1c0c85c41dd804e0d3cabd810b8a2216da019c4730b121322013c34f004e099401989c51b460a8a013c10b04ca00cc4e289c10546107c2398027003a0054011899103ba034c78488b501fe584c2e081772312131c264d5e112190776220841f0066007400a80231e121704762939f0e0a49aa085c9c1054609944cb841f0066186c0138015004616242db84e509c614440698f09116a584c2e085fb026e05dc42b87ad0216110411d8ec502fa39ac1d78363245207747bc8de305420a1c867410b938217ec42a9197006622d400a802301a6007407f88fd2bfa042c8c488ba854724fc4e08265132e180442a919713a20a644e342658bea479c49182650c9e184c31086b905450fce3b18d508547251c23990b51fc6141c84c4265899217d48f3812101561d3430989c112c2082c1f991bb006611cc31284710a221cbca4d85890b6a17ec2fb8855170e245c8cb89290b921c14151891f134a17ec42a8815002a184c13284730ac2250ca328507058a410a2b0d43d127d13262fa841f00463c221b3c9c10c3618943a483670bee243470090a686cf11cc013801d0372160c2fc427f90ce09fc148829504fa441a13fcdd104fe43fa130c3c9034237b2019c0150c26098426480331c1a220c1b38967002a184c13090c5209a) (ReplayFast.packedGroup 6 0x42c2726d2092139392e7258f7509b6485a725c4d9054242c226cd07309b205cc90b8f750526413a001c00321053926380863e9c8f152485f4e4384fa41ca720c60d092938f637d86da932308e411b85c1132138ee008800d037d38e601f93489c6b1bf43b44e33841e24341f54e2f885a1f724e3c44307ce0d041a1890d138d389e20592349c430ec43c44df588161fc43f991930f6245d40e482189b3716242aa49cd9b424f5a4c3c58b130d26de10694ac873300dc1cc4255897a0952458c03d116126961da952892e700049a7496f80024cca0e9c03d03a525a620e94f892c700444b441f3887a07ca396c4e90e5907960f29360806b0d4401a48c587e223124a9c001266d24ee26892549253110cab749198c863092481c42312dd23c61f795be85db10c4176435b80020d6a473c74d2ba5211631e884486c300041b048c587fe24a245bc42d0ac1222e4db85fe8c47269442943bb8682066c93e4083802600944a9939f087e0344041424f92760eec445841d2bb6093412482d7116e032c31186150d62254c125824f0882551c46286f5004e389a462d06105ca3fa245bc9cd049a092420e82d70156576c34b848511e1222e1dd89830626254a127c697037647141258e591d120b9c37a824e87770eec4c1893b0496007404188e5083a372c37a8e88877724ec125824d04920ca41dd88c5081a10bc4b188b7088e0c0435e875f115e1fe4710844e8777093412482650776102c47843bb8492093413283bb12c6239c48c842f2792229c3f994011bea113c39c8903075e222a132c42504c9258e195824b0492366c4b183e508860ebc1db82850522576c13f89730dfe434a4b1c9631b79366e125824d06020bfc35e8d9a85d329b417487d69b97188c30a8dca9c530cd4a7f4e1d804e3872713cfe505ce3f62711c5f110f136ae1258dab1c464414141912c9c4709f414a91109c430a44142903c810710fc0414e1d9fb23f941738fda9c33102cb034e17885e48da70ac4110719384e37b83029c17102c2f882189c031b0c6c64df588320edc227424f849a093c73d8e7d0805258e3f89193231a189a489c3352765237e2f2949c8c4f29b4a7b87d68c4b566c3fb43bb849609342238de483c716644c441b98bca52d2010c021087a258c312843f0882006c01281e3079606e46fa824b1226254c46f8269030a40aa0f1c627004210f430e874912c6189421f83e5049e09241b78e01049609244a982692192440c87d837f07760a5c81588df03c63e0a700c021087e37d64a9830b1275258e4b1802092ef092c12490e12c12445a4b1c43d12ed189601086250882244a312c0210c4a10fc4a946259bea008421e89770042109c4b182070c4937d601084270f7a08bc21f86230c3a092c36f802693431b3c07594128c4b0cd4aa5893a81a71af401182e905ce3fba010d5bd134224ec1f684610ec6172400980210c4a14440694ddd8bfe47b475349a1927637744e686a71341376630e86150d0920064008dd922020a047cc4de581ee0bfa6eec1bb1bba47126f1d0cd051243aa6d5c24b049236aa6eec41b12c6187430a824904964914342824d1276094c824903f0de60c2c180895281070934127841d2bb6020c2014dd9852609f47c54897a76e45fc44b4dd18f62465ca8691b12081372e35895da9117092c127888a9b8b0cac8c14dbf87c636fa1c4c57d0afe1ce40be83889b874aac2294db985920b1c81f446788860ab4182820b084a100c1a0834308ce0314066802890eb0c1443a82fe9b6f09547cf4d83860a53bc49f4863aa6e214a068c00107fe360c16b86f510c5005e00b800d01a1368e6e1822c9a3317c405a8878999f17ac3f44cb7830e164cad44c21888e03dc11b4bf78bc610b45e6c6a713a12eee3c3859e970f164c2ff4b25847a49d44914969803e00644b44ab38b2636424e8c40d27d21142059c40b016651dc75349c98bc21dfc7164467855a119a4e3c2ad23f6119e17f91c308ce0b5a3c4c40b0f12181a4e2d19322e9270621784070be654b24ddc7b1232e1f6c8dc8754934b464c91d499fabe248ea4cbc42f1579022604480850051264e11e899187ca08924c7c3251e02510a29ac3d720c5013631d85350099262e03784aa931317842ff47a58fb61e941ee49878a3215ba051c0a308e9005600a919a851b0054146497b802a4a7a4b7c0152bbd25a600a95c892cf00547f54961802a486a4aac01525b5251e00a94e69287005497a493f802a487a49bc0151e5924a600a925c924700546ee4863802a218a43ac01510e91ab600a86ac923f00547294917802a51ba0b2c01502c9244600a91fc921b00549f94909802a392a47fc01521c523f600a92608c53005492b4055802a18a2014c015005100be01784b900a908d63b1823491ef047c9fa48f58a9a4882476c5e51c1514fe28c85eb0a7d23ae020849291b74c541d382729187225445fd18d276d22ee3fc88b38762541a43fcbf1164a02f46584849909221ac5f7869d17ed21ae353869f196d212665d8bfb0d42333a41ec3b92a79189600086251d1e372c1648ee29017474c5dd472d80ce4b6235fc66b2975172635f85c91ced1afe72f8001052a3952318c5f310f1189600086310c4a3a7a318c2c505863762312c2c71b89172674487050d15168e09094d48b1f102c2f3944d0435))) (q (q (ReplayFast.packedGroup 6 0x8a488c46908da178c48843a382fa0064037806d12de05dc1d1896c92df11a423590870a9a42524b0c6a70a0125564df846b08de15bc3c088570bfe178c4d149478bca17fa4a1c083259124fe20f84410731248e4df89230bc211bc2369318924714ac2ae890388d211ac7378e691206398a48fc44100464bf248bc0ab122313f440a9248921b4b9429e4903899616ba1c5c2690715198e237846b0cc523664ca8e0d11b116fe2df88f78aca3722339d45d03464a5c29083798afe19cc1bc487388d211bc7168723249d198e331936886f70dec43948778e96000a439c74b0e82000a42dc8310d4e227440b850090431b0441047c588d611b428545bf840e11bc23685bf0f8a08b2426c40d1b79210604581f8905304dc1004807811607f23ffc69d1b9d1ff62f789a28f934e8441445b98bee4f2a2a1c07b078207822a0c5410b72150a316c62d1bc51e4e395872902c91e362998a888f1710bc15484091b7d1cd615683e706820b648e1804500511bce379914d0972456a379c4c5097e4512174d193231a0ba2253c5330b76129a356cdef0d2b47b470a46778bde1802331c46d08de1fa20f1ce2d113e20640f14655884a032c8e1463b881a3a64a4e46358c6a0ed41dc8ca88c6b2a7c1d88ab88c3b34dc2cb8d5e8c2b0d6c98280a88aef33246b187231af51526167823a85830684a2f81f701de03cc04642bf87be0b0415f92c3043514ce21c86cf245d13a66d485990e69139e2048e1689b33e6c145910489ab38ec99c44d3856602a2261c02902e205dc06293988983109411244778fee11c640c81d088cf03dc1814013802638ca044c01301110e7e00984668733004c5924383802611da1adc01308e100560098014851b004c14642f9802625ea16fc01312050b4e009896085a3004c4aa42cf8026251a127c01312850936009893e8497004c491424980261ab20b2c013123d046e0098916811b004c0b240838026244202ac013121901360098054805300a4009c013009a1c146ec40618cfa436a012c21f04420f94011c5c1047500861498f8c80370a1c7c0401380c2008420e95db057209341258013003609241278dab12ee19e401281ef011a372c08d80830de6008a030c061049e0c7c4c140618c3a185412582491b5619e42738688809b09241259244804b402c12582490cf225dc6d5910521c2187430a801b004a1a2495684b309d2135488e912b2246013403086630ffa491c97084a3253640c42ae913703d24af2164c4071c2d09e621c91a0849b093412492cb0041090e16f821e8467531c88490e505023e720e8c5e50c01065e8c69193032e08b20e2c5e513a1065e9f68dc882233824024855681fb41d4052cf77050e418204dc25712cd01fe1cf839b080500b609380590edd000e839802d216213648488003098a3dd425b909d00d2130485384b300fd01d62bb823a80a702ac091400380a6000c7ba4053805a392c8584003805a42c403a80032172014c82f8067013642fc01690b11d023a0c324803f26ea41cc131887705a60b3c14f8677210642741ad83930a0e3aec17c8fe6813741cc01690b11d023a0c1508289052a0a7c7ba905f209e420c01f82d304f1000e01690b109b2424483982a105120a5414f8f7520be413c84180031f8a176c6f48e471fcd000e23190c300ce000c7408e8305a209e485f809b09a2427204dc02d2162195400184d9212213941c190a7038607a429993272039000e01690b10006392c7ba4003805a42c40018075a09e0a54839400380ea014c82f8067005a42c426c803f20e60a7c0019083214e118c99c83650486155c0cb85831a6101fe14a8003007e413a03ac0530465015e1a0942480a700b4858828920e500b6016905f1c86015c33290bf00a63dd4968909d007e139c47b8e0480af014c7ba84e726ad014e016905f050e41ca01bc06b014a03f2016d073005a413c04d82931ee900b6016809b1eea3a048398111021e3f147f3804500da25ba016c1c501363dd426c909110b6401c01b907300ae3f9c029802d100e1e3403f82930972130c827909d09a6429a016d07301363dd40168695217100b604d8f7510b6401c33584d921223a0431a802d214e138c44490c30732387c14984f90972413c7e2909d008a01d44b74057838a026c7ba84d92122216c80380371d0201b42a49353217e427425c805700fe1e2c3ff8e1f2186392485c82931bd2413c7e2804512dd071604d8f7510b6401c0e881c521064a7480e409b90b6401c3358e8112a6413c4e38fc50c763f9c2738d99217241cc16484d9212213e401b809b0f261f244448035218518ee4e38fc509b242447408953209e18ec335885b200e152483990bf09ce366485c84f9109a21cc42088890732430a4e3c06709ce376a42dc85b1eea32b4827935d1831216e4e3855d0e5a139c42d90a70ab6090a4e3c9c726ba413c6568f7509ce0d92656c29320e51a5626c90910e021a5431f90a71c4a430a4e3c9c71eea30667279082938f271c273855a938f019c6e3866b2976110c9a283a709ce00f412580670cd652ec1a080291b8e3a044a9904f0e5a429c26c9091252a03c44e38e4d093612d42c18cad04a63062727c29d20e5392e15090729c87390c82744d989b241ca119d20920bd000e14f8002814b040411980a489b3392c82784d9052a) (ReplayFast.packedGroup 6 0x11be4298dee88db11dca62446b933237ba234c5f10876388c6d29146880b0d6cab4437f8b56201a002c9bf000a179c237846d28da3d5211fc3c51cd5001600289be837317dc08d823e800b0014479410184460f94a2d4005939e17940028469020226e42c9858b08d610142ba899511b215bc3a6920102c225fc1bf895b125e10bc7318e07064a380c0dc83511ca115d62f289b908d615d4900943f0156216c49e45759372162c4d8456f932a241c45e84cb844650fc1f383e5018e03042de446b8b262382202c46f08da081c412843b0b7d0dfe2f2846f08da209c42981d082030dfc2f2846f08da04041119201287e3ffc1f2840501561c6ca2d8755112a209c1038d3682030dfc00285891362132c0d1945b28ba00941f28427088e11ac0378101013e08942e1907b0e721d7423888ac88d711bc235846d0b061ce43ae88a71cd2333a280c09f03f2521401d80288997162426591ab0b82170c48a85e508de11b4103843b0fd2229c3de8df0899714042f2846f08da209c265456d82be2bec286835b034e02040fc4501840e2452265c8951c5a2592012c02528ba05740a889d086ff0014470859913621d341bf89150bee518c49f89790ece26141e883b921090dfe2f2846f08da081c413919e85f317dc29085f5041608e411e899302360fd496e4005800a23cc4df89cf0bca26e417c84cb06fe2554465437f89961794a3188d306fe235c32680db0bf6214c40e87c486ff10d4237846b08da4c6455e89031cde39a41bf85751c55132e2f2846f08da271c48a8df30a010f6e21293c6804b068ca2d945d004a0fbc1f280f308aa56241ad42f993721794234846f08d611b44aa856d263217fc1ed8855232e1d547318e6f1cd2132c47392171ca248c417c8e0706a224020c9c5f50a42064a2b6c9850bca0f0c48145558e361dea29dc4cd0b6d140698c87671d090e8e0be822a85f317dc234846b0c9a1104b09809f04760be402390890aea421a0c9c5a50aa9008e418830d2339002629481ad02ae4ae2002c8f3004614042fe87fd0cc60e8c4df8005117a11a423685fb287a215400488b8800b1ff40e1846908da00144bf85fb287a21544938009902a1094a1484fc800b0024002846f0c0a1824235846d081a25544d189472632240c429885507c2207441a9197246a13242b6856f0eae0dfc0c987a710de1aac488810d0a150e8e4df86632c2638342fe87fd07461ff429d846f08da1f2449189068f934bf42e0846b08da247c220883a8a7714ecb0943a3815611a4237846b08da265427e8813106a209c2b7820702fa0e8a331c5fd02be0584331816102ba1ff4234846f08d611b498c8e6f1cc632b4734466390e626ba2fec46908de231c4d489c30bc617f409b8161121a26d22fec9c30bc611a423686630bfa215440a84fd016e2504212821e8cc7270c2f1853b88d211b448b4501804614ec7069201044650fc1f383e5018e03042de85010ffa26a42f189c28a0302ac234846f08da198c4e1899b121e24d410386a7104e204c280466392aa198a0d2c19b034a0d6a331c921123516f69e789d1049e08da29dc02312f614ec2ef85bd2b1a46ac3e489c28a7711a4237846b0a7604dc0ae81510cc6246c4da8a890a7a25f441688350e8215b2331c53b02a2057409b846908de11b4331853d105a20cc41a8817121602ac06587d3120e258447d47d38196030405589d1049e4bec4908c190fa6266a485c15f121621ce439895e921705440ae846b130e05f448a883793a22642331c90b151225b43a086628a7711bc235853b135e26d44858995106e087c012842502fa24cc2b791e9106120de06380c1164a248229dc8371386266c487853b018e03043e98b25130114ee234846f0a1a087c4af84250e4624d429d924d1c351f4e234846d0156031c06080cb049e24d461086a7129a14043e9943a906f11a46988837123626a449280ab018e03041278c211b52255a492c46b08da088410f80250b820f9441dc17d047a036c41d483788de11ac490850d043e109449288370ade05f4012887312012496234846f105e465c29d872312b620c449249218156031c06080cb1a6e093c610892112fe24bc4a5866305521b3c186874104f246b44b5492188d2216c4908da981b24e8c9db485b88d211b442d4d3788d211b447d885b120d34c6b0980c701822454592c24f123d25ee0118b2512f6008c4aa8b24995b132c2494b259386081c234846f08da2c948d5850d1b42177c05588271026255449a896113353066234846d124e25844bf4b25840e271c3e4c9af0f92257a4e8c0f313a12a26a2f896f13a303bc01449c78bca25524d1c5e508de11b4192931907c248d24c1c447049a08da439c5eb10e51f26234846f08da17ac39187c892f717844d84023804623824bbc96f088a17d411b823d035617341ad8615128525be079945492ab11bc2368923840e4c62331c46f08d615b4331878107c250b2011c02311e5240e237846d0bfe25bc42983db104d008e4aa89bf124615740118985139e11a4237846d0bca103498c896f1206398c73781c70a9a381a4b7c46f08da222c1f093188047107c0c3817d004611542fa83a3923e242a011c18708d211b4011890b120e17d42f1891723cd008e0be81870046062497d83a3051a26c2011c41f02d6010c48582250882)) (q (ReplayFast.packedGroup 6 0x101c45945dd834e271a2ddc22707eb031445e42f985f22eec2ef84c1018a02ac212845508765634041944b0b76162421d80df0b3e524c9de89230f821ce43c1850b0936160c038806b050e3f621ccc4250b8614a42608455019a05da003d18d1b92464c8ba88df2a9a213438586331552001a17cc2f915122ed41cc874d2b2e2f042ff885d0ff2082c53783f5174e1d9c5ec8e891d421edc5c943f5877202721cccbb5085e2f1c45d8a6f0fba2e7217cca890f1a029ea3185f7084a082c29085f50e9a49b419682f90732029c22a84c3002a0fd403785dd0b0e11d430f86170e911e363c6946315122ad46228ecd18322c94662840d0bca10bc91b8601063221743fc877118ad331620685e5085e4bb491b4c45a8c60f443b39085153e0ee464e4ab58f1a518c544834707a22ad41a383d10ece42141df83b1155d2ad61a387670d6e421486283bf135d1e363c685f7084a0cb417c839918322ad23c6ca89188a1e346954ab5884e036c55a478d923a17943b390a90b6e32a47668c190f1a32b6272807b1eed3116544891d1a56272468b4c3787e249d447e4c198bee111c11e823b035a09325e0c5e10bc62f025f2c5a928f52a265448bb5178e178c300885d0ff22f6419494c4951301d45448b25894e324a55acd0d0fc6319a544c7670bca516c213896128ba01d40d185f7084a088c54480092356057c28685c3018a1404014858900de532455e4a8995121adc8628723094e3122544c4a718f928ee3918bc08c770ec4391863a89f713b4a1884fa939f38b451649c7833a00a24e1c0c505ad26fe4618e2c937306740a881fa936b36cc38849b18b5200a4044942e935f1c8c56749a393b626bc06d8a1b28c628c421889a2935f518c51885f7047a08e417c83f1147626a408d8ecd147e244c51349a9818a02a42e284c092270ed448942f9865a0be24d1ca1b0fc628e2010c02121a50bbe13483170d860bbc71f499b882252423c3c7871dc926661c9887102ca0c024cac019001a05da4c8cad50b3235724c3d5a51ad9234e05b88d29303037c6e14957a38e09bc49b4935926a182a483d5a50fa522f60668028832b06543d4c7a9001506fe03881be917748cc6f7486f90ba101c45d48639aea2934483886f1ada218c4c088bd12ad218e43189811242508c20e8957087e506c9e6898592aa145a4abc957149926064838a4d065234724bfd3fd2a9925f6a8686068cef35fc8f6867680eb111c156842512c201d44c1824d049e3b7411e40758332054403a497b8822086a483c9071ae925e6156841d23c60b5c3248683265e155a4b6d38729a525ae9db8c8492cb11ec27e490792ca1124483495f92be331a4b2cd6d08da34724b0c4252ad5256e3b191f292af32143298d4c920f241c68e8d6d12ae256a4afc7231abd256e61a85fd1a99255e28b8863117a506c20e843f05d62484a118955855a1bf43818f3b05b2183413147798ef2211a483c9071ad925363d88fb8929711049b849478aee1adc8384941a7ba35fa49ec15f03f524860ae80cd2c25234e06f892088a3114446987f090e31d44912482b826a00a2016c87110550016002802c8f4b00143d24935800a5062005c00500151df6002877c8edf00143b74007800a001a415c0051055211e002884692670014957460b800a182a3bcc0050ef124be9db8be4924f10fc20e82ad25664862492d17b07b9248e5369379022924869bd8a6c923717cc71848639ada35d44318a4d122b0ca4236486390c634723adc6cb0eb6198428442df855a1094223820d1cc23bbc8088165060a360c07d80f905be4f0a487c32509cd0b7e2e382de837f4f0c3db81be921b10bc059486390c635b2485c6b7214922f620e890f16d5218e4858d7510c624341f988bc922303ec12548bd8ec64f3445e8c34921b29344858d7510c6243448882ad1aa211049b8841f041a245448b95a50b6239cc37e801d07260f4a48bc41f0bea49b4196845509860934a0b862e922b3544220937123661c0c8c24911986a4ec46a6490d949a2dac486841d121f228c42a81d0921b513c61a490b9aea241e2f285331909240e209961492033314a388b6890c735b45268d75179e23cc43148fb87723b42431c8631a3923ce2f291e491cf17945dd48738bea13022c7c58f12b20434aca48639ada29344398863179d235e20f843f0e3922f6b058b692722352a431c43f11ae0ab445e886303a1235e46b843b10de23842fa91e70156524a470d5a50b6241a246bc8d71aea0bcc5b548d791ae2dac46ccc352722353246bcb6d186e51843d788d3a326167a465c8a310a9231e8c48c4490e729345e78873179e063464348bd887e0ab45e88d4f117354dc237487383a2214c8c98ee5190921be1908c3490b70cec452483b87ce2292419d41f04e601c497d482d8d4e20c4412d39528c9204e1248734900f1b14075920d24751ff6276923b01d61b3c9df47d38b6242a23e4c6cf28f91f162178409276e0c348c045fd8bca17f23d3c31b085648da3bdc6cf1fe1198e3728ff08c131b047f8460580b2038c2dec7b1232e16f22fed1f9106116fe216830d156a48ea2dec005083217cc3ed821b1ce2049c0189242870310ec1039193231a0e043f3411184ba4e4c088457582ca47da2b7c2ad08861edc7ea8eef11ca09bc12444778be61ebc44a8d351b9d) (q (ReplayFast.packedGroup 6 0x43f414191249b07007c008954503713576a8b82dc971b428482b828920d1210e156841d27aa478a0e0c1c11eb63da40ea8f6e8baf17349e545d58bae1752107c20f10852e162f285e31591163e30188532326163c91e8c4318a2078c62c458f8b1e2e32069c0d3245d1c5e5468a8513922a5a142c2851f19192616e864905ad17562ea8717080526a601483f50151268e2f285e318ed1f2e15789a88b1f2e545c281e314d105dea06950a806f05dc51e8177006e2d2c69586771a190736311860082ef073401b81770842522cafa89f30c02232c52a44e183fa280a0e6d48b006e57d4217860110a646340e6875e8137026c16b432f865e385a1dfcb4f0b2e2d8a0bbc3bf147a0efc28a89a30b4a163c20387cb1b1e357442a885d0f621fe48bb878d026e28d40bb8a0309c20ebc6de4d5d877e00dcafa86008f97363c2c789a30a4200dc1df95f50a2a1804429885510ba20743d887f928e21e346ae8d8301b61f2c24d8a451b4b13b42854d8f877e00dc4f949a3806e0efc2c789f30e922922348d1f91c59163e51683bf8b1e0efc01b86910bce104430088550f62268c10d4691806e0efc5a5458f99520efe01b83bf0d22179c2c7860110aa1ec4a468bc69a9721543d8950917951a466a58af6877f14541df85e70c02214c42a918d0f6252346c785210b4a32e4a388691158d363e1df85e70c0221543d8948d1b1e54246a24d8f877e179c30088550f62523465c43bf8a2a00dc6c785a50a421d9c1df907b0e7226ac5924d8f9b1e00dc5b2860110aa465c5b18e2d16e9363e01b8b2c8d231a4483d4d83a8c627626aed4a91469352e4798b74998b129c5c94a1b8bce163a500c5e70bc22d0a4eac7672189273e24b82da86f3068c2fb837920f526ae2f18b589347343405a8b4a9247474c69f4873808a499a404d50913e50efea3183d1077e42123bad3670ca11d268e98a54898b1d2426284b71011131684b84c51ed91d26843908b097e3daa392c3d1077e525231ac2b105b916e6212802907ea16e22ddc42507ea23f42dcc15d044d149e382934c80930b7416d804911f90efe1df863519b9149654a859918f90efe31a83be898706dc0d78028877f2ab41df8c9c8933356c65c8ac703c635121b1c3450c32201217cc8bf10a507f60c68a20839b1b3c51040a7885e214c9fd885c8113280471689f8806f0224053832d006e03360e68e36806f029c044803705f2291c29280cd29521d342ff885d0ff205de51e8a0313be38bc51640cd8a4a291c1b140a7811200dc17c8a470aba51d405381c328ba03342ff885310aa21748c991970ff2280c76a8059231a1f5c51e800714a9029ea3a87670931022601b842502ee17d419685a5014e38dc0b08fff0c96089c06285dd011249fc389947b284a0fd2044c32d084a17d40b08227018a17747ff85a515f6149c3948089094a51ec03b872503f9029e0bb85a5065a17d417c8425014e1d3493684550986129451e8a0313be28b421687dd0dba1fc2053c0a702ef0be4523817714aa47e42dc417785f200dc0bb945d140616a452385bb094a149c2e185c11bfe467a2ddc03705f205dca2e85a90b761ce4a3d92cd0a4d16ee5018a472c09149e212815f15f616ea266c5c3268105de5238527295205dc2ff8a0310a646343b390a9019a133484f85070fad149e0bb83638bfe21743fc8a3d14aa277c3b88a34806f10941b182230ece0be401b85268b7328b47168a488a4f1adc8628a4914aa1c8c516403786c600dc0378afb07ea14321b1c03700de109412582f902ee1d9c1b184998b6e42a21b1c2f902ee1d9c1b190a8873305dc6ae4363899a00da0e6d3e31ffd03362ff8853232629b450140378a2a036c2128037019a07341b18e370bea05841968fff044e49fc06285dd0b050d8e17c83990bee1f2c8c881a306c6258429385290b0603143a4808909310e6650193bd0e72160c0be822b14921ef48cb89cf14a90d8e3e585c30981073601b876705f210943ba8873039a01ac12541cd81b6160c2dc873924c642a480f80631eee07349de89d4819b00dc3b382f912460314066836307322bec2ee850089331834333849909d50e663a6876705f20e62491c50d14821dd63b38399a15205de6a58a48806f036c3b382f90b1216942d495d9006e03344d589a30bfe214c8c98a6d02ee0e644ea8a012a6227e21ccc5892bb217dc1cc85870a52093451e842f0d6628821ccc5890e72265c51e4177819a05dc1cc8775124628f24d1c0db0b120be42d295d9006e26ac06680c50ece10941b184551346170c2e094c893570be40be89ab1989268e50d8c1913450d8e168806300da3ddc830828b210a0d8c1409050806f169401b858905f2357652a8a2d1392292201bc425043e0be42d295d90b52162406d84c10b86170401b89a30e72161c0be8cc5a88e280a4d1c5ff10a6331421d899713f900de26085c10b86525c0ab816905f25764212820b28c609344d18923250600da50dc9972232286a6a5c59913bd34de21787dc9a63383c99784ea998b46343ae4c4d8002532a622c6cf18cd2ad62178439189926ae0628ab48aa34cbc9a385508de71bcc4d54b259bee500255ac0cd02352a262e280a8938f48248da91d89247161c491857e89e7149c27949238b121ce44cb48bd818a1772459c3291b1d1f066f78bc68f1b) (ReplayFast.packedGroup 6 0x25344c2860110ba1fe464989b3878621324c9c69d2a9926164d18b95085e1034300885d0ff20f0c227494d952e29a42178ff12b2a1804429885510ba464c8cb87f9045a016400347ef86561fba467d1a50e161dee1ee8dcf017602bc34d86a30ef1120e2059177038e36f21cec037073a06345e4439d8ef60e721d4c0170751120624184810ef1220602b835a8637114c6c38bf8838b0c6c34e81c487530ea451c481399be20c45fe4727956248f466946cb98ce0e7668680370bc60e74300463b95d638c45cb439d90a6464c91d8bb482d3178c2f08ac081a300cc6b3403782d2034463a803705f218042f287c5185100de01b8533027356ecabd958c81a305a406887450272178c300885d0ff2324c20685fd0ee22f742178b250fba113c22281b50e72361c5ed413994e617f454b40d182d204e42f180372af60024a31842f01a20e7431287dd18861dc4625439d952e2a34542863b150d04e62ae8745073a178c300885d0ff204e458e8813081a10bc59287dd089e11140da87391b0e2c3209cc5e30c0221548cb87b110a613b42ae820522ee4a94718813919265534a4e88270d461c343bb88810e4d0e762f18a59119e2a5c10284ed1fe22c9430086c70d96214c42a88270f62465c38791772a9a527409486a30a620e7249dc4210cd924c63b88cfc90e70ebc3364813963a1dc4587480d86261fba3a2c5e30ef5184621586108ddb29cc6f58a588c230c344ce457d85ca44221d4ca3f0bfa28321cec7a1108d05a60b48c66868721543d895b882d35674299411b8d420d0a068c5f70fc6036c11e823907ca06b40d9835b01a2087c08d803d0245008e2068022801317dc0048169018e03044e8811b047105a62fb800902d220dc08d89d101a10d8633f93b682d3108c0b4821e86870c4437640dd8bc6283a068c23d07e22a244c94017806e1d1400b93cc81130ab406e4017806e1d141b0941b1be61d8c21f82ad002e10740e980d1079206a4a1188710752092447284cf05b2100c31794c1073a4cbc04485210b4e4d0a044ca4701121802068c0370ec61d140e983611be6506c21f82ad083a0d0c929956501a2100c1a284db8c221864156857d1e750d0e01b87450ec60d840e9941b087e0ab420e92730da61bd41a1880d23c50d8601b8745002e074c1b084db28c608fc21f956514063f5413692631085136e292921886c300dc3b1874503a610fc156841d09b639ac1b0808e901b0b64022956329c11fae51b88a313d5136e01b84db0e89074e0dd81d307d5022642988552a6e465c0444745802e13843a287eb006d19b68cb866c8fd711046c185f7041a1074326927508b64ca4a6b88fd1b851d163a2801709c11d1601b84d9883a36aa0dcd41f037102260448a04850b0a1488b9109050e3e72142c4d9053a0a1236fcdc125ce0e542c146d585364382336d3d1129906e6a548f17037109ee8fa827a80cb485c3f582d8802f00dc00b93cd00c9043e150828722210436150829321e5019601b8017083a1184220806520ea43040818fe9021a043c7e38f77101a1996283909e8aa7167463642b191fa0b5a04acb7512623342032c017006e107403280950cca361436f82b105ba0b642a98096812b00dc00b8065012a025c20e937d0cda24ec4d94095806e005c032841d26fa1d12032ce3d002e00dc20e95590db619b43a2809512761b5497486f709ca0b6c2c180652abd1b5600b80371aa21b523a2d3e1069d19b643d866d25311b566628683ab062eea2d2c5991a8915d61cb946a89c710f4438435d8b3235aa06ec26d01ba0fe42014017802e0d7401b8db509c50d7601b801704b2138ca0d8df3087e0ab420e85752aca494c42191f706ba0d1430891d70afb098c37a82d88aeb1074a0d82ad087e5384006898489c700dc00b843f055a0964271921928c646243b185252aca210c37e91f68a4b49cc317838f06b90e7e317826d073d0ea613783a889c700dc00b8259087e0ab420e921909c61d8c26d83611dde39842ba888489c7005c01b82ad0c9a1d8c26d82df0e064d2a26dc3d3243113462f18aca86c700441b144cf855a1074439435d86861b4c3b14343887e0ab420e92a108061b5437a88e484b306ec26781d38d2e378206ec34304de204a00bc037083a145400b8df30b52145c382931f294a49141a784db09a236a422d84271b7e148470695bb141e1ce42be85830b82074ca344017806e107428b870311ca005c081954529ae08342fb84411b5630dc757845a802f145428b8705006e10743268017087a462422d80dd1b824b9c1ca82590b050376271834f248a2e3426d84d1007e4d1c99285830e7203744d195ff0a49005e01b85150c9a005ca5282598b4a36fa00bc0370a2e145432687050e06138c1a7924509b61344a68803f2abe160c39c874504b22e3406e89a30a4a0d743a68683002e4cb26e1c36105ad138e27284e3069d36feac686d88a4b565c3c385248c7b18f4a874db387ee04d447e4635a50218d26d5c4411be6518c1e9845a9b5300fc1e589b30e8b098c346c6110d191b665dd8cc48aa70f2ca8a41b9a952529c0dc43a98e8a0ea2020c041007a154a31ac6350db1037666280dd27791ac62528076835f0b7432486b080af06bc02b4d8f9a022f64afe8ae28b1f163c38b49af935e2b8a439d1e310e60b62316c62d21b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f439c86bd01b60c0c967810b0b05268e06589a295970d1c1e9472b887e1cac9b84abf8dfa0c0a54bc43b087e4dc420f85e32312282c2758a930bfe21548cb883117f2078c5424a938bfa00da542c41311da1a9c61744eb819613aa505c41f0bc65804936835b04da03d418186bd245d2526429885523261ec491e8deb180d13a64a484e916e92526274894917b1281e42a87b11bd62e024ccce311bd62dda4a4c02709d213442379193129248f46f788550f6237ac6044949804e1344aab83c51bde178c42a87b111eb38c46f58bf891d30ab445c4481830a10cc24048118cba233a274c0270aba10fc4088339867217f42748b088673178c2768def0bfa214c42a8b091702464c8c687b1232e51b4102841929d210eca9b8ed51b9208648d2870d0256082415381c90671204620e843f1bde0ab44298855114654dc57b44eb855a22141f586490002266223cc47909d51f6627585128fa34fe49d1946485e30c44154843709da1b141784787862e53623bbc7632a491c5e2cb89c88af7265436f82af020e048c288857a8d6b1a845b942cb9bd602f416542cd882e1a9c6f580bd0f5e1ed435a87e70fa20b32376c30b2aa50bee1029443082a0bea36fc41f01960994aa196128c9b10e4ab945998bee1662311c5e716b1166649f958c8aeb38c45f745539022211a27bc5e51ab5009e0138d5b004e31d42f28532806f2a042cc8c2e804f009c00b803709ee2fa49d88c9289ef288c2fe8a0689c3324c4188be885f3180c42a87b105f11366505943d146d121e2438b0b0d5a2fea243c7b11afe2c221cdcb090cee310217ccdeb287a27d213dc0b72b8106e650a80d194aa4e444f9403781a200dc326819781b61f8a068c02701a2034e6628a0281a3178c3c384e0804f00dc0cb802701a6034420f8b930ec64c320d6d1ed1bdd065e01380d301a2065c01b80d1004e1d8c36d952520ea430430790bb0dca323a0cbcb91172a15cc573412983722f62068c027006e03441f980d3004e04a2068c19701a6009c01b82f9035a193406d8487088217dc11d85890bc616643b186db01a241d4860852105ce09ec83041ad97ae2f642b98af6832f034c01394630253178c28f40d3804e08a454240278a22009a052c5e30399009e2f18037004e04a42c487ab0aa614840698197073611042fb864d047641d413d811f0149065e2f18129039a154a069c58928c60e6c21c8a0f0c02564c39c885301b6464c0698ed524124cea094c027006e04a417c819708364c345498b930bc615d43114197832e06b21a6c6af1db106e64188b808253180c42a91970f62009c01b85130dc204242f184490aba10f440791f305f206b458d82071bd62afc3768dcf0fb60f748d293c909ee13e490b87e902524472013c5e3004e14cc2a94027804e00dc289834d05f22e4c220864d03721b7a0d6c60310ae1eb45c984410bee49d411d81ad02fa136449f937106b61c5c1d791af2c25136658d84d90dd91b7e382858f823e0d3a1a6c6030bc60d343118853232610ec55e8ed50e7205f40cb85750e9a16dc2c191f50e0a2e322bac60310a6464c76a8a6d00b2178c21d922d157a197442a91970f622a54afe817f1292233c58741978bc6188c114860310aa465c2c781972af615d2311ca972bfa31622bac5e310622a04afe8bdc832f180c42991931daa29b402c85e3087648b455e865d10aa465c3d88a95163623a40bf88cf157d009e2f19463032e16242a98439141e48bc30087390d7a214c013839b977a16745374027a32629b476a817d0b064824013419785f2065a1a6c6230c050ce630188550f62214c20c87db23d61f9c093870b069a0ce20cbc03728c6144c3708109032e180ca3191891726214c8c98ed502fa46346e48739087a4dc420f87030e0a0e6c6e086df0aea16dc2e0926d25fa23d41b284c518d90e6e1d683f70662032c16e4331aae249120cbc60310aa465c3d885e3006e11242ae8197078a2c6c37682051bd62afc9e491eb1b9e1f6c1ee92170d2e02ac27b95e70fd204a619885310e1a04a43bb87d8832f2e4c30188550f62214c8c68037087a10ec6e49383032e1ce419d839b1b822c6c2c1946b0dda16dc2e585c1157e47ac9e487db0e36485caa04abf952e241462546ed8c0621543d88deb0dda24145ed4a93a152025c2db872b8e9a0f4a2bacdc10ae9096e395816f04b52a365388b9f120a2be2544d1ff0245251653f883115c1154e2a98a9485f30be430148e991d224144a2451f80662f5a005c51f00152a1e2f18532950b178c30088532326463454286c1150e1f5c5c94a878bc600ca243c5e3233e20742438a9327892a165eb923b191d03460688c7c8f57568c3d58abe94e710242068c289107071c44149a991fa26a21b1c00d06c51f8e21c87e2880b004420244d583d21352534c5e71be91b7e36f94a486d30da4626493d879624f252cc58b13110dee2ae837a87370e6c9014a05802e218a12cc10904b1268e90c82ad087e0fac20e8dc2871310d41c44985883237424a6c42d1b45140e2c5850282f710640bd438388420e0a13cc0db04f124ce1dc8ce88e8717943a14887831a31d23a1c40d11151b2e206840b16b51a962f3840b111512060a192a2873b197440a820709da039436387e90e1e1d0c240888727ce1a944994037873a1b2c2ae80371346) (ReplayFast.packedGroup 6 0x32e20e7c575160506e60e785f70372009c21f80070596166449f823b26e205f41d78ac70c02215c3d680070b4a2204522431b94f22774a278a5e859706e400b8007148a309ca278b58839f001c0dc81db10a6464c0e78a470b3e2f220e7ca4517762f1a0dcc0270c42001c5638027000e06e40ed81cf0e5656342d28bc72bfa33a20edc4f70c01073e8c4800710a62f1c0038027039e12620dcc007004e56ec3008853232606e45e3923d19d106e6add860110aa465c3d88853231a464c0dc8c272312076c5e386270a2248220edd5bb16b246348c984151c6232ec5cc875714da1f5c69a850720cd06e69078bc6800f001c43780170b3a2a020dac6a1064e0b2a01bc33304a253ea003c1b9006e178c48781b9006e178c013800710de005c39285e31bde21743fc890f1a6e2c9439c8447036a0ca418d41b9806e21bc00b85e30c0221743fc839c806f06e44378007004e005c2fb80370bfa34ac2f1860110ae1eb442a881510a617f42fb8447296624fc9b880db183208ec1ae8d6b075e05f452a84ed03b602dc09b879f28ca0364b0982c50a5e01147288826806f285460a85e30c02215c3d68447127e4dc411d8037075e05f4440c07b03bd06e643781b8873727947188a088373005c2f1860110aa1ec40dc85fd1bd62dd20dcc39b0371121e24381b890df001c2fb81eb004d1dd6a2695b88e4b180442e8c4111c6301a1efc40d2c290b2e204957907be0b2a085c86f1bdd001e085800714dd0b46191825321b905660b5815905a11ad61d7955714e9196653f8deb14c918ee05594648a772a046f58a66800f14ec08585e30aba10ecac9860110a6464c76a805910ba1fe442a9197245e2ae40038ae28a77009c085853b0b3b17f4571453b89a22a02132cfad147d042e2f1860104ca21548cb810b002e04a2272cb81287a2f621d4c44324b1099613288532326167c42e87f90216005c1d4839dab020ce61e184d684cb0994085802710a6005c19c843f2a6e0acc8c68dc90e72464c76a817d083e13947844339887e54dc159841f002e17d478442658bc61804085801710aa1ec413295c306720e6a132c8530216464c21d80171d6e06e20e3c2ad04c9042e0858dee828f110c1058425055a032c8e1864910e209240b294448217051c42a91970216071c01385e30252109406591c30d2e55345ec4147828e042c5da427182d605660ac822781e203d4014410b9bde042c113827110aa465c4299193247a33f42f189931a0109c60a3822710a6464c91e8cdc844f071c0a38def004e089c4294183884a0ab4065832d04ca4f4c8e1417f80020222085c027028e071c0858def0a7610b42f1855d10a6215442e9193231a1fe491e917514da1f5c3138dc90fba05f40c1817f0d7a167464e827119e225d41ce8c0684e329040ad835b04e20f5447894ec8b3b214c8c9923d10aa465c32a86972a9a34022c3c4430416109415680cb0caa21c432488748a77089c23744eb99a220c45fc410b838e051c08542d188860c0ca33826d0105089e8c68dc90e721f5c35e91931daa05f453680db0c4e110c0e7955704da54dca3383d707d20b4402b835b044e13962e185c1099a14ec2c341cf888617d48c9918d2a6e189c1f482b304da020c440822682171d9c398874d123a042c85441cb8816072c5348dbd0f5e073c4e244838f622edc5758f3f0c750756429885510ba464c3d887f9247a07548ba848313662cfa0eac2ad19be2cc4a9b83e51145072e8bb840b14d207546de41c7828e071c0e584eb0b39072e0e3859d004e110c0e3814703961dac6f787310676214c30790bb09ca0ebc9c144e590ba1fe427286b51616213458044e590ba1fe442a91970f6226b46f58dbd18261ffc60b41c7828e072c0138659038e1dac10bc3d5042d071e2f1876b0e4a10846f783d5210a214c8c69193055a29b40e38ed50c4e036c05581cf05ae048c85484e51c7119660138147292e072c3b58e870ee916760d68b81067337ac57b41cb8b3a0ce40a381cb0ece085eac79084839716740a381ca838f214c42a919315521ec476a81c7042e2cf20e5c0270ece42146f788532326463476a8627039e071c0e590a920123ddc03388b08b3b0ce40a383d489d737bc429894923262d2c6ca8b3c8673009c0a3859d0cb2525c221855d0ece3a1c84283390f6e13aa32cc55d292e110c3b3865906730ce45ec46599d0e19622cec027028e268c3b39075141616742888c1b063e3412505c5110bc617fc429918d23261d9c31387d714da1996904866493471d9c7438e890eeb1edc398c3d7210a13ae1e0873089d310fc1e9937083c737e46664147828e009c21f895b09d1051e01384e9028e2f642f181e30e56565c27587750bf51b7e15689a30dbd1dd642a9197173a20c44d18b8089d7078c21f8acb26e1078e8c481e317390cc620f960124da0d6a0f1c43f083e4dc427581e30662565c5424331887e107c9b884eb231247ccb00926d06b609b407a83030df20cc20a3c4e9004e178c54981470e560d746c74147804e10fc8f984d108764dc41d7841f0bc6462450586b72ae20d74668843b004e17fc55e922d2892214c42b87390d7a036ca9b87ad06060fdc15a826f09e601346b5814703c201e409185110e061c143ba4a93887610fc9b885e3152e1cac1e989a3152656a455e922d2892)) (q (ReplayFast.packedGroup 6 0x161e23b81bf0252178c003863b0b0e19942d286cb18c1161e68d85930af6319407b8587182650f4694463b8bc618ec68e86658b2617ec4298855231a20741f0463b9766155468d4477837e04a42f180070d66193c3328def10a621548c6881d07c237bc42a881510a6463423b81eb0e4a170439391e70d4218ea332c64f0bc633f421a86651ae11b2e07b812e8d67178c3278def10a6464c8c686b30aaa0e72359c007179e48f467b46658b261d0455e464f887a256a0dfc1bf0c9e04a433285930bc617fc4298855231a20741a586b307c2336a359c5e30b2617fc42a8853103a46341f085e30bfe21543d8820d169238c46f5857b194e304c63287b70b9e07aa1f0c4ed0d8247349ec85090ace0f843f446658882164c2f180070bfe214c42b918d0f5a0d2c3598cfd0cca03dc610872502fa38ec76080d7024601e40ef81bd075e3602332c5e30bfe214c8c6881d0356081427686c10cca4732359c5e30b2617fc429881d231a1acc5b885e30b2617fc42a87b11c62462466641bf8c9e083409485e3000e1b2c68d8b4508d618040198c0f10aa31843d8844701ee07ac61082ad1c62173c17f81bf19451b2e3278129000e1b2c6b88def10a621548c687b108ee1c943938deb2a022ce2393d50118051c9622082ad037911dea8084768d97178c365803316d637bc42a87b1041a178c2358e31118e07ac61091890b9e249c5f946cb9bde214c42a918d0f624edc480823f190515ce67c8cf50ae62ce2327c1290c9e164c2f185550bf6214c40e918d17ae1ace27691cd27b21b041f08665a6361422327c0070bc635c46fc8bce8c4f08e438481228ba3574466e412f888a08f411b85c1025d16962bd87e306ce036c4bb457b8bc60d820edc41f24be4e7c07b81eb1842170409792fd0af648720e5c7410a0506f607b94e5184106ae1a593b7161d04be4b7897703560d6c4288123007a0882094c1cb0bc6001c0de81292afe17fc4298855231a465c09780f71a3a0d2c0f28767102642a44bb85b0825f001c0e581bd025234742f181da825310fc8f9812901ee07ac61085c125fa479c097835b0af701c455f41298dbe178c0948def10aa465c36f857a837b001c0e581bd2afe1d9c85485b10e9a1cc20f2d57b0ece1f4a0edc555176906f60e58007037a076c0f285930bc617fc42a919710a646340ed833da76e13820f2cdef10a621548c69197125e20c49db8c8683b711049b88d5101963844abd96130b8208ec0f2888e837b0cf42c981bd0bc604a62c985ff10aa465c2aa8128837b55ec0ed85b1037a174480b433d8bc60cf46f788550b33465c2bdcd75106230d219ed57b130e23842ff8853190a0ba45e741db8196584cabd843d231215ec9b841cb8396001c0ed8b4b067a0d742cc85931612167ea1e8b74867b178c19e8b6b0b2615542ff8ae510aa465c4188af8867b10fc2f182ad067a155457b433d91722bca0edc1cb000e0cf40ed85e32afe17fc42a87b11c6203dc223820d2b720ab48fd8ca91cc21084241ceef02c9076e19e81cb06ba001c0ed8ab306f621543d88deb057e301a0edc00703b50d7661081eb0b9e03dc223820d0c5e47ec49380710da6201219ec1cb0bc6001c1ae957f0bfe21543d885e31a3a1554241833c86bb0d7455988550f6237ac429918d0bc615541a5859f16f2266419d841b078a36b45c1459f883a167a1aec00703b60d7420e8def10a62154907859f91462f622cecb3f0bfa2bfa2cccb6d0bfa2c1a2bac55506962ba22aac43b196d14be8c684f7a76e319a1cec34b174d072e00381cb073911de9db8c52873b178c3008853231a25ac1a58381a76e315a1aeccf7179e48f48c9846e857f178c0ed8ab310aa1ec46f588f52b72161462041db91b235d20e5c5e3000e072c58d8b6b03ab10e42c986b28397178c30081cb10aa0f6421c87b1232e08646498c671c62469409b85551891072e300922f10aa1ec47188c4523121b3c6244007800e0d720d9c42f030610349fe8381057e373a0c1c7f108ee2672013c6c11b19001e01380170396001c5228d5b184e17944874027804e188400381cb030610bc6ad840d178e23ec6744183839606cc003818314e6001c0e581d5004d060e013820b000e071c00087b7030612620eac1db03aa2f1a0e5c1b9000e34320d9c00716b2001c0d98017073a072c27b94630bce24cc522898f184d13de00b89ff289e2df21cec1b90366005c0038a391816513c5a041cb8816179c21681cb0bfe222c44195a8859738c464f41d590a6193c42e41b3804e001c0dc81d501ee52a40d98d0d12660b2c26b87f710320e72165c40908162c0a10bc8550f620b2a0eac007178e10ec0dc81d50ed6009c00395bb042e214c42e84f7232646343fc822d1b9205f439c8731268a0ebc686860716b1085e10b85fe89ef21743fc8853232606e400387270d9624cc6de439d8c4618020eac1b3004e001c0dc95bb03b621743fc81d501ee52a43ba8b591266181a0eac007004e06e40ed8853231a464cadd87670a222f1c21d95930fae199431341b3804e075422380f7295252dc0d98dba83ab56ec00381b903aa17fc5e3821796b2072c68641d58372009c3b38e87292e1cc43db81d5042d0d760038ac68373009c1ae86210372145a1aec1b9004e10fc003895b178e355c5ac83338bce37e2165cb591c62) (ReplayFast.packedGroup 6 0x7560198d0c80ff01fc2f280331ab501fe03f82170066001c217844904161d9c6a685930aaa2e1c4cb922d10aa217439c87410d7a465c3fc8bc71ab633a469b840d11be55342228cb911161c6c34b842306760ebc383837124f207549ac407f842e01fc01980071a9a2e1c429918d1a1a0d2c8c48ce880ff001c0198d4d170e214c8c6834b19d200cc0038d4d0aaa2f1c5c38853231a0ce4222820b1a1a126420f85f52c0206fc49f8a451e0a3c242e782370142129c03f82ff18e90ce604493b718e9085e0038033042e2d646a68593078622d210bc0330c4600cc17c82171a1a0ce45ac433d856600a219ccb8710aa214c8c6834b0836356c2c08ce885970b2c5a04217842e2e1a18ec555178d0be600380331a9906fe4b7897701de092c4a1808307ce031c1ad82cf27bd04a621280cb025206fa044c445084a0834156808885bf0c9cb064095812a14220e2c42b03890afe1ec838c83cb001c68e41e1a32e1ec477c41df888e06f20dfcecd1c22087c2e0815713a2189a094c0cb084a3b34260821f12de171c0ab88fd1d19027621082ad1bae26da04ac4a1093e146c3bd4033812a027404a81290bc6164c2ff885d0ff210bc50e8095006604a42c985e30bfe21743fc8c41081a0ce2094c033012a001c09485990fe504a6217811b943a30d2038c609146500ce08d80950bc6001c09480710066218c2c989970e8228dc1ef8a32806710bc2f181bf0b2615544cb85ff245a1d0442e86bd0ff233f40ef80331752219c62c41bf837e032c52088bb085e178c0ef8cf91ae62b44afe8033245a2f4464386bd10cd077e2069615126106fe2f18573077218940df4071812a112409487690236001c03888630bc6164c2ff885d0ff220340f08e891d0e1edc5114071823602542248129000e01c42c981e503c2178c2c985ff10ba1fe4217922d0d7a15540ef85930bfe214c8c68e3f1af907862c982be80e3178c45d81e10196290416f840d2c2a264403842df8bc618246b940718bfe21548cb89970e7210bc03841e1878606fa094c095000e04a42c981e114aa0afe2f1842f081a0f0c44541e18bc604a42c98555089207940f040718842103446f875711161c6c34b83af27e2258c16e804907e24bdc038935883c3178c2ff885d0ff210bc91686bd0e8a077e1e1842f0c0e113c2068b1d10ce2be20eac973244504a62f18a4d025218946ba877119ed06fe2178607089e10345b641298bc61d141e18625085e181c227840d16da051c643409d9bde21743fc83c30139046e04a8129000e1124084811b10c504a604a8007025206fc51685e30b26265c3a085550bc617fc42e87f910aa1ec464e8b9d03aa2fe447a8611165a1b2c62441d58892079459687fb116906fe6638129917634da08dc593025103ee5068deb13d9022604488710d5e09240b294be81130ab422284250416470c16c88e5018a022420182ff01f61cd204ac007023602544318593147a04a63b390a9195a16d204ac11b025202520c4c34b146904a60038863025206240ea85e30b2617fc42b87ad083e077c92f83af00f606fc0f041df8bc6164c2ff8855232e214c8c6833c83ab178c00388630aaa164c2728189800e218c2c9818903aa145c90c93cd055a110420f820b05be245c2d88e7308061bf400e838f06c625520eac1890252001c43185e30b2617fc429918d06960e048c4844126e20ebc2f188630b2617fc42b87ad03aa312403d8543037f077c09b817d123d062600388630312178c2aa87630a3e4f345c941898252001c43185e30b2617fc429918d069615540c48ba7047e0ab421f8855232e214c40e841f0bc62f645ce84130eae1a5c8f188e505b203141cf808901b6007435e93c48313178c36c4129825229542fe8a148253001c43185930bc6155443185e30bfe214c8c6834b146a10f4501937123120e6448b857b1441025608d81890bc6164c2ff8853231a0d2c04a8007025206fc2ce8189012a46242c985e30bfe21542cf8486837f178c2c985ff10a646341a58677289e0afc60441298bc617fc42a87b109b20be41cd89e50b0a285a04ac1890b26178c2fd8853231a0d2c42a8095083a04a40df87eb063a0d9c59f431d8bc617ec429918d069619dc59e41bf8bc606fc18e867719fe00cc62c431d99fa00cc58741bf946600cc50c4129812a54d40c480950252164c2f185fb037e2c6c0198d7d063a2dc20dfc8550f62214c8c6838d0cee0f643af8d7d0d86324a094c5930bc617ec42a841d037e08fc09489f113ea240c4f441bf8b26178c2fd885508ee29542c081be88ef27c401989e686cf214c8c6834b0cee3402094c905114628ba04ac1890b26178c2fd8853231a0d2c04a8b3d1a0219dc51a40958252110420e846108b606241069189012a149438184ce812b164c2f181bf06ce19dc04a43678b2607762fd8853231a4edc58d41bf8b2627cc4828a2c8313001c4314129800e218c2f185930bfe214c8c6834b0aaa04a42ba89fb0cee2ea2094d18914062a3433b8af6823706fc09485e3000e11dc2c381dd0312199466b811b18c207ac2e095011c22229c60791971062347a08dc5e31c7e1b0c45588ad10fa206408d85fb181e55ec1b3418999fa346c1a58741134a06244548ca70f021d342b88d1483bb178c0ee85930aaa17ec5d094db10a507765d781dd19ad))) (q (q (ReplayFast.packedGroup 6 0x4b041f388da827308e409c842b189251e4633442b8272147a1c5c6192a0504e647088d9085608e447d85c50abe11046f9841d02724c7c22d83af198e1b3c21c88e30eba22ac3c188a90fca32e464e84ed07160d842b185088abf327c59085e3032e13b49db86cf0abe328a47dc42b276e229c275d19709d632e247acdfd276d20ee41d931e8abf229c455946d06c21e0c2af4197832e5172478c74b0006238e3a08c9c91c3129c2158a2c91b310ac3f7488f8a22216a32cc659158910ae11c888f11b251e4215485b9a3a1644682442b8bd210ac3a585d1000510ae169885b08561624500836091b3223c11c9479094e28f2461c58b28a522ee2c58b629027204c669488f911e22ec4618878918f1d0459e48c3804e00243a68b852b4a0d8245dc02713be194c56348b9804e2ae2458c4ed1171223e4478239116122e6a36855f8abe1422458c027157222c400393b7115a20642f385fb0a224b8a458c4410e3b106c38e48a586962a8a447c5e7000e129c9db88ad10324c4c2fd463b8e822c9211cc88f047231222e2c3db1c2225840a885c50c75223e11c8745197100ce65d803315411fbe0138a9e8857169c42d4239885608e43f7888f0a3d1fbe00487ef000d223e2f48881990a0dec62b47ef8fde068c42d808702c6162458d888103ed220e6f58a7a91030ebc45a4879804e299a437cb55166a072c5a9476199fa2da40e58b60885721bc11c888111060b4cadd842b0e8a2d62215c40d084210ac43c87610d2e230c0c348798156086c43c87b1075e215444785891b21223e06180c9049e07ec0ff808102a5220e3a28d5a910321bc11c88810252009c3a28a5e9103102c437842111024edc36788a710e651f2440c0270e8a2b22169d1ab0a1a031c06082d290df1f143a28c2690b71fbc0b187ef0346021c0fc43198e8a29e211cc2390632288228fc02715290c6611c8915192508e611c84a7145908e618c885b0a3e217c28691ab12c203142e0824f0472036c3f18a448a3f217c28680ab0a3d217e01389de8a3f295450a851f1489216e18c8a5508560c4c20695f5246d0c6618c8449293d215e620946116e9214697185b5215120e63a0834b107224b2421c5e7121913262f3840b099120de2f38e26905720a430790dc81af035c0914829883e55c235cc08703de20aa2a4d40f27021c1a1acce2d0e4605341ac428f8336549a141c4450a910a061408f7f21e20a3c868428185020a0c14d8f8a8503443c1408fb08c8b2dfc1298b9a801f003c6e943078c8a0c1c35c45958b2a35b2410c66b023a0c0a406c80d06560c4c644480d98c60c5c69047fb811616b23b0c2db05ba095c1f882af049e08ec11b85cb01e6054c6d94387866a1d8493783868fdf517457d89d085a7093c2e185c1047608e41f780f313a20b4c09a47ed990207da359c40f05521aca3f5d1ff01ae0234a4347a581e2519a3cfc34102aa4f7a3c5d2c70c0d1e06943932302451dee414821c8ef3492c94e846683e70f1419d95d70d0a309433381f28eeb193445342bd857a1f9a2cac5951a7106561548278827f04fc0ca477188921cd69798cc887730ee4311472ba58a0eb22f4c3c70bd11c9e04593b486f30de4a2e4725914e4eda372c27707591b663a593a500051ace36787ec8cef02340fc4665888a229232dc2ad139915ee1e3857a84f309e4a2f41df855a077a31dc0cb13a220dc0cf89a88c4f05741104125824a00a2311c42f10bd17a6222885a8b4b0cd41d894fe8b3b01540914599863e55e22c3c3bd0f39077e39781de8b0b15dca1a4581810200a22bdc33b1e41091e2d681fa82a7054c0b18028848b091412387e68aeb1b046cb45738832105c52b45718826106452d456f85520c34a2b451f8d4e147c4184555a9be20c228fce8b1139146e276882089cb17a4276896480ff01fc28444d9893a40b2254c2052736146432d44a18ad22b5a24fc4210add126620c89ba85d310bc3d787b105d251ca1b8c3710951121e6f587af085e05b46ef4477884639940ab83df86b608921ecd27323ee55944214129801204a20f0c5ef03c10e7e18683b1066a1e2a05bc0b71f8d0e6e2f8914687332b5c1c0c37b15590dc64c5833886cf3e442588db6867319bc18ed20906050be63fd8ab8859754dc53740b7859602dc05a8a568597274c05e89d6842f049c3d241e1861a10ac5e641d5a99e2aba0e7c5ef1325061e2f2954c80ff127c2508778804f001c01981870bca353c03f958d2b76009c3a68cbb134a33ac0df8516830f00cc03f80071a9a061c0198b8710ba1fe46ab81cf0fde343a0e7c033170e164c42a91971aae0be40ea4187800e00cc03f8d4d170e214c8c6834b10aa465c0c38cfd19d638fc14c8c4f2a6a2ffa0c3c18700fe193a0c3c007006601fc0138d4d170e214c8c6834b10aa465c2c981871ab6073c66982f919cd073e8cb87b1041a355c71f829905f22d041658c5d18160cec3db8421000207820c3c007006601fc6a68b8710a646341a58855232e1ec40c38b3519d6339c1ee91b71b9e38fc0558bff0d2e478c6274187806601fc00380271a9a2e1c42a87b1030e2d6c71891891975061e5c38855232e1ec4429918d0ec654946ab8e3f05322f84a0a81ce804f00cc03f8007042e17945e48d591a9e061c01342f9885e11b4aa686e52459085e019831d05f1) (ReplayFast.packedGroup 6 0x4fa0bdc5e70297029c300409982f611440bd8b0902f630bc1a380b703862d94349817b0cb2128404c8f5508321ec48cb94b1043102662168419040e17fcac395a910aa01643d891970b66086410d82170eaa1d5c0a580990c6614c400285bd199e21b427784ed0d551966620817b826a196457b865902f62d9409a866d0daa2f2c3a7885513111d3e20a87b1232e3a9c3ab82c711a11b5605b941b0cb204d45da466d8cb204d45ec465982f62d9405b865916ea506c5a584170cd919660bd80b70cb2506c5b284150bfe21543d891970eae34d4a4f465996ca05ec1ea85ff082a214c21686a5075e029caab8d0087ab02dca0d8d2a82f704d40bd8af702f604d45ec817b026a4e445e3417b82f61a4c1df89f30a222dd4b058b7082f702dc0bd941b1a56356c05e848708d234020bdcb65016e05ec1ea8d17085a060c0d98cf1078e555a0bdd39102f60f5432c8d0c8d270424068466f93da19662168a1c8ae722ec5b540d181a215cc1ea8d2b0bfa34322b9c0d109430f5460a44738bca179c5854451826a2e021ead41b016d0d7e09a80b728362ed2068c0d10e9a04d41af8a032b022854aec8375863e58321afc0d10e9a0d7cac6832911e63104204960c86bf112409a835e81a30dd450a80d114890dd6ad78375085a0ca42284375826a2bdc4218b8086d71c6c95a427b84f6569c5be4367929a10342b9435f978e2f645da8b81109e280a19ec04727c50c6eae6858b299e33c2145d2cf06ce2012035c06b29e1058e2a5831a826b02dc09a816303cf30840cf81990e5e03dc22380870679058e09a80b71842058c0f683af0e5e111ca2d819f033207ac2e085cb01ee0b4c25081e7184203dc2238123067a1de41ea80470fb1079e3b390a929ca048c159851101561fac44795bb22360efa0b1c0b7026a1cbc2238c21033e066407b81e70402058c19e41e7816e04d425087671eee03dc397844728b61d2c0018c2103ce0a2c1af847303790d7e1b5835f26de048a145d009210a43141ba870b051638248309093259e584425c909e8a9f215c52a41358942111c05b813508461434111815f2356170411e874f25220114ae5945b2b1a1d9c7bb90510a9e42a4349958b1492243c617454fa9060a5c8424135888e02dc2a7833b0342186c1e3928f24fa09bca2d919128be172c07c815303ee04d44c1803f25aa0dd22acc34b19a5153e22380b728b608fc43140fb81f628e2250c447239202da11fc37b167a301ca278a34816f02dc1a389310ab208fc3b3823f292e3aca05bc007016e009c25095d5158e2b8c9c8874d14cd128605b8027170a17fc42a87b10e9a009c2a740b7804e02dc00395a50941176e10385ff10a6464c21d922d157a29b476a8569115112860b48a6f040e10ec9168abd2b52512428284a1263115ce2048c408a9b009c5c28ae114e22a0c55d840905bd0db609b836c8963001c5618a7b0bfa2b62245c92f15850e06003890d110629821b3c6750b050cfe2f385e314bd0c6e704854d06e90956a7e885482df3e441b384b104aa122a086c16f021a0cfa0b7d12d0daa3e6a087cf5f021e373489640b782de236c2ae820d068e24c42b98851120e3a243a6802707021edc28880d5016e0c6a241c447041a0ab473084210906219a2b9c55923121d9a2acc0270702236a2a7c53b158d0cf619e94e0891b0dec59f436d882a179c10c416f86da05ba1eac54f0cde0c0a1b6c76311b615743a6890682df0d1c498816f01ee145a0b7c16f12661d8c1a38931088e0834744836d055a1edc0de436d804e2e1430088550f620f5432c857306d90f560138b850c0221543d891970cb20db4738960b14f10db60138b850c122aea0b7c9330ec6236c2ae83471262111c1068e8910a23fa483a823d120e08dc25985cb0b820f543db894305660b3c0b7848d0ab2424c1b690bb01aa176c7e34943a0ea0bfc18283952496421449fc29f21650f561ea9561210a0a747bb49338ec60d1c498841b12e1236e00388da8cdf0bfc8eb91d50cde23121b6c36d29e524be4978a609263009c30c8139031a29ba497ca7b27222b6248bc917150e186248bc619031a245a493cd670b2e34ea48ecafb02be143406080c706b6177404081f6922f04e45e346f18de20a622c0c0870b0124360138ac2920b35142cb8d2e92031064a2495a90bfe47b410b48fb8bce178457848e39cf245d2470c0870051236e0138ad691b3179c216832b1f29186630c8c48909b016409f47ed8676108c0af850d034a1fb2336c31f0e6d186628f884d0796106c64985e502722e4c30c88d91b4219b458d48d997d223645f484172356170c2e08c750d4e13849b1889511da22042c48dfe8c3318645f485fd18e921ce2d48790909b04e45c98c670a3e324c46d8be9109a21cc58d840d12a217940e18c7508de464caca860110ba1ee410b9174909b21cc58d84210bca05ec42683af0cdb19b47aa48db8a3e324c43988d996364e4463a487390e6307c63e487390e616242f2858b190a15b446c4873881a10b42f287370bfe1d0c42a87b1232e237c0c3871b11b62c6c4398d3517d1236e1d7842302be4fc41db8c5690e7108421685e50bfe1a944398854842f016410b821891b3479451048a98a0a4c6209fc4151d4e02b410c8031027d186600b91891101157e282943888570f240d08239a63e)) (q (ReplayFast.packedGroup 6 0x46343d887f92802086c303899d06fa0af2085c23f021604e42f080d9061e1b546f985730bfe21548cb8e2d0d562c2a187c5e113da279c3678df30ae61b8a11fc10b085e04e420384490bc2036411f830f246d08fe4f287c513cd042e06c85d910c617842ec80d90ae608fc0858b4b088e06841cf87390a050e7e1e48dec82172c2404c80d9021617fc0a7c85d0ff20c22085cafd121e27a206cc10b029e111406c83c9107503660a794630952042c06c839f185631e43e28d10873f179c1cf867f1a0d0e7e09c841118fa08e636783bd28f9053e2548205021604e406c814f1be608e46768c2b0a5a31e211cc0d906f633c20a7c20502720e7c11c814f18bd08e609c82390762157a11cd45b084e0fbc0d1945d0bce1e2435281370b12509411c81f8873f04e4102839f18be303468886b319a90e7e10285bd19da30ac1cf8c788b7b14fc2afcc010f8a314229fc34b22fe1e32254c10b01b22c1458a84a9166e0dec5ae8df30f8a2d0a254c0d902162c54a2f80db0fc62d4a085c0d9013217640f380f70e5e042c2f384a9024602ac30091ed12f512a664c8cbd086a065e3a08a0e82172cdc1bd8b5c81b317840858139032e542420891d30f621fcc42a8a59095203646f98d74895304e421783bd089d08e604389d0832f042c2f081971be612a411c855e89532c5c5438b54835b48ac6f74197821617840d694630b7a065a0d6c10b0bc2157c0cb945d01b62c6c0d687e3168106b60858b090f8a2c6a0cbcb45162e1f14583410b8bc2042c0d6819709521396a269508835b042c2ec872f01ee079c2f0809901b214fc2728603035a5422301c09908d62fca29fc5e109ca32cc671814d1c4113962f08a5910aa1ec48ab81228217178430185d90e5e03dc0f380990a7e13945a28b3902162d5236acb0128b22c42355c9f528b22c72349c099165919fe10280991942303405e867f0b121644681808b0d26317c3f186b301b6517c66a469388223084397817d19aa0cd41a59271114e0ebc3d8877a8cff0d842fd8c5f10a61cbc8c695ce8bdb0ec431144a9813237cc66341978b16065c25484f5829a14642c582050bf6214c42a88270f6220bc2f6853d09ea0d8463a44a983ce03dc09180ab0bf647b42f641978a32162c04c813918421cbc0be85fb10aa20e4a3684ed192d036625480d9032e19b6a2f946301b634243f18c60832f026433682050cfe1a4c607819717bd1a4e55a939b0f5e4634622875e8cff334c6058c5d0a5b1dd49db40d9813219b410285d91a12303c05e939b09da1ebc3da87b1104e205c42a80d90a5a17ea336c1390bb2328a254c67f013219b42c5836118ba12a45ef467f813219b4610872f02fa20e466984a917f919b609c872f0396325211cc1a1079225bc22082388c073084397817d0c0637cc5b546038b1617ec4298835118e24b22dec58b03b9157e2c5867f035513965b2858b0abe048c28880ab0bf6214c42a918d102a0d2c59a84e51665157e5b285fb10a621548c6881d0ec20f84437453f827217643978b2703962c7a228c1cb14490dae4df8d7486cf0f246d8435f8b1614fa0a7c14f0e490c9e154830d042f1b3c13c41838b1627220a7cc0d0c9a335209ac1911071049e52a9391148902661a38099122d046e9c188528133046c05b8099026a307c57b81270236157a093c4510237049c08d8367016e026460f8b75063e2fdc5ac4127823602dc04c8c1f1611046e08d83670816179c2168347016e026460f82070a56070c093818306be091419385891201049e2958347024e02da08dc367016e026460f814f078e046a0a7c14f180e533c61a414f86ce102c1a380b70132307c29581c30b4e085c1b581278bce10b40e18a1d0fe21fcc8c987b122ea08bc8bb91471bd6016409380b9015a053c3d189a70edd0f566f58d5a842f0d1c05b80990b4e0d9c20585e7085a307c29581c307aa45d41178c41064e085a1ead19308de309a1b3c0b70132307ca0d8b4b016e506c60a836707a90dae193835e823711ccad7842d068e02dc0b3852b03860dac2ff8589256a1c6c6208755064e046c44a436b88e656bc216885310aa464c3d89175045e310410bc939042d0d9e9c88d0c86bf179421681830237046c4e24327816e059c3d887b90fe62284ae388df075e0daa08dd193040e08bc122821681a3214c42a918d232e03444188ba306962f0a068cba906962f4204cc11b013204d405b835f08922f0406883272b1e0d9cae685ff10ba1fe4229831f17010d9e08d813506be112405b809901a20c9cac7856d0b12180c42e87f908a619b418f8429180d0d7e1af811b816e026406883270b7a10b4336811b19ee0d9c52c8cf086cf21743fc8a1d180d046e216811b03220edc1b3411b8cda02dc8d585df0c0221743fc811a8cdb02dc8d585df0a1a02ac2b6891d0b1216a41d785ff0e86222c42a840914e6307440a84e5186116f605b809901a20c9c8d585df283619b4ac58d1d0bfe214c42a9193232e16f2336c0b7013203448d585df0ada16242ff8855232e506c60a8d2b1062343232cd195116d16f673a8812864f0f1c3f6416d885a10242ff888b064e05b44294327881217fc39b80a7064e33f22afc13509df11ac5e341b5836a2f1a250c46b19d104fe21684150bce081c2ff9587245a56a44298855014e01643d885b30abe) (q (ReplayFast.packedGroup 6 0x1804429885510ba464c3d887f922ea45dc6de817d026e0ebc1bf8512847f02641748b0315fa08fc6f742e99b121fdc40c8def16b106d60598bd7032a04fc05981b4859b179c2f18aee847f10b442e87f90c2504fe0598b80815b02b468b80ad140204fc04c84e51951086e0e68618842f1ebc0d1d193231a052647b8ed4827f2d2c056c1a3059a02b406c8217185d02b6166813f042e08fc0568c7d061e35142438cf0815b0c3c20585e7085a081c308830d05d21fc470c821b232646341228149027a02b48ba822f0eba159407387a911190c3e205817a857b0ef4434423f8816179c2168207106e1a942ff885310aa1ec410c821b06920af210bc5e709c904fe16685e7013204fc43f8217196104fe0e1813f0b1608fc2f38600847f102c2f3842d040e214c42a823f232609143d89175109a08ba09fc1c3027d0b361668b08829f053c6f743098fe20c22166c69316ca053c30042658f6221543e041a38166068c47d81951a9618020d1c099173906560598af682ab02ac4bd404f809e4e0426240b3832a055413280b302aa065443185f703464a5c08095bb0e721804592834284cb37cc4314155832a0554059943f04460f9c9e783e502c20c9c0aa80b31c1a099416680d884cb02cc0aa8e0d04ca0654a1f822307ce4f3c1f28161061e0c9e0d0832707350c3e04c830f065e34349d88d2a865f0c94487853f08da178c675430f861e327c9d88caa861f0c94487846d0bc632ea132c0b302aa088c1f393cf07ca0584a1f8e0d032a0c3c197839b02fa06841328a35066a0ec4938439b8a0208da197c195064e02ca132ca3904ca537c51842cd982a14fc6034155859a05540ca809917f228543568c2686171a5430042cd961205560aa944f0bce06546b08a4482ab065405982cd13e60c2c1a58b3d16b24ec48c885c10b960f240d086ab02aa0c9e2d585148617229c3d8919709d6153a166c19513e62d2cadd890e8583513c2f38a29144e02f410bd44d073507ee207842f09ce226426b415583fe01040aa41ab8bce102c1974155930605540fd419581660de426584a1073e06540d58217027212a46718c031672321410284390599085e3978cf6835706541cf84a101660de426581ab28be25bc0d080ef085e1e7c0468029010e0b040fc83af0b121d0a0d5cce318064e4459c4195873e128405981ab042e06542af945f12de068428180ef0f3e0234014808703f21624a1e8c14832b02cc1cf8451042e33a42818c5d18161b3c1858194842f06ac228839f085e085a0d5c4a108a20e7c05984cb064e14bc2658b4b0a0606aa228c39f09421cbc2288ce90abf301c270c8310d4e02f441244518e5e0e7c05984cb16790e7e0598379099611442708139073e3212270c451094202cc1bc80f703ce048c0558c35105a3532228c4a10bca02cc265855f02720cd420984350696229c45591970f0613ac10283e30b321144270459998ea0aa461342cd85520b322afc4a10bca02cc26581eb01ee079c2e585c10696229c45687b1232e20642af8419234a1c6c09180ab043a17ec09b8d9a8abf0d2c297c8a7232e13ae5ac8831161112a6281866c894313ac05984a10952179c2af8d0128be25bc0d0850301de1e7c0468029010e07e42c485fb0a5e214a2afc72f1a011286275842f064e128410bc2170b3214b63a28be8842f309c63a82a9061a085a250c72f0942301a193c0b3099614b45848b1b064e2cf2296c72f1679140ea2f896f03420f24077879f11c20b02275c4eb016635d41bcd45d01e603bc04681a30b4e21041bc44eb895213ac2f3834b11561e0c4538503184e11445f44503827208143268c9289d712a42f3834b115a20644558783114e02cc265844703d603dc0f385cb0b82048c2fd85891ab61fac3d286bd116112a605984cb16e9114636788b106c10e7e5b58c35040a14b21bec59106c10de6290837884c3101c2f641cb906230ba059c261039602cc1be945918f902ce0e580b3149109860e58261073e30bc9d88d44873f072c6b542618166072c2ec8a111486292c990943c839702cc1308139073e218c6f9876701321adc1b581cb0bc212a4695439f8272162c2f089c906c2324a130c0b30bb2218c1cf845109d6162c2f085fb1392214c8c6834b1a56140c223873904c23402275c58b0bc22724254c90f188111462c585e1013217ec2758854873f162c1cf89c914a90e7e04c8a09145250f4517436b944226fc52a41cb8e464312059c0b30216072c63e8d45185e23d46b541cb8166042c09c802503960dac05981cb0bc2162c1b04217842e33a20e5c10b02720094642858b1392324a085c1eb184203dc2e085cd033e06641ad86150c4e00a206cc09917f102ce0e58df3021602cc06c839f0bce10bc1948f948397072c08580b301b20e7c2f38099289e18046158bf110a62154208918d0f620d2c10c8c01026e06841e481f726462614618439fa89e30321bec4a717c5072e08580b301b2210c61740d981660364524410b96c602ce06c85e1021602cc2728139088e11441be81cb03420e7c39c850310c5114604c8df3144e513c5f641cb813211440e5944f17e5072e04c858b28a6072c5f5445188a229321bec09910c6289c4618bec8167042c2f080d909ca10bc2f08099061e02cc5fc430f813228b211fc42f08160814429885510ba) (ReplayFast.packedGroup 6 0x4fc0bc8099001620a404581cb026a1a7c16f41cb8c1e02644248cd106461bc47cb829b21b906960238589001605e404581ff027e107c92f80990ec64df44149411046505e6005813f008e026448289270d421adc307817905be33020bcc5971a7e32bc39190b6829f1644699413f829e069409f8b63029f06940e5814f008e002c04c85e10b2e078c2728b7516e20a6444a919302f20f24184417981161c9c439817d033a06a40bc8b3d008610cc118812283c7248c5a741cb8396053c023800b01662d942b984e51abe164469985890636068c1e487af06da1e420e5c047016657320a7c09901662e745b281e2826b356c35082de808f011c0a785110396103c0688d2f0e2e3512068c6a711d9011e0e58135040e0344ac6814f1ad6002ca118d011ab6011c2888d3e808f0ecc1298335081e466442a87df008e0d4c27685310fd1072e04c8cd1013250f465c413581662f64a1e8bc6823709542ff40d196ca002c06880b3026a0f240d4843d263e1c9c1f381cb023617fa0e5c099173a072c5ec81d78e2e2f2a09ac00b016604d40eb81fb16ca0c7410383090bfe474c42a8cf10c9a31f218ec43f081e0c242ff91d310a653a46784309881e1aec59e804723b61d520ebc099165a0b3465c414f801602640a7882903ae0b063b1825320a1075e3b1860f0132212485d414f81321d8c0d281d70d6e43140a786bb03f5075e5b281d6834b002c3b180b32a9e04d604c8af7173a10545ec825323520d645e540d180160b042f180d1034a508c91c8d751ad604d468041a585820b342cf40d180160b042f180b301320694a1180d10bf50b7e129832310550b362f180bd1bb90b0616080b300162f1ca118d4d1a8a04d467442c1801602cc04c8b65034a0b0420781fb16b217fc8e9885310aa357c8c987b1232e543473a875719e234d41e490628583026465c41fb96ca2dd46b594512a11075e6688ccd0efe0a620d2cb9d17962f3c57b81a517b1072e576880b177d06960a6835e829f2d942ff88550f62542409fc3331acd002e0058c15001604fc2fe8d2a827f002c6864047881e094c0fd400b808e002c61385e30c4a036404c81d7077a36f2023c13f0017002c02385e308120dd2023c00b016617f45ec400b829e002c0598bc7085a011c0d28fff0e36356c2f294b5064a2912023c14f0016011c0d2c0990d6e32e46a289d50e46356a023c1610b4e38dc9648047018203342ee8840831310a4af9414f831202cc0a7842f0ac21fdc40c87c0831302640d288630692062452285e30bfe068c1848a2c834b02cc204800b0396058496482cd085a06946ba8d4d0d4e0b042c488ec834b02cc005816125920b34ac1842d02c2069416f88310582227c2c493c085bf058496480c704460fa41f2837b063a3404649814906b6089ca8d41a582c24b241bd832719d234bc0d2808b0b5607e2160c8310d4e22547229193075e238a0e5c09903961d9c35b90c512be35d20e5c09901660b04204958d0ece0b7c1a1858b034635146b5889503950d0e1a187fb21510b7e16f8ee0868710b4ad4888b02fa0ebc28885ad03fd0b065e095cd058217fa056c0ad10610c7621684090c220d0c31b42dfab1a10b4204831d05be1a9c6b4858b0c6e05b4648431d863a17fc52c8d431b120d0e0d187f0863b214c42e87f91b12184463981a302d90b360558bd9105a2f1a160c855232e2f6441888df14762e620c4c40910a621743fc8611231a36f41d781892aae288213dc42f111507ee1d983548257169c8e0400b816604ac0fd83430bce002c06d843b2b2508fe0ff81f70b5605e2117c67d0de107ee5a5812b8256002c0fd80db0bce56520fdc12b027e02cc11f80bd178d06560598bca8293066c3cf412b8016065406d8b09085a08bc8c987f1143903ee45387bd10aa05242ff400b8166002c0fd827b0bce04ac30088550f620c7407d427b93da2bac5a085e3177507ee059800b059a07ec50d827b04ca285213dc099058228220fdc5e703f609ec1bfd44d228d07ee2f3809913f207ec4fb42cd859a0dfc4d58bba86ff27944f78def10ba1fe433742cd93c62b94166890e869302cc501431d8bce2eea132c5e703f5053e32c948082572deca2789fc8173073463440ad8d4e22540d188ec80170c74132814f015a14ac60a84150876179c10386012b26283c917885310aa03a40728505232609143d8946d1daa3a9c3878569025602e4005434396f611ac5d643278b22176a18ec14f169509960598bb5029f053c059832704ca0c74443426584ca178c0e68b1a864f0c9c1a1831d863a37ba1a1cb8b0f8a2df2193caef0e8a2b9a18ec8550f6237ac29642e9831a31aa132c18d162506d65e38a071bdd053e0da8511029d08fe1668af704ca451a0a7c23f029e179c17483270686306c2c48591186a309c6f78ff110a61af418e86dc868710b41de86a4864f0c7c4ac42e981322fe465c80bd090e11a464e414f96121a4c0a78b58847f02cc166823f032907ee300885510ba1fe40fd423f8132180442a885d0f621fe411f8b8103f71ec48a39177040a07ea11fcb771bd62e620dac23f036a0ba460583431bdd0ba62358d0c847f2d2c0dac23f187e06d4174823f0b7e323a174c1b5047e0ba461f830f064d0cbe69693911a790c9e67e84871aad0ba65b8823f836a02b411f840b0bce))))) (q (q (q (ReplayFast.packedGroup 6 0x6663b3802d0332518ca2f898b023e427c7bb84b9097e12f484990b32152485c26e84910a964a220ccc5e70c02214c42e918d0ff213dc3c6853318ad02e663a837d1a99014e20e844108b64bec0cf819903d21672027c7e318ae32141a5849d11561e0c6d2402d801602e40298909019638442ef81d70cb6048c06d9593086e1444636800b00a638442ef92010cb6368401686191982165c1b0402d83ae002c02992010cb600b438b8d450ffa31f2016c00b0172014c48480cb0246036c212821f026e38442ef92010cb61b8402781dd0b2e46644298855103a20bc016836118ed00b62cb847b036a36949e2853d0a8218cc32f868f0e1a1aa44e5802c83bb351c3f18c7e83af002c05c80531212032c09180db0a22196c2e281d717121f8c5dc41d78016014c48480cb0246036c900865b1b4217145ec81d717321f8c30c405381721444029414b8b5619da029cb4f16b2014c0ee814b03e60efc5a58b6328362cb438b81fa83e7002c15680b916962bdc20e95f72432506c21f8065167a0ebc596833529fe2dac2d381f2829707742f1800b16ea2bdc0a58def167a483c429421b878e0e0a0eecb5916361ff457b40538016077c0298b65077e07741b08b1283bb086c0ee8df31695014e0298b5903bb462c00581df0bc6077210dc00b03be011c22484070436178c11980530462462c2fd42338bc60efc2fd823190ba1fe458d822f880e0c4c9ff421b962608e45a041f3855a07cca5e91fb05fe1bf437d92090de507ce29080f101ea271c04694090711052e206814a83c710344bf41b5a33211ec38a40b9801602e40f18b710172002c0da81e38ec607168f983f1139906d60e281b516b22dd458d81cbaa5e22548c68e3e838b02e4afc8b2c836b06d40e28207001602e420e92190cb6506c15695bb16ea25b45ac869d2a5e225444e889f102e2064a3285fb0156162427d897916c50716005865b039506d600580b90cb6506c59640b9801606d42e28e111b42196c2ef81c503c6349c10d8d0d120602e20f1cb9717662edc4818bac838b06d400580cb1c22177c0e2959501b606520e2c1b5001617145eb800b1c22177c32d8da10b8a071420387a71725071630c8b9f038a2e620dac1b51695072e0ef8af6836b2dc45ac8def10aa465c0e78b74834b10342f2846d0cc60b520cac8cd0245062620d81f282f3112497941698aba1742029c5f700a5053e2038188827f001c4864127ab0a4c0a085c10b0d95049612b8362820b1eac2cd40d982d22b6a068c027067d02ce39785e881632e1456d40618c32311a027c2b9009d01661a38930804f070c01340538b4e19ca023c1df0271002e027800b0166011c706805308e6309c030860110a621548c9918d0f62465c06c8b0912721f6c21d922f14da3b546e4813d00b22042030c04f1881014e0da8ae4809f014ca278053024e013c288813f00a6179c30088550f6237ac1998d5680a7002c0238053027e38344f995bb1775014e0298511009d014e00580471c1a2dc4029800b008e04fc70681052bea37e2029c00b008e38345b8813f0016011c706804f01162d64350843b0a361f4406d8052809f018402780b12722513c52240b180c2513c0278a5480c3053c027813f0016011c70688e713e5013e058804f00c24e4469740619a7e013e05885e700c2011c04c804f01a23d5420a87b1232e3a9c6dc875681a30264668813f082a002c02380d10792340412986ed20a2324c22b94e90f5e0f52068c09704a61bb481f904119260a741d9829f24be3d8c680904707d2021c0a486f9044e4e72058c00b008e38345a78179081e002c09f8207008e38340a785e501a223bc5ac84eb0d4e225444e8d97231a207440b86bd1b9219749db93e7105a13b43638b1b08fe12d423e80ab0162209c21f87a50a161c3c06d80e90c16048c3be8081010e0492068c00b02f2053c0238e0d081e03445ac41798016011c7068692809f4a1c9c28e0304ba097c9918111009e0034306892a829f002c0238e0d16e9018609f8061029e0ccc197414f827e01842f3804701321a2c3b190b30cfa3334129832720a235c42d3811080c3002c09f80471c1a01845a68b511bf10186023809900c2380c12e938104be4c8c088800d0c1a169c25787630de5018604c800b008e38340a7868b00c1053e5958b2f16460c8c11740619c1a094c5b88b4f0646018209fc00b0166011c70684ef15ed011e0238c2f008e178406c86911881011e09f8047029e239c6b5414f827e0652023c047149204fe0598099027e053c0e585e117762f620a7ccd10bfa32e209fc00b029e02640238a2d027e1c8c716889b0fc20dac207841f24be508c1d7940b1469053e0a78179034a072e7168471113d06960a7944f16e905e604c944f1659053e04c8047029e28b4716889f22fa20220bbd2d10b05053e517874913e904fe0238a54826b4e149918200808f04d42888177001604fca1180470b1202cc04c8cc1029e241430e85e3179610ec103840f1ad633c441886a7066a22546cb91930fce1af415382a918fa10fc9ce830101b603d41d1828a82ef04d428880470b2e24142fe8d3e827f04d42888047077e04fc6b59391120904fe09a80470132165c28881e3195d04d600580992b1a06941d783c9026a33f46b38d57199a35f420783350e461a9c1298176826b) (ReplayFast.packedGroup 6 0x129c0c3818f005a1d145224187830e00c44ed418f8062217a0c3c02d147905ee6f981b881a700c406981fd031a239c649416d8c32287c0c18a22829702645028a3503220edc4a6413fa402002a09ec027032a2ac208dd5bb169628f41858d0c800f001c00b800a81d3002c53b945314b9039e005960b1501038e4518b3c81b30ab41ec40d1967e385467540b980162b8a056c37b1469029e2fa8cf2814b1ecc3d68542812b45ec4bd406f880e0ef4194844a80b31774a13802880a7408c81082892049013e255937f00de08da023d197030d00c60278031005a001c013804700a62a3c02c86df0961016656c848b05e62982029c02d0062014c023c02d016e009c54f8059005a009c0278031008e1b7c5638ae31502104c0564047809e0164018802d087e009c02388e9158d016601680b7004e2a7c04a804f005a02dc0138a9500b22a0441486ec812b00c401680b7004e02c454a8ac715c62374533857108de464c8c681a314da1f5c6e488ed0236039c07186cd0d921cec351893480b300b402c8027009e55ec0659613026e2a7c571835f159d011e0138ac714ce2a04023853a80a7029409f404f809e00b40138ac7005a02dc01380a700a62a740d28aa080a7029c01680270162014c0188229080e025406c80d10a9a06944a280b911290366a6781d5034a2aaa068c031241e11ba053c02d004e02c40298007014e2b642588031005a001c01380d114c2051c32a8aa70d2e078a068c031005a001c013830f08de483c55340b9a99e068c13d816d0d69029e01885e30876081c3008a0f10a6464c0d191750ad213b498c4053806206340744047842e0b32018c02d004e29bc023803100a604f204ac007004e2b54068813e8063011c0168007004e00c406c81bf0731011e01680a7012a011c0168007004e042c1cc4047805a009c55c80b9005a009c0238095000e052c5458ac314f2184418687f71032296456081bf02f5052e2f180b9005a009c54a802d0c0221743fc818e81730254abd814a812b025405c419592062aea068c90315b1025601680b7004e00c454f8095005a009c0ca802d01a2009c1328a8081a303440138a57063e139a04ac02d004e219c35e81b5156223540f28a5d157637bc276846f10aa51b440e87b1232e147404a41b581a23fc20cacab114ee11ac52e418f804e184418c4031805a00c20bdcab104c22a9206cc3f3005a014c28f80072b4a009c06c836082ab0e4422d414b805a01640138047000e009cad285b10ece1adc4d79168827b00b43b19415184203dc21f87631b624e7c6c983d281d300b428f40b9805a029e0138a6e80a700b41ae800703b6009c0168053158e00b401380a709c2299a053c02715c5014e0138a80809f00b445c403181a2009c5338007004e147c56b8027158e1b3c1b08031276d011e02c813914d500c645388ab0f0622c2016c18f005a002c02982ad0062179c023841d2432506c4b6860110aa1ec44518cd112f654240558d6b0b5625e2023c18f008e002c02982ad005a029c221804e814f011c09e802d0bce1804429918d0172029c9ec8d26814f011c016840b014d02e61998cfc808f002c02981df055a00c401685e701721074afb921928360ebc2888bd7174e011c5e384ed17b225b4074869d06ae22745e585ab271625e205cc02d0016014c0ef8bb5081610bc3b38155008e02e40a587f32b1e113a0aac00b00a6077c5ec8bb5085e00b40cf87c082970f1c744838280a7014c0c6800b006205ecafb8053005a179c30c8c5718ea10cc6f785112b26215406d87b102aa0652029c917005a1044005803102f657dc04585e7040a052c0c78053174e2f1c3678bd7066a10c41b084ed276e1f8c2c488a71156036c40a83e30f0621f409182e30a121bbc055849b0cf611e427e4053801657dc02980db0fc6355c1778ce88297002c018817b2bee1074045802d0bce2e4c62b8df30882014c19a8c8508b603bc07984f5075e31f40a59270833f104442a8e9510b905ee0bd818f0ed61b6c0ccc6cf2181063e288803082f700c401685e718ce18242888c8e829705f40a5413d886610b466e40e98ffe2f1a023c0471739013e2f38376806300b40058031009e077c0748bbd05e634fa074c031009e002c0ef802d177a341420580e902f63382074c00b03be2ef4907846f1a5d013e018804f027a2ef2027c00b009e00c402980db18da1f8c697404f8062013c074813d85d21ff463640e997562e243a28bb8809f00c40278c6d0e8a34ba027c02d0bce316c1b0885b06f25642018c00b005a179c02782ad03be00c420e843f0c02214c42a88a32a6e2f62018c00b009e077c01685e70c02214c42a80310172002c156802d2a6e483c1f288a31a560c3c68040b997b23cfc5ce403190ba1fe442a8853005a179c3d895ef027a25ec0189509082246348c9800b03be081405c843b14da1f5c76a8dc9048a141407480e5104e1df42b4870f041102e65da897d17b1013e0278619005a179c299404f805a002c02780b92bee063c2f38bc7039a31d20c7c4110bce180442988552326463440e87b1232e086409e84ed276e1d6c5c98c571926254476a8dc9031e233a05cc0b90822179c300885310aa21748c687f909ee10bc227950d17b21ff464940b9910e2f1a027c00b005a179c0cc95f71be6014c06d804f0171)) (q (ReplayFast.packedGroup 6 0x26e00388028063001c0184099800e322a038c0072749011e0138033800e08d2018c253180900b60038d62804f001c5274017800e348a005cd7b000f02b4019800701321084156800b041a111c77780711cc205948ec830500da03e4add8031002e009c055837e804f0ab4210809b0139005e0188033000e002c056809900e20ab405b802d088e08342108eef1cc20594182934b2b761a5c00b802701a62c94300874110aa011c59f4071816210bc00380b701a602e42f38197017202c403881ab000e026405b80ad055a00b400b800b088e009c67e4071816202e42f3842f000e02dc06981970162001c05b80b90bce026405682ad005a005c0058447004e01c205cc0b1000e02dc06980b901a20d2c45787f9116503460588007013202dc05682ad005a005c0058447004e00cc67e8b350bc6182205cc0b1000e026405b80ad055a00b400b800b088e009c06980332bea18ec4f540b18162179c0038099016e02b4156802d002e002c223802701a6506c300885310aa463440e834b0ab20f8467e40b1800e026405b80ad055a00b400b800b088e009c069941b00662cc421a874101ba2d02018c007013202dc056941b005a0ab400b800b088e009c07480d2804f108474681a1078e186cb17894e8017001c05b80d3013202b4210800b0162009c01888a3114e0e72018c0b9004f001c04c80b7015a00cc058800b0bca034c21094cf01c603ea005c007016e034c005802700620654058c007013202dc056941b292e086a018c007016e034c0168099015a506ca67803119ba102c50d814a8063127c200821a804f002c0188007016e009c2f380d3016210bc06884c90c7633f2068c007016e00b401380b101a618ec4fd40b1800e02dc06980ad2836063a018c007016e034ca67802719fa002c46c8007016e034ca6780ad28363374013c0ad000e026415680b7283610843b48e871d120ea2005c03315f200cc00380b701a6533c0058b350bc6231cb02400b800e02dc01980ad08860cec1e3938308de2d6a003c03101ce001c00580d3002e009c20e80d0804f001c01387b110aa37bc65c4027804e001c05840e7800e1fba068d31f11e102c665c8ca9291a28b2013c00700662cb2003c0310162009c0038138804f039c056800b083a009c06980d11146229c1a5811b0d5a4c7c674411b8016107498f8a3481a3356c3568a54804f00cc069800b16ea074420e8853231a0d2c98f8b3c800f009c00380d081cf039c2f38033023610bc09e86ad1ab6067c300413d948a06946f740e781ce1d9c019948913e504e601981390b26299a09cc027000e2982074c16910ed03460c19312816300c405840b980662bda058c0b101a202e42f385ff10aa1ec4a3880e9027206d40d689de8273179c2ff8853231a278455794530696281454140e98bce17fc42a87b128e221743fc8853231a00cc0c381392a1a22d407488a5140904e655d8aaf076222d205cc139027a17942ff88550f6202e209cc0b1027a17942ff8853231a00cc09c413d80662dd2068c0330016034c09e8d9110a621548c687b1069605ec0da80d1146d05ee069813d1b22214c8c6834b10aa05eca8688b519b905ee069813d1b22214c8c6834b1a0104f60698033027a034c019848c827b17942ff8853231a04e61a58b3c816304e4058817b027906d6056841d119636420bdc4110bce02b40bd88ed0bfe1a5c42a87b128e225ec05589df23c606b6a298a8082f7179c2ff88550f6251c4571413d82f602c60588139827206b46c8885d0ff2068c09e41ad9b22069651e842f033e295209cc1390066039c4648b74830f276c3c689d883071ab4563417b806621e209ec033023504e601989f281cf00cc5a540b9804e00cc0698a05070102c60568db5001500ce01380b10066060c05b81390212001c0d28862816302c42f281830272042430080b910c62ae40bd80e68173214c8c6803303060d2c5564033816200cc05c40e791ce29ba05cc183150217f456340b183062b8a019c0ad088600cc0c182ad011202c430082cb10a500ce0c180b7027202c4300885510ba465c3fc80b9034600ca05cc183016e2a7c56f813d01ce02e209ec76303062b7c09e81871aa229ba019c033153a073c54c41a5953e14fc55641a3885e01ba0c3c0ad1572134456341838272060c0c380ad001601d40698bc9034610bc5078741122a2ea20d1c1a5030e02b40058075055a10940d18915173d068e10581a2834b061c056800b00ea2f2419482c88347057c1e3931700020ea20c3c0ad001601d40698187032b0dec5d3418f975a06b44c64187801602b403a94231769060e341813882db0ab4221887102ca04fe156844310e24764137817f04920b6209cc03113be02b409c813f283628b209fc0d3015a002c03a820b140628f45228a2d14aa533c2069615146a127c5294139815a002c03a80d314061094a678a35088604e42fa80a7029203142dc826d1fa904e6524818314a902b601380ad030e034e005802d140902b60568a9501a6002c20e855d015a4c7c44040d3827e00c40b680ad01a604e458d86ad18e905b60568a20827f02b40b6813f152905b601880ad01a604e4637816d031e065448a8c7e832b034c09c84070b160ef413d418f98d2060c62f4187952a02b601384a7031e061c005841d005a281498f80ac830f) (q (ReplayFast.packedGroup 6 0x27e18582d712260182044c015083e033c6d5403b807a00ecb094043824e079200ac17b002a218c05c8441083e028497d891f047617048f38043013e03bc0ae808912220934089813302ae4a1c17a83430d6e20020aec01502ab009c085c2e30ca60262077c0150a2d028600a88630172110420f820b036203bca5985c10b9e479c97e8043059e02840aa840281df005443180b9036207941469189041d005620f8015021608942e0919102b9005600a80ef25f5005600a80c1018e093c0aec2a11aa103be08e80158882107c10f82250b8252cc11d80ef002a057471d410b92de042c22080c706b6032c06082cf02660d0415b861f0c2e1d1c37242a18ec6079428887050b6a0d2c0bd894b078a04bc0df811f06861adc893916305423eba107c5b1024e0d0c48541338882107c105820f296608ec09980150806171c97e420f8882107c2e085cf041e4bf21a9c335028654ca0a3c1470af50d4600b80ad06a50b7e0e18326806b1f6c01a429181320c4c8d380e68407566444441ab83561a740da41c984c6131a01fc1e90d71001e0038039881a4faa01ace0b05d1000e8378035215a19ac00183611ee5000e01a90ad0cd6000c44490bd040642d48378e7b00ce254c39692bf2096400c84682c5052214e41a8803920fe13e40fa85a31f8500d6001906f05420a5414f8f73209641fc0fa8e38800741bc8518035215a0a8414a829f1ee6412c83f803f1c72118c97883652672070c85e80032006406c2b2853705be482441f909b248e12ec4254035a14641bc73d866b06be42d41b18f7312a6412c162829120fe4a74978888906ca406c00190bd200615940e48537006a1f1c16f43638cd641bc1b0c29326ae412a1afc66b1b31080e3358202800f001c9534359800e2d7a1a9c0070ee10d2e00385948693001ca954345800e20321a1c0070aed0cfe0038ad2867b001caad4333800e30e2197c007274d0cb60038f1a864f001c920431d800e4e2218dc00714f90c660038be6861f001c5c7430d800e2a42185c00719190c260038d7885df001c4de42e9800e3552171c0071aa50b7e00385a085af001c62a42d5800e2cea166c00719350b2e0038ce48593001c66c42bd800e3502153c00715990a760038cee8537001c6894299800e31ea140c0071ac909fe0038c3284f7001c5b34265800e3522130c0071ad9097e0038d6e84bb001c57a4257800e2f1212ac007174909260038b9a8487001c5d84239800e2ada11ac0071a4908ce0038d0a8463001c4ae4219800e2fd210bc007196908260038a9a840f001c65f41fd800e330a0fdc007194907e60038cca83e7001c53141f1800e2b720f2c00715b5078e0038c0483bb001c61e41db800e2dfa0ebc007184507560038c1083a3001c61641cf800e2d1a0e6c00716ad06ee0038b288373001c52841b5800e31c20d6c007163106ae0038c88834f001c63141a5800e35da0d0c00717a9067e09081f8833b003400c8197848613020cac42f0c6105b634b86af037605b20c7c165118a0c12026c7510ea601320c1c3e52655033e00380ce82f7001c36c4161800e2dba0a5c017026b001c09a8b6f000e35ec9c88d52827b022c3454135826a1b843b2832b20e904d60038767013a35dc61d813517a6077c64593b7115e1fe41174135800e35b42888d39031a12746458371213d046e0038bf5187a38b46164101800e251a066cfff287e0cf471b4041808202e443181390202046a020c0b910c604f409a81390bea14842d38041019904e60038767029504d605c88630b52011c09a8138827b1d9c05c8863027a169c003814b8aee1adc862413d800e02e443181ff040206a40b093a70d6e15dc840411b802e0ebc08d4139810a005c09c832920c504e60038a2b057a284a08dc0270652046a098c00717ea30f43ce8c2c8237001c4c08bd281bb001c60882531949029e0038644810b001c39a4059800e34e2023c0a7124202e44318df3084a082c02382ad087e508c9e6805901b21d8c26d86f510f6239416c81390262100a02cc0a7008e4f34a118425087e0ab449080b910c637cc10585a90b921d8c20184db01ba0d12023c515000e05ec0a580a7124202e44318df31c1a1094a118733294a1a341318577008e046ca9183ef07e20b5c06285dd00b2021408186b08237060c490842508ae04f408d818f02a206746d9808e831f109447e83f505ad060e490842513724dc44d883f1138504f609e8085100105ee003814b014e248405c88631c1a16a4a1186b70aee50ac346826325fe09fc0fa82808297029c49080b910c637cc0bd813902a2060c0a54187a7aa4cb20c1c0b910c62f9428a417b8172218c2d4851482f3069c0f8806908aa170c6d741698dfe35720a5c02902061f2a09ec4a5010a34c209cc961084a115410f88bd0999046e21285c30a5216ec2ea40a7800e02e44318767014e3ffc2bb90c4814f109435b832d014e38dc06680c524fe192c5f2871300b103ee003858481d3001c631818d1761039e0038cfa817302b405c40e3893a16348ac40b9800e3324003855d01721b6206ec01924a6538205cd4230171034e0038b7f27622f1205cc0070016009c05c85771aa648049d88c3a81a3001c61d40b9800e005c0058413085e05e4a5591bf0ea902de0038bd281630274056c007019e293a04ec0071991) (ReplayFast.packedGroup 6 0xd4c013841d273e026420e937d01ce1074230842707e2025c1e583af2a4a0cf49be816105de02dc04e800b083217cc1ab86cf134203ac19a8269005a09842d382e309da0d7c34b83870e721cf439f818b27ca08aa0c5c33501d605f40c585830936143c40f919707c61fa43ac82ab0f421c84423435f8a42169c1f8818305b20324061855104c6177434684cc86a70d4c9e6809886a754941a9800b016e2504171435386a6009c0e2816086a70424067804702c10d2e21d899a837b10fc0de4127846a073c119939103a9002605680090e9a079409385b10ece01c43a5916a8693103420b81d486830c540d64339867207ec20581ba8673101c20881ce8663085c1678218806300c4166410382063f6c06f80b6865704248bc4325821203548bc8fbe85c3060c17f42d1819e0272160c329002d0a4e07081a6851b03548bc8fbc849b0b84189827324c903ce2fb80f32941092e0ed80151611063e0c280e680c73d9c0318ff88267033c70a81fa82370ce4256403f810200fa039d213242900ee171803b0016004c08d80a702c20bcc05b401380e6004c21f81332a3a063a08dc895231a004c39c843f02360fa40c78dc9016d063e61092071bc9046e44a918d007601cc00580130e72462421f845b263e04cc1688dc904b900ee00580130e721b7c109803b01fd029e41880d080e710fc4ad953502c2093400585f3083246243b1954f03ca0694125824904320b042ba403b81a2372418688a6804302741e081e48027002c2218013031e029c23083e7279a036c039803b0042462408d83ad05fa152483a90510526047c7bb411b82660f248c4811a831f036c039803b004204cc1e4918908860fdc17a83ad023705f40f2809d123602dc36b87ae814f01cc22c80130056110c01080a706020e4c28885c8814f1bf4010401380e60084221818f0236029c0099522814f01cc01d80a70042063c176811b07924624221828d08c20fa49ce86d10f020b446e791a50d2e1c6c291862906221bec3b9865086231bec086428da31201cc3c0803b014e00840c782ed071e046c10983c90886116437e87a5060a0ff41ff87050e060b448d2871b0a460a34328848f0ee6035a168c1e50be6227c8be8e310139063e8c48443072a0bfc317830307d21e049cf86f9248904ce07b92fb031e0e541f484670dfa4e7a010d1890ec654d4099401b804219e413e801a826704cc08990508267503c099424ba9ea03420c7c44301ee4bec1ca8de4814f00ec8c4809d23a600b2035c38b111100ee01d82eb02c100ee8c4803b02c21b8436f88290666183c06882d1013900ee0d29189007605f408d81610dbe20a419883430d6e034404e8253209900ee03983c9231203bc03580db02c2079401d80a702360cc41a186b7024e16c481b403b81b601cc01d80a7872a2afa01dc07307921b7c8c4882901b6110c08d82ed066209bc1c783430d6e40a4279902f031e0a4c14a8f61207600ec34080928027004c292406b80e611648c4806b0236058436f882906620d0c053411b80e60f248c4941701ea0bb2053c11b01a2029c129821682373f4c81480f504961ada053c6a71c3622548c9822b014e409c7e9902901ea092c183406b82c21b7c8c480ff04561ef43e19197115a1f5c35e806b06620d0c08d95c5106217ac15e4073801601cc92f83e90cae110c1f383a702fa4e7490c80db016e034411587bd061b465c41882e280e701cc04b42c190d607e2039d1890886497c1f383a505fa10743c0807301a20b0404e4073a4be10748c4844307ce0e9417e87810df201cc82392eb20810c2622193da81130cec2218089262e0dcca66871107f21ca449b42ed88861caa0dcc23507860c2419581b90342114c3f8918d27f106e6184804d013606e2167c10900820b3c00b8161064a10bc6f342cf82120d42164c061077a069a11dc1fb046a0a6c48982c8842b10bc21c81a6840f1d9c1a19402813f0c3404f8298828b05141034195835a0654185402180424412026c23b0dc201341a48214809b0134005827b881a3712026c27b0476002c0ea81eb039e01341649501114e465c3ff8232809b08ec13d81d510ce111c1568de50ce2002c0f581cf0be6077c11c86e10ed208348ea920b009a1edc0fd83c1028608cc34e82a1227e403c055848884f70ae411d86e102b908ee00586e104761b6c1a482ed0ec60c8c898423b84f61104370823a84f70b3c17680150c420c4413d82d50aaa0732188c2ed236e22548c683112a020b2a188c5f3017a0a8211dc0f704763082176c6e10eee0342167c6e10ec60054a9282cf161206b416a93b711561f5417642cfaa4a106416783192aee075a167c6e10db60d248db8895231a0b3c1889130859f540416b42b78d8650746c693bb0c0a229a10ac6db04290a8634e93a90ffd06be15780c3015213c40d7428d8886255a143c32b06460752127c219063609fc4d281e2849b308407b844104771d8c6d88d9308c1083e3b4820e842b1da4860420f868a44c20f5c1eb0b8238420d8c719139d057630781578ed204ce19990ba814b050c05287da82270344129809c81ff02dc077c01502c102860a1821506a501b67fd8f6900c753aca82402b8056084410680ff00da018c6c58e5d050e395a015c0f5023a00aa044c3fb00020dba00ac089004e005420f80091b55)))) (q (q (ReplayFast.packedGroup 6 0x41c0ad95b30406491202ac1f503d2062c013808b010205ec02a815b15f6125c94287670e9601c48b0916b01ba45520bdc28b02f501560c58027010e020401f84210b020154148801680ab23f402a82dd044e384c0d7414784a60c7c81f403f8316009c0cd83cf002e00fc0f4842f0026022c07380d1016e0c7c0ce82610322046c0a3419d83ea0ebc2b681611bce0b8a01fc1e90102021c04581f501e2089c4b3803f02b60344130802d063e0164834419b802e01e404c80e702be3afa0c5c18b000205141e580012646044c81f418b819e0f3a0b6c4cd02d9061e25984a280b3163402c4181897601620bfc4b900b105e625b80588267523409940a1882202820b8c425033905be9b381b0826b112409a412fa8be04ba020c109008105b62f9849882d317cc0d94167888605fa081c103004d059611d823882c706dc07a826d05d9057e18f83130631054e0dc81f082a3058405b80e7090202720a6c0110032024a083c0550561007e00f8019020d051e26c8058828b0c8406840d5821203541958fbd06420772031c045016e0b440a180cf0426070c084800b05e6026403d831500c504ee45f87ae824f17cc2f882e8808b011403d82d105c6026470a87b50f360c5474e403791ca0b6401b8402808b083420e843d05a2050c06782130386042415684e30042049c03d8044824f0ab4357816d01f221d2022c2ad083a478c47282d9099e4ba4a9c8045125205c47ae40a5961208640ee80a50635043631c810d1f920b147e7410d85860b1c87440f781ce07941da809c81d701643799217021901f603e805881af025c17c4091a8fa073a009c04d034a30843108127002604ec048851109a90246048804d034a049c3108c2101ee048c0a2851126ce0fa402c937f0b5a03ac98640918276049c009804d034a0d7400a844701ee08f42e085cb0c4230840488123028a0acc06b8e3b03da1faa0a2c127002606f2048c04d024e004c31080f7034a111c11e85c10b9630840f385111c761c242da80908277049c009844708b60fa40de412d898a0162093c0f7088e002c00b8767024e517c0ef945b00e21d2c068831f226d049e00b842f081a01340d28327024e120c068831f089a0c343f9412783ca0c9c00b83d7013a445c4e0831f02c207ac068412582de0162075c70502dd038e23d805881931a3497f40c5816a4782054d0750dd242ca04bc3c3078207ea044c08903e608240a682a681130d640a281ba808f00ec28887670b92079439890751d0e1edc093831f01a100a60648097011209b422180a90f4a00a40a9833b078e011c08f92111901011e0548029028e0f1c22187a5011209b40a9809704de14441b880e3018a080414785ad044e096c344804681c70cec22187a50a220c141f494cd0d120492054c097011214441b8803b08860bf437d82f701d604b410880a9078e011c2d6820106d24a2a023c3c702ce011c0b186f300b102a6096803b0a220dc4044809705fa03ac1e382f7024202a407181670f26174a071c3710b5a016413080e3005904b601d851106e2022404b82fd01d6051c1e386fb04da054c09285810292066c12341258246035c022928a81d7052c3c083110a220484043943f09260d0c35b85ad040e454c8af80dd896a0162014c03b02960224136851106e2110c3d280dd060a0fa411184050b5a00a40a8819b033e087a06ec11f023a50fc1a186b70b5a081c8af8fb7097a0162062c3970742031204bc5110076172432d821b029502262218089055a476417f86fd012d0226064844301120bfc1808097823e1bec087408980760fa404483c7029655c411183430d6e200409081ef043d022615983e907ee00ec94783bb25ee160401484050112021409a934d01ba4e046ea408987ee4a3c15a82b307d2110c0a99279299a0224388872902ca025a064c03b0ecd031608f81f703fe02342d640978cea199c8ec8dfa808f07048d181e4803b060419b813b0a3a04b2001c0d10003011cafb80c5012e00040138003087e0072062c097016e063404c40979be6031200ec0e7013a02dc0b082e30822404c70a4003815a0006023841d2bee00041e591c907de109c0018081001600740c180c300aa054c57d837300e21c6c3ae88a7232e46940b0401d812e1c0c00e40b9a76e0c3a001c0970ec6000405c83cb269a57dc000941b27c2144404c86cf000502e63828096800357dc04b841d0002472c92f83f10172032400e816926d64d32064c0970ec600048e583f1083a0b643818096817300048e583f1083a021c0908186811f06ac185402b8be60a82000c001003b1d8c04b4001812e107405c82ad011e02e404b84572bee007437e8001055a10749ce8f3b00561834201812504c5007605c80970dfa007205cd5f70172032407581211c1e4dac1a740eb817202acafb800b008e477404b81610e0a03ac92294a502f503ae20c817b0b4e0d0c8d2889f22fa0874016814d013902e604b841d01721c0c16e40b9abee002c0238161017207d409180db02f637cc2d380b7068610ec8d28f49112902e615783f72bee025c06294a5017200fe2c08529007d0316afb817a808f025c02389090cb6032cafb8123283e1d8c05cc705069d011e4908e0d083a011c05c815f0a1a0f2c43180c515f61774014893d03ee26d40bc409786a6025c0e28026812f) (ReplayFast.packedGroup 6 0x4c129806103f21b3c15480d504f20cba018c01302be00544b780f3042a002c1a4804f09960b4cab8832f207e00c4311813104a607f2027c01506920024ab883cd207e00c40f283b9049e580c0fe404b802a005a024c011004e01d40854011884a55ec1ed8e11019617142e085df03ca04a44ca91f1013e01340d2844528c60a0c008803d0096012438080030b5e013c092409f8252004c2e283db2af600540058995012e2ad41e68165013e0c4c12687cd059a1c8c14e40a7814e058207bc0f70df6367207bc0f70ce2019ca5d8277007638d485d40f7a15641b4144905a81c30a1c0d240dfa2a245740bf8fb481bb447489180dd2255017e02f84f91c4503666e787bb24790356206889681a74ee497c937f238d03161939498816b05fc7ce40b18536038c11940a782860b42050ce350df6043c96780ea812b0ccc89740918bde073c037c4ed00dd0226026818f016d015e35b808902ea403202ad11d224605fc7cd4045821200de28a80038a22009c001804501220154085800b087e07940568027012a1074156803700c6058202ac511015a011402b80a100aa056a050c045002a1444001810280af14440138003008a02440f2801500f6015c0d082e911a6077202bc05701a502561468026812301140008511015a000c013828d1c1a040202ac6fd05d5011628880ad00aa009c020804480ab0b8c288800300aa024404a8161015a009c1d783391e020e3204ac0ad004e08cc0fd81cf016217c405a80a1012a0ab406d80df0486111c43082ff0da648a411b409185c61444013818100aa144405680270122029c058c1d5059e08ca053c511015a0154013809106620ef419240918a2202b40018027012202840e781bb035a4c043c2822e814302b401380a1046607ec14985f1012902860568339004e02843cd8117042a029c3f987b1026603840da40a788964c0416440a18f6a1fd40998217045e06d2048c511000602b40138091022e1e6c3fa80a1124a002a050c1cf034606ea048c511015a009c04880a105c5024606d8339039e06ec06f83bd04ba218435e8090814314440138003015a0ce41c687b10fe6002ca62801680ab144405680458006079404b90630a2202b41eb403783ca074c01391dd02c20b4471887b501ee205c01b8697018a0b8a001c0a102aa144401380a7058210f401380ad008a000c08c80d90681000e00181e500c60c8403d81db00aa075a022c02700060964058802703ca01140bd80d4816304641a0841d24e603e409f40a782aa14440b980b1002a084c0568027026e10ec19081dd03ae3adc3dd80a6816302b4013815b021502860508511004e112416040a18a2202b4050800b02aa009c00b80ff01620b2c276816d05ae056c9c681e282db02c40508017002a09543fe82ca816305b4058415b802a056a0b6c51102aa002c0508213002e005407f8027000607941da8335082602b409b818529c610cc3de87bf0fbe1f941aa827d070903fe07380ff0163144405840ff8142005c00a8511004e000c0f280ff10c602dc1da8e28826f009c0bb813702b710fc06c40ff8a22009c00181e5076a028407f8016826f0c8412540ff8e36005428880ad004e02dc1a181850866064c03d813703b1028628880270006079405082df015a056a050c16d088208a428880270016028438180ff021502862888027000605b40568441014210741e9845c830302d40b040a18a22009c168800b23ba0cac050818110361ee41ee8160830314440138e9b01a10286195800303ca0b2c0eb81cd066a10d405082bb05f505b62888027015a02dc04e82e3069605820a8c1510015055635e8511004e05540b64177862a0c3a0b6c16d016d05560b986fd0dee14440aa8015088208a40bb800b01ff4774013800303ca096405682d101ee03fc0bd841d055a00da0bbc015004e09640bb800b02f70b8c9d880d082ab14440aa4177883a23944b482ad099e24a20b9c5110582009a0b6c0df2775056e1e89498828f22141f291fa826b384c15682e082330c8458441159c3a0262067c0cf0081000e19483210006005a086c02d01c60b8a083c76d21c1032635382e2817b0ba417881a081170c7400b406f817a1a9c27f406b830647ea02cc3f12a26060a02bc43b1e4d015605a80df022a1e5c3cc91930f620afc75b4053844e134a01fc053004e00fc1e4801706520f1c04e8079085e01bc3f887f523261e6c08c80db28be520405b4053807e0f240298767007e0f24a3181ef00ae02041e381e903ea0ebc00b800b016e01640b0890900aa4c8c08986b7068643e202cc78b28fe04e439c87f30a4205b202ac35b2591014e01f83c70792005c04e813512124c8c0a380d0807f07d40c58027011600fc00083cb2646015402986b70686044c130802d00b243b2029c0550316009c01f83cb0002021c04581e903ea07bc03585570192041c0b98052820f022c94240c983de07d42ab808701163904a5d4053a64618b4029818101a22244090810c80a74c8c09080c90c8e044c0298fcb21de436c2b182c704fd032688f910b04fa439a035c03f00020f2c991818b004e0e2ca5d808b00d6491202ac18b004e022c02a80c903d207d40bb40558316009c0f481f501020a2c01f83cb00024c8c922403f879e062c013803f0102021c04581e903ea07bc210817b00aa)) (q (ReplayFast.packedGroup 6 0x4600e83e50022003c15680050df619ac0238f3a803b00440f28161001e0ab400180052412099c032812d0cf61c048e19519230a02ac061825102ce002c19683dd0f6a01f43e782a48023003c1568003000a48242128655038e196c03287011c7204b2007c005001e019c6e38865023e000c90480110ee638e4021826b208500460018005001e579430680671b8e219408f9209007e021c24a804320f2419c14f9096801f000c0028009001e0044af681230156032c00d81e501d20f0c0ca807d06263d9a008c0030022485c00d81e5002b01f47b18f71052a3d9a008c003000a4824096400f8006001490480110026208c13982751d76003430684950259002600280090022007a004c009083a0004001801501961b7c10f800f02e24b5c09140158002079400a803b02a1005600081e5013200540a84009883a000c00292092312002c0048703003e230400e401f802620ca00ec161016e063417980988013462420e93cd09be208c75d83f100ca04b2002c049003e047c09080050012007426f80310305007600f811f00921bf408a4009800a10740008009003e0484024805923960f4c04c8015809e015a002c01f023e01240028015007e02143b38099222e15f47fb4015800a00240248015004a015c0304015803e001406b811f00920f3400e4005803e047c0018005002200540a680231eb20fc411e82370bee530a011c015000a007c090834d023e000c24a83ab012608dc03481830dee1c043818043213d00560028011003e00fc0459498800b007c090811f00f20124002803f0102021c0748023002a01141db9498804700fc01180318dee0452011c42105ba060cad888fc803b418c82a8fdd05ca0262002c00902c20124001800503c9005612a830f06263afa002c0e90786102c10a844f0fe2463405c80050f920c2a002c40b042a113c3f891931d221fcc3d880350282081412280e5045a00143c782b902124f241ee9217008202fa004c01f024201240018425003a0024484957b1c2200f42ad809302de170c2e0806902e2008c2db81050ece452c06e8015062602c2011c031231204142bf874b00e20cfc81c401f8092000c00d81e500fa012c0658009003e58040189613024604140078f931f0e1c0442c401f8092026402580cb0006006c0f2807d003e008c7c1831303f629040b780b11f09008e001801b03ca012c00480230626017c121401f80960024065801b00920d1c091800f884a032c007801f032d017e189823309da0b9c4cf404b8006012400d804b00be018c13480e680c7000c00d81e500fa3d9202fc1e500fa0044027805700be3d9c18980e880bf203c1e2852680af004410b87fd0491013e008816103ca049c71887af232648ec05b4025802205840f28215004a03a2025c0490131006e000876700350126024811f024204d2024c34f0e021bec8ec8303023a060a01cc0eb2412043a00dc0010036196c0b08039055a000c221830900e603ac37d91fb23b2047431e80488073022c00982e309da00e43f9801728fe02da01cc0030142002c17185f1102a465c6e786970e0e4eb402583cf050a482401c404b8006398499e88210d11006e00080030132012c904801b021e190c334404b800603ac38086fb0096485c9af82da8097015406f8313188901269a880ea8073022c01c4045831a0b5a021c04302f242342838fde808742b42838fe080831d9c0058017085e017c8494039a27602d489c4031800216da00ec121043d00560da80e30531004600e8031004e00441e480451b61004600e802700660074018801502c2009c008806303c9004600e80ad0022009c0898145207d00460188015003a009c0089287270a04442c481e5065602940538d9e806300c40e1801d06a2009c00480a7015a0f5c03d806c8063005c00e8027015a00c400e8351004e10bc0b08d1905c500c602081e4803b518c00e8011037e00c419381610026026400b840b0f910076009844512de007421581e4803b004c8c4809928c600440df8161001602740a180390832081421c93b7114e22ac8cb85b30f0646946e7871f0e420b8c13084ed017602bc34d86cf003a01fa01cc5f302760a8a012c143006a1ec43f987dc8023004401281a5009a026c0134011804a0d9c01281a5009a02b400a8010804b00e400480250023518c0084039804a4624a31876700861f4a012c44528b600940048038804b02cca3c8024807300e498f83c907ce00dc00986648073052c01240318166052a012c0ad027100461a185b10086015a004c009002a012406780110072009a008c009002a033c01380130096132c16980251cb60044836804f0192075c0e88219063200c413f404f85d207e4140830b04be00c628c822f0ff223e2008c307068641c2004c1e5006202b4008804b007200241e19062801300c405684230022012c1d780088073004c0af804a806300540f280970062009c16085348063079400a80130022025c025815f0a69008e03e8f668013013c0f28015002600c403a8023013e11dc2ef821502be002c0098015001200e409786a701b615bc0da409f8026057c0ee831907860352011c21502be55c404b903f004604c203ac5f524da0f7a011c253042e018401181f8809f004c0af801509960b4cab8903f002608540af804f043207442c381dc809f) (q (ReplayFast.packedGroup 6 0x4c0c681a08003000c0048005034a0044013800d02c2193cabd8007082655dc00082cb12260af2003c005000e002c0d28807042d0036005800700120ae400281a50022003411882b6801b002c0008005034a246c3d7918d2839002e0098007000a069412481cb04ad001e003800d0002070c0624007801e0ebc006800b0002070c00281a50026054c1a282e30d3a17bc897800700b6069c361820e801f1d9c006c005001a1c748c4801d08ae000400281a500220054013400d8016002421080050e3a0fc400681830c92224c00e84570059003600880270012032c0b080ab231205f40059411001a003c018893b090a1ef491d801a801f000400281a500260c3c3c38254801b001438e800b08ae0044013800901960584055800d000a069401880a90909002e0078002801300240088027003e00ec00c8161002e0004009800b016e03640734019800a007c46b8008802f0014199400f887e001438e400981a2002400283230349002604c80d1000a069400980bd01a2105c00281a50d8a1194171400183ca00040068005034a003c00483330c1e1db489791710dce45b2004c00f0012000400880271b4255ec0068005034a1db41a186b701f645bc3739172801f00240028011004e003c32d8da1084a032c31a896124f6185c0e4400f800a183c19980230003079400295f9000a00240f280011c1a1adc1a1800e801300440058161000a069400482e2802b022480f400d800a1d8c00b866b000a4c2448c80191b4e001400b866b2612025400b866b001a00640028919244e4c2400a81a5062e00840c4841b273e208a010c011004e0f4c01d8098802b001422f91d10042005200cc00d000a006401280d72929009600c800d002e19ac00283270d0a1db488b884501c100660128019000a005c014866b12324c2483a918701c1009600b866b2452001431f8029001a054c0d295e504ee37041a292e700a200d48919135206244dc48c868526121984385856b207e18ac897818704821a642a9401987ae003600b866b000a06940088027004a1a2c006803b0d0a4c2400c865b0c7a058405582e30056002a00cc00502ad00360198025002e19ac017936328460f2413b93110032003411f402f800a00443b68017123200cc01281c30cd637049888685068a40c432081071f36448c88e8297005e445c1cb9136806b005c3358005068a1a1c3208054804b009400880270006000400b86bf0cd6208c789880505d62a2200bc017000a3672019c005002204f40134031800a069400981a11c020c2a016c199013100a6002876c804b00143b140238eda42ea00fc00502b900760028db0803700140474017800a1d8c07e40038022009c00181a5001609ec00b40158c1e0ccc89f40138022009c0268003034900460028032801f183c19990b680131064738889d10fa205c44a881d231a1a742f8820509da4fe4360802b239a1d6c9db93c527ce209c3758509015e05e42b3805d01da1e540c34005806e000e005800f0022000c002823311ea069a002c00301320784171400380220014004800b0692004c00a8003003600740eb8233059620f40b481e5039a307c10b80cd0b4a099200ec00900160054002802303c6007c3538831003a0b52011c0090016001400a80110026006c011816101a220c40b4889d102e0242011c00501a2005400586a71062007644e88170bea002c2f784ed09fe02ac964822504e20f941f48123060a1bdc07b401b869209541218257003a076c2f781610d4e20c4276874d1136227445082490fc2205c3fc83b1066a13fc0a780ab058654fc96440118022006c00980b680370014068801105c6002c418889d102e22548c685ef017201bc077401185c6002c2f78015000a08a401196010e9a3834055801b27560042011c2e3000a05840689391001500762f881a1003a076a00fc5f10016078c00ec4ed271d006e00484e8802b0b8c00280d1001617bc00186a71062227440b93e701c600b2008c1d703b61ff418c400f800a0342004c0090076000c3b3800f021a000c2488701000a44748a780d1063e08d418f86a70465003e01d87670012000c00a88eb021a424a004c009008e000c008800f023604840a48087005216040d485a70bae014a007c03b0006003c00ac7670071003e37d801508861e94008830304da023400740158012011a008c003023e03d40788015011a006c0089209069d005600a82f5003a163c00dc11f00061c1400d401d823e003a00ac0f5023e110c0018073002a1c14007801b83ca01f47bb4015823e000c0078011802a0792007c12b005100262fa8009023a09c411040098012000c221830905fe0c143688011001e148409180c70182130c04188fe802317d4090943f044205ac049400f802617e42fa820b00ea048c1f680a3256e0d6a004c5f50416004c00183e907fe0acc15a8475001e048408e80c708aa01d40ac826d0df6002406985f90a8a151c092400f87d24e62004c163098615e403b4005800a006c00840058022003c0048003000a482408f8121007e0fac00e921712a6007c99e806b0dfa0214011913c803f04841f58005001e047c00e895300221c0c00f4023a27205e489d401f807e421449f90748023003c00280030022047c0908e39003b54ec0a3401183ca000c00292090022005609692170029) (ReplayFast.packedGroup 0 0xc0008009000a54d2000c0990002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33066 : (runProg 6 (evenMask 217) (s33066,get4 s33066 0) p33066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h60 h63 h64 h80 h84 h88 h102 h103 h104 h112 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33066 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R (R Z7196 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z617 u80 80),Z4777,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1498 93),Z5447,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z6156,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z172,Z3842,(R (R Z7441 u16 16) u80 80),Z172⟩,⟨(R u20 Z992 20),(R (R Z4963 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1729,(R Z5572 u112 112),Z1729,Z1729⟩,⟨Z2666,(R (R Z6342 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z349 u103 103),Z4203,(R Z7575 u88 88),(R Z349 u103 103)⟩,⟨(R Z1196 u88 88),Z5091,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1949,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1949,Z1949⟩,⟨(R u104 Z2878 104),Z6534,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z516,(R Z4535 u112 112),Z516,Z516⟩,⟨Z1376,(R (R Z5219 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2238,Z5956,Z2238,Z2238⟩,⟨Z3333,(R Z6805 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,Z7307,(R u65 Z29 65)⟩,⟨(R Z719 u80 80),(R (R Z4823 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5475 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z6212,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R (R Z7468 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u20 Z1008 20),(R Z4989 u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u39 Z1783 39),Z5601,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2750,Z6386,Z2750,Z2750⟩⟩,⟨⟨(R u104 Z392 104),Z4315,(R Z7655 u88 88),(R u104 Z392 104)⟩,⟨(R u20 Z1213 20),Z5116,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2110 109),(R Z5743 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2964,Z6586,Z2964,Z2964⟩⟩,⟨⟨Z544,(R (R (R Z4610 u60 60) u102 102) u124 124),Z544,Z544⟩,⟨Z1406,Z5247,Z1406,Z1406⟩,⟨(R Z2265 u60 60),Z5994,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3403,Z6841,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R (R Z7400 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4865 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),Z6260,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z275,(R Z4032 u112 112),(R (R (R Z7485 u16 16) u64 64) u80 80),Z275⟩,⟨Z1105,(R Z5022 u102 102),Z1105,Z1105⟩,⟨Z1832,(R (R Z5635 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u63 (R u39 Z2795 39) 63),Z6434,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z470,(R Z4363 u126 126),Z7734,Z470⟩,⟨(R u93 Z1292 93),(R Z5139 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2160,(R (R Z5797 u102 102) u112 112),Z2160,Z2160⟩,⟨(R u63 Z3018 63),Z6660,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z563,(R (R (R Z4700 u60 60) u112 112) u124 124),Z563,Z563⟩,⟨(R u20 Z1427 20),(R Z5278 u102 102),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2313 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3464,(R (R Z6940 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨(R Z932 u84 84),Z4915,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5536,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4111 u60 60) u124 124),(R (R Z7511 u64 64) u88 88),(R u39 Z310 39)⟩,⟨Z1148,(R Z5052 u126 126),Z1148,Z1148⟩,⟨Z1860,(R (R Z5669 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2840,(R Z6474 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z498,(R Z4452 u112 112),(R Z7796 u64 64),Z498⟩,⟨Z1344,Z5174,Z1344,Z1344⟩,⟨Z2197,(R Z5841 u126 126),Z2197,Z2197⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6776,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4749 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5422 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3566,(R (R Z7076 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4800,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5452 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2500 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z182,Z3854,(R (R Z7446 u16 16) u80 80),Z182⟩,⟨(R u20 Z996 20),Z4968,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1736,(R Z5577 u112 112),Z1736,Z1736⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z353,(R Z4220 u102 102),(R Z7587 u64 64),Z353⟩,⟨Z1200,(R (R Z5099 u60 60) u124 124),Z1200,Z1200⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z5719 u102 102),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨Z2893,Z6546,Z2893,Z2893⟩⟩,⟨⟨Z522,(R Z4556 u102 102),Z522,Z522⟩,⟨Z1383,Z5225,Z1383,Z1383⟩,⟨Z2242,Z5968,Z2242,Z2242⟩,⟨Z3351,Z6812,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,Z7317,(R u65 Z34 65)⟩,⟨Z724,(R Z4829 u102 102),Z724,Z724⟩,⟨(R u29 Z1554 29),(R (R Z5479 u102 102) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),(R Z6232 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3883,(R (R (R Z7473 u16 16) u64 64) u80 80),Z244⟩,⟨(R u29 Z1044 29),(R Z4997 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),(R (R Z5605 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2756,(R Z6404 u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z415 1),Z4332,(R Z7671 u88 88),(R u1 Z415 1)⟩,⟨(R u20 Z1218 20),(R Z5122 u112 112),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2122 109),(R Z5748 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z6596,Z2982,Z2982⟩⟩,⟨⟨Z548,(R (R Z4615 u102 102) u126 126),Z548,Z548⟩,⟨Z1410,(R Z5256 u126 126),Z1410,Z1410⟩,⟨Z2277,Z6006,Z2277,Z2277⟩,⟨Z3427,Z6850,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R (R Z7406 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4886 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R Z5518 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z6276,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,(R Z4044 u126 126),(R Z7489 u88 88),Z285⟩,⟨Z1114,(R (R Z5027 u102 102) u126 126),Z1114,Z1114⟩,⟨(R u104 Z1845 104),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2802 63),Z6444,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z476,Z4373,Z7752,Z476⟩,⟨Z1310,Z5144,Z1310,Z1310⟩,⟨Z2175,(R (R Z5802 u102 102) u112 112),Z2175,Z2175⟩,⟨(R (R Z3047 u124 124) u127 127),Z6674,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z569,(R Z4716 u126 126),Z569,Z569⟩,⟨Z1445,(R (R Z5283 u102 102) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2317 109),(R Z6054 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,Z6950,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z118 65)⟩,⟨(R u20 Z941 20),Z4923,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5540 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u39 Z318 39),Z4133,Z7534,(R u39 Z318 39)⟩,⟨Z1158,Z5061,Z1158,Z1158⟩,⟨Z1864,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1864,Z1864⟩,⟨Z2853,(R Z6484 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z502,(R Z4464 u126 126),(R Z7831 u64 64),Z502⟩,⟨Z1350,Z5179,Z1350,Z1350⟩,⟨Z2205,(R Z5848 u126 126),Z2205,Z2205⟩,⟨(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R Z6782 u16 16) u80 80),(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R (R Z3314 u112 112) u126 126) u127 127)⟩⟩,⟨⟨Z599,Z4755,Z599,Z599⟩,⟨(R u93 Z1486 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6120,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3591,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R Z7294 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4806,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5459 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R Z6186 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3866,(R (R Z7451 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u20 Z1000 20),(R Z4974 u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1759 u102 102),(R Z5582 u126 126),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z4240,(R Z7622 u64 64),Z365⟩,⟨Z1205,Z5104,Z1205,Z1205⟩,⟨(R u104 Z2075 104),Z5732,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2921 113),Z6564,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R (R Z4580 u60 60) u124 124),Z531,Z531⟩,⟨Z1389,Z5231,Z1389,Z1389⟩,⟨Z2247,Z5978,Z2247,Z2247⟩,⟨Z3375,(R Z6820 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R (R Z7342 u64 64) u88 88),(R u1 Z40 1)⟩,⟨(R Z750 u47 47),Z4838,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1564 29),(R Z5492 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6238,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z257,Z3958,(R (R Z7477 u16 16) u80 80),Z257⟩,⟨(R u93 Z1077 93),(R Z5003 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R Z5618 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6412,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u102 102),(R (R Z7684 u64 64) u88 88),(R u65 Z440 65)⟩,⟨Z1225,Z5127,Z1225,Z1225⟩,⟨Z2146,Z5768,Z2146,Z2146⟩,⟨(R (R Z2995 u124 124) u126 126),Z6636,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z555,(R (R Z4663 u60 60) u124 124),Z555,Z555⟩,⟨Z1414,(R Z5263 u112 112),Z1414,Z1414⟩,⟨(R (R Z2291 u112 112) u124 124),Z6014,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3452,Z6871,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R (R Z7410 u16 16) u64 64) u80 80),Z88⟩,⟨Z883,(R (R Z4896 u112 112) u126 126),Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),Z5525,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2574,(R (R Z6293 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z295 u102 102),Z4068,Z7498,(R Z295 u102 102)⟩,⟨Z1138,(R Z5040 u126 126),Z1138,Z1138⟩,⟨(R u104 Z1851 104),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2817,(R Z6454 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z486,(R (R Z4409 u60 60) u124 124),(R Z7765 u64 64),Z486⟩,⟨Z1327,(R Z5155 u126 126),Z1327,Z1327⟩,⟨Z2183,(R (R Z5807 u102 102) u112 112),Z2183,Z2183⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6704,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z579,(R (R (R Z4724 u60 60) u124 124) u126 126),Z579,Z579⟩,⟨(R Z1462 u124 124),(R Z5301 u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),Z6068,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3531,Z7020,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z128 65)⟩,⟨Z981,(R Z4935 u126 126),Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5554 u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,(R (R Z4178 u60 60) u124 124),Z7554,Z329⟩,⟨Z1172,Z5066,Z1172,Z1172⟩,⟨(R u109 Z1917 109),(R (R Z5690 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6496,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z506,(R Z4496 u112 112),(R Z7845 u64 64),Z506⟩,⟨Z1355,(R (R Z5187 u60 60) u124 124),Z1355,Z1355⟩,⟨(R Z2212 u47 47),(R (R Z5857 u60 60) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3318,(R (R Z6787 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z606,Z4764,Z606,Z606⟩,⟨(R u93 Z1490 93),Z5436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z6130,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3614,(R Z7107 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R (R Z7301 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z694 u16 16),Z4814,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),Z5467,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),Z6200,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R (R Z7456 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u20 Z1004 20),(R Z4982 u102 102),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1763 u102 102),Z5591,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2736,Z6374,Z2736,Z2736⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4246 u126 126),(R Z7643 u88 88),(R (R Z378 u16 16) u40 40)⟩,⟨Z1209,(R Z5110 u112 112),Z1209,Z1209⟩,⟨(R u45 Z2084 45),(R Z5738 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6576,Z2942,Z2942⟩⟩,⟨⟨Z539,(R (R Z4602 u102 102) u112 112),Z539,Z539⟩,⟨Z1396,(R Z5238 u102 102),Z1396,Z1396⟩,⟨Z2255,Z5986,Z2255,Z2255⟩,⟨Z3393,(R Z6826 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7381,(R u1 Z45 1)⟩,⟨(R Z772 u80 80),(R Z4850 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5499 u112 112),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2531 49),(R Z6248 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z264,Z3991,(R (R Z7481 u16 16) u80 80),Z264⟩,⟨Z1095,(R (R Z5009 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1822,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1822,Z1822⟩,⟨(R (R Z2785 u102 102) u126 126),Z6424,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z460,(R (R Z4357 u60 60) u124 124),(R Z7696 u64 64),Z460⟩,⟨Z1278,Z5132,Z1278,Z1278⟩,⟨Z2156,(R (R (R Z5780 u60 60) u112 112) u124 124),Z2156,Z2156⟩,⟨Z2999,(R Z6652 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z559,(R (R Z4683 u60 60) u124 124),Z559,Z559⟩,⟨Z1419,(R Z5268 u102 102),Z1419,Z1419⟩,⟨(R u45 Z2298 45),Z6024,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3458,(R (R Z6886 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R (R Z7417 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z927,Z4907,Z927,Z927⟩,⟨Z1645,(R Z5530 u126 126),Z1645,Z1645⟩,⟨(R u49 Z2578 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4087 u102 102),(R Z7505 u88 88),(R Z299 u102 102)⟩,⟨(R Z1143 u88 88),(R Z5045 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1856 104),(R Z5658 u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2836 u103 103),(R Z6466 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z492,(R Z4416 u126 126),(R Z7781 u64 64),Z492⟩,⟨Z1333,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1333,Z1333⟩,⟨Z2187,(R (R Z5812 u102 102) u126 126),Z2187,Z2187⟩,⟨(R Z3183 u61 61),(R Z6736 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z586 u16 16),Z4739,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1468 29),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6084,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3545,(R (R Z7069 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R (R Z7435 u16 16) u80 80),Z141⟩,⟨(R Z986 u84 84),(R Z4957 u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,Z5566,Z1712,Z1712⟩,⟨Z2626,(R (R Z6330 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z340,Z4194,(R Z7565 u64 64),Z340⟩,⟨Z1191,(R Z5071 u126 126),Z1191,Z1191⟩,⟨Z1943,(R Z5696 u126 126),Z1943,Z1943⟩,⟨Z2871,Z6518,Z2871,Z2871⟩⟩,⟨⟨Z510,(R (R Z4503 u60 60) u124 124),Z510,Z510⟩,⟨Z1359,Z5210,Z1359,Z1359⟩,⟨Z2229,(R (R Z5864 u112 112) u126 126),Z2229,Z2229⟩,⟨Z3325,(R Z6794 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z613 u80 80),Z4771,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),Z6146,(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩,⟨Z3619,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R (R Z7198 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z618,(R (R Z4781 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1499 93),Z5448,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z6162,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z174,Z3843,(R (R Z7442 u16 16) u80 80),Z174⟩,⟨(R u20 Z993 20),(R Z4964 u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1730,Z5573,Z1730,Z1730⟩,⟨(R Z2675 u124 124),(R (R Z6344 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z350 u103 103),Z4206,(R Z7576 u88 88),(R Z350 u103 103)⟩,⟨(R Z1197 u88 88),(R Z5093 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1989 39),Z5710,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u104 Z2880 104),Z6536,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z517,(R (R Z4542 u60 60) u124 124),Z517,Z517⟩,⟨Z1380,(R Z5220 u126 126),Z1380,Z1380⟩,⟨Z2239,Z5960,Z2239,Z2239⟩,⟨Z3335,(R Z6806 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7308 u88 88),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R Z4824 u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5476 u102 102) u112 112),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),Z6216,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R (R Z7470 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u20 Z1009 20),Z4991,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1789,Z5602,Z1789,Z1789⟩,⟨Z2751,Z6388,Z2751,Z2751⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4316,(R (R Z7659 u64 64) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1214 20),Z5117,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2115 109),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨Z545,(R (R (R Z4611 u60 60) u102 102) u124 124),Z545,Z545⟩,⟨Z1407,(R Z5249 u102 102),Z1407,Z1407⟩,⟨(R Z2266 u60 60),Z5996,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3412,Z6842,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R (R Z7402 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4869 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5509,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z6268,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,(R (R Z4040 u60 60) u124 124),(R (R Z7486 u16 16) u80 80),Z276⟩,⟨Z1107,(R Z5023 u102 102),Z1107,Z1107⟩,⟨Z1833,(R Z5638 u112 112),Z1833,Z1833⟩,⟨(R u63 Z2796 63),Z6436,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z471,(R Z4364 u126 126),Z7735,Z471⟩,⟨(R u93 Z1293 93),Z5141,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,(R Z5798 u102 102),Z2162,Z2162⟩,⟨(R Z3023 u60 60),Z6664,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z565,(R (R Z4703 u112 112) u126 126),Z565,Z565⟩,⟨(R u20 Z1430 20),(R Z5279 u102 102),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2314 109),Z6046,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3465,(R (R Z6942 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨(R Z933 u84 84),(R Z4916 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5537 u112 112),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,(R (R Z4112 u60 60) u124 124),Z7516,Z314⟩,⟨Z1151,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1151,Z1151⟩,⟨(R u104 Z1861 104),(R Z5674 u102 102),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2841,(R Z6476 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z499,(R (R Z4458 u60 60) u124 124),Z7820,Z499⟩,⟨Z1347,(R (R Z5175 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2198,(R (R (R Z5844 u60 60) u112 112) u124 124),Z2198,Z2198⟩,⟨(R (R (R (R Z3311 u112 112) u124 124) u126 126) u127 127),(R (R Z6779 u16 16) u80 80),(R (R (R (R Z3311 u112 112) u124 124) u126 126) u127 127),(R (R (R (R Z3311 u112 112) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z593,Z4751,Z593,Z593⟩,⟨(R (R u29 Z1483 29) u61 61),Z5424,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2331 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3569,(R (R Z7077 u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R (R Z7237 u64 64) u88 88),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4801,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5455 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3855,(R (R Z7447 u16 16) u80 80),Z185⟩,⟨(R u20 Z997 20),(R Z4970 u102 102),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1737,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1737,Z1737⟩,⟨(R (R Z2679 u84 84) u124 124),Z6350,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z354,Z4227,Z7599,Z354⟩,⟨(R u20 Z1202 20),(R Z5100 u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R Z5720 u102 102) u112 112),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u49 Z2895 49),Z6548,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z524,Z4564,Z524,Z524⟩,⟨Z1384,(R Z5226 u102 102),Z1384,Z1384⟩,⟨Z2243,(R (R Z5970 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3352,Z6815,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3706,(R Z7320 u88 88),Z35⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4833 u112 112),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1555 29),Z5488,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R (R Z6233 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z247,Z3884,(R (R Z7474 u16 16) u80 80),Z247⟩,⟨(R u29 Z1057 29),Z4998,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1813 u103 103),(R Z5606 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2757,Z6406,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z421 1),(R Z4333 u102 102),(R (R Z7672 u64 64) u88 88),(R u1 Z421 1)⟩,⟨(R u20 Z1219 20),Z5123,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2136,(R (R (R Z5750 u60 60) u124 124) u126 126),Z2136,Z2136⟩,⟨Z2992,(R Z6600 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z550,(R (R Z4616 u102 102) u126 126),Z550,Z550⟩,⟨Z1411,Z5258,Z1411,Z1411⟩,⟨Z2283,Z6008,Z2283,Z2283⟩,⟨Z3430,(R Z6855 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R (R Z7407 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4887 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),(R Z5519 u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2556 113),Z6278,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z287,Z4055,Z7490,Z287⟩,⟨Z1119,Z5036,Z1119,Z1119⟩,⟨Z1846,(R (R Z5645 u112 112) u126 126),Z1846,Z1846⟩,⟨(R u63 (R u39 Z2804 39) 63),(R Z6448 u64 64),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z477,(R Z4387 u102 102),(R Z7753 u64 64),Z477⟩,⟨Z1316,(R (R Z5145 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2176,(R Z5803 u102 102),Z2176,Z2176⟩,⟨(R (R Z3048 u124 124) u127 127),Z6680,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z573,(R (R (R Z4721 u60 60) u124 124) u126 126),Z573,Z573⟩,⟨Z1451,(R (R Z5295 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2318 109),(R Z6056 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,Z6953,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z125 65)⟩,⟨Z962,Z4924,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5542 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4136,Z7546,(R u39 Z320 39)⟩,⟨Z1167,Z5062,Z1167,Z1167⟩,⟨Z1868,(R (R Z5678 u102 102) u126 126),Z1868,Z1868⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6488 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z503,(R Z4479 u102 102),(R Z7832 u64 64),Z503⟩,⟨Z1351,(R (R Z5180 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2209,(R (R (R Z5850 u60 60) u124 124) u126 126),Z2209,Z2209⟩,⟨(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R Z6783 u16 16) u80 80),(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R (R Z3315 u112 112) u124 124) u127 127)⟩⟩,⟨⟨Z600,Z4756,Z600,Z600⟩,⟨(R u93 Z1487 93),Z5431,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R Z6122 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3595,(R Z7083 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z671,(R Z4808 u112 112),Z671,Z671⟩,⟨(R u29 Z1507 29),Z5460,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),(R Z6188 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3868,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z191 u84 84)⟩,⟨(R u20 Z1001 20),Z4975,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1760 u102 102),(R (R (R Z5584 u60 60) u124 124) u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2714 113),Z6362,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4242 u60 60) u124 124),Z7630,(R Z374 u16 16)⟩,⟨(R u20 Z1206 20),(R Z5106 u102 102),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u104 (R (R Z2077 u102 102) u103 103) 104) u112 112),(R Z5733 u112 112),(R (R u104 (R (R Z2077 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2077 u102 102) u103 103) 104) u112 112)⟩,⟨(R u113 Z2928 113),(R Z6566 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z533,(R Z4584 u126 126),Z533,Z533⟩,⟨Z1391,(R (R Z5232 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2249,Z5980,Z2249,Z2249⟩,⟨Z3378,(R Z6822 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,Z7363,(R u1 Z42 1)⟩,⟨Z767,Z4845,Z767,Z767⟩,⟨(R u29 Z1565 29),(R Z5494 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z6242,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z261,(R (R Z3962 u60 60) u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),Z261⟩,⟨(R u93 Z1082 93),Z5005,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R Z5619 u102 102),Z1818,Z1818⟩,⟨(R Z2782 u126 126),Z6414,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4343,(R Z7685 u88 88),(R u65 Z446 65)⟩,⟨Z1254,Z5128,Z1254,Z1254⟩,⟨Z2150,(R (R Z5771 u60 60) u124 124),Z2150,Z2150⟩,⟨(R Z2996 u124 124),Z6640,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z556,(R (R Z4664 u60 60) u124 124),Z556,Z556⟩,⟨(R u20 Z1415 20),Z5264,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2292 u124 124),Z6016,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3454,(R Z6873 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨(R u20 Z894 20),(R (R Z4898 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5526,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2575,(R (R Z6294 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z296 u102 102),Z4075,(R Z7500 u64 64),(R Z296 u102 102)⟩,⟨Z1139,(R Z5042 u112 112),Z1139,Z1139⟩,⟨Z1852,(R Z5654 u102 102),Z1852,Z1852⟩,⟨Z2820,(R Z6456 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z488,(R (R Z4410 u60 60) u124 124),(R Z7767 u64 64),Z488⟩,⟨Z1328,(R Z5158 u102 102),Z1328,Z1328⟩,⟨Z2184,(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),Z2184,Z2184⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6708 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z580,Z4733,Z580,Z580⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z5304 u60 60) u112 112) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z6078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3533,Z7054,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z129 65)⟩,⟨(R Z983 u84 84),Z4952,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5555 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z331,(R (R Z4179 u60 60) u124 124),(R Z7556 u64 64),Z331⟩,⟨Z1173,Z5067,Z1173,Z1173⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5693 u112 112),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2867,Z6500,Z2867,Z2867⟩⟩,⟨⟨Z507,Z4498,(R Z7850 u64 64),Z507⟩,⟨Z1356,(R Z5188 u126 126),Z1356,Z1356⟩,⟨Z2223,(R Z5858 u126 126),Z2223,Z2223⟩,⟨Z3319,(R (R Z6789 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z607,(R (R Z4765 u60 60) u124 124),Z607,Z607⟩,⟨(R u93 Z1491 93),Z5437,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z6134,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3615,(R Z7112 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R (R Z7303 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z695 u16 16),Z4815,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z6206,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R (R Z7457 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R u20 Z1005 20),(R Z4986 u112 112),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1765,(R Z5593 u112 112),Z1765,Z1765⟩,⟨Z2742,Z6378,Z2742,Z2742⟩⟩,⟨⟨Z380,(R Z4247 u126 126),(R Z7646 u88 88),Z380⟩,⟨Z1210,(R (R Z5112 u60 60) u124 124),Z1210,Z1210⟩,⟨(R u45 Z2095 45),Z5739,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,Z6578,Z2946,Z2946⟩⟩,⟨⟨Z541,(R (R Z4603 u102 102) u112 112),Z541,Z541⟩,⟨Z1400,(R Z5242 u112 112),Z1400,Z1400⟩,⟨Z2257,Z5988,Z2257,Z2257⟩,⟨Z3395,(R (R Z6828 u64 64) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,Z7385,(R u65 Z62 65)⟩,⟨(R Z773 u80 80),Z4852,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2532 49),Z6252,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z265,Z4004,(R (R (R Z7482 u16 16) u64 64) u80 80),Z265⟩,⟨Z1096,(R Z5010 u126 126),Z1096,Z1096⟩,⟨Z1826,(R (R Z5623 u102 102) u126 126),Z1826,Z1826⟩,⟨(R (R Z2786 u102 102) u126 126),Z6426,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z462,(R (R Z4358 u60 60) u124 124),(R Z7704 u64 64),Z462⟩,⟨(R u93 Z1281 93),(R Z5133 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,(R (R Z5783 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u63 Z3011 63),Z6654,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z560,(R (R Z4684 u60 60) u124 124),Z560,Z560⟩,⟨(R u20 Z1421 20),Z5270,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2299 45),(R Z6028 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3460,(R Z6905 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R (R Z7418 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z929,Z4908,Z929,Z929⟩,⟨(R (R Z1653 u80 80) u88 88),Z5532,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,(R Z4088 u102 102),(R Z7506 u88 88),Z300⟩,⟨(R Z1144 u88 88),(R (R (R Z5048 u60 60) u112 112) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1857 104),Z5659,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6468 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z495,(R Z4435 u102 102),(R Z7786 u64 64),Z495⟩,⟨Z1335,(R (R Z5163 u102 102) u126 126),Z1335,Z1335⟩,⟨Z2188,(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),Z2188,Z2188⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z6749 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4740,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1471 29),Z5418,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z6090,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3551,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3827,(R (R Z7437 u16 16) u80 80),(R u20 Z158 20)⟩,⟨Z988,Z4960,Z988,Z988⟩,⟨Z1723,(R Z5567 u112 112),Z1723,Z1723⟩,⟨Z2628,(R (R Z6334 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z343,Z4195,(R Z7567 u88 88),Z343⟩,⟨Z1192,Z5088,Z1192,Z1192⟩,⟨(R Z1945 u40 40),(R (R (R Z5699 u60 60) u112 112) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2872 104),Z6524,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z511,(R (R Z4504 u60 60) u124 124),Z511,Z511⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨Z2232,(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),Z2232,Z2232⟩,⟨Z3326,Z6795,Z3326,Z3326⟩⟩,⟨⟨(R Z614 u80 80),Z4772,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5441 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z6148,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3620,(R (R Z7191 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R (R Z7199 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4782 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R Z5449 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z6164,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z176,Z3848,(R (R (R Z7443 u16 16) u64 64) u80 80),Z176⟩,⟨(R u20 Z994 20),Z4966,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1733,(R (R Z5574 u60 60) u124 124),Z1733,Z1733⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4208,(R (R Z7577 u64 64) u88 88),(R Z351 u103 103)⟩,⟨(R Z1198 u88 88),Z5095,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1993 39),(R (R Z5714 u60 60) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u104 Z2883 104),Z6542,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z518,(R (R Z4543 u60 60) u124 124),Z518,Z518⟩,⟨Z1381,Z5222,Z1381,Z1381⟩,⟨Z2240,Z5962,Z2240,Z2240⟩,⟨Z3337,Z6808,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z7314,(R u65 Z31 65)⟩,⟨(R Z721 u80 80),Z4826,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5477 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),Z6222,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R (R Z7471 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u20 Z1013 20),(R Z4993 u102 102),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1800,(R Z5603 u112 112),Z1800,Z1800⟩,⟨Z2753,Z6394,Z2753,Z2753⟩⟩,⟨⟨Z406,Z4319,(R Z7667 u88 88),Z406⟩,⟨Z1215,Z5120,Z1215,Z1215⟩,⟨(R u109 Z2116 109),(R (R Z5745 u112 112) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2967 u60 60),Z6592,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z546,(R (R (R Z4612 u60 60) u102 102) u124 124),Z546,Z546⟩,⟨Z1408,(R Z5253 u112 112),Z1408,Z1408⟩,⟨Z2270,Z6002,Z2270,Z2270⟩,⟨Z3417,(R Z6847 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R (R Z7404 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5515,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),Z6270,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,(R Z4042 u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),Z281⟩,⟨Z1108,(R Z5025 u102 102),Z1108,Z1108⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨(R u39 Z2797 39),Z6438,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z472,Z4369,(R Z7740 u64 64),Z472⟩,⟨Z1304,Z5142,Z1304,Z1304⟩,⟨Z2166,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2166,Z2166⟩,⟨Z3045,Z6668,Z3045,Z3045⟩⟩,⟨⟨Z567,(R (R Z4709 u60 60) u124 124),Z567,Z567⟩,⟨Z1440,(R (R Z5280 u102 102) u112 112),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6048,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3467,(R (R Z6944 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z116 65)⟩,⟨Z934,Z4917,Z934,Z934⟩,⟨(R (R Z1658 u80 80) u88 88),Z5538,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4116 u126 126),(R Z7521 u64 64),(R u39 Z315 39)⟩,⟨Z1154,Z5058,Z1154,Z1154⟩,⟨(R u104 Z1862 104),(R (R Z5675 u102 102) u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2844,(R Z6478 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z500,(R (R Z4459 u60 60) u124 124),Z7828,Z500⟩,⟨Z1348,(R Z5176 u126 126),Z1348,Z1348⟩,⟨Z2199,(R (R Z5845 u112 112) u126 126),Z2199,Z2199⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z6780 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z594,Z4753,Z594,Z594⟩,⟨(R u93 Z1484 93),Z5425,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z6116,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3575,(R (R Z7078 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7275,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4802,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),Z5457,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3857,(R (R Z7449 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R u20 Z998 20),Z4972,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1753,(R (R Z5579 u112 112) u126 126),Z1753,Z1753⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6354 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z356,Z4232,Z7612,Z356⟩,⟨Z1203,Z5102,Z1203,Z1203⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R Z5722 u60 60) u102 102) u124 124),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R u49 Z2901 49),Z6552,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z525,Z4568,Z525,Z525⟩,⟨Z1385,Z5228,Z1385,Z1385⟩,⟨Z2244,(R (R Z5972 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3359,(R Z6817 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R Z7334 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z4835 u60 60) u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1556 29),(R Z5489 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3885,(R (R Z7475 u16 16) u80 80),Z255⟩,⟨(R u93 Z1070 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),Z5611,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2764,Z6408,Z2764,Z2764⟩⟩,⟨⟨Z429,(R Z4334 u102 102),(R (R Z7677 u64 64) u88 88),Z429⟩,⟨(R u20 Z1220 20),(R (R Z5124 u60 60) u124 124),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2138,(R Z5757 u102 102),Z2138,Z2138⟩,⟨(R (R Z2993 u124 124) u126 126),Z6630,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z551,Z4652,Z551,Z551⟩,⟨Z1412,(R Z5259 u102 102),Z1412,Z1412⟩,⟨(R (R Z2289 u112 112) u124 124),Z6010,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3434,Z6863,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R (R Z7408 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4891 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u64 64),Z5521,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2557 113),Z6284,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z4064,Z7494,Z290⟩,⟨Z1120,(R Z5037 u112 112),Z1120,Z1120⟩,⟨(R u104 Z1849 104),(R (R Z5647 u60 60) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 Z2805 63),(R Z6450 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z478,(R Z4403 u112 112),(R Z7758 u64 64),Z478⟩,⟨Z1317,Z5153,Z1317,Z1317⟩,⟨Z2177,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2177,Z2177⟩,⟨(R Z3049 u124 124),(R Z6688 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z574,(R (R (R Z4722 u60 60) u124 124) u126 126),Z574,Z574⟩,⟨(R Z1460 u84 84),(R Z5298 u112 112),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2319 109),Z6058,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,(R Z6973 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z126 65)⟩,⟨Z979,(R Z4932 u112 112),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5548 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,(R Z4156 u102 102),Z7549,Z321⟩,⟨Z1170,Z5063,Z1170,Z1170⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5687,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z6492 u64 64) u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z504,Z4487,(R Z7836 u64 64),Z504⟩,⟨Z1353,(R Z5181 u126 126),Z1353,Z1353⟩,⟨(R Z2210 u47 47),(R (R (R Z5854 u60 60) u112 112) u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3316 u112 112) u124 124) u126 126),(R (R Z6784 u16 16) u80 80),(R (R (R Z3316 u112 112) u124 124) u126 126),(R (R (R Z3316 u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z601,Z4757,Z601,Z601⟩,⟨(R u93 Z1488 93),Z5432,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R Z6124 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3596,(R Z7095 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R (R Z7298 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z692 u16 16),(R (R Z4810 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6192,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3873,(R (R Z7454 u16 16) u80 80),(R Z192 u84 84)⟩,⟨(R u20 Z1002 20),(R (R Z4976 u60 60) u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1761 u102 102),Z5587,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2731,Z6366,Z2731,Z2731⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4243 u60 60) u124 124),(R Z7637 u88 88),(R (R Z375 u16 16) u40 40)⟩,⟨(R u20 Z1207 20),Z5108,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R u104 (R (R Z2078 u102 102) u103 103) 104) u112 112),Z5734,(R (R u104 (R (R Z2078 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2078 u102 102) u103 103) 104) u112 112)⟩,⟨(R u113 Z2933 113),(R Z6568 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,(R Z4595 u102 102),Z536,Z536⟩,⟨Z1394,(R Z5233 u126 126),Z1394,Z1394⟩,⟨Z2251,(R Z5982 u88 88),Z2251,Z2251⟩,⟨Z3385,(R Z6823 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7379,(R u1 Z43 1)⟩,⟨Z768,(R (R Z4846 u60 60) u124 124),Z768,Z768⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5496 u60 60) u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2528 49),Z6244,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3976,(R (R Z7479 u16 16) u80 80),Z262⟩,⟨(R u93 Z1083 93),Z5006,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R (R Z5620 u102 102) u112 112),Z1820,Z1820⟩,⟨(R Z2783 u102 102),Z6416,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z455,(R Z4351 u112 112),(R (R Z7686 u64 64) u88 88),Z455⟩,⟨(R u29 Z1255 29),(R Z5129 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z5775,Z2151,Z2151⟩,⟨(R Z2997 u126 126),Z6644,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z557,(R Z4667 u126 126),Z557,Z557⟩,⟨Z1416,(R (R Z5265 u60 60) u124 124),Z1416,Z1416⟩,⟨(R (R Z2293 u112 112) u124 124),Z6020,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3455,(R Z6880 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R (R Z7412 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z908,(R (R (R Z4901 u60 60) u124 124) u126 126),Z908,Z908⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5527 u112 112),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4077,(R Z7501 u88 88),(R Z297 u102 102)⟩,⟨Z1140,Z5043,Z1140,Z1140⟩,⟨Z1854,Z5656,Z1854,Z1854⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6458 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z489,(R (R Z4412 u60 60) u124 124),(R Z7768 u64 64),Z489⟩,⟨Z1329,(R Z5159 u102 102),Z1329,Z1329⟩,⟨Z2185,(R (R (R Z5809 u102 102) u112 112) u126 126),Z2185,Z2185⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z6716 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4734,Z581,Z581⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5305 u112 112) u126 126),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),Z6080,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3540,(R Z7056 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z130 65)⟩,⟨(R Z984 u84 84),Z4954,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,(R (R Z4180 u60 60) u124 124),(R Z7560 u64 64),Z332⟩,⟨Z1186,(R Z5068 u112 112),Z1186,Z1186⟩,⟨Z1931,Z5694,Z1931,Z1931⟩,⟨Z2868,Z6508,Z2868,Z2868⟩⟩,⟨⟨Z508,(R (R Z4501 u60 60) u124 124),Z508,Z508⟩,⟨Z1357,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1357,Z1357⟩,⟨Z2224,(R (R (R Z5860 u60 60) u124 124) u126 126),Z2224,Z2224⟩,⟨Z3320,(R (R Z6791 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z611,(R Z4766 u126 126),Z611,Z611⟩,⟨(R u93 Z1492 93),(R Z5438 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6136,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3617,(R (R Z7117 u64 64) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R (R Z7305 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z696,Z4816,Z696,Z696⟩,⟨(R u93 Z1528 93),(R Z5471 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z6208,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3877,(R (R Z7459 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u20 Z1006 20),Z4987,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u39 Z1770 39),(R (R Z5595 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2748,Z6382,Z2748,Z2748⟩⟩,⟨⟨(R u104 Z383 104),(R Z4248 u126 126),(R (R Z7651 u64 64) u88 88),(R u104 Z383 104)⟩,⟨Z1211,(R Z5113 u126 126),Z1211,Z1211⟩,⟨(R u45 Z2096 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2952,Z6580,Z2952,Z2952⟩⟩,⟨⟨Z542,(R (R Z4604 u102 102) u112 112),Z542,Z542⟩,⟨Z1401,(R (R Z5244 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2260,Z5990,Z2260,Z2260⟩,⟨Z3397,(R Z6838 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R (R Z7398 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),(R (R Z4856 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5501 u112 112) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),Z6256,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,(R Z4015 u102 102),(R (R Z7483 u16 16) u80 80),Z267⟩,⟨Z1098,Z5014,Z1098,Z1098⟩,⟨Z1827,Z5632,Z1827,Z1827⟩,⟨Z2787,Z6428,Z2787,Z2787⟩⟩,⟨⟨Z465,(R (R Z4359 u60 60) u124 124),(R Z7722 u64 64),Z465⟩,⟨(R u93 Z1286 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,(R Z5784 u126 126),Z2158,Z2158⟩,⟨(R u63 Z3012 63),Z6656,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z561,(R (R (R Z4697 u60 60) u112 112) u124 124),Z561,Z561⟩,⟨(R u20 Z1424 20),(R (R Z5274 u60 60) u124 124),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2301 45),Z6030,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3462,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R (R Z7419 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z4910,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1654 u88 88),(R Z5533 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2586 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z308,(R (R Z4109 u60 60) u124 124),(R Z7507 u88 88),Z308⟩,⟨(R Z1145 u88 88),(R (R Z5049 u112 112) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1858,(R (R Z5660 u60 60) u124 124),Z1858,Z1858⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6470 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z496,(R Z4449 u112 112),(R Z7793 u64 64),Z496⟩,⟨Z1341,Z5172,Z1341,Z1341⟩,⟨Z2189,Z5839,Z2189,Z2189⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6753,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z589,(R Z4742 u102 102),Z589,Z589⟩,⟨(R u29 Z1473 29),Z5419,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R Z6098 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3561,(R (R Z7071 u16 16) u80 80),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3829,(R (R Z7438 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u20 Z990 20),(R Z4961 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1724,(R (R Z5569 u60 60) u124 124),Z1724,Z1724⟩,⟨(R u20 Z2647 20),(R (R Z6336 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z347,Z4196,(R Z7571 u88 88),Z347⟩,⟨Z1193,Z5089,Z1193,Z1193⟩,⟨(R Z1946 u40 40),(R (R Z5702 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2874 104),Z6528,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z512,(R Z4507 u126 126),Z512,Z512⟩,⟨Z1364,(R Z5213 u102 102),Z1364,Z1364⟩,⟨Z2236,(R (R (R Z5869 u60 60) u124 124) u126 126),Z2236,Z2236⟩,⟨Z3327,Z6799,Z3327,Z3327⟩⟩,⟨⟨Z615,Z4773,Z615,Z615⟩,⟨(R u93 Z1496 93),Z5443,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6152,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3632,(R (R Z7192 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R (R Z7200 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4799,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z178,Z3852,(R (R Z7444 u16 16) u80 80),Z178⟩,⟨(R u20 Z995 20),Z4967,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1735,(R Z5575 u126 126),Z1735,Z1735⟩,⟨(R Z2677 u84 84),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4219 u102 102),Z7582,(R Z352 u103 103)⟩,⟨(R Z1199 u88 88),Z5096,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1996 39),(R Z5718 u102 102),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2888 u88 88),Z6544,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z519,(R (R Z4544 u60 60) u124 124),Z519,Z519⟩,⟨Z1382,Z5223,Z1382,Z1382⟩,⟨Z2241,Z5964,Z2241,Z2241⟩,⟨Z3339,Z6811,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,Z7315,(R u65 Z32 65)⟩,⟨Z722,Z4827,Z722,Z722⟩,⟨Z1553,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2519 113),Z6224,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R (R Z7472 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1042,Z4996,Z1042,Z1042⟩,⟨Z1811,Z5604,Z1811,Z1811⟩,⟨Z2754,(R Z6402 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),Z4327,(R Z7670 u88 88),(R u1 Z408 1)⟩,⟨Z1216,Z5121,Z1216,Z1216⟩,⟨(R u109 Z2121 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),Z6594,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z547,(R (R Z4613 u102 102) u126 126),Z547,Z547⟩,⟨Z1409,(R (R Z5255 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2272,Z6004,Z2272,Z2272⟩,⟨Z3424,Z6849,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R (R Z7405 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4874 u102 102) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5516 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),Z6272,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,(R Z4043 u126 126),(R (R (R Z7488 u16 16) u64 64) u80 80),Z284⟩,⟨Z1111,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1111,Z1111⟩,⟨Z1838,(R (R Z5640 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6440,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z475,Z4372,Z7748,Z475⟩,⟨Z1307,(R Z5143 u112 112),Z1307,Z1307⟩,⟨Z2171,(R (R Z5800 u102 102) u126 126),Z2171,Z2171⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6672 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z568,(R (R Z4712 u60 60) u124 124),Z568,Z568⟩,⟨Z1442,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1442,Z1442⟩,⟨(R u109 Z2316 109),Z6050,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3489,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨Z936,(R (R Z4918 u60 60) u124 124),Z936,Z936⟩,⟨Z1659,(R (R Z5539 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2603 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,Z4122,Z7533,Z317⟩,⟨Z1155,Z5059,Z1155,Z1155⟩,⟨(R u104 Z1863 104),(R Z5676 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2847,(R Z6480 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z501,(R (R Z4460 u60 60) u124 124),Z7830,Z501⟩,⟨Z1349,(R Z5178 u112 112),Z1349,Z1349⟩,⟨Z2203,(R (R Z5847 u60 60) u124 124),Z2203,Z2203⟩,⟨(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127),(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z595,Z4754,Z595,Z595⟩,⟨(R u93 Z1485 93),(R Z5426 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6118,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3589,(R (R Z7080 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7286 u64 64),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4804 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5458,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3861,(R (R Z7450 u16 16) u80 80),Z189⟩,⟨(R u20 Z999 20),Z4973,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1758,(R (R Z5581 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u49 Z2682 49),(R Z6356 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,(R Z4235 u112 112),Z7620,Z359⟩,⟨Z1204,Z5103,Z1204,Z1204⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z5723 u102 102) u126 126),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u49 Z2907 49),Z6560,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z529,(R (R Z4577 u60 60) u124 124),Z529,Z529⟩,⟨Z1388,(R Z5230 u112 112),Z1388,Z1388⟩,⟨Z2246,Z5974,Z2246,Z2246⟩,⟨Z3372,(R Z6819 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7340 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4836 u126 126),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5491 u60 60) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3886,(R (R Z7476 u16 16) u80 80),Z256⟩,⟨(R u93 Z1076 93),(R Z5000 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R (R Z5614 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2773,Z6410,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),(R Z4335 u102 102),(R (R Z7681 u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1221,(R Z5125 u126 126),Z1221,Z1221⟩,⟨Z2145,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2145,Z2145⟩,⟨(R (R Z2994 u124 124) u126 126),Z6632,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z554,(R Z4655 u112 112),Z554,Z554⟩,⟨Z1413,Z5262,Z1413,Z1413⟩,⟨(R Z2290 u112 112),Z6012,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3451,Z6866,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3741,(R (R Z7409 u16 16) u80 80),Z87⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4895 u60 60) u112 112) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5523 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6288,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z294,Z4065,Z7495,Z294⟩,⟨Z1128,(R (R Z5039 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u104 Z1850 104),(R Z5648 u126 126),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6452 u88 88),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z483,(R Z4404 u112 112),(R Z7762 u64 64),Z483⟩,⟨Z1323,(R (R Z5154 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2180,(R (R Z5805 u102 102) u126 126),Z2180,Z2180⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6700 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z575,(R (R (R Z4723 u60 60) u124 124) u126 126),Z575,Z575⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5300 u60 60) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),Z6062,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3512,Z7004,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z127 65)⟩,⟨Z980,(R (R Z4934 u60 60) u124 124),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5552 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,(R (R Z4177 u60 60) u124 124),Z7552,Z328⟩,⟨Z1171,(R Z5064 u102 102),Z1171,Z1171⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5688 u112 112),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6494,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z505,Z4492,(R Z7841 u64 64),Z505⟩,⟨Z1354,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1354,Z1354⟩,⟨(R Z2211 u47 47),(R (R Z5855 u112 112) u126 126),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3317,(R (R Z6786 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z605,(R Z4759 u102 102),Z605,Z605⟩,⟨(R u93 Z1489 93),(R Z5434 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z6126,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3613,(R Z7106 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R (R Z7300 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),(R Z4811 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5462 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6196,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3874,(R (R Z7455 u16 16) u80 80),(R Z193 u84 84)⟩,⟨(R u20 Z1003 20),(R Z4977 u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1762,(R Z5589 u102 102),Z1762,Z1762⟩,⟨Z2734,Z6368,Z2734,Z2734⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4244 u60 60) u124 124),(R (R Z7642 u64 64) u88 88),(R (R Z377 u16 16) u40 40)⟩,⟨(R u20 Z1208 20),Z5109,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R u104 (R (R Z2080 u102 102) u103 103) 104) u112 112),(R (R Z5735 u60 60) u124 124),(R (R u104 (R (R Z2080 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2080 u102 102) u103 103) 104) u112 112)⟩,⟨(R u113 Z2939 113),Z6574,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z538,(R Z4596 u102 102),Z538,Z538⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨Z2253,(R Z5984 u88 88),Z2253,Z2253⟩,⟨Z3392,(R Z6824 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,Z7380,(R u1 Z44 1)⟩,⟨(R Z771 u80 80),(R Z4847 u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5497 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),(R Z6246 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3982,(R (R Z7480 u16 16) u80 80),Z263⟩,⟨Z1091,(R Z5007 u112 112),Z1091,Z1091⟩,⟨Z1821,(R Z5621 u102 102),Z1821,Z1821⟩,⟨(R (R Z2784 u102 102) u126 126),Z6422,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z459,Z4356,(R (R Z7687 u64 64) u88 88),Z459⟩,⟨(R u29 Z1260 29),Z5131,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2152,(R (R Z5776 u60 60) u124 124),Z2152,Z2152⟩,⟨(R (R Z2998 u124 124) u126 126),Z6648,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z558,Z4680,Z558,Z558⟩,⟨(R u20 Z1418 20),(R Z5266 u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6022,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3456,(R Z6882 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R (R Z7416 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z926,Z4906,Z926,Z926⟩,⟨Z1639,(R (R Z5529 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u49 Z2577 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4079,(R Z7503 u88 88),(R Z298 u102 102)⟩,⟨(R Z1142 u88 88),(R (R Z5044 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1855 104),Z5657,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2835 u127 127),(R Z6460 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z491,(R Z4415 u126 126),Z7776,Z491⟩,⟨Z1330,(R (R Z5160 u102 102) u112 112),Z1330,Z1330⟩,⟨Z2186,(R (R (R Z5811 u60 60) u102 102) u124 124),Z2186,Z2186⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6733 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z585,Z4736,Z585,Z585⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5307 u60 60) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z6082,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3543,Z7061,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3823,(R (R Z7434 u16 16) u80 80),Z139⟩,⟨(R Z985 u84 84),Z4955,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5557 u102 102) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,(R Z4184 u126 126),Z7564,Z334⟩,⟨Z1187,(R (R Z5070 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1934,(R (R Z5695 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u104 Z2869 104),Z6512,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z509,(R (R Z4502 u60 60) u124 124),Z509,Z509⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨Z2225,(R (R (R Z5863 u60 60) u112 112) u124 124),Z2225,Z2225⟩,⟨Z3323,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z612 u80 80),Z4769,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z5439,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6142,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3618,(R Z7127 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),Z4819,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5474 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),Z6210,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨(R u20 Z1007 20),(R (R Z4988 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u39 Z1782 39),(R Z5599 u102 102),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2749,Z6384,Z2749,Z2749⟩⟩,⟨⟨(R u104 Z386 104),Z4314,(R Z7654 u88 88),(R u104 Z386 104)⟩,⟨(R u20 Z1212 20),Z5115,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2107,(R Z5741 u126 126),Z2107,Z2107⟩,⟨Z2953,Z6584,Z2953,Z2953⟩⟩,⟨⟨Z543,(R Z4608 u102 102),Z543,Z543⟩,⟨Z1403,(R Z5245 u126 126),Z1403,Z1403⟩,⟨(R Z2263 u60 60),Z5992,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3399,Z6839,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨Z776,(R Z4857 u126 126),Z776,Z776⟩,⟨(R u93 Z1581 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z6258,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z4028,(R (R Z7484 u16 16) u80 80),Z270⟩,⟨Z1099,(R (R Z5018 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1828,(R Z5633 u112 112),Z1828,Z1828⟩,⟨(R u63 Z2789 63),Z6430,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z466,(R (R Z4360 u60 60) u124 124),(R Z7726 u64 64),Z466⟩,⟨(R u93 Z1287 93),(R Z5136 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,(R (R (R Z5786 u60 60) u124 124) u126 126),Z2159,Z2159⟩,⟨(R u63 Z3017 63),Z6658,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z562,(R (R (R Z4699 u60 60) u112 112) u124 124),Z562,Z562⟩,⟨Z1425,(R Z5275 u126 126),Z1425,Z1425⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6034,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3463,(R (R Z6935 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R (R Z7421 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z931 u84 84),(R Z4912 u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1655 u80 80),Z5535,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4110 u60 60) u124 124),(R Z7509 u88 88),(R u39 Z309 39)⟩,⟨(R Z1147 u88 88),(R (R Z5051 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,(R Z5661 u126 126),Z1859,Z1859⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6472 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z497,(R Z4451 u112 112),(R Z7795 u64 64),Z497⟩,⟨Z1342,(R Z5173 u112 112),Z1342,Z1342⟩,⟨Z2191,(R (R Z5840 u60 60) u124 124),Z2191,Z2191⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z6764 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4748 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1474 29),Z5420,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,Z6106,Z2329,Z2329⟩,⟨Z3564,(R (R Z7072 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z163,Z3830,(R (R Z7440 u16 16) u80 80),Z163⟩,⟨(R u20 Z991 20),Z4962,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1725,(R Z5570 u126 126),Z1725,Z1725⟩,⟨(R Z2649 u60 60),(R (R Z6340 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z348 u103 103),Z4200,(R Z7572 u88 88),(R Z348 u103 103)⟩,⟨(R Z1195 u88 88),Z5090,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5703 u126 126),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2877,(R Z6532 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z513,(R Z4519 u102 102),Z513,Z513⟩,⟨Z1370,(R Z5217 u112 112),Z1370,Z1370⟩,⟨Z2237,Z5954,Z2237,Z2237⟩,⟨Z3331,Z6803,Z3331,Z3331⟩⟩,⟨⟨(R Z616 u80 80),(R Z4775 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5445 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6154,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3633,(R (R Z7195 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33066 ok33066)
