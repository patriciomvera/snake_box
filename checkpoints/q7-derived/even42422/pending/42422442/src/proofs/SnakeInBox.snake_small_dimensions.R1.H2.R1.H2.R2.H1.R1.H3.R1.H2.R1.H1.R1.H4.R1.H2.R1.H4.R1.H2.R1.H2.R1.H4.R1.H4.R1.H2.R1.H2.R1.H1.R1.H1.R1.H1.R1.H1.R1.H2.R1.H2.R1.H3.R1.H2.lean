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
private def s31159 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539291) (lf 1044925280483147812) (lf 155653)) (node (lf 990895282651873420) (lf 7084369463003828371480) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532543) (lf 85221546786828) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499207) (lf 10201096216) (lf 1062977062656868400) (lf 110510650499207)) (node (lf 15772000427) (lf 94568603549726) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1071941933532561430) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 738667307924226060) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854093) (lf 1080973874818842696) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446929) (lf 131952938975276) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 138001057775664) (lf 1744981) (lf 1744981)) (node (lf 134705476960436) (lf 1153052356020912142) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 100615582834823) (lf 774698309066784784) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 116561118134336) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384981) (lf 1130537662727225452) (lf 14564384981) (lf 14564384981)) (node (lf 3326251) (lf 101166210285606) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3178869) (lf 9076770951952484466724) (lf 1335443)) (node (lf 1400995) (lf 116558433779736) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 747682759824424974) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 8560117987306438590472) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 8781713129760258621496) (lf 11476787339)) (node (lf 103915460010125) (lf 100066161770526) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 14496235547) (lf 13490512009) (lf 13490512009)) (node (lf 909415) (lf 8560172032700990390284) (lf 909415) (lf 909415))) (node (node (lf 12013707411) (lf 1080980471888609364) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 7896071250339426730030) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 1130511270958104632) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020088509751603462204) (lf 891794094777827348) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 13745439023113) (lf 7822284257551779889168) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 14362001484) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 78074452492296) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 107764488110136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 8781541983078813581350) (lf 13221601413)) (node (lf 127005875364007) (lf 94568469331996) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 1130538755930636302) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 9076770936559321677832) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 900814488306475052) (lf 1153052359644790852) (lf 95118293082253)) (node (lf 91277957943850287122169894) (lf 6641611587432091074604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128656485138570) (lf 747687708499165220) (lf 128656485138570) (lf 128656485138570)) (node (lf 1657386792527921200) (lf 127552879132686) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 117108525670547) (lf 5756068777307456864272) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 11677958190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788998) (lf 1130537660042870852) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3514795) (lf 127553416003606) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462613) (lf 6715317487938654404632) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 10402988040) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 82472499068936) (lf 8389369933) (lf 8389369933)) (node (lf 3408201) (lf 127556637229126) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208302727) (lf 1080943082922860560) (lf 140749836845104) (lf 11208302727)) (node (lf 7046750217) (lf 109961632350236) (lf 7046750217) (lf 7046750217)) (node (lf 8412670170696942895236) (lf 140754333892628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 7969633027961332547596) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81604190059559036492267526) (lf 12080930868) (lf 9076897081329353392216) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 864785691555921964) (lf 62125695688749) (lf 62125695688749)) (node (lf 183625824387086) (lf 882796796832153638) (lf 183625824387086) (lf 183625824387086)) (node (lf 16443662547) (lf 891790796242944014) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957683957892) (lf 85771570872336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505339063) (lf 105565330604086) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1130531064315183192) (lf 135804116066455) (lf 135804116066455)) (node (lf 3424537) (lf 1153022669743390742) (lf 3424537) (lf 3424537))) (node (node (lf 237595) (lf 8855211858086892765208) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 1130531058946473992) (lf 4094074925) (lf 4094074925)) (node (lf 140752388325592) (lf 134149546344456) (lf 140752388325592) (lf 140752388325592)) (node (lf 3473749) (lf 17181802604) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 7305739405685070168100) (lf 1106053)) (node (lf 1288063580369010710) (lf 864774696439644184) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4228243487) (lf 1130512367516958732) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1153012773199069192) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 774704902311346204) (lf 140753326932016) (lf 110511187435657)) (node (lf 26941055082509) (lf 7379481342685233922078) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 16845668388) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957302051044) (lf 8707601870102859120652) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1224988445433233416) (lf 109959484866627) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12148170899) (lf 810743595539005486) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 138001997414448) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798700558169410289718) (lf 7969669061156398088212) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532435) (lf 7379481334988652527632) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 1080969472007602240) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384921) (lf 1108019656671526939) (lf 14564384921) (lf 14564384921)) (node (lf 3457325) (lf 135251071254566) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8781713118765142343716) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 131951596797976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187618913452080) (lf 828747553117241358) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547813) (lf 7969876220142187741192) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 819744752982736926) (lf 8560181070686570725444) (lf 1155085)) (node (lf 1062952877763674276) (lf 8855337962174994251806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012101) (lf 16846225512) (lf 15638012101) (lf 15638012101)) (node (lf 131957436268774) (lf 8560262104693537964044) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161436819) (lf 1080981571400237142) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 109962840309806) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 1071957876786708536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 210014640652350) (lf 7305739396888977145876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48929945346057) (lf 109960827043856) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 131955623329876) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 6789041405042750504968) (lf 1827019) (lf 1827019)) (node (lf 3522881) (lf 129754720993336) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 9003056034351061729318) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 7895990175650529263644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 747682760227078164) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 9003056017858387312648) (lf 16040911047) (lf 16040911047))) (node (node (lf 774698310208405636) (lf 107213927055404) (lf 9076770970644182138950) (lf 774698310208405636)) (node (lf 105015105872015) (lf 7822203208151649861676) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052438445024641036) (lf 882795697320525860) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 141303419363561) (lf 135249460641806) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117108525703317) (lf 6641512492847125954576) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 7896107282434980642868) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 972886381565771846) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326217) (lf 17181098006) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007063) (lf 85772107743256) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 1130494775062216712) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 8559964864919107715080) (lf 1810589) (lf 1810589)) (node (lf 3391821) (lf 127557845188696) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 89619862355984) (lf 1062957271447273520) (lf 13355835527)) (node (lf 3825508361) (lf 10469605404) (lf 3825508361) (lf 3825508361)) (node (lf 98531217821732469624815622) (lf 747682760361295894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 91268860657676) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 1080971125167358006) (lf 1153055660595642472) (lf 96216999387271)) (node (lf 35737416622097) (lf 864785694777147436) (lf 35737416622097) (lf 35737416622097)) (node (lf 1974417) (lf 972868789379727398) (lf 1974417) (lf 1974417)) (node (lf 16309182643) (lf 140747018207246) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836387863) (lf 7084261372214724771856) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418983) (lf 963870381587398710) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 1130537661385048152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3473693) (lf 9076843001849941131286) (lf 3473693) (lf 3473693))) (node (node (lf 1269907) (lf 7084333434206809341976) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1130534357481406472) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 738665108900970504) (lf 942147) (lf 942147)) (node (lf 3424599) (lf 17181868148) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 7305793448880598712356) (lf 1597573)) (node (lf 999886538786652302) (lf 105563317338136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 1130531059214909452) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 972852292208689160) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803497552822404) (lf 107212853313564) (lf 140753998102576) (lf 900803497552822404)) (node (lf 90671650296583557193433100) (lf 8855220868584682405918) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12101532535098123534404) (lf 2056240) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 130307833233580) (lf 972854491231944716) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79724190736521) (lf 131948912148547) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 7822239238048180518958) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 138004279394352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805928259766) (lf 118757188632596) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782210711) (lf 95667175669776) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 7896161336625625464904) (lf 3825639449) (lf 3825639449)) (node (lf 119311307448473) (lf 5460866824533992112136) (lf 119311307448473) (lf 119311307448473)) (node (lf 3522863) (lf 13288128560) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 972868784883105830) (lf 4630683653)) (node (lf 810742502000967812) (lf 7084261378811794538524) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151800) (lf 972862741193359374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 1153029265873731592) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 86866519416862) (lf 8560262135479863541828) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 10603823134) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595131529) (lf 15973179502) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974385) (lf 81373390077966) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 16107462768) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 11677564974) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834291348) (lf 891820483057057819) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 1153040261795479572) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846101) (lf 116557896908816) (lf 48932092846101) (lf 48932092846101)) (node (lf 417835) (lf 16107143280) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 8559928836122088685576) (lf 2056403) (lf 2056403)) (node (lf 3227973) (lf 118760409858116) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543626759) (lf 684626312694005776) (lf 1153052357631524902) (lf 1543626759)) (node (lf 3825524773) (lf 98966515908636) (lf 3825524773) (lf 3825524773)) (node (lf 97926681079912863791333380) (lf 1130512368053829652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 9003083039456151584776) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 11543273516) (lf 9076843028238220197958) (lf 1171471)) (node (lf 1071961176664260774) (lf 783720901484331052) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249124504285601103884) (lf 1062939682415673380) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177961) (lf 6789140487533087719438) (lf 16175177961) (lf 16175177961))) (node (node (lf 99516339626117) (lf 8855121781696298680336) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 98964368621620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 1130533262130511942) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244303) (lf 747680004737122326) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007049) (lf 7084261376612771282968) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056363) (lf 1130504670667014152) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 9127198728) (lf 14967038111) (lf 14967038111)) (node (lf 3539277) (lf 135254426697816) (lf 3539277) (lf 3539277)))) (node (node (node (lf 7305658333200028598407) (lf 783709902542848024) (lf 1044943972181000240) (lf 7305658333200028598407)) (node (lf 7046897713) (lf 131951865233436) (lf 7046897713) (lf 7046897713)) (node (lf 1035945575462789314) (lf 1130504671606538262) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15772246187) (lf 108861046964236) (lf 15772246187) (lf 15772246187))) (node (node (lf 6420178585566483398790) (lf 1080969471201902627) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 963864884029259820) (lf 3288702993) (lf 3288702993)) (node (lf 7718215763) (lf 1062940781927301158) (lf 7718215763) (lf 7718215763)) (node (lf 68727329169461) (lf 7969876223440722624526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84023517546404981246148614) (lf 711647914283483152) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 116560447045686) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 1130533264412213352) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408159) (lf 11006246948) (lf 3408159) (lf 3408159))) (node (node (lf 10478164998020038606868) (lf 8855220865286147522584) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 140754333794312) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 8560027915313891016712) (lf 1990885) (lf 1990885)) (node (lf 3211609) (lf 7969741127546529169444) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 9002902910864219226148) (lf 1597575)) (node (lf 303139) (lf 10201169944) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 140747891376140) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 1098953083654111240) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033271307) (lf 10940022812) (lf 9076689898154307928120) (lf 5033271307)) (node (lf 90673421238057828838834188) (lf 7084369466302363254814) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147973) (lf 13154607172) (lf 128106595147973) (lf 128106595147973)) (node (lf 925807) (lf 1107962482066325516) (lf 925807) (lf 925807))) (node (node (lf 79724123619464) (lf 1597516) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 819750798014988334) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 138005084799024) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056435) (lf 135249863294996) (lf 2056435) (lf 2056435))) (node (node (lf 7896026202252887867526) (lf 98965710602256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 13422788680) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 7305541231908302716936) (lf 680011) (lf 680011)) (node (lf 3424567) (lf 15972810800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 1107976775717486630) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 6420241642551826022428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441906360) (lf 1130533258372415502) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 9076689871766028861448) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 89620801880094) (lf 1153049061109858372) (lf 95117487743115)) (node (lf 61026184060967) (lf 117658348077086) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 16510050422) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722695729) (lf 101164599672846) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321931657363) (lf 131949717749827) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 8855401021365870575662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 1130522266879852612) (lf 65426915254295) (lf 65426915254295)) (node (lf 3318163) (lf 10066722838) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252196339615170568) (lf 9664692240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548467) (lf 1130481580922486792) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 6789068426640514777096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211591) (lf 134153572876356) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 900827137522073616) (lf 972878680487821360) (lf 4764917767)) (node (lf 3288653833) (lf 7822284264148849655836) (lf 3288653833) (lf 3288653833)) (node (lf 125908377182341) (lf 1130531059751780372) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282160193960349040712) (lf 6051171644292049518604) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2080514063) (lf 1080959575597277230) (lf 1153052359779008582) (lf 2080514063)) (node (lf 8781505959233624260750) (lf 8855247897879028072492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 183625824419910) (lf 91269867372582) (lf 183625824419910) (lf 183625824419910)) (node (lf 1990771) (lf 8560036925811680657422) (lf 1990771) (lf 1990771))) (node (node (lf 6641530511650192507012) (lf 6420169578360718196752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 1080962874937835572) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1107994370387132486) (lf 135804116164807) (lf 135804116164807)) (node (lf 3277077) (lf 140747555078166) (lf 3277077) (lf 3277077))) (node (node (lf 7969822186296669536392) (lf 711652312329994264) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575925) (lf 1130512367248523272) (lf 4362575925) (lf 4362575925)) (node (lf 1810649) (lf 118756383326216) (lf 1810649) (lf 1810649)) (node (lf 3457359) (lf 134155988795496) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4899086345) (lf 83567984533528) (lf 1062968266563715120) (lf 4899086345)) (node (lf 3154485291) (lf 7084324430306089467934) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 1130522263792844822) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 134149814779916) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206245908614) (lf 105561438314560) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 62125695672337) (lf 116559775957036) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 1130537658029604902) (lf 14295916691) (lf 14295916691)) (node (lf 134706416615604) (lf 8781541969884674048014) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118207768879251) (lf 774698305845559312) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 12214829110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549287205854937160) (lf 1130538761970434152) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3522847) (lf 129753378816036) (lf 3522847) (lf 3522847))) (node (node (lf 121506572181645) (lf 7084360455804573614104) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 16845471756) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 747672308155727880) (lf 1990887) (lf 1990887)) (node (lf 3391835) (lf 1153012775078117412) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 1062939679261065252) (lf 286725)) (node (lf 8117414155484147122316) (lf 8855256894083166552088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 137998104920076) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 83571205759000) (lf 1071984262045827120) (lf 110511187370119)) (node (lf 11745452171) (lf 774706005648179230) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 1130537656955863062) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016382146554406048989228) (lf 7305649320498383061004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854089) (lf 13422362659) (lf 26939175854089) (lf 26939175854089)) (node (lf 91882494649641645491191824) (lf 1080958476891324460) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 64327135158341) (lf 107762541953072) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 9076897040647423164430) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879239) (lf 6641611572038928285712) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 8855401031261475225664) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764553) (lf 140754334613612) (lf 119311441764553) (lf 119311441764553)) (node (lf 3375405) (lf 108862791794726) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 8707908128071660404772) (lf 7158066364012550996100)) (node (lf 1466531) (lf 8855401009271242670104) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1130494775464869902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 8707691939896383438856) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 774706001822973982) (lf 9076897063737167347768) (lf 13624270987)) (node (lf 130304812884133) (lf 8855301933377975222302) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 14496784472) (lf 128107668906183) (lf 128107668906183)) (node (lf 909359) (lf 7969885229540465754124) (lf 909359) (lf 909359))) (node (node (lf 14161191059) (lf 14227767363) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 8855301942174068244526) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 1130512370469748792) (lf 119311307415701) (lf 119311307415701)) (node (lf 25636552814) (lf 1098959680723877908) (lf 25636552814) (lf 25636552814))) (node (node (lf 31337759301653) (lf 8855301925681393827856) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717040857240) (lf 16107044940) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056413) (lf 6051171642093026263048) (lf 2056413) (lf 2056413)) (node (lf 3375425) (lf 108863999754296) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 8560262118987189125158) (lf 11074183301)) (node (lf 127005338427527) (lf 6715398554930970476572) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 10403086356) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1153040260990173192) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 900827139401121836) (lf 8560262136579375169606) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 6715398563727063498796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59929625468997) (lf 90170355744804) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192107241) (lf 129751902421006) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283283) (lf 5829855753602429288464) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617969311018801217558) (lf 1130538759554515012) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3547567) (lf 129752439291926) (lf 3547567) (lf 3547567))) (node (node (lf 119307280507029) (lf 7084252369413516525592) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 16845438984) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 6789077433839769534472) (lf 6241755165) (lf 6241755165)) (node (lf 3424585) (lf 129755660517446) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 891820483057057840) (lf 13355786375)) (node (lf 3825606693) (lf 954848888547278876) (lf 3825606693) (lf 3825606693)) (node (lf 1026937276495052932) (lf 10403102742) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033582792) (lf 8559928838321111941132) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 87420906365067) (lf 12080144436) (lf 1153051262549065832) (lf 87420906365067)) (node (lf 4362477615) (lf 7822284272944942678060) (lf 4362477615) (lf 4362477615)) (node (lf 1974473) (lf 1130511269750145062) (lf 1974473) (lf 1974473)) (node (lf 16443662515) (lf 972855590743572494) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309060) (lf 6346391609265000529936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 7896107283534492270646) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1130533263338471512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375389) (lf 8560181045397803286550) (lf 3375389) (lf 3375389))) (node (node (lf 253979) (lf 94568200896536) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 1062934733338279944) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 135249057988616) (lf 827459) (lf 827459)) (node (lf 3490133) (lf 135255903092846) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 8560118002699601379364) (lf 1138821)) (node (lf 1288063580369010702) (lf 7822284261949826400280) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 516143) (lf 972862741059141644) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 828737101985349640) (lf 7315726437) (lf 7315726437))) (node (node (lf 684626317392527492) (lf 900805692213452828) (lf 1099009158747635760) (lf 684626317392527492)) (node (lf 59926672416805) (lf 783713201681711134) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 11141341222) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080994218402152620) (lf 747674507178983436) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1225005488064806924) (lf 116553870311491) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 16308936883) (lf 7896017207143898185774) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 118757658394672) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805995245751) (lf 9932505108) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145171) (lf 783705505100316688) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655833) (lf 12885917760) (lf 3825655833) (lf 3825655833)) (node (lf 119311441666201) (lf 1130538762775740532) (lf 119311441666201) (lf 119311441666201)) (node (lf 3359023) (lf 17181229094) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3277175) (lf 9076897052742051069988) (lf 1409392645)) (node (lf 99517413499013) (lf 1080947481775046680) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 882790748645785614) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 819741998096760862) (lf 8707755023276515573828) (lf 42333143932939)) (node (lf 1062944631225090188) (lf 109961766567966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13490495625) (lf 15838961772) (lf 13490495625) (lf 13490495625)) (node (lf 131957436268718) (lf 8707836057283482812428) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 954858784151928878) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1130537659237564472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952513) (lf 7969822183543728963604) (lf 17248952513) (lf 17248952513))) (node (node (lf 48932092846103) (lf 1080943082922934288) (lf 48932092846103) (lf 48932092846103)) (node (lf 499755) (lf 14228095060) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 7231763262812585050120) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 134152767569976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1153049059096592422) (lf 1105927)) (node (lf 1035927981061849222) (lf 95667980976156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 85222083657748) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 9076842994153359736840) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523466) (lf 954857684640227372) (lf 8707908146763358076998) (lf 774704907479523466)) (node (lf 131404458746023) (lf 7895990184446622285868) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124496039062568972) (lf 891802896575283236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194345) (lf 17181032462) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516071190661) (lf 7084234350616960499728) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 109963242962996) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415315) (lf 1130522267014070342) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178765) (lf 7305649325995941199894) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 702645113075236888) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 85221278351368) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 1153003977105915912) (lf 14832803997) (lf 14832803997)) (node (lf 3440973) (lf 129756868477016) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11208417415) (lf 79173159247888) (lf 1071964470836232240) (lf 11208417415)) (node (lf 7046897701) (lf 85770229088284) (lf 7046897701) (lf 7046897701)) (node (lf 127008023060679) (lf 1130494776001740822) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 9395634188) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 12215148598) (lf 1153052362329145452) (lf 96217938927759)) (node (lf 62126769446959) (lf 7896107278036934131756) (lf 62126769446959) (lf 62126769446959)) (node (lf 16107765904) (lf 1130522264866586662) (lf 16107765904) (lf 16107765904)) (node (lf 9224480056519836713138) (lf 8560117990604973473806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447000599) (lf 711647911062257680) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 1080963973643862070) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 1130538760896692312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3490077) (lf 9076870023447705403414) (lf 3490077) (lf 3490077))) (node (node (lf 1269899) (lf 7379481339386699038744) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 1130537656016338952) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 6789140484234552836104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490135) (lf 747687701318516772) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 7969885242734605287460) (lf 1138823)) (node (lf 999903581552459926) (lf 864774699660869656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 1062934733606715404) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 1044909887320358920) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609030) (lf 954848888547205148) (lf 7305793459875714990136) (lf 900803498022609030)) (node (lf 90673421238059478307651620) (lf 95668115193886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101460469257547055112) (lf 12348489755) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131957302001836) (lf 1044912086343614476) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 9731956877) (lf 131954482479180) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 7896026214343152943150) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 129752774836272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928128694) (lf 127553281785876) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 6715326495144419672198) (lf 783705508321542160) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 116561655005256) (lf 4362543129) (lf 4362543129)) (node (lf 14564270233) (lf 76974940848136) (lf 14564270233) (lf 14564270233)) (node (lf 3326257) (lf 14496235568) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 1044926379994775590) (lf 4630814725)) (node (lf 1026919682631049378) (lf 711654508132024348) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 1130522263255973902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 7969885227341442498568) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 1080950779504255006) (lf 8707836088069808390212) (lf 42334217805837)) (node (lf 1433647) (lf 86869740716062) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 16846274670) (lf 15638143177) (lf 15638143177)) (node (lf 62129856946281) (lf 8781325797102559870990) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801155093) (lf 16107044931) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460773) (lf 7896161322331974303790) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 891820488761327684) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 9003056024455457079316) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846089) (lf 117657408552976) (lf 48932092846089) (lf 48932092846089)) (node (lf 352283) (lf 698134917183275016) (lf 352283) (lf 352283)) (node (lf 1728667) (lf 8781289765007005958152) (lf 1728667) (lf 1728667)) (node (lf 3293509) (lf 127556503011396) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 734173610343907344) (lf 9076897053841562697766) (lf 2617368583)) (node (lf 2617548809) (lf 819740899189112860) (lf 2617548809) (lf 2617548809)) (node (lf 97926681115941660810297348) (lf 972862741596012564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 9076870015751124008968) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973579) (lf 13087637548) (lf 1153049061244076102) (lf 1140973579)) (node (lf 1071952929991475342) (lf 810742496027377708) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5033746447) (lf 1130533259848810532) (lf 5033746447) (lf 5033746447)) (node (lf 17248952557) (lf 8560027918612425900046) (lf 17248952557) (lf 17248952557))) (node (node (lf 117108525670533) (lf 83572547584016) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 116560312827956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1071965573368102982) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375377) (lf 828744798566744086) (lf 3375377) (lf 3375377))) (node (node (lf 828746454143238280) (lf 711652309108768792) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 882790748243132424) (lf 2056347) (lf 2056347)) (node (lf 1827033) (lf 101164197019656) (lf 1827033) (lf 1827033)) (node (lf 3359055) (lf 17181638744) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 810731500307120152) (lf 1062958370958917680) (lf 1122313)) (node (lf 7046832137) (lf 1080949680798302236) (lf 7046832137) (lf 7046832137)) (node (lf 963880284776317062) (lf 1130511268676403222) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023324234301610) (lf 118756651761676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 1080969471201927232) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7583703085) (lf 1080958476085723180) (lf 7583703085) (lf 7583703085)) (node (lf 5839151123) (lf 1071947981182058534) (lf 5839151123) (lf 5839151123)) (node (lf 13724936101522781798484) (lf 8560172033800502018062) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 84023517546408279848181766) (lf 6420241635954756255760) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7010591510958326464662) (lf 8855401025763917086774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 1071984265065775208) (lf 48934106603545) (lf 48934106603545)) (node (lf 3440927) (lf 101166076067876) (lf 3440927) (lf 3440927))) (node (node (lf 10478164998020038606860) (lf 95667712540696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 698136016963354636) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 8707601867903835865096) (lf 1876163) (lf 1876163)) (node (lf 3277145) (lf 8560036937906308562980) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 9076689887159191650340) (lf 1204363)) (node (lf 319523) (lf 83571205832728) (lf 319523) (lf 319523)) (node (lf 864796144030826654) (lf 698140415144149006) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443580645) (lf 140746615554056) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 10469531676) (lf 9076770962947600744504) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 7379517371482252951582) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 16845930564) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210991) (lf 8707691942095406694412) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 10939760716) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 7379562416274619760686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 138005219033136) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056427) (lf 17181081620) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551489900678) (lf 819734302119346192) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 963886874261880908) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558296054108602394) (lf 7969624018563054534664) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3359035) (lf 16375513136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 140748628820006) (lf 13221568645)) (node (lf 3691372583) (lf 774704902915325980) (lf 3691372583) (lf 3691372583)) (node (lf 565315) (lf 1071941932995690510) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1153030365385375752) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 86869740642334) (lf 8781713136357328388164) (lf 95118293049483)) (node (lf 61026184060943) (lf 131951999451166) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 16846340214) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1657386792662171752) (lf 107761669537806) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516071190675) (lf 1335420) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 117659421818926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 1044942876092203076) (lf 65426781003847) (lf 65426781003847)) (node (lf 3326211) (lf 101165136543766) (lf 3326211) (lf 3326211))) (node (node (lf 10330573028832560988168) (lf 5829873772398985314328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548459) (lf 698139315229851656) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 7969660047360073564168) (lf 6241820749) (lf 6241820749)) (node (lf 3227975) (lf 135253084520516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 79169938022416) (lf 1044936275599491120) (lf 4765048839)) (node (lf 7046832167) (lf 8855301932278463594524) (lf 7046832167) (lf 7046832167)) (node (lf 1026937276696404162) (lf 1130533258775068692) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1080992019110461640) (lf 639588116121894924) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3154255887) (lf 11678277678) (lf 9076897071433748742214) (lf 3154255887)) (node (lf 3288719405) (lf 98967589650476) (lf 3288719405) (lf 3288719405)) (node (lf 183623408467982) (lf 137999849750566) (lf 183623408467982) (lf 183623408467982)) (node (lf 7986913395) (lf 8781397854696597929998) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822122132367603810436) (lf 6641530507245635469328) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669491) (lf 12080611380) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 1130538759688732742) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 7305739397988488773654) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850667656) (lf 6420241640352802766872) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 972862740790706184) (lf 4362575917) (lf 4362575917)) (node (lf 17248788697) (lf 127552476479496) (lf 17248788697) (lf 17248788697)) (node (lf 3539279) (lf 135255500439656) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4899151881) (lf 954846689523949592) (lf 1071975465952673840) (lf 4899151881)) (node (lf 90068884478223274941366282) (lf 774706002426953758) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 1044920335768289302) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 135249326424076) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206178758790) (lf 109956263641155) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477585) (lf 8855401020266358947884) (lf 4362477585) (lf 4362477585)) (node (lf 16309215443) (lf 1130538757541249062) (lf 16309215443) (lf 16309215443)) (node (lf 134706416484532) (lf 8560262105793049591822) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 87421443301511) (lf 7822194185559232315408) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 109964048269376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691760790363645214744) (lf 140754334580840) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3309861) (lf 134151425392676) (lf 3309861) (lf 3309861))) (node (node (lf 846763051944411276) (lf 8855247886883911794712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 738675560435449868) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 6789149491433807593480) (lf 1892547) (lf 1892547)) (node (lf 3440987) (lf 828752495148138532) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 1098968476816900132) (lf 155655)) (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 828747552983023628) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 9002758780282980319240) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 734173611149213724) (lf 140753058463792) (lf 84122371432581)) (node (lf 15772016811) (lf 6715398556030482104350) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 1130538756467507222) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873069) (lf 7969732107153134878732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175837705) (lf 13422362691) (lf 26939175837705) (lf 26939175837705)) (node (lf 3691421747) (lf 11543740460) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 138001863180336) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896983) (lf 82473304375316) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782161559) (lf 6715398548333900709904) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 117660629778496) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441764505) (lf 140753461166107) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391789) (lf 127554489745446) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3309941) (lf 9003056033251550101540) (lf 1089541)) (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 85221681004558) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 1153022668803866632) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 878296495940796446) (lf 1153055657374416952) (lf 13624500363)) (node (lf 130303739076749) (lf 105563719991326) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 16846094424) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090799) (lf 8560181039900245147660) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 14228676692) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 105564793733166) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 1130522266074546232) (lf 121510330671253) (lf 121510330671253)) (node (lf 25636552766) (lf 140747420860436) (lf 25636552766) (lf 25636552766))) (node (node (lf 48929945346069) (lf 105562780467216) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565532897432) (lf 1015884) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810587) (lf 6124958618387998687240) (lf 1810587) (lf 1810587)) (node (lf 3408193) (lf 118759604551736) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 8781623047872106397734) (lf 13221666949)) (node (lf 819750800901554310) (lf 783712102170083356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 16845537300) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 8707908112678497615880) (lf 15638257831) (lf 15638257831))) (node (node (lf 6346382602072256233604) (lf 94563100622883) (lf 8707836089169320017990) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 7084333445201925619756) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 137999715532836) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363565) (lf 130851414065166) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86321931657349) (lf 6346364587667236257808) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 7822284277342989189172) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788950) (lf 140750642962500) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3383707) (lf 130851950936086) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462601) (lf 702645109854011416) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 738675560167014408) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 7231799291609604079624) (lf 8389369885) (lf 8389369885)) (node (lf 3457353) (lf 135253218738246) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134610055) (lf 9664225296) (lf 972885277557686320) (lf 10134610055)) (node (lf 3288637449) (lf 963856087936237596) (lf 3288637449) (lf 3288637449)) (node (lf 1630279) (lf 16845553686) (lf 1630279) (lf 1630279)) (node (lf 131957033566408) (lf 81373255860236) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 96216999387275) (lf 900819985864613942) (lf 9076870068527682142312) (lf 96216999387275)) (node (lf 3288719377) (lf 8855301941074556616748) (lf 3288719377) (lf 3288719377)) (node (lf 1646737) (lf 891803996086911014) (lf 1646737) (lf 1646737)) (node (lf 16577880275) (lf 1044913185855242254) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 6420178585559972954128) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 109963377180726) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 1071975465952673819) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3391773) (lf 8560262110191096102934) (lf 3391773) (lf 3391773))) (node (node (lf 1286299) (lf 774702707113295896) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 1130533257969762312) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 17180983304) (lf 942183) (lf 942183)) (node (lf 3359063) (lf 17181818990) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 8707691955289546227748) (lf 1204357)) (node (lf 10551816850382935736334) (lf 7896071238244798824472) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516127) (lf 1130522263121756172) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 882780298319101960) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 900827138327379996) (lf 1108016358136594480) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 7822203200455068467230) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 16845684774) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994218402152620) (lf 828739301008605196) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1225005488064806920) (lf 116561319460940) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12282388627) (lf 98967723868206) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 138003205521456) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805189939383) (lf 101165002326036) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488007) (lf 7822203192758487072784) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 1080973869248512072) (lf 4362543157) (lf 4362543157)) (node (lf 14564368585) (lf 140754334679156) (lf 14564368585) (lf 14564368585)) (node (lf 3408175) (lf 12348489776) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 828753594659766310) (lf 4630618117)) (node (lf 125906229502117) (lf 10201563160) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 891797947900542990) (lf 141300197728441) (lf 141300197728441)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 900806791725080606) (lf 9002902928456405270596) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 963857187447865374) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906181) (lf 16846258284) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957436235950) (lf 1153040261258608652) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1220629) (lf 117656066375747) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 963865983540887598) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 1130538758749208632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248944320) (lf 8560117993903508357140) (lf 17248944320) (lf 17248944320))) (node (node (lf 31337759285257) (lf 9664299024) (lf 31337759285257) (lf 31337759285257)) (node (lf 516139) (lf 131955757547606) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 7305550239107557474312) (lf 1826971) (lf 1826971)) (node (lf 3178821) (lf 135252279214136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 9003083055948826001446) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 7084360458003596869660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 137998641790996) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 1153049057083326472) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 1080971124496269356) (lf 8781695123058330501190) (lf 774704907278172292)) (node (lf 131403384938639) (lf 8855220876281263800364) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153036) (lf 972867689868099620) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248952559) (lf 6125057700878335901710) (lf 17248952559) (lf 17248952559))) (node (node (lf 117108257235077) (lf 684626313297985552) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258007) (lf 1080962874132234292) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 1044943975603830854) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 7969732112650693017622) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 6346391613663047041048) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 137997836484616) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 90169080578056) (lf 1827031) (lf 1827031)) (node (lf 3457357) (lf 130856380121176) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355901063) (lf 702645109250031640) (lf 140750642249776) (lf 13355901063)) (node (lf 7046733833) (lf 116558702215196) (lf 7046733833) (lf 7046733833)) (node (lf 118210990497927) (lf 85222217875478) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 101164465455116) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 12214362166) (lf 9076897093423981297774) (lf 96217938911371)) (node (lf 62125695688721) (lf 109962706092076) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 1044926383417786406) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8781478919489890746382) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 7822131135164449013776) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 12214435894) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 140754334449752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522845) (lf 9076897045045469675542) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 783709903146827800) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1107970729612066824) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 7305649318299359805448) (lf 1892581) (lf 1892581)) (node (lf 3539287) (lf 6789149506826970382372) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 8560181053094384680996) (lf 1204359)) (node (lf 999903581552459918) (lf 7822320290746845429784) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 1130533258238197772) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 1062924286098276360) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803498022609028) (lf 1080949679992627228) (lf 7969885253729721565240) (lf 900803498022609028)) (node (lf 90673421184014633310388236) (lf 98966650126366) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12101532535098123517960) (lf 12349300792) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1957999) (lf 1062926485121531916) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 1335372) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864357) (lf 8855256906177794457646) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 138004547862576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1112522164304265398) (lf 129752305074196) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7895918115861830975622) (lf 810727102864588816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 8855401035659521736776) (lf 106115288719541) (lf 106115288719541)) (node (lf 977398781112287384) (lf 630578717843881992) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3424565) (lf 15570108464) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 1071947978161651750) (lf 9463472261)) (node (lf 1026915284114751620) (lf 7895918118056491204636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140750441922748) (lf 1044920335231418382) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 10940039198) (lf 8707908145663846449220) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 116558836432926) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564270217) (lf 16375832692) (lf 14564270217) (lf 14564270217)) (node (lf 62129856946225) (lf 91268994875406) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 8855392014166615818286) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 1130512371275055172) (lf 65426915254343) (lf 65426915254343)) (node (lf 3219847) (lf 9003083046053221351444) (lf 3219847) (lf 3219847))) (node (node (lf 10330428896601853558792) (lf 131951059927056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11584834534455200006170) (lf 1130480481410842632) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 5534689829625983565832) (lf 2056395) (lf 2056395)) (node (lf 3342661) (lf 129755526299716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 711647910458277904) (lf 882806686598234160) (lf 4764852231)) (node (lf 7046750245) (lf 8855256896282189807644) (lf 7046750245) (lf 7046750245)) (node (lf 97926681115943859833552900) (lf 1130522263658627092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 1153052355618258952) (lf 1908841) (lf 1908841))) (node (node (lf 1140973575) (lf 900815587818102830) (lf 8781713137456840015942) (lf 1140973575)) (node (lf 1071961176664260750) (lf 7822230229749414133804) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449698319) (lf 1071946881670430756) (lf 7449698319) (lf 7449698319)) (node (lf 17248952553) (lf 747675606690611214) (lf 17248952553) (lf 17248952553))) (node (node (lf 117110136348821) (lf 684626316519211024) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1130534361642156102) (lf 119311441649815) (lf 119311441649815)) (node (lf 3408145) (lf 972859988790083606) (lf 3408145) (lf 3408145))) (node (node (lf 972861642219094152) (lf 8855148807692109463576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150015983770) (lf 1130511267736879112) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248805081) (lf 107761266884616) (lf 17248805081) (lf 17248805081)) (node (lf 3408207) (lf 129757942218856) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1677860873) (lf 819738699561877528) (lf 140750776483888) (lf 1677860873)) (node (lf 7046897673) (lf 10469998620) (lf 7046897673) (lf 7046897673)) (node (lf 1035937878814244998) (lf 891797948437413910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 12886237248) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416605713) (lf 11543347244) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 1130534359494672422) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 7969885230639977381902) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87421443301523) (lf 6641602564839673528336) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 117659958689846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 1130534363923857512) (lf 48934106505241) (lf 48934106505241)) (node (lf 3473695) (lf 108862657576996) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663780156267462668) (lf 783709906368053272) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 698139315498287116) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 9002749773083725561864) (lf 1876131) (lf 1876131)) (node (lf 3342681) (lf 8707610890496253411364) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 8560262117887677497380) (lf 1335435)) (node (lf 1351843) (lf 7896161310237346398232) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 10403037198) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 7305739390291907379208) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 13087506460) (lf 1153040264211398712) (lf 11476770955)) (node (lf 95119232770189) (lf 819741998700740638) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 13288824902) (lf 14564270279) (lf 14564270279)) (node (lf 7584210991) (lf 7305793435686459179020) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 8322121795) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 864786791067549742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 17181925424) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711436585662906428) (lf 9002758786880050085908) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7896026205551422750854) (lf 7822239221555506102288) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 14227767372) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 8559919828922833928200) (lf 1827037) (lf 1827037)) (node (lf 3391803) (lf 16509747248) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 8560118003799113007142) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7895981168451274506268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 1130534357884059662) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 8560262102494514708488) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 783720904101576748) (lf 9003074065242245660740) (lf 86321394720901)) (node (lf 61026049777679) (lf 1080950780309930014) (lf 61026049777679) (lf 61026049777679)) (node (lf 630859) (lf 2097307) (lf 630859) (lf 630859)) (node (lf 1657386792662171696) (lf 108861181181966) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117108257235091) (lf 1015875) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 963865986091106350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 1130531062973005892) (lf 65426781003799) (lf 65426781003799)) (node (lf 3449251) (lf 108861718052886) (lf 3449251) (lf 3449251))) (node (node (lf 10330573028832560971784) (lf 6346382606463792283672) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548443) (lf 1130484879457419272) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 8559955857719852957704) (lf 8389369941) (lf 8389369941)) (node (lf 3260743) (lf 17181474884) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 954842291477438480) (lf 1062950674377408560) (lf 9597689991)) (node (lf 3825524745) (lf 105563585773596) (lf 3825524745) (lf 3825524745)) (node (lf 954873085387358340) (lf 1098963531162615828) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131957033582820) (lf 7231763265011608305676) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 25840603750411) (lf 11677491246) (lf 8707908156658962727000) (lf 25840603750411)) (node (lf 35737416622125) (lf 810742499248603180) (lf 35737416622125) (lf 35737416622125)) (node (lf 1504262753647902734) (lf 828753601303609382) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7986896979) (lf 1153012773601722382) (lf 7986896979) (lf 7986896979))) (node (node (lf 7822230220957885309074) (lf 702640711807500304) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091751) (lf 7379562420672666271798) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 140754334302278) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326231) (lf 7969822184643240591382) (lf 3326231) (lf 3326231))) (node (node (lf 972878684850651272) (lf 7084324427007554584600) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575901) (lf 1130522262853320712) (lf 4362575901) (lf 4362575901)) (node (lf 2105565) (lf 129751499767816) (lf 2105565) (lf 2105565)) (node (lf 3375445) (lf 17181769832) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760533807327459983364) (lf 1080947480969371672) (lf 1108004263508508720) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 7895981169550786134046) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1130531059885998102) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722466349) (lf 17181016076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 109964249628744) (lf 1187857) (lf 1187857)) (node (lf 7583834161) (lf 117659287601196) (lf 7583834161) (lf 7583834161)) (node (lf 14430134419) (lf 140754334040102) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 8781623034677966864398) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985504407) (lf 8855211853688846254096) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 12885524544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205854838808) (lf 1071986464089030764) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162407) (lf 135250937036836) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 98966247473176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 1130493675819008012) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 7305658325498614562824) (lf 1892515) (lf 1892515)) (node (lf 3473755) (lf 891802890870849572) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 140748494602276) (lf 77978150488493595035746308)) (node (lf 1288046537603203086) (lf 819738703387082776) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 516151) (lf 882790748511567884) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 9076545756577952743432) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 711654507528044572) (lf 1071986461069115440) (lf 110511187370117)) (node (lf 1417261) (lf 7084333437505344225310) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 11007123492) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823917) (lf 8560027917512914272268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035244958226898321416) (lf 13423370312) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12282405043) (lf 6715425586424339398702) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 108862053597232) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 6789077440436839301140) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 7084333429808762830864) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 131954281152576) (lf 4362543159) (lf 4362543159)) (node (lf 14564384969) (lf 140754334629998) (lf 14564384969) (lf 14564384969)) (node (lf 3440941) (lf 130853024677926) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3162487) (lf 1153049058962374692) (lf 1409359877)) (node (lf 3557138469) (lf 963853891463200792) (lf 3557138469) (lf 3557138469)) (node (lf 1441187619047669808) (lf 137998239137806) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 7305793433487435923464) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 810734798842003486) (lf 7969885260326791331908) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 7896107270340352737310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564270277) (lf 15570526312) (lf 14564270277) (lf 14564270277)) (node (lf 132507192058031) (lf 8707754992490189996044) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 116556554731587) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 8855337970971087274030) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 1130531062167699512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25636487230) (lf 7231952420594004721684) (lf 25636487230) (lf 25636487230))) (node (node (lf 31337759301641) (lf 7822320286348798918672) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532881048) (lf 117661971955796) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827027) (lf 639585917098639368) (lf 1827027) (lf 1827027)) (node (lf 3506497) (lf 127555697705016) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 8707908129171172032550) (lf 13221798021)) (node (lf 1035927981531652258) (lf 7822203199355556839452) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 738675560972320788) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 8781695088973470040072) (lf 16577847527) (lf 16577847527))) (node (node (lf 702640716170477700) (lf 94568939356204) (lf 8781623065464292442182) (lf 702640716170477700)) (node (lf 131403384971431) (lf 783720898263105580) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153092) (lf 828752501791981604) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194349) (lf 134149948997646) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339658901) (lf 6420151563962208682000) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 105565196386356) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 140754334285892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211529) (lf 135249997512726) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507017) (lf 8855139800492854706200) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056383) (lf 747682759421771784) (lf 2056383) (lf 2056383)) (node (lf 1810645) (lf 7969669054559328321544) (lf 1810645) (lf 1810645)) (node (lf 3375437) (lf 17181491270) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 1044942872669356080) (lf 11208351879)) (node (lf 7046832165) (lf 1080949679992700956) (lf 7046832165) (lf 7046832165)) (node (lf 5839069255) (lf 738675561106538518) (lf 5839069255) (lf 5839069255)) (node (lf 7449976939) (lf 90169349013516) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 1080963977066709046) (lf 1153052362060709992) (lf 87420906365063)) (node (lf 7583703087) (lf 105564659515436) (lf 7583703087) (lf 7583703087)) (node (lf 16174882961) (lf 1130512369261789222) (lf 16174882961) (lf 16174882961)) (node (lf 16577880243) (lf 1071934784022118414) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650343447) (lf 6715326490739862650896) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 954863182198439990) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 1130534362850115672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3440925) (lf 1153040261929697302) (lf 3440925) (lf 3440925))) (node (node (lf 1302683) (lf 6715398552731947221016) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 1071941932593037320) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 6125057697579801018376) (lf 843843) (lf 843843)) (node (lf 3408215) (lf 135256305746036) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1153022670682914852) (lf 1335429)) (node (lf 855771350710796430) (lf 8855301930079440338968) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 1044920335097200652) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 891787497708060680) (lf 7047258181) (lf 7047258181))) (node (node (lf 900799099506311300) (lf 85767007789084) (lf 140753461166128) (lf 900799099506311300)) (node (lf 59926403915789) (lf 7895990176750040891422) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 1269808) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957302050988) (lf 891789696731316236) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1225005488064790536) (lf 131952334995532) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 16308953267) (lf 819750794793762862) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 127553751547952) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259798) (lf 107762072190996) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532423) (lf 8855220860888101011472) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 13422395464) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 5239505895649074839560) (lf 14564368537) (lf 14564368537)) (node (lf 3457327) (lf 13153894448) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 882796790993518630) (lf 2483200005)) (node (lf 125906229436549) (lf 6346391615862070296604) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304824) (lf 1130512367651176462) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 8781532959386884407304) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 900827138461597726) (lf 1153030369411907652) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 1080950779504328734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 15972810779) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407344877742) (lf 9003074034455920082956) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 16107044899) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 1080959575597350958) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 140754334187576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 1153022669609173012) (lf 3162371) (lf 3162371))) (node (node (lf 48929945329673) (lf 79173159321616) (lf 48929945329673) (lf 48929945329673)) (node (lf 516123) (lf 14362312790) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 7969633025762309292040) (lf 1728715) (lf 1728715)) (node (lf 3195205) (lf 108864805060676) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 131954482479139) (lf 9076870032243798425638) (lf 4764803079)) (node (lf 3288653861) (lf 810733699934355484) (lf 3288653861) (lf 3288653861)) (node (lf 97926681115943860034904130) (lf 1130511268542185492) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781927) (lf 8781713103371979554824) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523460) (lf 11544059948) (lf 9003056051943247773766) (lf 774704907479523460)) (node (lf 855780147877691534) (lf 95669054717996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 1044925283906158628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419347177) (lf 738668407435853838) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136316053) (lf 7822104113566684741648) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 12080218164) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 1130531063107223622) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293453) (lf 9076536757075279380502) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007061) (lf 6420178589958019465240) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 828747552714588168) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 91268592222216) (lf 1826975) (lf 1826975)) (node (lf 3490125) (lf 134154915053656) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 774702703288090648) (lf 972886377069330480) (lf 13356032135)) (node (lf 3825606665) (lf 117658213859356) (lf 3825606665) (lf 3825606665)) (node (lf 127008023044231) (lf 137998776008726) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 107761535320076) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 105558217089088) (lf 1153056760509939822) (lf 96217938911367)) (node (lf 4362477613) (lf 954857684640301100) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1130531060959739942) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415253) (lf 7305793436785970806798) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84023517546408279848181778) (lf 86871082516496) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 135802505322647) (lf 100063880249398) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1062977065811017832) (lf 1777753) (lf 1777753)) (node (lf 3359007) (lf 91270471270436) (lf 3359007) (lf 3359007))) (node (node (lf 10478164980977407000588) (lf 7895990173451506008088) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559213) (lf 1130538755527983112) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 7969732104954111623176) (lf 1925349) (lf 1925349)) (node (lf 3178841) (lf 7305658340891777351716) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 8707755005684329529380) (lf 1335431)) (node (lf 8191210140077751713934) (lf 1080947480969445400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 1098963530625744908) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 1071931485487235080) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 1080971123422527516) (lf 8560181064089500958776) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 810734802667208734) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 16845832248) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 1098955282677366796) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940489) (lf 622659) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 100067235512366) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530437) (lf 130852286480432) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805122822326) (lf 134150351650836) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7896026205551489900690) (lf 7822230214356251344912) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 7231754255613330292744) (lf 761931) (lf 761931)) (node (lf 3359031) (lf 15838576688) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 1098969576328527910) (lf 10000343173)) (node (lf 1026919682161262724) (lf 86871887822876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140750441922744) (lf 1130531059349127182) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 8707754990291166740488) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 10603749406) (lf 8781695121958818873412) (lf 86321394720907)) (node (lf 26941189316623) (lf 8855401012569777553438) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012041) (lf 16846323828) (lf 15638012041) (lf 15638012041)) (node (lf 62129856913457) (lf 9529851918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840614172431630340) (lf 131952335093872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 116559910174766) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 972885282054144068) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 90170020102166) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028832560988180) (lf 1080943083728535568) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564861) (lf 698136016694919176) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 81372987424776) (lf 1663131) (lf 1663131)) (node (lf 3162439) (lf 130855037943876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 900799095143686160) (lf 891813885987192880) (lf 2617434119)) (node (lf 3825606695) (lf 100066027552796) (lf 3825606695) (lf 3825606695)) (node (lf 117111478853765) (lf 1044920335634071572) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584161865) (lf 78074720927756) (lf 7584161865) (lf 7584161865))) (node (node (lf 25840603766799) (lf 954858784151855150) (lf 9076870049835984470086) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 7896017206044386557996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449665551) (lf 1107975678689460260) (lf 7449665551) (lf 7449665551)) (node (lf 1153054011731837160) (lf 7969741115451901263886) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117110136283269) (lf 5829873768000938803216) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 131953475846196) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1130537660177088582) (lf 135804250415255) (lf 135804250415255)) (node (lf 3457297) (lf 1107967979624464406) (lf 3457297) (lf 3457297))) (node (node (lf 972878684850667668) (lf 86871619387416) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 891797947497889800) (lf 1548349) (lf 1548349)) (node (lf 2105567) (lf 108860778528776) (lf 2105567) (lf 2105567)) (node (lf 3440975) (lf 130857453863016) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40133852274697) (lf 900803493190197272) (lf 1044953867785797680) (lf 40133852274697)) (node (lf 1400875) (lf 6641602572536254922782) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 1130512368188047382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478797) (lf 129751768203276) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 783713206245908618) (lf 12885450816) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 62126769446957) (lf 94566322110508) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309199059) (lf 1098969578946330662) (lf 16309199059) (lf 16309199059)) (node (lf 134706416615636) (lf 8560181040999756775438) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 100615582834835) (lf 7084324422609508073488) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 131953610063926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972287513) (lf 1130537662458789992) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490079) (lf 127554355527716) (lf 3490079) (lf 3490079))) (node (node (lf 103914386137229) (lf 6715425574329711493144) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 10403020812) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 1153011673687425032) (lf 1925351) (lf 1925351)) (node (lf 3359067) (lf 9002758795676143108132) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 8707836070477622345764) (lf 1597579)) (node (lf 1368227) (lf 8855392002071987912728) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 16845488142) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 7969822176946659196936) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 85770229014556) (lf 8707908139066776682552) (lf 13624254603)) (node (lf 130303739125925) (lf 8855256897381701435422) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012103) (lf 16845946950) (lf 15638012103) (lf 15638012103)) (node (lf 909419) (lf 7969876222341210996748) (lf 909419) (lf 909419))) (node (node (lf 10134659219) (lf 1080980466318344259) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 7822284274044454305838) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 882806692436803640) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711436585126035516) (lf 828743699055116308) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1253401) (lf 100065222246416) (lf 1253401) (lf 1253401)) (node (lf 105565532897460) (lf 1080981565829988428) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 8707493781512778776584) (lf 1810643) (lf 1810643)) (node (lf 3522875) (lf 2097200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 8560181054193896308774) (lf 11074117765)) (node (lf 100617059360903) (lf 8855211860285916020764) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 1107970730014720014) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 8707836055084459556872) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 878297596391964716) (lf 9003083072441500418116) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 10604216350) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772246155) (lf 2097403) (lf 15772246155) (lf 15772246155)) (node (lf 1657386792662138928) (lf 118756785979406) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 99516339626131) (lf 1597564) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 131953073193006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1130533261996294212) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 118757322850326) (lf 3482023) (lf 3482023))) (node (node (lf 84122774184073) (lf 6420169582758764707864) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 1130485978969063432) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 1153002877594271752) (lf 6241820701) (lf 6241820701)) (node (lf 3375433) (lf 118760544075846) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10134560903) (lf 954870333050617872) (lf 1107986671322202160) (lf 10134560903)) (node (lf 7046897703) (lf 864776898684125212) (lf 7046897703) (lf 7046897703)) (node (lf 1026930679425286276) (lf 1130537656821645332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461640) (lf 7305550241306580729868) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3154370575) (lf 900818886352986164) (lf 9076843038133824847960) (lf 3154370575)) (node (lf 26941189365777) (lf 100067101294636) (lf 26941189365777) (lf 26941189365777)) (node (lf 183625824419854) (lf 1130504672680280102) (lf 183625824419854) (lf 183625824419854)) (node (lf 16577896691) (lf 882783596853985294) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230218758660702340) (lf 7822122127965194256400) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 7822284278442500816950) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 1044953871208480856) (lf 135804653068487) (lf 135804653068487)) (node (lf 3408153) (lf 9076626829067826954262) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 774702703892070424) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 1044920334828765192) (lf 8389140541) (lf 8389140541)) (node (lf 2105561) (lf 130851011411976) (lf 2105561) (lf 2105561)) (node (lf 3424597) (lf 135255768875116) (lf 3424597) (lf 3424597)))) (node (node (node (lf 84122371432583) (lf 10939990040) (lf 140751984590896) (lf 84122371432583)) (node (lf 11611234443) (lf 8855211861385427648542) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1130533258909286422) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429645) (lf 6125057699778824273932) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9346855575561) (lf 1080973869248479299) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583703057) (lf 963864886579478572) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 101165472088112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1103514964915290292) (lf 9076870019049658892302) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171548823) (lf 94567664025616) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 8855392024062220468288) (lf 1515577) (lf 1515577)) (node (lf 1549287205720621080) (lf 1130534364192292972) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3326247) (lf 11140464678) (lf 3326247) (lf 3326247))) (node (node (lf 990895282651873428) (lf 810731504132325400) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 747682759690207244) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 7969741112153366380552) (lf 1990891) (lf 1990891)) (node (lf 3490139) (lf 972867685371478052) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p31159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462a91cc443247148d691a8688a4831d943b8523f850a0f5291ec1f702c148ce0149232a473011491c523b8c8a46ea91cc4ad08c148de21e863b0a6a11a22a8c5510a9a16e291ac5ff0ded48ce21d86130a12114a2b5c699136915a62b485a70ad546260379188a4631614917c4f50acd14862858452895f189c29084ae8efb110c3be522d8c7614fc234522b838e48a602f809086f71934031847686f30de41e0837a9053186c330475190521d42913c00d0012064a912c009032911c62228470a44712e4049434380d211d219fc34307720cfa3f5c06f0fd548860bf85d10acd487e0a485cb0a5548762a98470a43712a430e865aa4330f7c1ec83db15b9485e01a808b002603220cdc19b1e1a06bc7d2419b835a06cc7884197833600540cb5215871a483a909d213242a3ddc1348fa6a42b09b413a8f72a427376c6e9826b1b99484610e803f0461483e4fe8393168d1c0608f81588df71bc453646938e0217c437d468f8d2617bc347520d896a1782905c5c1016213443408297241320ec3c4c81f0f11481e3158238906b14742dc478d858620d441b878ca40b026c06252038dbe1be21b0c6df0c4e1be21adc36106b60f52126c41708320932900c41506e547fe08f8194a3fb1f2441b87d4a23f447c16151fb823e057a348c6690d211c5e04d80c88e271c4c2fc8716a3e705048f951f9882245ea8fbc84d0f3f0ed43d5879ea3eb0d544238799905a1e628f9c5cb085147c6388870f06e215928f7c3670ac908060f28200a3db026c06351eb83d6079406348239062208a8f4c09b01e5479e1908158a3cb088413f8022a3c7104421751e1802e181a8efc43d00b611a28eec30707a9476e10f864b0c0d4766093854d09fd475e32580610491475600a801b01e5474e13e82cea3a3144441c87df905a1f7a257c443095e00ec23051cf8c0e1c6437285b8a39b18fc32e51cb87fa1082228c43b08a1472641787b6a38f471c8e48f85049e3dda8e4c26704b63dba8e3cf711f2a09547bf51c58c7e196a370c7190dc216e28e1c11f02b5033e10984190d55032e065800b019d442620b9108a363078c20281670411444e0f1840901be082a2cbc3fd236113461f486810e3d084e0f382128997132c2cb84d08873170433c911282c71cf43b9415d82ba00340b14437843a00e4314832d046d025621c83b7086d024e04a800901251cd6022845c8e67001c39a8732a38319bc26051bf813e032223cc06d08f11d86416876088f311142b0864d08f146f630e845aa377087c1b1824aa373186c32e51b7861e0f528dac445093e190c23b51b3808a057a8d8c3df084946be8798a69016229028d6c11f033111ce2228472a357110c10e8047004546a6311845a904b09f415347398e72209261dcc3d187616e28d3c62b008e117a8d2c8030f6511ce2aa849d08e5468e24f91a18c86465a8cfc50b1429467609083d4814f07ac05347f3902e1fca8cdc0a301e546662228472a32f111423a51958c92464e32882d0a31311148c45191803606728c7c69505a9463626d91218e7e1dd23ecd1210fb1462e33486a8a313194423a51878c9e092a8c2c21f0499460e08f81928ed717243b5518187ee07fa8bfc1530282008a8bec13d029a008a8bdc27d05a907fe2e581fea2f319348bbc44508f145d6222865108f145ce10f865104991ec61f884348e9b1ec4414874ca2db07948b647838f061f4e42187d28eb3205c3ac51718dbe1bda8b7c8310f5d1fae328824a8fcb210c3f2473f8e7e1f623c2c8370f091fa640287ea8e7b1cf43f4516d87e208028b5c3ef227d45a62bd87af10621fc28b3c17f03b545963d78831101d458e0f381eb01e5458640c86bca2bf1e544168838a2bb3f5435a8fd6a2b709f416851598c82196a8abc61b0df217e432d46658bda1c42331c6630bda19928aac5f90bfe1aa28a9c5ed0bde1aa28a8c7411079453e0548675227d21063238710903321044218818a29b01d46e8481d8e7e2072899c3e72265452e8818832a2931a64391514787de10ba8a2c39b21f9450e1be83c905b14506110822307a944fe13e82aca1f71a6487d513d80ba023c00580f2a277019407951398f4a1d9641b8764a26f0fcc153421581de085240dc447089216e2360c81b0d8144d609686ed0a5544ce2e2867b0e3d44c6183912f84fa0fcc1ea512d83c217140f8512ba2221e92894c3f5028e10a2893c20103fa0fd40af51258b8a1c72891c14f03b944260f3817d0425201e30d865a8efb189c23046ad905e1df2355c6ab0bee1ab207cc0d9221103de07b801301f11ea642684210e871d0c3d447918e861e42398c731100e17aa88fd11f0e4d448640f8848a23f21243c7c81f0f1d44765b283811695446e16188190f17210c3c55119823e008a88bc1e70429445627a852aa2271af438f881b9036444641b8834a21f0174079510d83c60c041ff84250416442e3d1876f90861dba884c1e30d321034393820b220f212c3bbc8050eed44163a9910390862102880c0a9055943fe1dc83748e8b210442487450e7e20cc3ec871f0b2e137a87ec3ed085d43ee2008727084a43e642088430f451dae1fb82008e831d043b550f7821643d63b288370ea943ce8798af5015e25fa879c0ad016626b20ffc1e5029207fa214c1e503fd109e21483a9084d43c633983cf0b71) (ReplayFast.packedGroup 6 0x1334986c7cd0fed126630e8498a617187c984c32b046d4c1e03691a0a5fb190c97e5305860e0dda981c6452603187c33052ff8966198a97ec49f0685128e32184a30cc14bee03592dc8933126422f52f98ca209223a5c47b0cc10a8619382a08e5f1cbc3a580b4a5ef1f7c3fc52f58c5208da979c307082a0dda978c59d0acd4bbe2f69196a5db17b411a52eb87e644fa974c17902554b9e02f81c501214b9601c806125b94b8e30f8234a5c3142c22942a1854208c296fc03905554b76322861f25b71ecc1248237058e08d296cc62b046d4b5e1f7842f25ab0f0c15652d3807612ac04752d18c5608d295fc60f257d4b3e93e85370f6d1cce08e809700561cca931c05f038a022a399c43d0e6649f27a7c03904613d3603192628eb30b343ac451f9e9a14dc7a745198a3e146293ec05924f94b361cc842ea597103c21852c9860e0ce2963c64f04914b161428606a587203c32c52c18bee1a2280dd01b1e954afe2909165a2ca196295ec41308691d363088097005a0a3405a874d08a14aee8a991cca48718fc92152b98c32197295bc3670e254ad61dd8200a5670cbc293457f8afe1482958c64922ed2d8e2e38528954f184c2294a9b95362a9c0b38b62953705ac0b48a9aa55f190433052ad87e210a2810c413041d3d3e29f90209e9b3d3429a8f4ea557027c06352a9861204aa953c061011d207e40f900b1fda096c7fd501b8a6e14e480d52a585ee43ea951c5cf04214a864068658a53f018c8cc480b80c6202a94ec03b2507187422f5143882a450a916caa107062a5290ac09f2381482e30c865aa3e3188c22f51e7882a0dd28e2c0b70045449e8a991c4a1e345548c348438e56025241bc845222244ca417c417105b173c88b482b8b9207f240fc81f2002095c7f9481f84be09c47f547598c960922003c759000d205e32884769017190c23b480590364a0a3ddc1a50f75200e32791f09003079489347ff87d2482a3fec71b21e11a0e35a86828fc710f491647ab883a4852114c12123cd07c60f081f08417078c1054219843208a20f9c1e103e507d60f081f483df07840f7444f8876113a22ac43b08a908360f1820c8413078c104420783c6081a11ec21b047911a621e8468842b106410a4521891214823bcc7ab0ef11db63d5876c8f0320143c047cf900a1f8a3d0c8050f9d09ee3d0827a8e771e8439d47938f421e4a3a4c7a10e911d3e401874e8f9b207c3e647c5903e1f123abc81f0ead1f0e41687c28f2b20b43ca4737906e1cda1dac83707691f2641b87c88f3b210c3ce479790861e5a3fdc81710551cbe417872e8bd7202c2f5459b9002166a3fcc7fb0b351fde3fe859a8f3b1fdc2cd47818ffe166a39bc7f90b350ed63ce83b484f71e0413d40078e6e001a397c72f000d1cee39d8006a4bf079492f529b8c9211c2911c1d124450dee222837a904f12144134343888a0d0a126c21f0499481e10e9206a3b311248ec51c1888e470239ac4430e694a66208914688e701b423951a9888646a28dec44323791dae0f2876a825707a409546eb8e321baa124c21f0491091e10f82468983111c26041fb83ca07ea0fec1e503f9080e0f282028473087411c4237843a08da119c21d046508d610e8234848b087c122445d88861172231c44308c519ce38d867288ef111423b431184460c4227fc44909fd08c610e82308423079c108421783ce085a107c1e7041d44961f5912488bf110c22f445b8886116a3aec06b0eb949c63269270a47701ac91d517380de45ca8d3c443234d4a5e27a8562a52b05d401142b181c6008a155c2ab07760ac2949c12d03ad4a463598658a51f19348cb452180621482946c01b0189475e03191318c92465a165c6230f5d0b1e20a91308497018410f91d70c960b1c165824aa5170184923477f8f421dfa944c59f0ac5092e125928786ae0f528c3c6470e1d1d7610f8371230d1cce39987b882e31d740b85285843e0d943278246a48f087c923521d8c9a4872290c43b0c1e148293ec43d24f94a0e37085b9024e13fa940c06f22e920d609185b88a4b149441a44538876114a93fc62122e149ee10f927aa4fb14dc23447eb843e0d943f5527b86c61faa93cc09f0b7149de0349176a48f193c92352758cd616e2934c6690d11493e0e592688abf157c92752738efe17ac3d0880a8a3314642dc5271888a01b42b0847688eb11140318474a4df184c28786f48d070a3430884c50d0549b600d80faa4d70734934c037012148e630e852324711e6e421879b076915ee0d7850d0af5499e36f870ea4cb073401b808c8f6f1edc41787ef0af5498e2228643094a11d2930c21f0fd514c60df80908a5b14b42cf85308feb0fbc15347bb823a142c0b8857b0ebb1d743d087f48d931b248e64461888611823a8c7510f75497e2e581fca4bb190432e525b87920b3a92cc65d0c0e0a1435282d4a4af103c1b983b9085d492e258924a8eb720bc3ad525586ce0662418c34b0e111ebe221804108bd0ca619783a686430ca419083d48aff1ebc28588310fe215fa341c6670d05494e2fd85fd004549461ac83d4a49f15642dc524d830a076a413c04f246d0da61b4836d07a9202641888090bd51ece10f824a8e731ce43d94821904220bc413524b8c3a1982924c01b0199491e1b2824aa48b10ec0148452a35b07048d652438d86)) (q (ReplayFast.packedGroup 6 0x3bfe2e7910896d719ec899920905252cbe383830523ed2aa620c937494ab103439287dba20e082a158c0df0d46137c3ea87db0e7e1cdc3bc8849041a14f4394427b8fb213620abc157176106f625e8b1482af4d8c1f784e502ae17742e385c927061aac0de869316ae29c45cb8ba317522cfc3788135089a1a8c79a8735217d06f69b181570bba02541f79383257a29520abd363037a13940ab8aa90bbe175c1f7935305622ddc20383ef26a6457c1438b5714e224bc4998b9717462aec18281e1097a104c13d882d175203ac9c88b3f108a13c635187268563078c20682b116ee2e8c7b58725108a211c39e8a71172e2eb425e937f27222ea2158cb771746457c14384bd16ae29c44978933172e0c1413d8ba9272213d442287270e4a1a54351870305622cfa13dc3e5097a1bc42269125106620ec881879b0f3a1f3439384f1098e132434f86a30d4219fc055827b0bd52aa60ab936307de4d4c0de84e527064af41f7843507f24e3c9cb8b2f1dfe2a7c5548a91156e119c25e86a30e0e2dac26c53978b9a17842c48a289dff1aac3898b771ed63bfc0b68bac9ed71c1c5d64eff967e1a8c06f8f6b24da3bfa9c7d15f271d4e5609781f0a71f2d5c5388b7715760f9409791b1248207c29c3c6890bee196a8afc5c10b8a299a18ed15f0639055e9b183ef02ae4e0c95e809514ab0e6c35584e5172e2cfc55d8a290d46037c03d8ec5022a377a0abc1bd16ee13940de93631746177c2eb815707de4d4c25e8ba914e2101c52a93870736451494c8413167e2aec35180df162b1c9c3ec84de94ab0fac0f083ef172e113425e85c1162a29543e387d10f9a440c3ce876d10761c9c283871f0d4607d433a8b3f015244fa58ac5c1224a20ec3e68a55a71e3ec2474c3410e830f24154415787de4d4c25e815714e2101c9c888450e4a1c9c38187070d2a1a8c5d68b3f09ea0ac62b1841104fa49841684157897a17041f7935314aa07849c888450ee21d040ab852b0a5a13b4986938e82af23a4473815702860ac454f840d0e4e444c1058695162a03448fc42b18826084c416806505611d061f581e10b821bb48928833107620f43ce87cd0e8213b49c78529025a07c29c9c3c305514e3e225938f0cea131a9c8d1110f9217040f083eb224a1cdc38f86ed09da19d4293938f8896469c26480a905554e3641d87cd171b12f42664b6b8fb21ca2597cb6b171a2cbc5cf8aaf080a1a8c233870701be1ca43ec84e0a717055421453898d462cfa59acb35089a2c9a9c3ca29172e15dc5d44a738d0229ca3d0c7a110954e163c0884aa3ef47dc3945383882210d29c0c41105a94d8e9b18ba2a6ff119c383857109de15029bec5c925594d8e9b18bb0a6f71c1c3925363960212f49b186810b8217241f88201015213343e6883b09a14dbe2e6936ea6f34dac264537787c216ec059813503e94dd6075882ca6e7163c9b8c5c70bc14dbe2c085e0a6db03ac16a535f8c8a091a3c8c7910fb51d7e3af81b4837b103c0de85df26bd4dae3e687688fd31fa442553698c9a11d29b2c7a11079367e3148232837b103c6cf882d21fa4d941cc81bd16ae2aec376936926bf10d41f7935ea6d3078c5d184bd0bba175c5d8840d0b820f9438e883322061e7439384ed0d2a1a8c59f82d5079e0f44141828526cf13042dc5365885e0fbc1f88ba317622c049b1ca7126c312f42e0868109a202cc9aac83b0f9a13320ded0fd09ca06f49af935517462e5c5d88b5714522c04347807b0d02089c80f8f4f1c7d4d7e87e840f086a0fc4538868f17462ec45ab8b0101661a041138f79242239da9aac5dd17462e5c5d88a29160215dc2ba84bd0b821a042688ba9175a20ec27a87cd0a4e112c26341bd881e43f49a784e507de10d421785dd06fe2e8c5cb8bb116ae28a403d84bd0b820f949a98a71037a04bc0f8935f0ed202a408b87cd1bb612242645353818208020deca2914e204bc0de81f10ebf1d943af4d9fa1fa103c2728113022a2e8c9a985df0bba175c6cf83ef085e0e649aa8b97145201ec6ec935f972e15dc2ba8ba9175a13d4293852b234e4d5c155535d854e4d6e1408688a6b314ac2939357808a47c29aad34b055a0aac05082810c520f3c26086e10df14d2e31086f90bfe1a226cfc4e5022604545d193530bbe367a87ec40f072a43f26cfc68f268e367c1cc81db030a4d0c9a55353a68e103c21a809507de0e643478d9f94e228a45cb807b160202cc6cf868117614d460218230a69f1394331534d82ca1c0c1bb534b972e2c045388bb101661a046cf8eab090a3a9a9a4c61f04654d1e2e4916ca68b1724100534380da46629a0c40f073210ca99fc20b0217042c99ec7570ee94cee0df91fea673187c99bc0390469202e252880a83f300f40b081e503f216e288cc06522314cd60908310a4db0194936819ca66701a489853318d96197a553c50f154d4cbe39f87f6a65b18ac25387ae8eb3019c3ac532b807a48f40b0914123894ca61f8842e804f009c24592e0a64f00fc11a53158c564c5290dc6cb24354c2e021930aa64b002411b53238dc60c4291ec03d24794c8612482c70f6546ee03591baa63f010c3148337046d4c763f38540a637010422e53198c56011c2315317823e0cac0af5315808e11822a7c54f0a9216e2989c4970f5d148e2918734a623187425487aea61f) (ReplayFast.packedGroup 6 0x1ff445e82d105660994139826f0606026466a8d7303be34a2181c3cb0b662fec6078c0503bf187c322924711a502662d285b70d9216b42d987fd079e0f1445e82d105660994139826f06060b54012800f00220ef415681050a0a329c04c84c525fa34ca04cc28d0b5a16cc4bc80991992347c699861f24f6491c8ba84a30acd026614681e714f6079451d86b503be18443418813102a1d3c8d2879301321152282c5051a76184434184c5090218e640991a508a1141631c843d051a199c3228505198e347c30f86110d0613143038811118a1b6439845058c8a0f2c2d9923b248e141430f88d38c0e1baea0586ea8a0b16b423285b30ada33246338cd7098a14fc5784303801e00441e585b3008e333c1818cc685670f3c1e288bd05a216942d685b70b661ff4364800f00220f2c61d82b30896234c133826317be2f3c181c6450c3a491c30386eb095220a2159cc3b17660a341de83cf055a1b241e288bd05aa32c435a802503be07940f581e717a6184434184c51026205451d8a7b0e9e46943c9845501e602662df80d1056603f405a830301320ffc1ee820b0ee21d9439b850503e130ee1e783c5117a0b5408a81eb03ce0f3c1e288bd01e60b5256ac50f06322b52469c8d3008e00ec5e248d397a600e466448bf86c6489a45ec8bd190e22fc45e8d6f04ca099c124864517bd22fe5fb86c9077a0f3c15688bd1962304c01d88bf11a6332245fc03b04ce093c45f84c51a762ffc67048bd917a32c25ffc645049122f60f581e923561b2401c83bd079e0ab445e8bb304b22ffc124864504e6303a45ec28d117a234e26288bf8d462b1a45ecbd304b233841248645114b09cc69d46c9877a0f3c15688a10d920ef41e782ad03d20f140f588bf18262294168821f11a6008a452cc1303d207ac45e88a51afa0ae4678821f004617ec12448a5917a07ac0f380fb03d207ac61d821f0046110c4524c1399a2503c6094cd185120a346684c3b98760aec15b8cf2987716dc2d685a50b66308415c8c3a918f07ac0f380fa917f0ef41e782ad1a26231c60046c9877a0f3c15686c91a26300445f88c799860a3c0f481eb118e131468184430046087c2fa8cd908be12ac60cc253179522fe1de83cf055a22860f481eb28191b2645f83bd079e0ab40f481eb0d920a2c146940d17f51b2645f83bd079e0ab436481e903d630644508be31ade503611a821d0be6008a5f9c3dd11930ffc21148c783d207ac46388c9004522861e781e9078a07ac0f382cf117a229401188a117e6231a452c1e7119222945f9c0df185613145f94c19877a0f3c15686c903d207ac8d58c191a8a12c46b7cd6f049e09945e34d6f998209645e24d459a8a099c12d8cc09a8b333c1278cec983307ac0f48443004617d422f4be3822a458a45fc3bd079e0ab436481e903d633c45f18023043a22fa5f1c3bd079e0ab43648cf1281a22fe1278cd08d9307a40f5821f004617cc36488bf046a334245fc5f30c96099c6b786cb04ca197c25b8be28d9322fc14588c91a8a1b241338c0e8d930a2c4648d450be61b2460c4d458be6110c26282671a761b246a248bf8be6110c45f828d1192131411a8cc8917f08d45fd48bd83d207ac45f88bd0045503e1458bfaa81b17cc11a47b78a6a1edc91b540b865a08caa04c0b303e5501e31186210a4d50162e580a3013616e41df8200a80706240c78022a8030a0c16a511f84f2036c88f53ff882e17440c882128dfb17e42f686fc82fb105c0be820ea7fb17440bf8210a7f717440bf8212a23f0b7c20586a3223d0a6e2d785a90acd0a5614d83ab05294fc62c293f0a7ef0f9c05681f2a6ab19ac26047218b824d5439053cf881a4f3a7fac3db05ba4fda16bcdf3204609847fa42d385ae0f0c16953f98292497a9fbc279052d4fd6277879ca7674ecc38f53f38a122e4a9f8c1490a514fbe0c181daa7870bdc33e93c2a7db1d0c2cd53eb89d21cb29f4c5c922514f9e87c8724a7cb104416853e38c9e091a9f0c3f12599137e20680d909bd4f46206870727a110ce1f6839b08654f7e0338244a7bb49c440b83748a2b145441c47918d361d16206872689bf1a643a2939a85870b0c3c884dea41304b490453db882245129bbc3e726ee1bc43b6883f0e414f6606f8ee6a7af170438f53d5847e0e8a9e9c6e726694f460b68729279f441c106518f81a2463a3c3c3e1060a0e0c113831b0f0e0a6a9e6c62504654f2e1f69340a6df171c9b753c984f20b8414b47218d02170439053c7a2064e6a268c5c109a11e1e3ca8786a78b1bc418e53c3880242fe34c90be8a2b1f7c28a53c1847e4802342c6870d0a181a9dfc4010e494b3620792cc8fd30f94378871c8a8b1fa42a253bd8d3610e2949c16525254ede05f93b6a77710349cd53b98d361c9a9dbc0b900454ed6183833ca7671e0441e53b188424ebe895871ea75b4d9426353ab897a131a9d4c5c90ed610a401e80bb0272008a18ec3e5063a1c729d3c7990ee54e96313845ea7471724214539987ee4e629d0c4f902554e7e1299032a73b08fc07482cea7371a6439353998b924d4a9cbc0df04194e46153938f8c4a08da9bfc3eb0b8a19d438f537587de4e0a9b1c4f50ac94826376833c82af13a40ab51f78b9a16242f05161897a137a8afc06700450d4e34d90be856b0ad41a950bfa2c21c9a79ad12109bd))) (q (q (ReplayFast.packedGroup 6 0x7541d24137943a04dc66c4a1d84b2097467f42a5807e0a92463c081143a205a450c619118d205e6b78cd91832330a3ddc8170f762f7a39cc73924dd205e40b8ced04a6333a40bc26104da33023ddcbc704aa2f12399c18503ad1b260df808a854b1894152823481031b2464580610102323c04c88a117ad1b260408c9504ae323a040c5ad0b6602040cf81cb03a2071460d8733043e491c5e98567143a1b2440b8c1718c632746518c43193232e402c8c0e8d93087c5e981c503a2072c0f481eb08f6021c36480230f6611141a28c63193a310c02c8c99194614dc3dd4a1d8c3219144634733810207140e885ad0b6628743998619094a2ccc4054733983628742228bbb0e65287660d8be3183602046158a1d0112021c8f58098943b18640e285ad0b6607442b283cf078a0f2c957837d143a0214364920b0d860b3c6004a1d943a023a60dc081038a0744041805d00c2018c61585ad0b6615941e783c50796186492192af05b20df4600cbf5191630046168d591aa6352415e834f0a722c4a600ccb109ae30c461f8537069e1a8c5894bf59836300463a408181022fd402e806100c6017c6348c6d183631d412d8c7b2486300626b8c8097eb02040f481e7013200d404886c911423004631819503260d9c5fa4c018e6646ec6338c6d04ce31ea450c2a511412fd62d685b3094a12e42b140818102002450ec035013120560f481eb17e91cce6a28d0f102a33620efc4b12539020639981170132020403081df1855204650e8c988e672fb40b285ad0b4a16cc049808b08f612d425b84a1009601740308565102214a46248c470c4a08d415287331a76315c6a68a1d1abd1cce10d863704b630946008d0b1a0e1ccc6254c478b66169429485ad02ca15946238cc91996287466682551abd332e6a682551995332666482551a75311e62b8255188d31262d985a50a5216b40b2856519d233946708c49143b14dc28581a5143933de4ba80b3132933ce1e783bd03ca07ac06380cb007e0aa2678c117006a023a66ec1e50195128e30f84a2977707a40f58bba99af01ac1b1824499ab0cac2954cd18b26162423840fb801203ea663c5c507d61c7a653cd1704b233ca643d10b0845317603792f898a743cc4b04c2b991e329c12d8c8a985330a466c827319d930a612c82611a1d2fde2628ac6826f09bc66e4007800e04da463c6d10cb91a3604c8c8f17ee04040828c1d00ba2f0204cc099118e2fb43464c179852305c23f84891a9130a66998d3b090634da60bcc171a992fd62f985f500452fb6311803b0956117a346cbed191e1a3410e821f1a891a36463868d00722fd46478267190d1a365fa88c7191e07a40f5802304e2099c12d868d011617cc614468d97ea323c0f581e9004609c42f988c701320f3c1de8c2b096a1a341538237193232542d285b3086e0cac2938c531946142c4924c5398a6317461dc509124930ae12d826704e20244614c6c9190e322c64a8237072e1eca346c6010be6139c3464c1788fa357a5facca717db231c04c86d117cf12dc3314bdb8c3219825ebcc8704c632525e9c1e903d6110c01d80229777087401c8022914300e44504b33a55e159a579c18503b1231e4638ca715e6323c04c83cf077a18643688bf5054e305c32e8be703d607a48d583cf078a191432186410d922f1c168804305724bfc5dd8bed17ae2f4c2d685a50b662f6c2b185290a1614d45994c17991e305c5798c290c8a190c6154c29991e305c1e78af3078a0b5404c86d10c3230a41248c2b84b233cc67284d7184130a624f865e982f0264368861915e607ac1e783c503ce03ec609cbcf05a1303e28587b6980f0ef41e2842e97f72fec602897705c2268a602c2dd05d625f25fdc973131e0bdc4c34bf581321b4430c868d0bee19725e7c6450cb92bce4638af3194d2ece363918a95e7490c04c4ad5816625ca469c3cf078a07ac0f380fb23260d0a463cc8f04e62f02462c6490d5122f60278468914b19a48ed481584aa330a408c1e903ca16942d9815b256605623fec1e903ce15540ca479384560a9a375c623094f129c22f46d98da2196a364c1e903d6494a282c6d125fd077e36886628133323c04c8caa816b025c08080b481330ef41e782ad0d9202640ef8bc10db200ec64c828d0a091b665d9803b007200dc6098bfb04ce303c36c863f096e1b2c40346d997ea2fec60383bd0b4a0f2c2d98c17068214bc56a41df97ee026436483bd079e0ab40ef86d90dd609cc61a88c7059a096467646eb84e61bac69d80470e9b099466746eb820a120418146d98db209cc6a646d9820a0a34324919708f6125c36c86eb22c6139c45284c515e61d2e35c8ca68dd70a346158c35098a1ae44bc84e715e51b6608283031149077e13281de8a0b131457a42b38c7e486a0efc1df00e635bc14686c9077a0f3c15681e90b4a16cc0f591ab0086187c13782b3281614bc12c8ce1189233dc262850f15dd0ace12c8cdc83bf09bc04c863f020a0a34364800f00220ef41e782ad078a1d6412482b30c3e077c2ff9258860713143a642b3877a0f3c15685ad0b66331c91d924718ce335c36592ff199a159c29c8afc83bf1d6431f801103d207ac8d5861f23b6077c6148d1f098a1d2c3a641df879616cc92386ea81331b240078011077a0f3c15685b70b5a0f142d283cb0b66) (ReplayFast.packedGroup 6 0x1d8c205876f1d9d5096a128dd31f0209847d3545989fa1592a07d13908450d4e176840b06a5043e87a810ea73f16fca2c5001a86200d4a074de99bd240049cf8e129bd337a4130826d1fd5516e2df83dd28b304c40f8545780ba018416753c183024f02a2ac0d724b150ee70d903b04a6401a18fc3f3063e50ea6f4cde904aa37e2a29c46326320104153541b87e608aca0d418f8ba2063c10b545180260912a10c64128421c420f7c0af03dd513e3b78d44a89b16a405d80a6a8970fac60b544984de09cc12c903c837706ec3b9544787d644b297cc40d25f21d12a22c6991fc937de72682671bed510e20393c6a8171034a054e099c12386c12d8e4ca8830c1c1b950ef8d4643ba0ddc761037550fe79281a11eb150f6172823b1bf150ee14f83d4a873084c0329116a86f022ca18803703f550d64199103199150ce7bf8eb7057a3e62a18c03501152f46a178bd104e22f82a17cbcd1a0209d4688542d80be064aa15c3c9054d36a601a808c9b47368c6d4826b1b6134be6978d7b04ea2fc2a06c409281950a62068cc902da4be2a13d42704d209747b754279b9e09446e65425a84a097c12e8ddaa84b3e1413a8dcea8473f2c7e686b31f9150862f8865c8ebf0fac3af912ca83f0c8c1ea4f67a13a3d9c0d38e42a83b017c0cc541b806a0a9aa05c27d059e456c06886952816082aa0cc00d0331505e03092c6a82b0b54167864b282701843d954119d22384407f8ee2a81f004c063540d8d363b3ca05d1070e894a8639892a0a813002412253e3a7c645cc122806b0ad150161fd838908454fde1ef871ca7e30e5c399520ba416305a9ebd241182d43de05790f6a7730f7460b53a98b3e15929cac05d00ca07529c5c1c904254dee3b7935387fe35129a6cd1710994cee8c48568a647060c2368568a5f3441c10452e18e4a4d34104529d88024a728c7c745231e082a968d15118314b1633a92eaa5671c6c14083d4a53b20cc41f8c2d1a2d4a560bd9294a5230174047526f88ce136a92ec05f011d496607b8eb6a4a7161427a921ea48f171438f512f83d20c2489751eb8b8a0fac92381f081df03bc8f5524989a24d9468f5247a2a2449291ec7890ed148d611591eca4671b6c39c521da22e026c6a9521b827e0544011520ba2721092904d10b0415347e2e086811a3d481ea018212a2eb0f241dd83cf22e947ae0768022a3c304ec01147398e722a9a8d5c33b067a467e0218234a3270b447fa82d4a31710a476c8200a2eb450496283d4a2c7036404b515f807e4b8a879c067248d3fd603387b29db300f40644ed5840210a401e87169a270bd4689430b86160f52767c0d7041535f60b6820c8e2b17c42f6871499db33b41a04d6f87aa450414086069a6f0fcc69b4d5f845a0aaa6accc872361354e109911700ca03d26a6c01b0331352603082449a8b03641054d3b84560aaa69bc2a91a670c7c1ea4d2985d2165a61fc5cb187d347e0588b8c84071a041014d178e86108a689c3df09a21ffc41f83ad0e861092687c41707a9342e3c48ff4992b0fd464a4d0782da0822360c6790d82340e33c93d699ff44cc2e2915127ed33b61e482ae840702c414b4147828e0fd41014ce987ea10a2352c6a50d4e181a5b5c3eb16d52046245881099cb0794a02457f891215fa670c62708b5336620593b897a718c45e94c0585d23012667c4f527e10c0e0808302999b0f8c9ca4ccb80624b8262bc3e718ad3326203937a98330fac60c4be380c62f8a3fec06d0ff9330e314940a8fd316f43f44cc1891648ca553c031154d329e02f933a993b0fdc9a94c958b964e2a640c61f046d0a8601f82a098f7111490e47e380b21f8a63ac413105908560f3821497eb0fc40ff4325864a2fd2636c04725a131a6023920698cf104c9fd4c578b865022625c5cf0b1e1782624c5c3084644e4a044c47a34e0b2c1534c3f8852080404d917e8e4b10343924c3587d617143b2911103e248248924c318b7a04c41f581f0985b1dbc881820906961c9260bc5c3182d1566326855908ed30ae1fb93a89817303460585b8984b0f0c1db82a8812f082c99e810c800f025c0158006984305a41044c1b85a20b5404d915e983317140f94c17815e07ca607d18d040d09361268212980300f40fb924924792fd6090932297c712846784bd78c4a0a8c11a4bd38c164a425e2c05f023e06fc0cc4bbb97762f1413982611da92f1677282591db12eee6d28da704b636c25d9cda5049e368a599cecf1daa094c6d34a1d82d205ac55042a583d207ac15249498c4248d2463cc99194611f464e48a180324782408c1af233d1d363a689490262256a3a6c13502662502152c21d007e008a09bccab010304dc0408c290e9a0a9404c806f026e02043a682a5013230a403388a104e630d46a684d7102235ca450c137010230a43a682a50132019c6838c2509ae345c408c64b17651d363a68d0f04da330a3a6c2730e9902060408bc0879711ec8d34137826e1864368925c826f04dc04088c7054a2f0404c806b00da01949218ca70796135c683825919c90f2e6128259184104de04088c7054a2f0404c813718da0964634924300de019c5fa41378a0a22841e583c50c8a0df42d688c70c320a9404c8009046e02045e08137065a4c2c2d986430ada16942958a1d07364c6462482591a0e312c4088d0a943b)) (q (ReplayFast.packedGroup 6 0x186c30f833a9bff37fc22e54498e0e2e127f8d10b29053806200946c8f9f1f3c3d34ced808e33b2624c3e7189137fe1fa8151008207ea6fdd4491bfe096c1388dfa9bff512470082571c4137be7f88dff049e37ba7f8c26504b23fc2517c0af145d4ba6312933686130c24974555d87fe1092aa4c32b2a91556e4b182ef14f103c6005800901e135be1f98d6e91d30fcc47451e1806e47840485559806e0d02aabc1030202364aaaaccf30131554e04c85b8a413018c821c039011d28ce05880ad14653fce1ff92089a6700e49484327864e34ca6f8c1d50656076a6f3cdf120163fcc12a826d1bcd402e6f8827504be379a7f9cdeb04c23fb26f8cdf11fe609441348de69fe740f41298e209be3402c7f9825d1be1407680e904304aa09b46ff50439bde09847f8501da03a38f4129904299db0fcc020804519d955461e483bb0681553e23b954d8bf213faaa5c61f255d54f60328067288125ce4b9953caa93469c196852c9f0f0aec15b8f86aa7b54f456282f1130d411615d82b7208925ce17d8972a0f70af483d55478bf217b437b546d87be51b49fb496592ca551617d954492cb25941718968aa8b0b945435543a2221342aa0ce91051e3ffa53cca7905e225a2a9fc59f025525ce17182ef12e535360098d4c8e431a041f48720aa7b0b9416d8976a31f440c3b7827d082a463aa80c015001205828d8cc572272520a3b9c2ad00864e3a1a8c22705e6401a0dac305025e1dcc1a8825303691dce18283e3025e46c43b9831a86a310340b38350a48f0fac3b291111832491c0549500a90305a4a408c20aa7733648a58d0286a30d448d8471fa2961c7aa9cd21126a207ea1abc3d506ae0b3a886c3df221954de31486f8999f172c66755358b960802a99c065032954c6061814503f50dae1b59530a90f39ac6e880ff1d6d3bae00594869da7002c00480f29b47368c13a8ed29da33b44775826d1b4543ce8798568aa630494a97c6e70621544606d9510aa5b09146a4806b03a554ae3d48cc8a3970f7c1c087e92256472aa94c16d23e9549e0c1805d03b5481e2e89206a9970fbc20894caaa4b098481d4729880e1ca2a91c0d7012d3b3e2058ecea24344848b052e1882a4b8278dc1311e35548600a815e836b101c0b381b50411547e1138f709cdb39b49088f72aa3b0af481d551b87be1c7aa8cc0410e2d545e7088e130906383aa8ac4fd02560f342dc51cf8c9a473aa89c27907c20ed2932c4b524c954463519160aa1f002c00d815eaa1b4444681550ba2a649a29ebd3d71a8954261808f9eaa0f0a9c33495058c4a1a22a81cf971f321acc7ca401d803a005c0784355870a0d52a80c67505551b8e37186f8a97f0faca5f54ff807a0562a7ec6e909fa0c42a7dc101293d35662068d58a9f310548ad534d88024d32a7bc4a1011953d69fd8712a9e70f74a78c30121f553be00d800d018d482e00d80c6863b1dbc881918e82e71bc42de8133063905be1ee920a800b05cc002816ea9db0f946815151a98e45443f44d1787d6345aa75c38f281e333268bc845109a0c5c68b4035806a031aa74c67906a5539e20994e587de10d2a71c3bb294953860658e6aa9bf1b7c38854dd8b862e32a6dc6430c0d51a620b9468836f06dc3b3431787d60c5aa6cc4f909ee0c42902c03d240947d6203870723ea3322a6bc2a70c4a5332a6ac23f059d534e13e913f29a30aa4a67c03f1901533601c8236a5c31dbc88192e10792463aa65c27d229e21143b8918e8ebf04bc3af54c98c3619742fc86f8a25b187c1554ed384d23b4a18bc765222244b418b91249feb19147fa54c787c616fc09a81f0a98b171409a93c4a9870fec211514f87d617143b29111229d463e206918ea98300dc0ac54bfa89645446814d07880a341aa5ec5ed0df1453e60c914f0e3d52ee203939aa97347b415352d9808e4b623b9c7950ee552de30d86f88f3709dc3cd4431882210c2a5ac00d002a022aa59c2ad055252c601f92f4a95f12842b254ad807e00f419c54ab8aa23e4aa3ad4750f4552a6200939aa833528ca0c80c8852f0f6c14b54a78012056aa52c2d505a2019c8f454a3802600240644c2d880e30b43b154a1881a0822a4fc40d04155276a3e80390671132e265936509a1526e2fc865ca9330fb48f154978c3e186c19f5495a6720cfa887c2d105a60a0c88754938d2a0344169548f80d60b4a9a6d34d0e4d4e9e110821f05a10d469d383508fb71d1420687daa8fb0ce4a3e82348e531c1c394523f8e3648fa900c2c52401042e06c810b291d0d36881834d0d2a1d121a6c40503c61dbc881820b069a03443cd827705a906360c6818700455246a46806b059d523e2028d44869b101c392834d04110c2e38c830aa91b0b54167948b8c961ecaa44cddb1b9e09546e65487801203d2a42c4fd0b71520e1ed8424a9031dcc0dbc761036d4c9ea3e9327067151fe419871ea5c310343b7910325c151f619c8629067951ee3478f968587102c06d86a3097a0b0a687c3071a1d06d63b98761036951e64258728a8ef00dc0ad5475a2061c9291ed23d052d51ce2008424a8e301940c9546f80ba022aa36d12b084951ae8959124a8d317440c88216a8cf193438854658c9e1c42148d23d0521518e2099144a8c309ac8194de79bf6379c1358e00a58f51049638376a8bf16c42d18528a8bb) (ReplayFast.packedGroup 6 0x18402f805308f6024c08b8c9f07a200641df812b18fa4ce41568bed18e611f42828c788257323464f83c707a20b3c38d87190b560f342d8821d025630dc613861f0c0e190431f837d0ada3104ad38c3c8257327c38d8719043a32a430f86070c7e04aa029c3c7000e01742d5805f042e018400c804b0e360f4438c83cd043a01fc0298c2f19ce31dc1e58d4f0c3e181c1678d090c820adc1be8d5b069e261406c8a848797001c025806119ce097c69181d10795014e003806100a6120c23f869f06fe097c1df83cd19d6338c0e684ae8d3f0efc1e683cb03a2073469084af895e0cf21e5c04b08f6168c2d895a12b524c5421b8cd480a7001c02e8053195218fc116cc1f0257135c659411b99de095c6934053878e0f44003805d00c20b3c03f80190e361c6410e86070c3e08b4688914512e5001e01c804b08f60f441df8007088617cc2fd8235046e33c415680532b421b646b08d4f08fa34f2029c47b012217ec1df83cd0efe20a465495a30886326a003c47b0072023c1e885b5000e33c4ae04007807211ec048819f011e012c1e883bf078e0f342d8821d0046046c1e58cf1022a17ac18991e1025607140bb949d291a0ab4a968bed000e3434692825719d5001e34f8ce7181230bc69a8c510436014c21d850b000d1a7e23e8ce31a0a095c69045eb87a20efc11882370c4a0ab21e5d22b24d604aa025c04b0796326a025c4450e360f442da871907a616ac1e385a3079a087421d95bd0c1e12342f58677239e181c31786492b66012c036806900c611bc5df837d05b22ee45e48bef17d20d3c15e821b162608f434f870524e556ceade848d043a17ac33b847b091256cc5e4825b179956ce10e84450cee0f442da83cd0b6200e490482352b6648ac935812b00464edcae0c115014d56ce686825b19d51dfe93581d1067917aeade8489091a11ec2a9c6290c4a17b4307843b06864bbc025806d00de018c5df8bc917ba2f945f58bb90c6e56cc5f48667057a17ac2a98bee8bd7086c36d834f0bd61dfc11e55bf888a0f442da83bf043a2f8c04880a7055a008c1848230ab7b555c65455bb84360c4c048819f08760f442da83cd0b62045408b8c371822029c029802323c2046c0958c59000e48ac2858d60aaaf087430f94da8cef1c6c38c84452aad000e33b8003101156e638c864f0e1d4c5e02193168aa71c642a954678e32519aadbc47f154d154e32685530e1d4cb6307848d2489011e02383d1077e4cb2adac719065a54daad9c71b07a20f1c3249333059e1aba996d32d0dd60ab288ed11d16f5536e38d8719088a536aad8c1b319492c9e34c8b26ab4f0d3c29f95a6ab5f351c2408bf0ab5b0f1c217872c9a9756b45ee8d4b090234e2ad6d5ad17aa121469a55ad88fa122c5ec55ab8aca1c4aad4cd250906348aad3c2b9162556962aa9342ab4711fc64f55a1ab4211fc2418d38ab43352c2448d34ab3f06fc8fd559b8bda1c3aaccc6350c6e339aacbc60f0c1a3502734c6cb1cd213a4acb4e69ab3213a40658e691b25501e2e394069cd3566c27480cb1cd239aaacec5b900261302734c4e90196096c734559b89c613a40658e6b2086099c7334e8585163a12821c0612085566627480cb1cd609cc27486cb2b2f032c73a55958bb2153a4dbc627222926aeaca89b70d0226aaacac67d0cf626baac9c3f103f54cd629a863b0e110c8e1919334ab23522413682611edd51e620591130d461ddca3c558f826206dc9cf46158b9e104c1094219874e0dda014c0290c22114a017c02f0c2a0862a58c32d296114c602f80370a613cc607e84ea9b7f3cc472181b11b7d3cc60d981ad1e615636128903aab17017404651df8c7a477a31cc4c5005a18e434155899ee63e041298dd2a7cf10049f39472ab0f171c29355859c1a11f4707558387e254d2ac0c5cd26c555fe1378269200555f60308248a94f0054a5354078a4e169c2f052078826481a88ac5c70b02445293ad4070d121c6c93a557ba88e49041045579999a4904610557785ee520aabac3ef259955a61ef82f70cf64ebca4153dd85ee1082768c64308e114563f486f10a29368e6d18ed0a64b091c12285ed26494ece1188233001217b43d941ef8b8607ba469d33311a52ba61ee8ae89afb10146be44f1881613c2625c5c718954e9e30d8bcea0f70f3c09b8675077a0ab260dd3a7183541161ef93b2965f101c59742b1881a0ac277ec06d27b93b8e1ee95689daf411476b8efd05723b8a822d04520f640c2ab9c01b02b555c61db8376aadf4a742684ae987ce2ba2ab6c01300120332ab4d40f03e50c2609d8308a2030ffc6104c35986a30641e49100818b004c00480c4aaaf19443035487a90e555c6d081051cad5046a088e61aad236bc0828e60aad71d742b14ced99da1172aadd0a71c52556c71e44778bda11daab4c1010206366aab1c5af0b4214aaa17c21d2ac548d61f982a9246a0ab27ffc26119b52f465e8942e95d30fac5744741818e08ac3a094ac9bdf37bc7ff55679ba23e541308f7e9a1f079c6875565808214b25e8cbd104de09cc693521ba43610a2858c3dd03e5429e85390b10902430aab1c2210551556e23f8e32a14f121c24690a694f329e417d955a9fff416470882691ffd51ce1ef9472861313f4184556185d22b1aaafd1a708b61cd4313833ea35746ac2fc86f68677)))) (q (q (q (ReplayFast.packedGroup 6 0x96c648423d954e1eb435691c90dde18bc327864719de35d402d91df0a6608f438946ef8e321c3c388853306ca477c67746d9896a0f2c0494609805a00a423280070e3216ac2d88d611a7235ac31a95b51ad2182436c8c5508a217b438791ef0e211b6623287190b6216ac4018ceb00b62a9c3d686ad2392477c29990f10e26359c11ec3450d4608f2304cd610c121b6469c80070b4616c401c84370a4e35a43778c55249e0cac0e595208ddf1ac430786f28c131ac469c8d610c1e001c2d185b109ce12ec21b85271ad215ec3798c548af700e419581cb045b52d40af402d805a138c116452f84b23442227c00d00120d8c0cc422d8c1200b4358863b0052001c2d185b10af656d42278d3d2b2e196440691c90fc631cc1168bd5117a1bbc29784510bda46ec1308ce28ddf14cc0e48594889f56d435880290dde07242278501262e32dc2878c44889f1c1430780290d621bbc0e4822d2b6a18ec21e80070b4616c422784510a5e1d845f58bbd0de74594553444f800e17b431291bb00062fac1308cf88007183c36d8659101e45bc411932d08a6113c379800317c91c1601486b10dde072411695b50c7610f400385a30b6235dc5f086130db61c143d687410ec214bc22885ed0c4a46ec6b88cef04361cc43338d750d9a35ea3b0ca1500ea13a44d347418a02143c98b8c588e0b184c0038aa7248a316428093168ddf32a4003863b0c1e196440691c90fc631922bdc02d0d6200a46b086090af61b665ee82731a19182601486091ac21a7e69282711a19046e314811a8ca718e460846098c12192e0148ca88c131824016860f0d6218ec01480070cb220348e487e317a208b46324609805234f42c1cd2104e23412016c02d0bbe32922bdc0391a72183c31d80070b4616c421b85271ad21964407880d22de4724adb87e318aa31e4195959e895f0454699422d807212d4915402d805a00a438d8d7b1b0e3474354864b04b633f2025c71b2a0900b6025822d005a1adc68e402d805200b42f6804b045a35b400384af2b6a2e5c25a8d2e895f18ec01480072b2e2e5c32c84b5101e34bc8b784511b1a351cadb8c6088a3010c984422d80961c0c34a802908ca00b432985ed0c76001c2d585b10bbe34e42b1860f045a11446b186b30cb2203c406916f23921f8c63c806b06c646b462a8aa72b6a35a2228c71b0d1108b601685ed0e361a242ef804b1a72183c31d843d000e358c359866717a620341168d690db624bc398422d8bbe001c0258d6317a6135c619880f22de34e4307802d0bda1c641df85a3079a4c7c62a945f00621bfc22884c5181a4c9c04d811308521d02025c029095e3582016c71b0e320874025802d0c0e08b4ada8029000e2f4425a8906845b087438c871b0c0e004411b88a100520efc1e6822d0b060cf42bd8bd08b070c4c1958935000e1adc6268d0524663462116c71b045a1a246b8457b896a0734048422d926a1ad4688402d809600a4312802d045a1acc257422d8bbe360a016c029009618a431285f30c1218ec00383bf0b4608741168d711a7e360432c880f101a45bc8e495b70fc6135c62d8c7f1872010c0e1811f00ca008c04d8c15005a114c2808201238508b63338029009618a4304863b087a001c11685df0af506e63b081b88af72e5c4978bb10b062ea46bd8d8d0dde4a82116c6290c12012c0148007045a12be2ef8d7a845b199c31d843d0cb220348e4892f0e621b6c3828b95117a12d45f5404b8c761c0c0148465087a001c2d585b11ac234e42b1860f009618943148d631ad21acc33386db0cb2203c49788088097183c003871b0e320874303804b0d12358a025c6b30cce213c4948705254100a611684b30096187c003869f02361dfc0148d391ad212bc62a930b04de3492257caa70f5a47243f186d918f100a611684b30d3e012c30f811b0efe001c29a88270f721ef48b787f304de00a4660857b1a424c2c627402980961a7c11684b30e06187c08d877f04de209c3dc916f000e350469580292616142c62f4029805204ac257477f8b62168c29385ab08ca1c0c2b18d051a1a17ac68c46d984b209bc675923b1a491a7e11684b300961a7c23287190b5616c46828d4310060964671469f845a12cc2d885a30c3e046c293804b08ca1c6c38c85ab043a1a7c32088030c0e1b6461d8cf904b2346236ccd0d04b233aa34fc22d096616c42d1861f0236149c025821d1a3635ac6c585090d3e1c6c38c89250c0d1a7e322825919f512be2d885a30a4e16ac23285631b0234fc6b185eb1fbd046e38c931f023508b602586630daa4c043228cfd04b23472025c61f0256012c30f84b72672014c1e58d3304590f2e1e883bf0795012e30f84650b56168c2d88bd5009612bc5f586630cba12cc320852717ba158c5f785eb8a1214d45d344af8c3e1c6498f92ff0237517c37b404b8daa2fc2003c47b0096001c8d38d4b0236177cad7412b8e361b44344411b800e11ec8d3804b1a96177c6ae40538c7e4cc2003c04b08f60f441df8039000e014c640823125b208dc312811b1a9e568409580930797045c156412b80c2339c0e8825f1a45046e02992d900723204003806108f617ac08b8093193611fc23e8d111ac2074408d4053809611ec1e883bf00a6024c08b8c9f025611fc64d8c6d17da0ab2023c04718d904ae025800700ba) (ReplayFast.packedGroup 6 0x7c2f280110c5618042fd8901088a1ab43549444888b007c2f289010c0217ec2f9401f802218ac30085fb09c6111444889130b92007c2f9c6a90d3232ca222c0110c5618042f984e30d12196422186810cf2233444b83f70b92007c1e880030551007e27186010bf61aa427284450032111c224801f0d5a16e47e38fe50b9e135c0798eca8cb33f8465686ac8c57079444e45e5888a110c2f24011888a110c00885e58bca196433b862b118d19662228c9f08fe196465446778cee1ab622384490bae17742dc46778bca11147e3847d0c563f4a32cc47b0bf617cc330462f8cce512a2cbc2eb0b2d17ae2e293ad198d0046315890709ca241c31785e5002219dc2f586588cef17747e94011802219da34fc0d9293d19de483862f0cb324342718676802300440f6801f018e17942f58659088e112460585d71d5919de42f94bf124118be483858d0c5d19a620c82128ccf02bc9bc465990ce02bc48c45e58bca110c2eb85dd1936326440d46538ece1f7c289464b87da10d2319c401084518be22184490b8e18bc29486ed025a47aa317c4430892561a315c5df197a18a62ef85d30bb232fc40d460ba5a2331a2f5c5090a1647aa2f2c4431f79115628784548b0741f429f8f548af718cc24492be86bb0d749434579822e50c22a9c6690cda0b52297c061249d127636591cc88ef0fc49c143cb8b9247a4196c5cf0bc108f677f94f4843700ec3be412b82563cf429c8fc4825714dc29a8f4680a7014c78785091e2d014e286850b1f71012e29493a50a55011e7e48f9304e23e92019c657157500b601984528053000c96c802d065a00a2016c003005a011c31584510b4616c42959318808f000c014c029095212ac5e8402d808e000a014d1a70005001e0e88090800700a4003802d0cea000c02580531a9e34f45f0861119222f8c329852e80a7187caab8bd9096e4ce402983cb02563552025c003005a00a4003804b1a6a353c21d86110c3e08f498595b518a2355c55387ad0436357436a865c843718bc31f86410c8a35546ad8ce70cce1b6c10d8730847b00a4691802904de3422025c0032aae34440398bd104b212746774003800600b411e804b0d7211dc2978bcc88ef00b423b804a89cf017c364404b8caa00a40258c9f0a5e2f42025c04b0a5e2f3424e84e68a5f12848eb8cb2809700b43058029000e2f64025916f101e196431995992516356a11ec029047a14ba23bc0290d72342211ec23d093a09cc7ff423d80e608f2001c003192104ae01c8695000e0f442d583c720864a440478ce7185e0b6402f82bd1312085c06c8a88800700b433a812b000600e403184a1241204541e595bf08ee08d2001c00304e62f5224ec5ab0b621944930806f24f60d948cb9177093a159a001c12b0c6200b4359860b0cea001c31c823d04e62ed4a588beb22ca10ec3188007154e2ef422885530a12000c5f7825b0fd62f222a9cbdd093a154a11ec65517a104ae0148c9e809700a469a802d0cea001c2d185b1086e355c5538c510af2072c19585270db24d42016c029000e08f469a8d510c4a34240958d4f0af62f6401c82370626012c6aa86b704e2348c21b832b1aae00b4628457b8256353c297c2731a11012e363804a82571894095423d843a1114aab823d1a7a35c431286771a2233bc12c8be10072018c25092092b7608da11ec21d0a5e19dc3129189094208f2297cc9109cf096c646411b8cf219ec57a402d8c1e2a9c39c916f0bca4b0a014c02d0ade00a423280070e32046c25d84e71a7a2f84027852f0c524c7ca2f8c590dfe20440d7850b065a07643db8d271af209743ae8cee8a5f00a42738d3d023600b42b784650976001c2d185b10a4e4fcc6bb44e78236139c5ea82731a09139e014802d0ade046c38c8bd109ce18a498f832d28be1bfa273c02d0ade16c42d185270052046c23284bb000e4fcc5f582731a3108f65f282731a29046e016856f023600a4654802d0ade16c42d185270072001c1e883c70c6a565c2738d410af649f4641823d0d3e14ba11ec4e7047915ee00387b922de332c62f823d0af31144195857b0c4a0f2c9a844e7805a15bc2d885a30a4e11942d5857909ce059429b85650bd600b400386350b06337c67185090c95139e2bc84e70b06337c1388cda8b07097c12d8d0089cf139c635825b18dd139e01c83d1078e017c0e292630122139c08a82cf0d561ab461184d719e915e601686350ade16c42d18527000e15e42c1927d0f7a1fec37785090a1a350c62786db266a0d141a594131a4217b422846ef8a6e16ac232856f0b62158c5d345838b561194016856f0b62168c29385790ac600e41e883c70b061a7c64285350bd51a7e030926306c60454a468d488bd72ebc5d386f10a1214345aa832b189d160e016856f0b62168c29385790bd609c42c145eb8b5611942b785b10ac634b42f58d208b071dfc68d45798c6a00b4003928b0eba15e493e869e8af300b494580070f7a1fcc37785830a1215e2377c75d25161a7e638827118dd15e629b85788c9706ac967402d805a192c34f86098bbe32fa11ecd2b04e23462016c02d005256d411e8d771b161bbc297ccf904b6346211ec02d1976182401480070dde1bcc677823d18b2114419581cf26a2189436c852f17c108f611e8d3c8de71ab464686ef8e32193c1b287108d5b)) (q (ReplayFast.packedGroup 6 0x233c2fa89150c061cac5f1868b121e345449882f909ca218a2c1c12b0b0524564678d3912761a0448a491b8bfa17d432e490f921e24dc33e891a921f1a0433d890e985f3a2c6ca82531d011d063a08c2f206e094c70c4d4181d60b3a69cc1371a72450269ecf1d1e46096c7994867843e08744334d3987da34e244bc8971c16094c8164d3991c217f42fa821d043e471c32e8221119e089c7bc8f710d860b6c16888da8103088411183ef285e02041ea4c2f84ca093c7024297907620fc3c48743052e0eb42104011985e004269ad59129123e141298f769a5f05948fa4d2d8a6a3f1a695c689285d349e1fd84209a4b087c11191e69a470c141c094c486ab1c1c1aa4d21880234763f4912b125134660f18d18836b0e440da4d1b85fa43ea28fc51f2036404a68cc4bd261d34461f194ea9a1b0a2c7354d0981fe3792213cff3084d34160d58dd8935725f47bc82891f2d25f6147828d1ee10d56182835492f326ac4bc897d0cf22602452c2d5114a0b3a680c01f1c4d206e01483d110360a9c3628c1a818f004c00480c6836f06dca234c87990e082266ac0130012335267ec5c3015e3b8a67dc5bd0e6d33e620c882c99eb119c2704cef883203ac1074ceb823e10a2673c6811989338e20c8cb699bf02346e94cdb8a2604b46744cd58b9e316c073821099a7186c8b846db83c61b6a665c3f10b924d146658428987f445ca1c8c3e999718546418c74998b0f7c9d78424972b09f48bd82cf227e2e54153473987ba1ce431942158b9e0852644c2f528e5303620083d90b8a53aa5f7c0291922206c6448c0d17dd32de2e7882d0006084a64fc7652222511c89a871c85470a7c15183d499370d2c1a3903886933d5c1a48f50990b021c04180229907026c01e800298ff445c63ec3b7040100b630b850b005931e60349198820f041c87a81f298ef0f7c17e955c981f036425e8c0e98e7173494b4c718cd631be04f84c08007000c88c4c6b8006481a630c0032435317e0018d6e831b000c0c64c5b80064a52077c00301dd31660019174987f000c61f4c1b8006306a152c0030549229600188a49857000c615468580061a12352c0030d493156001940298a3000c8be4c4f800645fa626c0032655310600193b6987b000c8f24c3b8006476a303c0030c0d008e00180229873465c2fb84c08933468c0048498986f04549484c3380864b72617cc2f1bae11f46ea4c2f891612147d74c2780761172611c8331823440c2784b59a2961c925a8c38129852d362d585b128ce56aa56ec7190b4616c437c86930c4e14a21b0c69306c214a256ccadd169a2b4c33c8ad8969b1a0433d8b4c95bb2d4456e867d16b1303638d86190d11302e1c48d5898071b543964be580522f946628c03051e3452604c06124d52ff6322941297c72ff45f18ca897fb3244014826719112fc6aa187a497df099c6544be580522fbc5f28cd297df0a2c1448c1497d700a41e883bf054e0b2c40d4be9805232225f2c28d17f92f8e5ee8cbe97c31a8c34c8b38964f1a8c5934bdd8daa198a5ecc1171b512f5601b805f037e0232401c38f10052f4e27a85810a4d2f46694910b1d9d2f36001841504fa0c1c163912f03d641eca5680232a7a53525e4c3c907760ce214ac22705292efe00180bd23892ef679d8dd303423c325cac0030c4a22925b5c003054a0262544c00d24492a16ab38a851bb609647c24a8584e6096c6e74a1589e2441c88949a7872e4bca4c4c2fb084d24fe29f8fbe926b0bd4a41417d81d605f2497c7df0f9524a61ec838f0845249620c936c8c670f74319490181a22402490c0d10d32458248cc2ff00ea0432466c40f1199244e3a583d4921b3ba4a8e908e920f10448ad49019f0e50ca47ec0c1054d23361ca9304918f231c801900d04de37ca463c8c71c46099482e48c7aafe098c70a4891881a308240fc81f1122098c133824f20792246448825128c1230e1798de88c73184431c48bd897a22be20586a301b62c5240dc3d11035228626b8ec8913b0e6442145158b7a13bc0998514912f3fb47fd82591bd52246816825520b522361cc92988ec30fb43b04867a00e409c12d8ff890bf0fbc9c994e490b30bc41138e80904738c44118e3a909f03443ed471f8e3e1d12413c3ff2aed208e23f8e4c8e9704dc3a58c8e903700a415448118752340a407c3e7051a07ca406c02907a20efc1544809835a3c22401d101221623223fdc30728f9025e17d80968fd7119c26c47e38812548a3dcc02925b51ede0298f108eff0b9c6f4477d84f20b845b54761872a4b2a398c3ed0e611d762408dda8e8340147fb82591be91ce689c81f08e630c1c1ca833c8e0b0f7ca0246ff860e0e5420783728de7509cac446ef898a143c0fa4003800624fa36dc4bd05611b662e685628d9312f434c86ad881a036458a467782563cfa2c1c58320dd19662e685648c5741cc7fe828f1d1d18a61e1842e8c0310448e945fb8b9e17ce2e485e08bcb10649fd44498b3a10a2223cfc908fe3ec2222c2891d55110e832848120dd0f2e8538485091e122c854401f88fa120c7154019891238d2008cfb11f7e12046ec4003802217943158443003e223422284e911fa216492488c307ee1dac00c83d1000632fc36982a88033179427488590b9218a400c844708921ab42dc83cb0b9e3b2c06c88ae888b) (ReplayFast.packedGroup 6 0x3e24030804f1fc6009c7ed8cb91976189401c92e91f3a08dc3dc8bd7053e09c43288fad1f8a0c7c1ae84d71a920b24764404f9f3a009c7ed8cb9197609cc12d826704e2378c7c48f7d1f5a00e45eb824a800f009c7ed8c7d1f763e74139825b04ce09c46f18f891efa3eb40038e7b060618e46308ec8800f10dc7f38061000e32e465d82a104963f8c02784a11f89013e0138fdb0c62001c63e8fbb096a15e47e8819f038a14249678f46800f009c7ed80071a8e378a003c0271fb6001c018cf7d04ce3e72003c031005e3e2403080271fb631f401c8f9d04e2001c7d68fd1086e4b9c297812b0a5a014c2b48b90809b099c00380391ef900c66a0802f804e3f6c12d8f9c804f009c7c48c59006218fc7f1802f1bc63d347e28039096e30dc4504031805e378c25b9300805f009c7c482591f39009e7ce80271efa00bc1328de2804f009c0178de319723e7408281031cf63b2401f806711cd009e05a802f1bc631f47dd861b1e3200c47ce804f1d92013401387b50e9201f4132848109163df47e284a31fa1009e7ce802f1bc6009c2828fde804f00bc6f1861b1e32191463e8fbb197218440138fd1096620a47f38455154e099426284811efa39ec7e2803f00de239a027c0b5005e378c63e8fbb0c363c640188cb900ce1d6497e8fe31f8a1204027807d0e8e45bc5538fe718e63f7c13286391efa39ec01f88e6816b00bc6f1861b1e3206b40d08fad24763d1a017c61b1e32191465c88b91efa202c73d86171d9212dc5ed8fdf1f3a0a3c63e8fbb098a00c405a874f0ef620a40178fe68c2f202c73d8c7d1f7632e445c8f7d0c2e191430d8f190eb23e747f184b717b63f7c26286831026469441484551fcd202e03084b719e1186e30d8de316923df49858aea8c3724ec299861b096e202c7e88531025524ee49d930b1efa2d246f184b70a5d2d261328f9c8a0b31f47dd86d10a0a4e9c7e88cc11fcd24ee49d8de315d7353c7d6493b927612dc298493b80c22ffc3229413082a4bcc1bb84b7006e087c030864528260c340118bff197222e47be861b1fa231f47dd92a701ca24ec692846508fa15a45a4822715d5353e1378f9c9a8f09cc7ce4c5998b23df263ecc7d1f3935068c48f88800f09c40034ced892e0d0a63ecced1efa31f41338fda9a4b46247e24ced99da378c25591a699db31f41398fda98fb3e7425481df234e378c1328f7c800f001c7d64c738da24e9a630c7591fc531661278f9c893700ec031849b011d30ce2e084bd0b353026004919889971a042654bd387321c4a5cac211041e167463e493b882a0ee4186830f18822e5249acf2b0342387a151c0290545200e1ec8802926300a461944558062115200fc485003d23f601492fa91cf00a496e44e7806e139a46dc58118e5234e2e38bd28c3712e460443198c36480a017c319005d0d3e1e1834e919f01a446948b980524b92454c4a123ad0d5e20a83569133187c5e748859a9a5062158c1e3056121a68d48cec90a70fd4630431f80520c7a101c3e90405206e64a8dfe864f00a4193460386fe402a1a7c3d118b10aee1ff8934856f13e42944081801e008446d93830822206c040401d919e0d3c00e885284470aec78082b720a100761f7942f0442087415388690182180c2fa868911b6087c1118413003a221436289011a8d22167c582b71d9521a649d8221043a0fbc15380a9285e19d4305889890a70d3c47a82e311b5213e057860a844719d409b9141043e323465f82b90d8a088a1a7c34f11ea233c10f8907010220341f78d2b0d8a32fa1a7c8cf043e088410e82fb069e21a41ef8401109e214c20c82d10d2a1c9c42687431a82108a1a7c221043a218c1a783dd11310d3e10e822110c60d3c42788851172100492388450f4a4efc49884230e0622a41bf8d2490c70fdc47e484f85fa087c10e884f10c60edc20a837f070e095c131942f103e239c3678ff890c7218c464484f843e088416882cf0d2a213a695c6030bea34aa6a5c3052a5134e64808d389a8f3b1415c8eb49a87170c7714867843e219c6a1903b04aa42126a1c24f04ce412a6a0c26304ae3dba040c411010134e675a8ec505723ada68ac3e3182d343627f9366996743dc9dc4cb18a2e476264dc41506f926ae36382d292fb37f412a8e34926f07140e8856683e30f742e181f092630fac1c38422922b108c3d19103277d18163768604844708841118cb119660f523c6c2790d3a1e3489948638f461dbc881886291d726ac73b897d1a1a399a0b9c30502e522d6a35842290ff0f74a07945a90c7527ca4987448d5f17342b3468b82ca150a302c12d22290d3e10f82210832350216dc68b081e218c35784110826005c010834f0736064c16d821f116a236c43f823b02ce3d421a7c6050d16103c2fe871110c61abc20883b70446087419c88eb12290d26498834f06923d4a1a7c34f193640b2498d05f19363d5a48ac21f043a236c11d8feb207240b41a5838b04d23d4443f81bf1bf123ae345841105b7236c16d88ce90c7218c34548e1843e0874803958d20c1218e20788ea8d5f1a2c357841311691abe34586af0822236a357c6af0d16103c475868b07f223840f188628d5f1a2c1fc87710416104430185fd043e1abc480490f8d46037c9e84863860a544c46742bb8d2a243415d82b91db91a2e48a83bf086a))) (q (q (ReplayFast.packedGroup 6 0x1d3c40c85bb18b224cc2748871127a31cc44d93e911c531f622e845b00124bba639c43b08821fa437891d090331d3c0b184dd1102206462c893309d2219240cc0fd087610f403b8dd91f6220647df474f97fe248c62d874f09ba10fc639886518fa4fec20c88af11b91d3e26e89050e9e1374639474f88022aa421f8c7d11ba4ff4068874e97ff248c62c8bff09d224ca63ec571125531ce482857711012ffe21f8441116e078c2dd87370ee21a7c4324b9181b22e42438c66710c921be3bd931c8fdb10ec21e807709251f3e2f784c08ca7173c21f9249115e21bc5ff887082c715bc0b187cf0ca6160445b88810b9e1004220843d125622d44768417042605942a187e70fda1d0c49488e3192a226c0f085c30ef522d61a288b498c31c4c01347cf8b1222dc2e791090e26009c495870711d9194e49e84dd0b2a058c200856f0b82248c21d8441116e194c440889b1a3a17244718ce927fe04b447685130f9e1c12615d2f70a25058e0f1856f0876110421f8163185631cc63e879d0f8e1f746308513025a20ac05484c898c3318443d4c7382c631cc2e185bb112531ce0b181e3080215bc220843f0f3a1dec5a487630f461f7442287250876110444d892303e2315c31994c70a2204b4468837f0696238c37683f3276a23b2615c1630ade067c615816303c61004220843f18e631f43ce87a31252238a641c5c1124d31ce0b18c7318fb16ec4914c7382c6248c21f844103c61e743ee85c90ade10ec66d41638ade163c2c08163110131ae0f18441087e17049f68aea82c7058c4954c618b1e248a40cc03b00c602320b1c81902c6440262dc4dd1209316649e843b087e19e42e083df275a340a62ac441087e4e146644c518016117a627c2eb21f53026604845c90cf10ec21f886698830c040b74c3f85d60f7c9de4c2b8ca6226a5ffc41919f2003c10944dd89c61374499400f8b920fdc3b5800f0851137626e84010ef1194e4918881087611042df81310ca6516a45ac7130e0e009a3bcd39b0fb21de239cc40107be1ce430288b489bb1374272886497b74e142784bd78ef61f9c2a14bcd8fba14425d9c765289524462e2843b0882144c098888091f31caca7248f3894a226a3bcc43d087e1a6426c44dd8ef2138c26e48ef8b1a178226ec43b087a10fc26e88f911de2ecc47944dd888210f421f84dd1162247448884a50d32223c26c81e10b8a4cba26ec43b087a10fc5df8c7509ba03442e180af09921f1c3e984da977f10ec21e843f117622cc5d9c5c10cf21a6426391fd09b1137625284dd0d32225226ec43b087a10fc2528c75113e225406885c10cf213748fe84c68ccf10ec21f93b90b86199a5c8c43d087e46341054b158d322c5247ac43d087e4eec34c827a917310f421f84da90b74c34264477983c610ec220843f127a138c272840d10b6170445c879d0b360f7c47a87a30f8e1de421294fb0991216e48880f910b52a9e0f18441087e15cc67d8aa68a8f110421e87070a8d2d260f18441087e166c3bc820895d70f7c4644aa78fce206247ac441087e23d249dc3010b8219e4662491b85d205ba45cc1e30876110421f85c10f3a1f1c26384c90cf202a44799347117123d6430885b0b8219e48224831811207522f3c3ff0bd2179c42287710f4a1c941048831119122e645c88e18b8a170444748b983c6110421f87f70e7e10f421f84d909b6036434c8860914319e466348678cf217aa429c8190fda1de44484819888210f40b4854290270fb48ee480b81b6036454847ff859e25ca3fad43f1c351eb613e83b9061a0aa489f803f00411ea63d490b90902434a3d4c48d090e42ba201c40304760b9415f477b887e110439b474f8d462c5235fc6bf10321d123a4c749070a0e245a3474993fa0e04508474788aa4ad405346c382721152352c03d2416056a0c6c5cf031a084a342c3db27b91a0e13c82df058518fe16f82790ffd18f629c85351eb518e614180a68c3700840ac815f017654d230bc3f70401184618293c48c0f3d6c7af85351eb9003e0078c828bfb003c66a45f5801e32122bcc00f19c514160078cb68973003c61f44a5801e332a251c00f179911560078bbe8007003c0014449801e31aa21bc00f29b50c0e0078852831b003c0c642ef801e316a077c00f01dd0b6e007868485af003c3524221801e315210fc00f18a108760078c4e8103003c620402d801e30aa011c00f0c0d0086011800f801e00b436a891a803b07ec0fe83b70b3a084a00bcbb304b20994766400f85ae0b6c1f7942f050e088410f800f002e087400e886711c250ec01081cb011634ac08880810d86243216bc2d7003a0bbc47a42d78bfa17d410f821d10ce50ec25b8660805b087410f91c680433c9410f821d28762384433903b200e17f42fa801700421984925847b09721294836907f20ea00b402d863d0f5a472493e8469246e3d642999091038a4952150c6d518950886110821d0fea0b6a14fc2d7053e411c1298e44853f09b412a8e02851f0364886424b89ea16042b340b59d96342473e407d98da010c296404fa4c255aa026c40127360bf43d44031843a008c1418c3d25da0922013cf9d000f009c7ed8c7d1f76001c2468de308fe3f1403184891fa211ec026402f8892084a003c02f000e378a017c0271a8e3f6a003c0271fb600c40038fdf005e) (ReplayFast.packedGroup 6 0x4d14214803d031b105c0c6809b105916fe16d87ac81bb1a7406f91212225014625e911301be1a8c79a402b80a203743b29111005507ce1ff82dd1fe2444a08ec0f71d9500ae0b183eb0b8a511c0f98d03023a00ac397407d8462367c03e430b84fa1054163940b0616203412082da8a8f17143b18833101e331a2a0c72b08ed144e2e1840d1a8630b48584511875e445a26ec3fd1235131e03b8da0892717441108216803b00749fe814502720eba220c5d109ea172c0f28211222e31fc11083c724f100760bf93fb27fa00741e083b701ce10a4a9f8454887f13f40c4813f255110f60bb818108a910ee5ca83af81ce038c010421d883203bc10741d3843a497a0b1c1630c5e10ec220874f087e07842df87390fba074c1d785710cce1c14289851102ca1c1c09681350dda18544558731114d0ebe3bd87e702c618bc26e88ad0c2a059433385470ae6239477f887683a71d3c317843f0b7e07843bd87710e721d8c1d7816309ba103461081d310ee341ca6388e52796237a0e9c43f081a1d3c31785bf03c21dec3b88c210e721f743df81ed02c610ec220843d0ae2124c33387050a2601cc0b2816d0e0604b409a877903a60e6c471443f8f021d3c1d781630c5e137437a843f11f6223c2b885c9094a15044588aa710f110fe3c0874f02c618bc26e843b08821e9c0f1843f0f8e1f2c3f287df098e172425292ad115a04b42b88512898f058c31784dd088210f444588870ae21a2c30a443f875e058c21d843f098e132434080a9268e2224a7388868f4f1e041d78163087610fc39c87c7098e132433a868101524d1c44483ef25aa539237ac163087610fc48e889f268e129405488bb0992078c39c87c6875f0ebc49587a71136058c395862f03c216fc62a87390ef623b44198845127a24cc37a8cd92266237444688d08f4f058c2e484a5255a04b43a7862f127a16f426e843b088210fc48288b70ae2078c61547818c5e16ec48b454182c618bc21d8441087a4ab41f8812d2682144c3ee87e50e7215040f1870711551de60b1862f10da21d409a88cd10e51d3e1d7892a8e0b110421e886e8c5f0ebc49581630c5e1c1449184dd17ea241445c88b710a62202317c62f11351c1631788f302c518be3828163116e23d40ab88650c5e245a382c70502c60ebc30a8eff02ca24ac47685470e7a211c664470582c61bd60f083af09ba241449588811196214c45b861502ca24f42e28666875f0ebc2c08923075e1bd438285c30b1215bc21d8441110204c428987dd03c21ce6220843f0f391c1637a81e1075e16242c0856f0876110421f890b10f216fc0988c2a8deb245c44d86f502c60ebc2c0856f0876110421f85c9268e4ab4054812d0e0a21742dd84c9125e144a382d39902c64d1c05484a5075e16040ab8441124622dc46885bb0cfa346237ac91718b6058c1d785890b0215bc21d843f0dea21ec3f687c10f921c1444993470152320c2644705887610fc05785c309911bd60b183af0b1215bc21d84410b761c143f08513025a4df444d89110de91c1662d8163075e16242b7843b087e1f143e687ed099202a4057934710d91bd62df83af0b1215bc21d84410a2604c4441462f8b861ce21d7c163075e12942e685f30e0a1cac48b88f5177d0ebe48b843b088210fc37a862f02ae24f433c84c70f8e0ebc3ce462f8876137448b874f0ef21cac37a862f1136219c49e462f90c224e431788948ef33f4c7de936f237a11747ee803b091e37923a7c91709ba10fc445890926c2219c46088ff02ae0fbc3958857270622bc46a47398876110421f81e1015e216a317c43b087e18ba382c72b12650ebe1d787788deb238444f85c31239058e0b188f68ccf110421e8bd68c0b44443b294470c0a4492125c5cd0495058e0b189168ca714e439245e997c616e22f3c5c50e71178e23891990bda002422f459b88be234a25cc06d232d09ee39a931b03f5058e3a7850118b209ec0b184010cce13a425c85c10b36194c42a459b888210f421f81e30e6e1f542cd885101b2136a2cdc3df087e11040f18781107a1c7420087370ee21e9c2f485e3184224a42f384cb90421bd20b1c27b0e9e058c9fc91810152132c49e44b989d212e443544cb8876166c26588a28b37170421d8441087e078c42d41639136058c45b85c3087e11040f0859b0eda1e043d384010c662d240f8837f2525199e459893910fa0e4c635465384f610045c888b689732e4445d427b8b9e1d3c62c87c304f62194333841d09ba110421f84b910e2232c9ff86530726226c49e88ed0e0a32542e087a30742324c3ce46538e9e316413d886510e2199c43686531105232e49588b98aea2202438c667113624f48c0924911a120669fe817f246213d43ebc5650c9a0d0a13dc43d087e2aa427488d909e21a8c13d47c382c6316426e87c31272170479888611552236435586a31aca21c23e1c5cf0e9e137427484b910ca058c21f88af11ba173c220843d083233e410980d102ca22e43ea87d70f861cf43f685431032170444193fb12592066650877a897310fc48488572492199c45788c1111623541fb841909711d3e26e890517fe1d3c49385c11032172444981e10cce217455488d710e3110421f8bda9033316448f8927087e13a442e8871249222bc44988cb11ae15e61fb876b017610a406185788e9f)) (q (ReplayFast.packedGroup 6 0x248e0d38db6923f09f41f7939122d5066e0cd8db71ba606c46ec491d8bda4b0248dc5b312091ede3db8fcf0a1e3ec2223c4471f7d245e0f4919c92234d74155490b818e36a2484c1af1e5d1c2620883ef23f21804384915522a648fc61d4709882209f4a4691f9002a1c22312c2ad0c4a0a9a482c5b129fa0f5247fc021036e029a47dc4fb29fa4acc01148e391c63f7247bc0d901b62a1a10ec27d07e64bac15492350dae031c115821c91eb1904a6f48f3916625ba476c051132121a622d862710d1239627a856300da48ba439c873157d238e23f8fc691c34c5415547d782fe17443eb922091bf2df40578a5c807f00fc8f648dd8ee21dbc3d1817488af115c25d48d9807647c246bc21f0a551d7646b88d908fe1d7246ccfc1091a375a46bcfaf1f66121c6ea48d583d25212468c03b008a07523a6c74d12be253c0978996919b0fdc21448cb8cde230605184c0917322e43a4c74916c122ee1748b3691731d24502838f168522de5a38b8b0de22e02459ca15132122c635189909147228c66748ad8b3e4bc2455c9990fd226c2453c9b113721bc44cc48a3a74a494a44fc5ed0c82118c25d489b860e0df244ac029283d224e61e80a6911f42747b081a91c49222e96c92f50a4d208e2ad8c390b711ea63d48822911316840534887a3124ccc8ad4883803613f49b346e18bfe13043704881817621c243ec3d916a121c60c18870836f02ec0db487b80c653da43cc4c10bfe17dc38844b5896a01d46f24877878650e461e48758b164c8a160c3ab058121ce55a86f1152921c60bc802090df308c3f4486d8b1600842fa93ee870b0a9c155861926b505ce1c2817290a701a4010481387c64f5a407c35d09960b5c1684705802a00240af422d806e08b2219c2411935109e06c8426843b239c16941b781860082077c69d22c1001e21989b30e0a10cc0db89b301de0fbc9668713043a104447c800705fe1b72384d15506211b767b58b72862f03dc763421d90a626ca0bac3df062e2322077c43313660bec5c2402f883209f41fb8855005e087407782ef289a445a017c175027200ba219cbaf13661b7438481ed08661044407872b29ca204a435c05f0339215e01d81dc901f1c240f689b310ae032c347880f173e4d8457d480f83da203c3f38e7690af1b7421984110e1207b40db83ef04fa4f6c94c888d0f86215c2c787e5018e523404d91ed043e55923f2c27d07de45ac153862508a24b6429647df818e47a23e1d34b296510ce3e18433157226cca2a8b3a88671b74395870903da06dc4d9841329ce312c21980cb101e21443498e968f871c244d987c30fbe1f923e1cbad0dba31d406889b317421f0c59d47e596721f9455b47df87d621aca0687de90d72a3c9de8aac9043452c9dd470994de1b740db93e917ea214441046dd93662e1438486dc8fdb1cb465f470988021fb236ecb85036e21ac4d9886d0dba21bc9f4870923022194428946c8e131b741ef8709084921be3988a3490db2e849248a6f0af22bf2435cb8528e61e8c88184f11675219e1db921c90cb16f42e08b9a90c31134264485d8b2613aa42bc6931f3621464288b5490ab0fdca984853967622f45d048518de22e9a410cbf5104120f63b28c3490431a4c7cd48138196203c7354811a8ba512a407c80f016202bc51e480f95e202b453247e78cf219ec578473b828a030cac941b7975e06dc512473187fe0f7c281c4250e621e8a185c077021106de1858503036d1c263d1876f0e12344c34f8aac8e131a7c53e45039366203c5d044cb8e3246da185c1b709961cec4d9850306160bec36e827d07be10943d1870902de29ba185c6dd136607941fb8ab9289e1e8c57589290fce0c2c5aa4709955a302c18e841516d1140e36e82fb0a051b761ff8ab88a070f7c21287a30f4a1dbc88885031a06351455645039a8a2ada265c73b036e26cc2bc8a6f08022e842e28d1103c24ee40578cfd097a1d8c3b4876d0c160e2488187d30f3a1f3441f867f0c764efc36e84c9224a1c2428184ca8fdb05bc5d045798b9215e239dc7ed036d058e0b1873a901f344c57e47ed93662cec6948c110f451f9e1c48b748e470fdc31741b7944a1c8c0db8b848fc34a340ca472f88220fbc13e9251253106de5d087e114de1cbc4d9944b0ec606dc3988ab8836f26cca2587690f9a02bc208872b0b9e18540b294e52706210c06583ed06fe1f9c0978e65036e05742b793708fcf347c56b472f974226cca2587630ede1f4c3f6872f0fcd1fb64d9944b0ec61f4c057872b03ce173c2098c750c2a53940658bf91aa6002c0508d4d10261c04732812f2a222c2a3f3d511151d133633c84cc8fcb3b3ca06877117662e7a3f0c9b314de2eb4a5f8ba08fbf2ce4a5f8b2c8fbb1a6425e9161162a1f541d4950c8f871a6c33c82ed08721af41d583a92235080e16f827904051c8e4d98723170a1f0c2a08ab901b2527c3ba8ba116761cfca8847cb8952149a3e1c7c3136603e45d647c583523d223e1d34701522adc55687ad8cf217045c687c70f9a440c41d881127351e9ea4f933d02111e0698d873510551dee2ef8fb08ef30fd43174723894a2e12350c5c5199918ee35087230c7613623a7d36117411ce63b187318ede1a7a397cecf16751c161788afc8deb4f7c122806b2041199e20c8cf9042605d4077462f8b92) (q (ReplayFast.packedGroup 6 0x20ec881881d273227749dd89d1155211044f447318b2e141c4e093991816277a2cbc507142e283c515859712a2344c4f0873113aa15e445e89f08e6328ac2f38a0e8b2f165c5bb8a2b07be10042e0939913c22b54340929d198a275416e8aa913e1165e515859712a2344c4f083f70c5e27542f3c2fb0e61165e51583df080217049cc89e115aa1a04419883f198a1d0c16e842313e20dfc55492e113a9141e2838a290b2e286c50989cb08020f746208955190a27942f3888913b1179e2008c4f13ea463c3d182fd0849165e2cb894d0bce28224a6c3df138225322cbc5971412270c45093611066277488189c513a22aa466c89e8938b440c8c7879113d1165e20083df138227142e2956913be27b42cb89d293db0f7c62789ed231e1e8c63b49e79066271e88194a88a27059412545078a26141c50b8a1b14120f7c4e3894da9e225324e3c3df0b2f2aa462789ec8a0f141c2cb89c7142625544e584011881271e2f389c18cf2170420089f68b2f283c4a889c7140610041c38cfc8a0f144c28385971426272c1ee88899552313c4fa45978a0e144c2e086790b2e270c5548401198a0bac4df4597914220fc3a188891402165c55489e691132284a2188328a0f144c5078a2b14062aa44f8850714461c1c17193e68a0f28ac4e38aa913e2283c0f085c1097a13c442287652222181439b81f127ee141c50f45138a2628622f3c94b297e270a289c5e70a26179c44489c1144d22262e088891406280433c840d13ed2706a148a06911350a450688891445179e4ea89d11376276433c840113f5144e2f38513140627045008a070cf210344fdc5c313ef0bf466245138a2628ac50989cb07ba346a289c5131112270c495d3bb22962282289c5c1141e271c1ef93610a26285494e89e1015227c49628abc8bcf10342f38a031382280450389f71a2e4eea2f3c5e71426272c4ff8d1d07ba0e049a645e78bce22244fc8821904253b2444c5c107be4a7444445e7941e271c4fd892b0702179a68ec69914551e5e2e088888a8b33240b5854486ab1e5c1aa4bfb850600825aec46716b92a660b5816915312b165628bfa9a230be45734395872a4b22684c3a9182d259e0b5816912cd33be2fb919285470d641514ce38506316a075c41901d5336e1e483bb067933561c989889997245c0af45458e0e1512663d0fd133d330687e8b0c997f51245b040eb81d652446774cbba20613c45924cb999922a8265bc6a31525151e3d185472905328634c92f89937089c179867b2005324e179951e8527089c1494c87929649245094c738cfa0bdc6394b898cfa2e22642c2f72361320e276879c98b3232c62c84c098e70f6c8d883ad10c531ae94c8b5107453176179822720052af6515951b141d29fe53f86811579316e20a91dc92c7255c05989628487090c1694c59850a0b4262ac0e501d20082623c44d27550c3e014830e986b2d6c2688ada968b0e44907477384fa2d143b94c2d87e2560c8f98454968b03045a84a7382ce10145a2480f84fa209483d86250052203a3dac67d14e5058e0b187b490c7315c059923c8ee70fc406088630ee6564a615c0511399308e1d18094984302c40578a40945f02c45174c118d0e357a5d9cbb309812b564f084d114552a0e33c867d150528e656a80af016228e256acad512b12ece33883d491ff30f447f4b3383d25452266c5c109992b3600b8b32958b2b1407e8acc954f2ecc9f1489587ee2a9a198c3311129302e1ed92a4916b14cc45a45158ae614521aac40706a912be25b84ae96ab03f45aa4b51a53209f4208907b07de2d423c6c2e10f190a5e1ed82968ddf0ffc64344c389861bba602c80d1a6d0d560b5835489470fcc25146bd87121af25a2c12f2af5222633c951a850309fc14084c0907b0fcc41e46bd87ba530a220c69d0881172e0988b44888319f435e443f8ba213d421f8ce501ce044c0e9443f8b96174422080bd18fd10ee2e8843f087602f405b83af0442084221dc5d1087e301421d8221075e2222602c3f502a207ea35ec2e10d792b166028b2305f22b12602c2ed05be2b925ffcb7d01622b9a5edcac501622c72444d1170786222463f4acd8602301417a8acc8af73c2c7c78f950af63e4a187c27d061d2dce2f885f904fa2dcc8c945bf826e16fc83d483da22220f25ebcbbf12dd124e9ef8492979300e401b8bc928352efe06f89909767317494283630ad12e7e1369006907b4dfc41e4493a8d251442494b9ba34e311c1544b9584e60964825490d84e60994813422384462432547ca8f0ad12e4606d80d915252b5e56b865c8c4318841a04b759c1e03fc747430f847e0c3c5b583d496e708dc36282a8807f09f41f7803e96ab04dc34685bf8cea33ca187c30f048216fa5a8c327054d2d2617f82e5167d2ce630c912c95af11ac3208568956f167c2ce8564955b104c63393ff074610ba332c5f10cc9124ea34940909252a9e8f981b6951f13ec3884a8789ea299451e808c94cb00ec01b8528947b017c0319362946b0ab43128688932f46249b48378929f3b1c7cd81031bc124f61b0852a925b489c063892c927315a427d8840807f45ac01f82a892675344156492fa0b241dc12f9030920b0f54482952f0acd24b6905819291f716cc47d492b943e28ac4fd9151138d24266df8e2512124272493d3070ac5) (ReplayFast.packedGroup 6 0x4d4a694c76f2206194e32994a082db0e040b6403380662aaa41ac16103d220d2629d1af18a534961098831860a0e046974721897a1c8210fd3fd01ce038c10f817f0b0a20c427a87d693970f644e5486f932221bc4dc498f8d461a644c74d1f8de23fa243eccc921f221f268ec2dd13970e044e54591829e164268dca032ada46440664d0b869e19ca680c14b010e0772673d27b247612ea35fc6990d7d338e20384cc95f72bec3f38afe8577442c15d44d389a6150a66cc3ff05f6140a519d37b0f4528be5178a3314f505b60b686ee998b01049d24c77a4c231dc3d9413b860e4f04643813a993f0194a47433b86761982643c1eb19c5321617882fb15cd1c5638a92ae9137105411f889a98f34984a098c778c9e15a2398d1d52a650f2e17f82f11601007e33c8b8c8033556c39883cb003e0062635d19524ed2e7e13782731f4d24365cf890d1bed2e7e8428b9f1c35315e01c9558972b38245ca95252109248e0d1892297f72feca464c35850a0b52121c6a70485022e030808a98574a0461582d296eb2dd408081031b312a3e547856498570b3c8aa91530c920d3a3c9c27d07e61e4a404c8091b8d302e4e6877092ab02144aa4b2f92f251ea15fc67b07d20afa58ac397030a1c341bc86510ad12b5e2fc94bc95ab13c4569c84522222af661a8b4e94571c4c0138a278e0e2d0a374c6e90621289605780ad15a5288e1f48ada943f3bacac54a1b903e3d3ca124a198e0e295a50bc8b516f1284e383899e941f2cec506c8b5162d276e4ed814b13b605fc04281d494170b744bd440988124e5a504d3cd26921b5a503c7650d4128161ff85c52ad1095612a8df5204a09847fb4a03801a00240ce4255940609541368e04940741241298e4894033f2c6ee81af1e2927fe7888f05035236da4fdc04508bd27e6036819481f7002c07d49f7817e34ea4fac2810b7127c60ed832f03a927b60c08177010127ae2f69153232527a603581da93b74ff418483ae87c319bc61d427987c209e44ed49e586a6465a4f1c30d027a4e824f0d4750c651e0e9088f4f02311646044859103b90f9e1f3867d016603bc3c193c893bf496c1be49dd8e521f6408347d78fae4ff24edc6a3165d27662e0886281d709f407549d789de4e1439449cb880254aa4e4c305070254a24dfc3dd00991bf656b866282fb1bf48dc40eb82fa03aa4aac07f004104ee09d814b0041251e2c2929692874dd43474941897a49bc8fe8d1e90c71a6438f48618e0e2812408c5ef0cc10eae2e183aa8fd716049b1478b8456008226dc68109b613423c2d43509a1136e685883a899b12f458a440387be13349b28d02875702cc5c642bf8d361c7a0dec5bb097a2182083c4bd0fd5037606e8941020e06f4101c72b26e906f650c84e905221cac0de89d7081a080c4e483eb057e4f5c4a342bf9022254a148c72b29cd080e4aa89cb13ea3b3c06b87710eea1d943c78c171a2a0eac4ff87610806281a0dec3ef0e564e649a384a5015253941e189d701ee254c25e869f01b21dd43d384e30e7e2e6ca8884db1d7612044f541079432250406e81070a82250c0de80cb0e5639f2083ca191286276c4f18203037a254c4e489f318ae1d8c3c583e70b86102c13c82df10c60a4434089d918ea03440838253057d080e10289bf12a627cc76787710eca1e1462b82031395276e4a184a5137e27cc3418952937f30ac4ed49438d62055a4a0c0dd137e250c50889411431275617d816e93a7171c295494189d228b420089d312a6275c2bc82fb1281274e2f389529287250c50c49cd87d6327a4a1c9cd1285274611d8da49287250c4f949cf870e28124e6c4e901b926fe06e8a19137e28424e2c3bb0506462a4e1ced32b1526fe4f184e9145a344c4a947dd8fba11c24dec64505a526ee1fa8ce9027e1154100494da3f25294769891e852302cc1488c5692970f6cab745078b82141a4a2c5c30cfa02cc62b936b1719250e45e8952928328444e4816f12a524867c98f9509123e3a444ca25116a28123eecc7906a51eae785850b1f251cc6aad83cb1a0111064e18a0b026a27e21a9c64923120b4a151c7ab142107c689c81f081bb28642208a29145a0374347835305464d1c310c0a90f590a8e33c82a286a70d4c252867913c61344419910313ae3e5c3a286b7269e3f521a9c67906a626f4305c2f31f2d0d4e45093611066440c1a984f113b50d4e55493bb13990a8e0658e77037b06f405880af137906f64a080b31289037650c8a29037a28b433c80dd12a60d4c4f941bd945a06f4151860b0af2275a305c9bb18ea03443ee42a3945a03740de92990b7e09f4208867907de52fc3058943015218548b58c6b05460a9a0dec0dd0b7e09f42088a2d07de0c7441994ed0c424df499489fd17de0c8206eca1902ae4e64516873101ba22244df89bb08161a6c63a80d103792226450883322061f4c27889cf124231d206eca2d0e624e6449580dd137d1cc69cc8aa913ae1886a6589c88b2f24441e486208a0f0b741fe8ce68883141c2cb84410e62284c9cc894a8e63284c50d873113b222244a5cc0b13c922264aa8579117a27d2398c0f912a911062cb850708821cc4504894b0cf222244e8894d0af20d4c4f44951836e1daa4a6cc8713b9222607c894a8e6311044a685968883165c283873114124e644ee84d11066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6e0178b4685870e7c0ed42bb8b9e199a14acb8b15ce2df445b8720839f10349a9876f0f46107a0bdcbb1173234bc582416d84fa2712017c02f094a2fd49be812d039e0aec0b6922d1542184455a416d805e2fd406b81cf094a0aec9be812d0d2604e40a29347015215042e4840d058635640b6817b17522dc44d882f90cf61e1a0bdc22707ca14cc38986f10b7a1fa4815817b1076284c5bb878905e219ec14a42c387ca035c208827d25320dfc60d8d4b0d2a2ddc4cf8b6d05fe10e215dcabf07062de20e7d3e1005d05b65808af90fd24f1c419402f81ae073c15d816d05b60b0c210802f0b9e10641098831062510862998cb9154221144e5911105ea1fa4540918115690b0e4cf82c312dd0b6e55f8b790587173c20c8d2482db0f64341816d16f20b0c5b891810e3a2b7a161c6f10b7a0bec70042bb839e035c5b082bb154a00bc5738b7d0f0a2e2a15dcb611992212c3bb82c31349073e06b81cf1dfe0b6c15d84cf12de10843f48ab523022a042688ab0884310041ec8833107e440c3a187270d2a0a5c54082f5071a1082267c2bb0bce133a38eca331911133e0f182bb0b921c740a4858f23024fe44bf80a9135a13442e08681097a20cc41d879d0f9a13b46a784ce8e3b0aec0f189b1115613bc2de88330f3a12f44d642bb9dfe035c55f89b9062e0aec5824317882a35a401642db81ae073c5c589a5062e460416d43179dfe2a942068b8b17021fa441991030e4e1a5414b82db95ce49245be429783ca0fdc3b580bb05b5073e14b81cf0e5a1f5418b871d07ca1a0c0b6886f81f22dda3eac1cf0e5a0a5c5b089a51992211442591110eee1fa45c08c4b05862a920e7c29717162de44dc81cf17611c76550896f039e2aea341c9c9133d0ece18082f516010c4e56f924916d90b0e06c8d7c852f035c77f82c3052e1cb4349831307662aec55a89e70fd10ece1d98d1f17510ece68f80f913610c4e06b82c3052e0f9477f8b87134a2a945c08d1915ce19ec26f42c3882a3bfc2e481490b1e07fc9fc872d077617842d38529243e189c37c915529490a5e5d882970e5a54244dc4297970e269477f827981f22a92058c2f50d0202c414b84d0839f0c044e540d781ae4fa458680d7039e4fa445e8b4e839f4fa406b899882f750d438e40d782f6035c77f8a0c82f70b0c13c817b01ae3bfc0e781490d060ba450542c384f2035c1618eff076509e629980d71dfe12940bd83130e26227c3ea81cf02921a4c45b8b5f15c6362413c47d581ae12943ea82c290cf4a8c109885d876e3b523eac7e9197620ca0e7c5c90b9e20ac433842882f7035c16185c9094a3bfc2e7831307ee00b48c088550852004c0bd8d5500ce01a40e783b313620ba4341c9cb16e10ece1d982e910dd0ece43791cb117a2db20e7c5330e261a4c45b889f20a63db486d853721c2164c0e78b5d068e428a161cb4113720ecc1618b050d062e92161c2e923022e941618baa8767035c77f85330e2612946ba42c389de16eca8882c3097a1f541d98736862f21742fd41f385d626d206bc0d703e62a4c18b8ab52302447c540431781ae35bc18b84010fd220cc8818cb70e4d07ce4b780d7862e10046b781f3121e46049fc80a901ae2b3c6898b3081af035c174933e921f2f4459b87e926f620ca0f9c317132218fc8c081f312fd18fe43789b0862f0c5c5fa863f156a35bc18b8bf50c7e26744b7463f862e0fc44b4872b26822fd431f8b37121e2dc231fcd6f062e2fd44b483f10e564d0431f899d86261a4c07b86f117223b1a31fc5330e260c4c3498a130c7e2634487899c8c7f03dc3788bbf1e050c5e5528d6f062e269431f8b249af30b7c570463f96fa18fc5734317a30226941898693116e2c9406b83169aeb227c013496992d235d46b78b3f268e02a43d68b309aeb2c944b4c969157635bc1f2953b156125a66ba89691ade2fd4a068ba90b7a1b6c5d149699ade35e456289689af32e1c8c08d19170135de33d867915c134662de84ef0ed602a45be86791a3135d64c88d6f07ca26d4a9d89ac9adf2d044dc88bd17492a3606c8acc92d303dc3558a8d1dce23dc4b486ab130e263c9ec43838706352a546c6a3151935b61db82129ad71a6453848b5916a2a82187c27d082a132c16b82db84fa1054265915b04820c3c16d82a89ad308fca054a8d8d322c8a3c5c3f3072e321c09d830725924f043c5496d951a25b26aec0d91ab9359e091815e929b09f44a64d61a4821a825ebcb9117ad357e50c8a6e9abb037c4c94a8d81b62a326adc05f0329107e1ec838d05f6107a6acd21126a207f26abc3b92ae1172e2208a590b95083e8cc934300d2083a6aac2ef04212966097813314b1354e94f91991aa301a408c47c7897a4fd43e38c4695231a8c34c8a909a9f112c2944d4da2a22ea26a3c39f03b9350e4508ab089470e5c2514d41a3120062659d415023104ee1cb813a8c2316f4308489f8a6632fa2c2c5d10b091d1e00987468f270c0465946e9817e1e4a094c1290dd1220e0f488829033193444f45858b0a20623a3c01b0e8d2fbe1df8bee9a5334a45d64d3b822a505269bc67d18b934be11386571eed11162229541051a3a12222d01f088a41e2695d3511e9e077265cccb915712e263408b8892770ff449d4c838de22e924f1c3b729c505de0bb89e2939b320c4e642bb8576) (ReplayFast.packedGroup 6 0x87c55486b10d561c9c2dd84bd01ba15cc34c94a9108a1cdc6b285df1b091cee5548b24843f1c9c554821f1dfe2c5a10fcaa90d621aac203821f0e761d3c63a421f897a1a64203821f0b7652a4266884501a244449fe87970f0a32bc4eb478595522cf239dc699080e2aa439d8b2127fa1d3e06884cc8e7727742728b1a843f2aa4272873b166e17f477f8aa90d62087c38986ab23322cec58b8407020d1cee2728aa9165107ee0fd945a8e4f2aa45984721a95221148888797109a1d0c1ef8c4f27fe2aa458786bd01ba162410f89db1656348c584471d8b8e23ba0ddc40d03760822367d41313d21eca357ca39015a291207fcddd1cee03fc76146858cf619e456341ad977a37040d68f0483631a1440481b3036236d2342cdc31eba06bc7834683947619ec5354667950629ec33d8ab28ca729fc557457f947e1ed4533416b82d205ac54f40678afe019a31fcc4317820684631406783d6079c079806700ba2f0464782591915096e40b825b00122daa308c72b2705181604c8b6b079e0ef409b8675055233722bfc0e90226026212dc817190230a45ef8bc704b62f2a19cc3cd00520ce22a3cfa91bba06b478a4543877250aa258c07f04911186258803b08c114f60d8857e8a4317349b94513891245a429045039f9214dc7e040f19ba203f47bf8a8504a63dc4a678c8101e2521a21ec4a5076905de9fc814902ee163c05b843d12aa075226fc40d0c0a21143b8872504121c0c28944d588161332267ca432a22294a236c59303b510862ef84ba883f4df4396409b9bca1f147e940358136044401a430f8cea1a1c09b830e883709f4a83913e87b3031c67843b58b9244a4058434f85ae0d3c16a43b38b9e20b4672850487031c6438d802285c70b9c17189a2862f0edc96a431389de15c4233854285ef1724674429594061172143cc550231082e33e8f9681d703ac1058a6f0e9e2eba105c0eb04163bfc554828706260f6c17b83171a3a0a545a0431796da2de49bb8b7085ef3bfc5ad8b430f0a2d3a143c3db14a2295c68e8a4a841703ac1ed8287041613a43968317157e2aec2e282f70cf610041c693b0862f0c5c2c7838117562ec4a639139104d0e065028d4c862f3f4c18b8bb118e62e9218bc3ff140a34a42a3420b83c22a545ad83ff0b8a151c3b791030416528439287450a7a13543ce428781d60a1c53a84e914e21cb417b867b0d1e4222189d3eb18950a76095893f004d03ae07586b10e5a0a7215acc3f169d0a7617e8f9e81d703ac2748b5681d703ac14bc4e9160103ae27480ea852b07841ec840107020c1438389cb199253144228847166e0ed43cc82b481d710043968bb114e22eb42e280eb1576454468b8ba90b1e4dcc2e38fd30b4e302c32940eb9dfe03ac3898b77167e1aac7b590ee83f7271c3b141078d324e6c233884921ae1cfc383810716d905e606b8179000d02c601680d7000e17240588179a7fa21749fd40b18b92035c003858901620a740bc84f503f505e606b80070b1217342e485e106261b4c36a829d005a1a4c3c0829707660a5490c838305ea2b6c5768af9160a1bc40bc42978d2626e445389a912fe26c44d6844d0d0242f20bccfb91fb212247e740b181ae001c2c485cd0b9217840168179053a0a5c18986d50d9a3b5407b83b707760b448c480b1030a43cc0ed40b18f020064058417981ae001c2c485cd0b92178460180d7000e16242e685c90bc200b414e829717c61e0418986cd062e0a541d99487294605e405880191242462417482f505a62b3a0bcd48702f207940c281d503b635640a281f7004202741ae8a8c862f0c5c4d48d4105a502c688e8b7b13522bb45c780b117310a7606b80070b1217342e4829c87672afc558924915010e0e1ff8502852b2ffc14a435ba73621343a1868486470ecc6888b86852f494c9fc8cc5199d07ee53288a280e3416482d90550912416482d90551e3e14842859168805b090c39d80d7000e319c1fb81e5005a09f420893e126ea247c05d887100e2253414b8b730d8a210440682a903f60c8c1ea42978822246c8aa88410d5d01c606b8589000d00b6121873b01ae001c63385890b9a172401685e10e5613ac06b800703060054009887508da020c43680f700e105e609c817903a909ee367893283f721541fb842903f622044564071a50a01c2121c3f701ae001c0f285890b9a172401681ff10aa10a40c1812d04f609f4121806900ba549c2b4856506fe16c41ad8a8f0bda190440c94530032106a121c27b01ae001c2e685c90b12178401681830e5a1b34121829705a601bc547429d8bc2138c396427b87ee1724214812d01ae001c2e685890bc207fc016831309c61b5413d8383053a01a402e952700320dfc20dcb6516962e643088b92853b035c003802d07ee07fc2e484290b9a16242f0831309c61b5413d838317c61b4c3498183002a1dac0f293fd0836241414e82810c5a16e427d88fb08de15a4a3280710396207a1c1c1830b123bfc07b83170706072c5538b9117750e0e07b81db00c22e447608eb504be3ae218bc63f13310c4e2e480d7000e0b6e2e685890e5a178206bd3e901ae0b6c2a084a5005e0c4c4cc8a9515b22d6c56d83e909be2d5a16dc02f06260b6c18b8a951dfe289c56993be862f26645ad871d15b50c4e06b802f0af22a5429983171455)) (q (ReplayFast.packedGroup 6 0x2e7218dd4ed19362bd214cca951502199c62e422787ae2d5c5d18b010d021344113883910761e543c4831b07620a621ebc3e514450d4656c89d9169d0a4e1a88aa921fa055c1498a51146e2084534429389ca2f8c39582070cc6175c2ee85df085a2aa41cc90fd03ca4d1c20f80b7017a044c08b8357050a13042dc812305d611540af87dd27aa0a4c29282d302ca006434a92f915550d4687e847726ea29042748351279a055c33d860a86a329c41a88a50875b2b5c4144293840e0e6487e93d501d21a72103c41526521af404a91e307720eec1bb89252702059406882070e5629c43908a36840f025414982070e562ec2103c2930d7a478c1dd938101a210541dc837702ca249404a92990e562c0455d82070ee244442688ba285271c9c35e91e307764e04068841507720ddc0b2892507ae4a6439b8721150219ec89988331076440c3c4939b075a0a4a39bc721157d1c9e87e86bd23c60eec4928a9521fa02543958b570d7a478c1dd938101a210541dc837702ca1c869e793ba8d7b1af404a422796ae089c58046bda1fa10548f183b906ea0b341f787830d7a1cac39092bb0d891c8634a91e307720fbc20a872b15520ddc0b2872125f2194a390c11b160a19f45d246c58d8a1c84801827120451c86135826321011b1682e909f04ce4032361c41527391af6362868e8d3b10544ef459b8d36166a2e5c5cb14b2293234dc8d3008a4452345c0b312f518f66d492de8c6f2bd45d28cff14d1003e2e4800f231518d694485e08c6318c431a86372081165e1c989a48847160446d836b26c50f6e1ed8bf10845144e285851283b31cd422e803b03b108ae1f989f70456165c153429385e60a4a015c69b0f224be43ed802b108917ae2f5903f04a640522f5c26d04c23fba2ddcfcd1bbe06a47a24599874e2d145de42758b3237b413a90148b3309ac1348e348abb18f484c45438a6a14dc7b441a19e8606846ee45158ffa18fa0d0c1a11e2913561c9838b16c113362a7954e897f06cc79f449393fe124c0d081af1e7d124e6ec81a51b81112633c938d11410ac65518ba3097a296c2e18b8305622c8a221c3af2545102606f8f35081110fe1cb8af288370f3c4fa427f84fe02e405384bf14690e1608b8115227e106c1c2440b80fe021408b8115112625521f3d3f517990e3e2f691aa832713d40c992272306220c29485ef08bd0e2625e85ea870b0b4c48e941286b717140f087a3139a1e9218fc40112290bae27a84fd02bd0b0e25084748477435435c90cc809b1ac411d817305d6013434d8aa90d56198c84142c18582561470842c18886122c2429062847b545c11e906f091e41c211ec485090e41da11dc08104763bfc040817315521ac434e86ab009a1c4c65f866321c908ee2c4823a843f087c0408b7a84774ffc9fe817f13b61f5c07184fd12aa0b0a10fc17305d62aa435886ab164e3e620c4c5fd0b9e17243618145075e31fa026c65701022dec3588aa9164e3bfc0b983fd05d62d94278838704762124026878f0581041e3258c2281cf157443c85b881031394358810718ea038c224861503124ffc07381731552087c1f7808117c610fc11e891d1292461418f83850a862ab462b877e863f104c1f7842f03ce0c7c556423d87de27dc5564225a352238210fc107155231d4071844927fe104c0b9823d0926087c98a91bd00761dfa10fc22507da1ac40838c7501c6039c06884a50c2a05cc2e781e7022a4af42ee85df043e198c5f18823003108963588663020e08f45548c7501c611249ff80e702e6089422d9315007617b48c280d111860e2211ec6b10d1e041c63a80d102e610fc1c4811317c90896358868f020e319c06e8aa90d5631d4071844901a212940b9815d043e0d6c08981150bbe0124a1182250aee08f21adcaa90d621aac63a80e3020e1124252861506b605ca1c4c4d515e90d6e08981150092089411e8577284615543d4423d94da2eac3be8af8843f29845c783e715d9041e2728c7501a212940b9810729ce102c26a8ba514d21e3457a41078826083c2528173020e2ebc53783eb2a762e82083caa90d621aac63a80d1082605cc10f8eff047a102c083835a843f2aa435886ab18ea03440b9869d043e102c1adc4cd171d087e23385df01ba15d4863417395521ac410f817308260d6c272838917c61aac21f820f13e62cec5948575071d10fe27285c718ea038c07385cf03ce4ffc27a85b9098230e42ff85f70e22236a1c7c4670d32177c863438982e62aa435894e70d1e2d0434286b10d561a64875435b955205cc63a80d1043e03741ad81fb16764ffc58b435b99c62cc20fdc1fb09de15cc2a2817315522d0458b8515198105ce39d8173043e03742728aa92952212439f88470e7a1a6459d8b290aea119c67a84d901a2166434592a283f72aa459b417395522c9410f817301ba2aa49ff81fb162210fc52b8721163107ee5548389080207ec1c78a4706b64e64564438f955210fc52541fb8d7a510c3d14173843e2aa44f981730e762aa42dd872727fe10040fd838910fe292a0fdc1fb148505ce39d85bb0e4e4ffc5549399087605cc1c4838f160d05ce200817306b62b0a0b9c73702e60d6c560473786b62b42393c21f155227bc200872714924e64565835b07120e3c589877916151c9e554821f03f627ba2ddc4ef0e76) (ReplayFast.packedGroup 6 0x1cfc39e80ef06260df42718b4a803b2d6c5a985bd07c229442e480b1193a007427285fd15b621445a78b4b0f0246643408467089a34c43e343e1969e0f845ab88b7187e2d6a1f0c8b7169e13741c1c4e9114d04c60f68b53116e05744fe887f11720e0c09843ab83c216f49dc8cfd097a1d8c45c93f527f621421c1cb5b16a622dc1ef8383155221cc1ff918f0ec61e8c3df944717e61094138826f0a1a143c24a84e516950e0e45b8b0d07fa2d4c1d5838310e50eae77f89fd168a21fa1c1ca1516190b7645b8b5b07be0b7477f887307562c34174838287632d6c1ef8b5706020e0a1d5c27d082a0ffc1ef831d0f460bec21242dd916e2d4c4fe945b0eca1e9466a4131961a2d6c45b8adb0262294441580a909b62d3a098cb0d116e2b6c16e8b5b026221cc50284e906f904c65a98eff13fa04c4785438596a622dca2d876d107e2d6c5ab88a1169d0df65ab8bb10de22ea21b5c58903a90d4e18b82ce864b02941ea42299ac2444a094c3c92401049620b8d0f0426061c43b4111897a1322083c2832802029c167915322aa0f82074c35308e90396272827d02f610445f1822927b60394088941481cb041c5f1822927b610440bd827d0e5627ac94c83ef02562aa4192806701d2221c1ea812901ca0df40ea812506d61b640ce437d922e114462682a681cb039413e85d50bb616e44658cef09810c969cc827d291a5244a8085df03a908a6208817b04fa041c39589eb25324e6409583a3225e1ba45a8815b18aa306ca0a949101ba49a431f8c048257041c2ef822908f604ac94c827d07de171c083872b064a13d45cd85290a4e0cbc3e14325820e04ac13e872b08220a1c114847b025609f41f781070e5605ec331838517360062088c0850222247a114c4e504510a665e7890684531044083872b025609f411483ef27b605ec4f582990e26163c2e38be30cc6009c152874b07aa1c24a6c86e301ca03a446b429989ca1f0c2cd422982564a6413e83ef0b8e041c395841102f613945f182290b0213d40ab8b9b0a52149c197832522ae244a143cc6b185508a6554819704fa171c5f188891536318c1ea85df070a2e6c2498321064a53642934193943a2182095c19305060a141e883cf0776171c0838aa902f6177c2eb84c10b7213e427a812b03fe25541148a03029a0752114c0cd050d04ae27285c703260f3c08385d707a20a1414184c10b7213d43ee817b0e261044395868f0bbe0eec2178aa901ba065c33183a32a920a6408b837d2aa2146c11488eb088e04ac57e437d8cc614bc8e3429987a20f3c249852506f9064e2e3810708222aa40bd829909ca177c2eb8be30756037469d8493032e524407481928757041c2728be30bae177c554817b08224f6c69d81d503ba5244216806701d20f54149812508460672152cf6b16ed0a662088299054a03a4a2b8118854b0a6420881070e561a3c0bd82a501a227ac8cf831b91d60c6c580437d803208a218dcaf519c62b7a114ca9b04510a960bd841129190a66208817b007a0a6461680cd01ca523214cc41101d255b41678c9507e24ca40ff93d4820f05ec20887b126ea10d41dd810705320a9409e814d18aa5234ab68cb2854b4dd42088095086a041c14c84e90d1e1394331864b26a2072c1dd87b10e6a540460082930f520c6a14cc095082210d408383bb0c964dd40bd82992922071407484e509d20a4c08986630d1e0a943d4841113d608cc18dc8eb15d90a962748aa9054a4dbc50189eb08bd0a662088435020e0eec0bd84e509d234ec33181d50b12163c3ee82990f520a964f5845a853313942748663082205ec21a83bb1a76055c3259375150a4ecc5a58c9315d90a4e8ca919684533ce479b82671e81041e208817b020d089e0ae851926e1081e2f8959a82f7081c149817b0e06055c113822914ea0f9439288452222340c5344229844e055c208817b0e0608a439288450f920a6494c836528150a665828ba50cfa0eaa114c22702ae05ec3818229108a1c92114c2930eca44443509133114203744468af4844f055c1038aa902f61c0c51b82291552350c55f4207a68e02a49be812d08224ca41bf87730a8243f410382271761081e3b985410d1e0fc487e953905262aa40bd8703040e0a645ac831a85272aa40bd870321fa0a4c5288a950ee62d6455e4293955243f454a817b0e0643f4208829306ca0a9439288452222295406882cf077618445ab913316b50a9687e82a504fa2b6a152c17b05260d9420882cf01a21c0c52a4293955205ec38190fd2532210c5ab829315b62d5c3818725106e2d6a149ca9714ee44cc114c833220645220bdc15709ca05ea103cb5b0d620fc43b99539174a1a3c69b8b0482f71ac41498411040e0e6487e866316b62e6432b822907e21dcca9c817a84532e64516807b14ea04bc7898ddb006e14bc298822906f90a4e149869902ad0a4e87e820707620a4c152841f09d21a3c9a587e4883f0a4c27485df12850a96149841109d2044c347891d0aa61aa48fc429389ca43f4103839905260ec406e8aa902ae0a942748663083e330c8d393511e9e01f4119823111a6177c8a98a890fea395413990e6883f17141f58299081a1c7c26f83512af21f9a152c80d22d60fbc13e82a902261b0c1528356876343f41498aa902ae0ec48a88a9512562d3a1d8cab51256))) (q (q (ReplayFast.packedGroup 6 0xfbc20883d489ab3d8c861853921a1134e5d985b889a3173431a407780ee00aa264ccf50055131e333865289871abc6108ac6871b194403785cd22ed0e261c4838c892b0bd4ab0446785f6119a23bc2f105f62b82233c2ff05ca2c8a22ac05f283a20bc0ca41ad98aa0b4a0d2c1dd033603720d1c1a5034606b2093d54d08a9048e091812706150066015866300311156015865b08e20062185c1d50615113663884c10146046213fc7ab1f1d06c634c9388834b06c449a81a5035236e2008c0110055068e0d181ab034e36ea048c03900c64a7c22683f3011e024418484e904fe0082226c4750bda5332224c11b1609111e01588e31f7910969409277059d107e233802a861f09f4343830f01da22920c7c419232a0a4c3ee8343031d0ff60cf85ca851b284c4d9428b8c560a34741828b1d4d0a36144828d202d0f8626a89cf14210f6e01587a9234e243203dc07b00550f5e03692b087631d7401543ab803200aa1cac44d00550d360518852869745b405842998b0217344208298863b199495742b5815e537210fd4ef29fd003e75b800f1e7105ee643950e82eb3e7c35c8fdc815b18bc1ce8dd280572e640568aed02f62aac0158b7b171e10041ca83da815b05ec5558a1516522e640158b7b015a26a40bd8aab2732298410f827d229e0edc1f9831d02e9087e42287710f4a1d14392949f294218cc34a80d1069645ec20a8b6482f702b44d4802b16f610045548b29171e2e641ef850715da4e6453086a309e24d344228d1706fe20f45a541758f4605d45a540ad815a29840158b7b080227545c740ad80562dec0568aab171e22f459485791732344c57640ad80560ad45bd402b805605ec5cb80ad14c212942a08aab16521a7c3ba873f2a222e3a056c17b172e02b45768291155610345cc83eb00564f5c5c740ad9732171401580ad171e1a045c687d10eda30620bdcb99005605ec55584a514c252fc5c7417b81f200ae4d48157043e2aac5cc802b16521044072812b02f62bb45c98b6507d219ec2de834d28fd00ae5cc89a902ae087c55589030f2200ac4228a6122224e6457684d1171d0e561bf84d10a0e252c4198b6525c22ca21c6c95b1842293a1c4ca2519ed0c4e23885f90bee0c4a1c2d0651dae11145fb9078870728bc4b1896a86a3308453180ad15dd0c4e8cc8013002a3432185c49301b90b765de892303590afe2d485e0856b179c5cc429991b623948984243a7324fa41214203898219bc61a41fb88be26dc22e41cf87de534c9218619053106f62e2844882e74c945424133a7220c5a098c3ed072900ae2e282bf005503be0cf8eb91d7e3aec76081cb0a263ac2017c11d10e6007425280ef033e0574098802f14d904c625280fd026605ca08ec01d037a03bc08e86f1026229d41f18739273d04c63958205268e11dc5c880a90d3e1dd43ab830b09c62e6208ec1bd01de067c102802f026229b2077c0ef023a2882077c01d0de203bc51641bd803a073c45b4131944203f4395937d268e11dc07b8b9109c61c145ec84c7172500be5d5802f10a204c451080fd003a07b42e2812f199a05743b1876f181a22dc0b9869f10e505ce14880cb18a63992017cb9d1756007401780dd02e61bec0de88b7100621f4689887316e21c8c57c41bd9756170439584a508ee21cc36d8b3682e703742e080fd003a07b460680af025e33340ae88b70ec61dbc44888730522032c732402f81fa007408e802f116e29b4200838d19f904c607e811d016229b445b813110e6179459b84dd173904c608e88b701fa02c45368bab003a23749a9411d803a2eac395813110e6047442885cd0b1217cc5ce8a6d081a204a08ec0fd005e0474536413189c62e4c633829118ea2e9c57c80d112822e7208ec11d0ee21d9468a8b9c823b341c44e8b7081df0e0c395801d0de203f408e80ef14e904762e4802f23ee2eba077c4e3003a1bc45cc94c70ed21f3464180af0379007600e80ef09d2047200ec01d13322d3c09888bd161904c65ad88b702e600744cc8b4f1a262b6c2008b53083215e452882dd0755007645b8173080200745548b0d026229449cc8ad482e705cc27480ee82e721cc5ad88b707be33644cc411d93322d6c0b9899916b603bc0fd887301b21cac101811c83f70a440b9cb4f24922b6a077cb5702e607ec4cc80ef01f221ca0fdc17301de21cc5ab8b5b03f64e641eb835083f72d5c5a98b5b14a213945a78b4b0cf211341c4417396ae2d6c5a985bd116e05cc43983b1114e2d3c33c879710761f342728c47169505ce5a7801d03f6172445b8b5716b605cc56d8c9d0af2266449d8b0c82e722dc5ab8b5b1a26229c61f817283f727f41c28a5081df00744fe8b57094a29445ad83eb16a64e7c3b1910301de21449ff94bb168503be00e80ef16b62d5c00e89fd062622dc1f088a7056a07ea1f0c3df29e22d5a189c9fd16a61294528815d1e3503be5ad8b5713fa2d4c2b984ef0a8a2d0c396840f01de21cc2528615010229440b2899907d633fcac78adb06fe451a077cb5b16ae27f45a9857302d2078c27793bb0e4221144238cfb0e7a134a00ecb5316b6007455485e51332214421e84ef14a22d3c1f581e10b7a02bc25e8c33261e216c3b684c2803b2c345a7801d094a29440f0861502ca2d6c633885118ea03445a984ef16b616f425e87f70ff2) (ReplayFast.packedGroup 6 0xace7c8848508fa383430e82b30da24e1a159cf91090a11f470693110556121423e8e0d0cc60acc70b93111b2a187436a84e908be314c005800909ae17ec0798da682e305c423d437ba47606921b0c03b08be17b423a431589ca0132182c193004d0b9e30382e7212a14fc84d42e78a6e1572160cdd31f4a06a479d427f8d263c5a062ca89018a1f8213bc5c901ae47dc0034235833e024c03b8d9283f726b44bf86811371078e4dc89ad12c226c49bb897e803b0c5400e40ef8de64d7c9094053862e45ea019c0ef00a6022401981c503a2001c5e985ca81df00cc02984e30106021c1cd81c50732074463b81cb0cca1bf407741cb894215a209ac71d0956169c5b140538066014c33181fb046a13741cd81cb03a2071416081350d2600747ec413583a207141cd81cb05821a4c9be8615073204d41f28277146e29b452b86fb03c610343f4830521d209fc419842b085a1e6c48d4135826a29d2160c5c7222a13d41b0824a826b2eac09a8f1284ef0e6c1cc81c503a2072c160869304ee2dc409a86f11e6509de1f181e107360e64203830504fe167c8fb842b085a246c13b879f109a52ea13fc1d1038a17342488564846b00cc0fd85cd00a6198c1cd81cb26fa0e640e281d106fe2d5c5388b7717620c1411a936926c653145d44235a6fa29c41cd8b570b9a0e6491785690d260df45d49261026a34f20fdc03300a6198c0e2839903a207ec5e9827f253e110411a802684ff13740ab42358cc61b747ca82e705e62cec0728afc83f713ac029c033039607141cc81d10e5613a431781fb0bc2169c2d0929f00a507ee01981d1038a1cac317929f039613a41cc859f0b42014e029800680ff0f0ca6b831680a714e438a829c8067072c1bd805303f60dec029803b0066023c03181c503a2001c2bd829c806713a40194053806613a40e581d100660dec02985c716c6169c27a85e1253e1b5429c405386f608d4019807f0afa07140e881cb033e014c1cb85710a1a14cc8fb827f07b21b5436992eb0a0d15c60e581d100fe08d4029839706f60714315850d800e4a7c281c71305390dee271803280a71a4c0298ab4846b00cc0e292a30ae215d410dc4e3252100ce0e2823500664a8c2b88575252100ce11a8be700fe07140e881cb00663c4c7e4821b05822ae428185fd06f6009a10dc033156a14342858fd904363eca2edc8ad23ed014e02987b684ff03dc4b28eb704fe25b211ac1c503a208d439685e48a0f0e0c0658506846b02240e281d1000e08d42e5c4a1053908d611a8712881707ac0f485f4846f2f5c92c423597ce0e5c9458087040e03be11b91c680ff176c07786630bb603bc27585db046a00ec0e881cb00fe045c613845f234e012c2f685af09f225542e58249238d08d611a80ef0bb6198a11ac2350bb6074494f8538846b176c0e581fb03a207142ed862b01de198c2e681cb0a724da48c48475053617b45998619010a102c11a91c68c33176c0e880ef0cc614e48c49209238d14e629c8fc11f9211f47d945079cca39cc73a85131cdd0c7e7e98fbd09123f72077c6190bb603bc0e281d1063e4a7c283829c8c33176c077929f038a074418f8503053a14e401d857b840e117a18fc0ef063e2e12077c31f0bb608140e281d103960dfc299862b09d247dc89e86d503f603bc06c89a483f700ec0fd431f8bb6081418f8115227914e629c848309123eba29ccfbf08fe3ec218fc57b09d2074400385390bb60dfc18f89b88af714e435885db0afa07140e881cb0b9a13a41ec862b23ee1b3436a86d30c3215a4917802700c648244f28c270af618ce15589728c330dfc381928b1a720b4c4f089588a73176c10281c503a2072c1bf80fd0a7244f430c862fa3ee18ae2cf88ad26d2196230cc5330daa0b0461380d901dd182e75f8ebd08fa3aea29cc0fd000e176c102929f227a036420f8ebc863f0f7c377831f0a7e14e494f8fbe8bfb3f2429c8f408bb715f41bf85db09c617f452e82fb084d17f603985e701f22e8a2f3c0af01b204243a987550ede1d946848d448bcb173490684a12751176e2718089134a176c04489b506fe26fa2edc0890afa25822d0c03b08ba012e2e3804a857f168415f45cb98aa18e2160c5cd05824d8a2ded06720e211f483b45a9a0ca120c831457d876a072c08b882a85c7119c17189868aef2c7c17289a08aeb07142b885cf0426106477592a28ae30454951413387860edc09945038a063d02283c207255d0eb61d691c689234da449b447b88f615f2229c47b08a511a623d846880571244015448b891600aa26ec65700551236246802a89131224015407980f200aa26ac5750055130e2b8802a890f121c0154485890a00aa241c48300551206240802a88ff11fc015447d88fa00aa247c48f0055110628384d4884b4654212441b81fa130a1d9c3d10835054e0a983b287fb0ff422044ad81b22efa1a5c4ad09b9051e0a3834a88471734211401f8b82007a112d31b044910760cf8b44831304e40c440eb883a03aa171c2e505c510f607e843c8aa703f41da4339877e0ce2230c61d08c115160518c588a87105440745318702317a297c61d13f50b062e3824b09ea44543268529232e00249d2423d80560b048de823c8a3748bc27a89268a1f15dc01545078a863d9429f90de853b0a7433b44dd81ba163c8de44db84fa)) (q (ReplayFast.packedGroup 6 0x44f40e182ab2412410c1a982f90c15073625180fd08ae469c07e82ab039a47c226dc825076e45ea251cbed0922469c155449181fa115e22b8a78802f12440e881c3002e128c14cc2990206136a251c4a3002e070c5fe853889b7504414c8485020a397a251c017092207440178553041e03f427584a302020be41698e6906a726ac13e83528947070c3054299a82212640808dad08fa36aa00bc491005e070c107926105320be400b84f5253e3b445dd4017805e070c0e884910532119c07e8973041e0be493085c70a52149c98f82ab0da6148494f8016853349844f287dd05a6173446988e50dbe0a62248c5c703a21a3410780fd09224984999806901ee4664079919b0b9a13d405085b9078e0b42248c0d103a200bc0e1820f01fa44f417d8079092212640578b7c8933365c6cc847d1b3512462a980791462237c3d3445785e211dc03c85e71481108633183b083a300bc2a9820f01fa1f7c017855301fa0f640e843ad875a3bc477a847f1df50eb61d68eef09123bda1d6c47d09063bca1bece431c9a120c71d425788420e5417d8b1c83a3095c01785530386083c07e80c703a10cce17d80d905fe2a8a0e8c2f913ca040c07e80cb03a2376418dcdd708fa375217cc2fb11ed095e0178553038603f46d080c704ae0aee15d848b090a123c77791a11de50aee778848d09023bec8d08ef484af4c443d785ed232e095c77d84871de9095e242848f1ded086e245848f0cc63bca0e8c27d1736031c1db948c827b04f47548ea508fa3a8209ec13d1d3e11fc751413d8906122474e402f827a2d2409e820f01fa210c395839b006603dc017936f057500be349802f129d04f60e18411228a04f44219299085e0eec1de83bf03a2171c695821b0b9a13d42dc82570cca508490188d30b3612ac909425789ea173446d856724c21514a4841d188224514349813d2532210c0e18d2b04ae3eac1318f7a827b07442089145038600cc17c83ef04fa23e40e7821b0b9a246c09e831b03aa013c542431b87de09f4208891b038254042b3948d27a62d3403384da827b0be41f7827d0822451447c821b123600cc0e881c301fa0c6c0e0837d02790c6e13e81d516c6524496c81c9054d0be60198411228a070c07e82f903aa0c6c03e833315ae537c8dd83ad26de13d446d872b16c6125c27543ada28a086c27183ac8667171c88a89d30436169c39585e086370be40198411228a1a4c18d81c3041e03f46f0894f020a4e548f48e7885f300cc0e88411228a03f40e0837d027a1a4c6f0894f020a481473c413d838200cc2089145038603f409e814d0666086c2e6824b0cca2d349018cb505f2253a1bec0330822070c07e86ed06360ccc10d85cd0496234c9b184970cca19349898343290d086e389821b004d0cce208872b0c224dbc1dd80070e26109414e431ba28a083c43982ff023a0df20e8c411228a03f45fa937d268e15040a29329005a1a4c01981d104af0bfc1be41d181fa1c5c4a741c38b26070c0e885df0129086e17f82a483a3070c2c781d10736083c17f80790d26378410d837c81af035c0034249a9ca0fbc1e18932848f03dca4341c9808247b20e3cebd090e3b020e1c1c70b12070c03c81c91ba60e5c24841c984e2095c1318ddb1b9e4c0c6e641c38b1e070c0e3831b00f237820e1c5890b1e071c10781c909221a4c1cb95471052141c0e182470666484a123c30701fa4c9c3fd81cd9da6521a0e4c58f0d26154c2c4858f038e083c0e49547105207341cb926707e60c1c07e80f7290e2d542ec85d3018e53bca56824900420de41ba809f078e20120e6d547048e2a120e4c5890b1e551c0e681c903860ce42518490839b162424884a3134e1c6438741c781fa07340e381d10b1e16242a9845706721264aa385071792023c00980c70d1a17642e9850d08ce304437086f68a1b0b1c248450781fa25cc2489267134d126607e833f19b634cc8218499076e0fcc3ff4499a76a124222bc5530b1e083c07e86930636115c89e8ec688af03f408083d91cf10c6e17d88b684370474439420f865a0c6c10780fd08ae086c63a445788ae126210dceeb0435115e18d832d27fa017410780fd1dd6138c047442181fa22ec2bb432d88420cb221ec45b0a7110862108eff0b9e083c2c4938b08260f2a196c42106363bfc21e820f01fa0cb43958973073e0f2c1f993fb02fe4ff41e18df11dd652e2196c31b1dfe083c07e8c4b09c60cb42cf87d70796518c1488c750dea1a4c7758231005e1d02210c31b108612642c4916687971c4c507802705d232fa198c33102c10d366ec81051ce50be62e384f526c60d342dc42ed85f20b7c1768b0085f32cfc17c8ace8637083c5a442bb85ca283a107c41927f63bfc1078490842b14e40228856841f10648a282bb001a33e407680d10b9e084c9fd82151dfe10f428380fd041e164c2fa83cb0196115c21091770bda08cc18d4457a28a4d242548049038210bc1dd89eb2576304a210c0fd019612ec636831b8d1e0c6a1e5c27d07de073c9ba828713d6108422b9452841f10649fd85cf0a0e083c33183cb04fa4a641f7938b173614e2283c4190a0e138c421872b228a00cc625869300f200bc6f0450788324fec24cceff09231c4c01382fb197d101e17d82ff16fd0f8e274866285670acc6e891891ee212642458253205d) (q (ReplayFast.packedGroup 6 0x2a4252826504de03040618490818309bc132818d073a2e7c6408f72815b03b405680c1242202f455484a5031a045c1ce80ee815b0374252805d02a60fdc39180ad07261d220a9c05d0b9203b42529211294625cc2ba8dcd19f210640b695190af60a4c1d8852105a248ec1318dd281db0374252857d0ed6173c2e4805d0aea356463f80650afe054c4b980ed03a6166c6c98dcd051226044bb897b1a4225d22cdc0dd0af601ea0a9c57f0ed615f42ba805d1ba22cbc4159345076e047c0a98f8f09c6122c2408f9308e63e422bfc57d00ba03742528025229915f606e85cf0b924d144158c7f076e038c282803709ca15f403d8dd08afb4e6441585c90b9e31fc0719345076e141401b84e91ab20374252857f27fe0e742be457f905617242e78c7f01c64d141db8505006e13a427280451aa610822bec41d0e5a403c1328e248af717246428d59074e138c3478979118d15de252841c8aeb17242e7886682a746cc28e815280bb017402f84e7286220aa02ec5cf2546084c02e83b7286d15c625283a48abb031ca7781948a631214241847d1ba23e540ef8f8e892b12546bc45218d9613aa286c50d0d962f9a286c8a909ca0bee7da8fd508fe3f0a048c4750bda024499b41cd8a1a073417d84832155143685990dd08fe4312280caf50a022c12285c53f1ea5140633c8b0089e7369c76f84811dc10e165508b7916c20a3c5bb42b98572121424590ae85670acc1c28e9089b7119c0f9c9a503e6264224cc5dd0bd10fa62ef85388103172464e849909b645b404080a907d22bc453e8aff003f007c3d093ba87d3126435885c9193a1a3c1f486ab17c22ebc3f3908705c22cea1f4c5c9193a126426d808102562ebc1f487e710ca218c55c44db970a2e8424c85c9193a4f0c57e449989d22eb2248c3a71cd911de4fd852508af17b43e78013232d112e24090d2880f17244dd43fd875647c419943879946326424582f0814f0e5c18380a70c720f0c1dd949d037e4b1a1b7d0a1205209a4727433386660dbc24184871c7d0dbe71b848f21890d4e2e69261009e1962199ce4521ba121486543259bba3ed42408fc2863f37947de84811f8d0c6e18d8e3f1c5a1224722431b863642cc24790b48637123424590dc861f0c942dc42fb839a42d217cc38714ad0b962bf8a410cfa1a0a11acb8b1aee2b9433d8b891745086e6ec84831bad062e2ec85c904fe037417285c7031646a443487352636309c50081fb18a608d20c5c18b04350bc66ed84571bb1062e2ee818b1f7a3f4c2458de485cb176415ac5c7056a116c98d8c272abe17b408c8ced042d0ad61f1821a831709fc2e385c9060e16942ce859f0c563d340c58563042e51dc1b7870d0e16334ca4b8531292909fe2c48185072e18ac0ed421b8bba0c7a10bc59d0b3e47bc2b141d189ba3e520e6c48908fa432a06dc6a301b61ca43ec84c8824b3bac092419184fa10541638cca82c7104413e83ef23f252940338ed3227e0a9c193938e823b16f4088c5a908fe122483741099f2614d47c840d5a4ca52ba069c873023a229a012c2fb05e22b9c17d80250a02040c00b820f03ce15e406981cd05f2297c163815d149a0ff4378850104fd034e17d8b8b0206034c01281e7002e30c43b6883f01aa0b1c9bf880c81ab009417d9151168d034e10780dc804b086c17d820f1422040c642827d0b9e005c012818f01a606443f540d381fa01d400380170206034c13e818f01fa083c17240d383ce2f8c1634025802e4ffc00b8103061e321403a82ff05f6083c07e800709c623c40e880250b8a07842c685c70af2173c20b81e7174602bca2584bd0ec61da43ce87570f9a13b4084811124ea0344225880d042e2d8c1638700804b17140f08025174602bca2584bd0ec61da43ce87570f9a13cc08482b502220354069867f02c6114a17cc417077e1c6417c430f85f62e2a17cc30f10190b9604983a7083a107c70e41d1864615e40e6c2ff14b5005e00b84e30399005e00b83a503a10a661ca8dd484af4bf436582d284370bec5c041d1802e037403b821b03a2374a10dc01707c1074607e80170125073617f82fb170d040e17d82e51649005e1a9820f038600bc2a981d1039a005c07e821b06361b2c36886d502060be40808257053203dc7fa82b91c5238fc2628477062e456a15ccdd508fa38ea12bd26125fa0b4c6d98dab1b4a0ae412b42f98206126493092fd05a60be46c74103820a040c199848b080e4bf472e4333820a398474f92fd06650c6e0e6831b020a142c26d84908a17122c2478ea08637073418d8507a4c22a12251ce2f0912391a18dc4a3092238a423f8e328437083c0e1802f0aa607440e680170636086a251c4a3080e141a251c48308fa128a283ce27091238d218dc32303862ce432f8643069a0c6c203c1050916121474e433389023a8a10dc0fd0666073410d91d51da6101c1a644db820a123474f44919d52041471e44078646119c13e84070922128c245850b0a1236f47248161263e44da251ce2b020a3a82248c48f08af12246ea421ba822086c1d6cdab091236c21a9c20f038600bc2a981d1039a03f489e835308ce0ccc074860a86a7083c0178553092203f4107913d0066070c017855303a207341a986c70da20eb426d8d49103d0eb636880fd227a482482189ab05f20eb21a9c0fd041e) (ReplayFast.packedGroup 6 0x58c0b3872c82c7058c09d85dd0b1217345f181850066029c08a8085132e1ccc32c85af09fa20d43a3895482c706142c4813b03b60e649f5413b830a058c27486630b9a16249b785f323ee176c317836b0e6a0ad438695010275058e9b7818502c6162413b91f70bb60dac0ed821704fe1c34a80919682c706140b1414b86ca4cea070c73508be1f3c29240b38b1217345f1818501c2171c27a824b01664d8c385870d24060c649b49189232e54dc2f7801309821eec2dc413ba32e0eaa070cce10d2616245f1818513e203849f840a7831647dc0c283090b1217341cb89970aca16bc2d887330296029c58a813b2afa05ca053c397060e4f043c5802119e230dc053413b872e06144cb85890daa07641f440e1830a16242e68397132e15942d985690c5e052c58a93e906120cd419b927f0276038444e84e90daa0f64319811c81c30e5c4cb880702e60db41b48061096230f421780e082e71bfc39640e1958a0472059c5890b9a0e5c0c2814f26c6265c21f40ab80aa26d406d80ab00aa26d4421839b0e5607b44b789990522312c0f140ab815601544da83eb01ba036c39589ad0b8607b44b7899f08260a443258c53133204bc0f181f526de1d8c1aa89b2815701544da80ab01b625ba055c055136a1cac3b083eb135a170c0f685cf0c2a0a449ff8eff012a05944bf89b301ba0dfc059899903c604bc38e81f509aa01ec0dc876680ab26b41f58d03107620743e688330fa6440c33c85c303c212f49dd8699037a452431d84f122c24eac3ce86bb09b202ac23f853b00aa03843a8846882cf16042e681850732560491781db0c9a0b0a0b1c5890c5d037e26b8fb708fe3f5a06dc0df01b2138c12180dd01be01dc3d380db02e613a4054816318a5036e271824301ba037c03b87a70e56036c0da8761081e13a40b984e30486037406f88f91842106c1c4949f036e0b7c3b88a41140e2bda06dc0df09c6090c06e8077080a059c10687710eca1dd40dd85e70e7e2cc45d280db0d4651e46188ba109c21c0c5ce846511b506ee0b98a6902e6014452541b582e6138c12180dd01be527c3ba873f099e527c3ba873f0ee21d9403b85e7161e2dbc351947918621384264870316ce119446d8b6882e7138c12180dd01be01dc10284e90a8203dc06c80931b4104fe26a850f136617349b785f312bd037e27480df027e032c114824301ba138c049807b1b2504fe06f824301ba1cac27484e30b920fc49be801f2316210c21a812d2a1e0dfc1fc936f039a26ca06fc24301ba1cac27484e307de09bc06f8541003e10d4124840f02e6054206fc72b26ea13a412180dd01be06ec0da840f11f1037e271824301ba13a403d813f018e08143ef826f0e561d8412288ed01be262c4e8899a84df13a42718092816f1c4c05b413f848613a42718093027d08a612184e909c6024c054813f04dd058e1f7872b040a13a4218913f0d8e058a0ddc22912b906d6149805112b2264c5398982827f04fc14484e90e56090c06e9347036a138c03d83ef040a23e41e1840f062e04cc5cd82930da2489c0b3838b1b8a372424481ba852701444c2428987de08142748411129a1b1c89f41b587de25741148995036a10c42a1899a827f13a42df813f116509be27480a9268e314a121c24309d21cac13b8c53048602a4421803307320e6c274872b040a23e41f7937504920f0c07b82a7264a2eec395937509d212b2121c4e90e5609bc9ba84ad0e56210c1cd826f04920814274937501ee23e41e184e307de2e6c1218033073209dc1448293018e0aec1d68dae84931b4412442938b12163c389828d114e1a4c781428989c60c5c72e8d8f0da21234731427384e63dc472d8c2f04da3fd4749427384e609641328e7f1cb23fd4743426f8e56210c2748277019600cc6c9884309d21cac13b80cb073639a45048e6b04ca399a121c843073213a43958277005e090ca70872b26ea12b2121c843073200bc01984e90e5609dc10284e3048623e41f7937507862e6c07b8edf09e6369c72d848d018e468c772424390860e6401784e90e5609dca704229932a262c11489ae81bf037c4c541d389de130c1f341cd89aa52020dbc0770fc506261be8e43237a0ae20bcd1891509054e1388fc082a301ec6e68ddb04ce374209fc3ef04fa52642088327104903be83a847f20d903b626b8eba805b4fa401640c18ae626c205ec9790d1e3f7a05bc28d004d02b62ef81cc81030c3c269405da172112c726401f998e4fa406e808102ce01744d684bd003e10244c8401fa68e02a42a089b5003e26e2040c4a512dd017645885410ad5003e252800f0486173c2e48179031220ac21480bd016e0bbc6b6400f815a0fd406e84a5268a0bdc3bc813f02a2003c203843b27320ebc221808108aa01ac27284e909aa01741d28dfb22be4bfc6f7405d815a003c17b8151027e0ebc21d844308aa1394203806d192a165411e400f815a0bdc09f877907ea4d1406e84a500ba03040768579036e02ec07792a301a24f7c0a98f8d1ba2069c00740ef80ba129403580ef02a7005c2cb8f8104b2374a077c4a507c23e32076c0c100ba02b417b81510ef20fd49a285c901ba12940f280ef0aea03244428f8d1922374404f81b32955030605687790ae102b605680dd094a0e9c2bb8f8c815b03b406080ac81df25cc38b8cf88183))))) (q (q (q (ReplayFast.packedGroup 6 0x22a41b090690d6641aa09cc65528460c6c24786b3094504c693b928105a504be321918906860b4a090c5c71115030e3838b7880ab3f5473a84c51f6500a62d885a3078e16ac1e985b50c12178424c84e309ca00a41008429007a048476a868f105a04bc35581b50262030c02a81391786307c656808b12023574342880a80ab1aac3478054818716ac2d186090bc216d41e985b10932138c2728121005210a410080c3078e0f449f481ff027605ca098cac5192104be1e385b507a616c42d585a30bc21264271871b07a21c6416782d522a630ea090c5a30c1216ac1e985b50b62178424c84e317dd01564c789791afd00a601485ab07a616d42d885a30c12178424c84e509c6030c09d872d00aa00bc6484105a96e1f2a061c5ab07a616d42d885a30c12178424c84e32b5901564da896100aa26e2014c5ab07a616d42d885a30c12178424c84e5018604142508029067200dc2d583c70b62139c04585652882140c00340298b560f4c2da85b10b4618242f08499020a12ac25b80c309ca138c01483cd296a04841a0945f0e5a551c0989413238d0486197852728ed041630480dd194a2f0c5f481a7035231941368253195248ec64640c38b6a0f4c2d885ab0b4618242f080dd0932139409080c3025e311410f8bc317f20414648412f994a06bc5e140c38b6a0f4c2d885ab0b4618242f080dd09321394271802907a21284061812f054e16d41e985b10b56168c2f0849909ca4002097c68f195a2b64172812f1889030e06e85ab0b4600a41e883d3078e16c410f815d298200dc93a801b023e058c1578505000e030c1c184c7182904862d583d30b6a16c42d186090bc2126427284e30b4616c40908add188a14ac3a6412180520f441e985ab0b4616c410f815d24ea0abc4bc8cac817b0a3405e40c382d23192037c5b90a32359a030c41d0545000e2e483f70852048400181f5273200b42bc83a701860184930822880c30fdc13e806f082a245c0308950818701bc03083f704fa030c20a891712a1030e9cc802d03ea0e9c2bc812100c247fc00187b31172193c9cc802d07ee1724100889501ba165427180c280df4e6401681f5074e15e4090806123fe000c1e683c72b720ddc45c8c9680c34e6401682210e0a07d4001823f11720e74030806f024215e406e820d0b1a05ac0dd412187ee17242148003273200b4090800900de01ac38282eb0b021962090c951000607d49cc802d07ee07940068015296a13f40908141023e06cc3d9841504320d940d58587031506ce2e6864f0ca215b20d5c7b317c606420c5d399005a062c06e40c3840a001a001d399005a03749cc802d000607d41d080c3042e15e40d989090356460c0cb936f0e0906ce9cc802d000607d41d0821707ee09f40d9827b284906ce0fa872c83573d9c44781b30356372a0b5c0771ba5030e9cc802d01ba085c00181f50af222e41d080c3000e06ec6e9807709c605aa0ddc197000e0e8445c85df12ce3d82061d399005a000c0fa83a111720fdc2e482010186037421485df0b02161c34987050376229c8524217a73200b41fb85c9042e024c2c6822d0851085e1fb8217000607d49cc802d0af20e74a1b8063045322e410642178006085c9cc802d0b9a088401b82eb10f61592110c3f72745085e9cc802d07ee15e42e48ceb28590816102816b8e26065c10b8f5f20be2a64180816a842f065c65f82a503260c047a9420d800e065c38982e6840b284c4b38f5e80070fdc2e48003085106de25d83aa8317062c0db40038006030c3b540bb84fa4e4489f4003a73200b40fa83a707ee172410080bb03ca09f420a84cb273200b416882cf00060de41b983cd061a064430d80690846461a0fac3f704fa4df42a0929903ea0814a7c915324d2114415442058a820fdc13e81f5253207945f7835c83eb4a649cc802d074507b632481e3a32e07660318d50839b103c87f92cc8397247495c40e38ba2038c1d7822128b106ee07e807719bd06e62479070836f370468282c0836b1aac34784c7152235fa0b9d4a301ae00f4040891b01ab06fc06a413980e603f41f8934726fa172401e807501ba00b413b93e917ea035c2ef872b0bae05cc09c809d8856020634991bf03ca462c34784eb013a020209cc07501ba03f403980d70b9209dc2ef8173005e175c395934726fa00f4016813917ea4fa41f881e503b6060c438809d0d1e1a4c01e80fd237e01cc2758081078e10440fc86ab09f6156c33981b708c6008c11c84bb0c8a06d20dbc0730bda4614a1292e3036b3dc413488968103246c2dc83cd005202042b1849f08d6125c31683808103199440c83810e221b9404041a7ab62325a0c5c0730582069c25f417381ae0e64926416389fa1962059c0b302761cb4053858b030a11b40e5941724ad04ee1cc872c8167029c2c581850166127c32c859f23ed02ce053858b030a17942ed81db06ca2e52058c32312fe0bcc4da40a782762f8c0c285cd0b1217740b180b30066265c39993630cb200dc05385af106a02c40a3889d2636038633185388167058c09d85dd0b122f8c0c281db03aa0e5c1cc8bdd029602c4059950101c2465c0b3c5ed08a234d2070c58903aa173432c83ab0b5e234441a40b38b1206140ed8397029607542e680b30496560434d88d30e1a465c0098be304b603820b1c13b09d2) (ReplayFast.packedGroup 6 0x13940a485e1017e16cc2d881b5022e56541d840bf89ca17a409b867509ca17a410c85e103ca07ac27480bf019a1cb40da811709d2139407281570d5604e4331813702e61ad46b940bf826e079c08b84e9017e00f4263830b02ca4fac6508156843313942f485df197906d627287af2636469c02082cb0bde171c63781b50ba6145c10c86090b7108660f283bd079e086440a41b589ca086c08b81b5022e1394988821b1bb63f242428fc084371ebc2f78c6f0bda0b2c8d3931b232e178c2e6936f09ea12640f283bd079e0866154956c842f1a54a11804d0d6641c42428e12842b13942c7804a841b393424090b8840b0f148a2825a8403145406e41ff89f216520eac00b26a9061e6538bc5006e105c0c385108377220c005880082931b4c0a441afa0ee3844243906e82f3390486f8487219105ae0dd82f08293177c2eb86750cc607540bc84eb123a012c09b816b232e11c424c806d09ea038c0a481da82e705cc83390770916384a0bcc0dd03aa198c2ef81791bb63f240d781bb26ae3c4a0faca89061505e62ef81d5036a198c0bc41d58cc6177c46c891d08ea14e20e8c2f10376123c246877a83773f242458fb2836b086c24784871f7d06ce7eb8fcd091e377a03fc3b700fd06ae22282ab15e906a62e685c7150d05c6891954681ab12ac06a81a90822319c2c4800108ca011c0b88c79221d06a60198087000211942c481850e664f840b1949902c105c649c865882df08ec35b86b52195017e24486b72175015e75d8ebf09123b02018cb87136a2e8c0b78a70800b0b844c84001800a0002011c02305ae342a002c1ab0b12017c0318083014e06a429c4001835600cc2c4819f0002021c01b81d7000a00c47948f271e563d342448f2c806314cc0188fa10a263e92018c0310ac23e8a018cfa71e9a2f7426840058066000404380a7007200149308f4d103d001601c8f75010e029c0028bfd04a23e0a002c033010e162410a40018b12011c04784a1096e00047e081ab1f5e067c2998589006606ac0df80051f7e144c1388f20800b424c84a90970a263ca2000c1ab0b12011c04784b709420354019819f03ae001498f8057006200047d140318b12011c04784a10cb216c42cf81630ad200cc0eb840b18f20db40188369066207dc0a3405780ae42a430990ce80af183c30690ac800314cc7c1825f2152430c7b190cf00ae0d1c284847b02e21fc4000916f08a500162c48047011e12dc25081ab006600140dd81b31fde405412f900883671624023808f094200cc0d981b48377162425081630bea19642d885e50ad200cc0eb84e3096e102c06a8c79282e0a0c1b481bb0c5a1a3c446872c83770cd434941b58b12011c04784a1096e3f02002c5890942196427d856909c617340d584b701aa00cc00281b52152430c84b8251207e193c12686f7219e142455a8ba904c61afa0dac4a1006606ce1358fa2800b1624250865909f6138c0d584b701aa00cc0238533033e4044809901520123d2c12f847b1fde1fbc63c875b068a1bdc00290190a122e745d486c9136103562e68589008e171c27a8a3d14ca2d8c06a808e835717342c48047035628f496941aba6321624023849b1eea06ac2c48047093600cc7d141ab88c21624023849b04d63f0204bc3ff01b2025a0d4c5690c82173454741a792de2aec51b8c41154905de5eb8acc82cf53cc5344153946e52fc558414187ba5572095c4f516c503ee1ff89d481d723ac4bf40e38b12060c0c595012732038c004823081c716240259189238d038602381c11be2471a05cc0470096062c0ed926102ce11c2026c33328461ae435a90cd090a391a025c047036e469c90980e1008e06dc8d384e901c608942e3804b0bae013405c813707fa0ccc468814d08b2010493a9269123a46ec3448119122208ac27a866d076e03ac16880fb062a2e1a05cc2250b8e2fac8d3867505561ebc05c86270f9e04ac0c5851d0a4a0ecc1de8b9a825719d415581c113da23a41cf404d808e012c2eb81b701c608942e38beb234e0e640ab80e5085a01345cd83cf05020ecc29284f50316280c66b83fd025619e43bf8b4082571dfc598404b81c6011c0db91a7025619d442f804a8257011c0db822526e6169c2e384e907fa0ccc0a6804126b208ac9a5404b808e06dc071822526e6169c625936f01c2469c27486750556309408987af0082454c025917b029e03ac5c582b10cf22df2071c047036e469c48680e1008e13a4347833306fe06dc8d3812b01c60e6c0ab8ad919261122071c04709d21a3c19981b701c6131c05380e105ca07848d38ae9046a05045d191c711920ffc1a98743189213b46198b0281c74ff4071817f11a104ae274812b02930e6c396414185fa0742095c04709d21a3c19981b7234e03ac56c82350732055c02684dd19262bec0a0871302560a5422041418e2611049368d1b0231038602381b727d21e040a48bf502ee351a048c39509863ec2044c4890281021677284891dbd011e0198089010a02440238fa3034e3e92023c091006602240a984e901c2077c02341538122022427481a901c23e440ef8152835302242748531090603840ef91a704c63dda048cf4d0112021461b91890122471a0d3c48308fa3e849418fa68317075c01981d482e705cc832848d1c2105ce24784891c1905ae335844c8283)) (q (ReplayFast.packedGroup 6 0x151477540998bb2174c2dc8089196217c422d405f80be02646ee848d1fa902665ee809901fa3b442e686430686468465580ff015a17842a480bf815a004c2f48811098102b62e480c68133017c00c8ed126de190c1a191890cc61b2c4d68257072a088c4c6405f80be02646558fb5010b02142f140999ae234fc30e843680bf017c7168655234e462414f405f9f6a02642f1805f0aaa148c0d040999f6a123c02f85e30b9a358c6558a0108ee1cd202fc5e3091e017c6b18cab010b173463e85c709ea16e422b845f0016002461c405f81ba163c2c48c0880ab0754375404d809a38e42418e4a809b121424790d0809701540d74019809a171c00c84e500be012c2328d5326d200042e6858109ea48bc53292288097017c02584e909ca02640ef803b17da117c042915301d1021602f809903be012c5f685df010a508c272950302de120c8ae40858132139402f803b010a117a04cc4e5013204dc1f4409989d2139433184e5088d017e27283e300320464056805f013206da056c04d003213940668d53119e17dc46081268133017c08b804c80bf017c02584e5013217b430e8623019a02b42ef80e88133017c00c8119009a012c27484e513f6117c00580090132230461c93550bee02fc2ef866301d30444089813a817f558c40380ac81330064272845f0012026400689fb009a13a409385e30112198c185805f009a171c02584e5042a06542e785e1029202b60d98217066502262e385d30a2e17a202fc019023213a427286630eb2017c8d391c6810b13a48a9405f89d205ac05f404d89d21394331804c80bb3e442988f92809b012c02f808900ba01342ef816b02210136272805d23121194044805f009a116c00c80ad21023a4c83380cd02e640cc83b84c50c92045494f8001010a420c07480dd057a143c59540ad80ba022402f804b02d6457202ec4e5009a116c29c808900be1394026845b0096177c056811101de017472290b50902432a088c11321c503be2ef84e5009a116c044804b02ea1432056c05f1f29022602f84e502923f7202fc4e5009a116c02584e900be052448e8089019a03bc35b811c811313a4934405f89ca017c044850d0636177c0b581388113012c27286b9011205ac077408989ca177c0b5811080bf012c272805f02261acc35c85df20d61224a11405f8096139409d85df015a0c6ca11805f011104ee87586b72111013602681371fba012c2749153009a04dc08985ed09ca04ec35b908923520334077413b809613a48a9804d026e044c2f684e521d646a4066811da18211fc86c411382261acc35c908e8227439c35a9084809b13a48a985ed009613942ef8149019a01343319423015a047435a86b902de11f485b404da37a309c026823c8097139402591a7030e0064089404b809613a427291270096061c27284e900322e8c09d85df02d6055a09dc04b09d204ea0c3c04b09d2542a09dc16b09ca449c09d416b803213940f640ed9d7a11fc76040df9f6e03b47d7405580aa12140dc40559c1e120c709404b826e037c02a80cd0096037427291a702d600ec0a8416b89ca037c8d3801923e2044e15588eb052d012e00c84e5009608542c480e188b611742f885ef001a13fc07040df80aa04dc27280cd01be177c22340df826e04ea066c01909ca078a02ac4e91746006427285f7019a17642e985df022605ac5f180552312354c0ec85491106026407085e9035a23041118b351f79015606685d909d2247427280190ba6044c09b8ba30032015427283b105f6045406f8e71098a3eba06fc47f01be3aea0b5c4e509d2006406685d90ba6044c2ef891d026e160400c84e51aa613a45d1815780aa3f1c23f8fbc822f006427285811aa60ec2066c0cd0c9e13948c485ed026e012c08b813b08b627ec22f88db007607d209dc4e50a71045e27280cd231204dc32785ed087a13948c4804b11b6045c0db89fb08be0c2c22781a4822f171c2e784e5022a08440c38455001a117c15b40cd819a045c08a8d38824f17342e384f50bd1045e09b8a84819b04dc2728117022a03348d38d34822f0b4c2748b3e81c3174c2ec80e0822717dc2f6845b08be145c070c00b00122f8c26095528033139400c85d3036a045c2e680e101c73b4400840e18032174c0da8117019b139405c4019836a045c27484e50032176433180b985e205ac246848f1f61006627484e5017200642ef8663036a045c2728fdd1bca12347de40bf89ca108200cc117036a13a42728019057e31bc2fb85ef022e027c0da84e909ca30e4238806d053645640e840b989ca0f8c06680bf0b6616c40da8117022613a427280b901ba03842ef83b108e6153c8c4847123324a6c3ee85f9002a34e427f8519034205d459f405d8d720172070c1b5022e13940e885e0817302fc0da811709d213940ab85e1024606dc09380e301c24d0c05c813b03b5038627281b5022e06dc8c4855b014e0c2c0ed80e1073d038e27281b5022e06dc8c481230b6616c410684f50ab60c2c0ed80e10856038c626420d836a045c0db812309ca13fc8cc934317ea02e4aba956c824f17c427b84fb024d055e0da811709ca177c0ab85f919a204e20abc5890b1e06d408b84e509fe00548cc83b082733f1c106847f090e38c2066c0cd026f13a49a740cd89ca13a448e81b5022e033423883b0819b) (ReplayFast.packedGroup 6 0x64769800900a2017c026800d00460d9c913402389c6006406685af0ab213ec0db85210da2008c169814b0cc9015e02f800d03e9014600684e3234e017c06e815109c6003436a91bd0a5e4a0c070936f03e9013602e8051009a551402b404d809a0fc43958435081e025402884e3001a037402b801901260e8c64a881b1562045455a405d80322f5c02b800d01ba01442718077021a1d4c3e98ab12a222a4a028c04d00ae103400680dd09c601dc2e480d91a8a458c3d3876f01521e8c02882e905ea185c9a283f512522b02028c0db081a003406e84e300ee03643d380a922c61dac5ed80510929015e00c88f2809b013400c8bd6809b006407b800d01ba138c026805d00ee307c60e8da1010a21ec94f80631e9a002c02b8c392b290176026801901ee138c0068c1f183a021475d80ad1cae031c48591a300ba123476040ad89c6307460f80851d7600644d684c51d861b4c765404d809a02b400c80f7001a138c75e80e7083e26ca073cebd01c636840e38485237a160475f40e3984e16040d440ad815a006407b84e3001a395c75e8ebb121612046d040ad803203dc056804d80be0132056c9ad09c63aec26280ed0da23b0a02fc00d04dd01765db8bb909c602148cb9199234636ac2fb8db118de1224aca8dae809b138c00680dd00ee006407b8bd71b4100ae0b4896e801b138c006801901ae01342c785df005626cc4d689b1072a13bc25e89610b8607840e9885b114e314c4348fbc805701340e1802b0c1217642e9858f001a02b45aa83131f1e3e5423f8f9080570064006804d000e19542c7856f01ae01744d68961136226e40f0841f097a13bc1ca8cfb0f8200aa02ec019001a01340038ed10386107c7c8404d8032003400380e3009a017400c86d1234e4c440068ed1083e017a071c04d00ba4a0c0058019237a0a8400480f3234e1b4498882ab03be003476880d718a6107c5ba8e5e81bf107c83740918556039a02ec13b00ba003400c80d7113a00bc055405d8276017402686cb0da2003400c80d701c60f640a180e3001a006406b83d9009a3b4436586d1135a024489e80de812300644d680e3001a035c1ec805d009a1b2c3688eff054233e420c8bfd095e456c475809112f5050e1078c85227a014a02ec00d009a3b4400c81431dfe02dc107805c828703dc5eb860a827700340268ed100b9038e00680e3009904de67980cb04fa08744f18932809b0034026812f8bc64a7c05c404d803200340038539001a0064026803b08be081c92e829c8223309c29c404d803200340888eff000e012c196871314260132088c019001a001c20f8111036e469c03c8ded1c6a099c0254111836e469c006801901ae26cc4d68111009a284c44e8961083e12f413a896f134a0ffc624897f07b626e411285dd06b62baa026c04d02f10446006801913661c0c0db91a7040e27ec22d81430e1e193c097901d0c06120c29b8485022104be2f5813a80470b5c4de8022819b17342b2928f0acd003606684e3003200340f285c9028e00b43c08137237e049a073c44512fd003606684e3014e00640738961001a26e42c284df12dd00368d38c27237a338422e845b2352003400485ed03f621a445387b304a9039e27180cd01ce116c2f6845d0012002c98d8c27014e162400c85cd232e2a3c0bf913b290d039e2718be3019a029c2c485cd0b8e2d54042958111b6034e3328c5101cd033606984e3019a162405c40d3819a1624271800108ca14e2066c16f09c6029c2c486d5025e3d3431784d102fe06fc0e286410e223d342688cd300321b9c06680d2825f162427180110b12138c00c86d504ee1b2c368816f23124bf48d19307025e031c2ed836b03b6552ca80839b055625cc159416f8b12171c27a852709c6029c2e6816f11ea146a0b7c58909c605bc09580192b022f540db416f8b1204ac0a785c709ea149c56b84e3014e173423a9197070e004c0c188e5169a480c3e7855e81a7034c7f440df883e037c73884c51f8505ae38986470e1e1b9c1b94157870639a20a1c4f70dbe274a09dc97d1bd9032646680c9105504e60f581e503d20804a538020826f0104022882a823b171c0a182b6823353248dc839b02e1045e4c788a721d903961f78435078603944998249039503961f78435081e0f0c04a937500320e6c06e81170232039427186d101260ab4154892d06560c2a072d2bb0cc650845f3849f09a2065c0724119a6fa4c2c61286d10395045e97f80950032488c077839b01ba4dd41f78435081e4d7c1e184b30da2036c43482a9156a0cac9be808900ee045454e943d1515045603b829880cf019c08a40e58b760a745f04067822e0fbc072841100ce09f4a5281192486534a08cc27d082252649218c04822f0fbc08a80e504fa3b4c1538b511901045600c80f6822703bc2ca411182223722055c961015626e2088ce4b256e3882077c0190b1e1634077858f0b1a006407ec0930bbe3792077c07b00f2254a070c58f0b1a00640498581000e037403d85e3083e375a066c33d067e0fcc99c405f85560a2c4bf400d80be37740068fc3090e3f52056c5890b1e4c6c070400d80be0034192408992e202ac4ab400d9bba017c0068fc3090a3f2a006c00d033e0d2a006d2390c3a006465584a7001a00241a591bd0342151c0448581033248ec544835f105a))) (q (q (ReplayFast.packedGroup 6 0x340d840178b1e053c01d818b002e0e6c2c891231a02020c969811d02560144aba804c80a30e6c1f687fb009b518c43540178032005c2e3800d05b5012e7c98f0b1f2a14f47c7403196ee2e1c1fd8030802f001c2c7800d029e4fa402580b70e26005c013889f054a286402681dd06fe0f744c487a50eca305c0b3404d8076163c2508108809700ec0a7858f001a0e5c396813522450126a3180f68083009c6968fd28077003400840238e5602f200dc6ab17ae06c46d98eed04ba3b6a00ac28d022d004e0078011803213aa007c4e3001a037403d8013001e008c2718011003604bc271800d01ba006400d800709aa004401180130b9e01242e385e10da6010400a803b0a7100562e7958b011a084400a84548083004c2e784e3001a00640db804b234e01340e494ef018e01040c68199042101361a680908093037426a81111bb1006e00d801309c6079c01480850022008c0068019012602e2014c3bf0051006e00980110046079c271800d00320124071801b00264ffc2e781e709c6171c09388db26c616d4069401b844a4c6c629801a8093138c29c40118046004c27186d500224ffc024831d09a1012600984e3260e4bf4951401189c6003406e80190022001c26a8ed10046004c2e786d50bc2171c36880df0092062450f8035095e06ac33480912b16019431e8c211ce501264168cf9082e1c4c01383cb0519008e00c800d09c603f2008c01309c600643958c75082610d41df80110046012405188c111964d542f785f70cc21b5a011c9ad08261cac21a83bf0c960a4406585cf03ce003406e85e1057e171c113874d012636ec6c8850f0d1604fa008c01308261cac21a83bf0776173ca1c801918ea185404a800d09c6008c290930724764f9407a8a1f1dd6028c94180110093004c30a81e709c600342ec85510225008e00984130e5610d41df83bb0c9600641488c750c2a138c00680232b4a012404983b08093004c209872b086a0efc63a861503ce138c04c805511961b5a011c0cb0b9e079c06e85e1057e167c2e382270046006c1a8850f069a3842011ca1f0b42063c29c401b9b3a366c5da8483091236640428d9680270134009841101b61504395800d01ba138c00c93752706032c1c1815701120eec03b82d51386364a009c0130036014402f84e30021006e009805100be013427180b909c6462412b401381de012400c800d0046006c2ec85d30c12004c028805f009a138c2ca86a511aa056c769804300ae0ec429086d100a5015e2719189234634d2024c019001a008c00d801300a2017c02684e30b6e466c07786a500920ec461c800b2ae5012627180190a421b44169893100a5008e077801b0bb2004c0268019009200f401191bf013e0c0c0014023809a00340098049007a079430485d90ba601bc0fb801902da316c1d2804d00be004c304801b03ca00642ec816d009247a401e800d0ba601bc271859511aa07dc62d805100462fec1e088ff071e0cec1d84049803600342718595009a00642ec816d03ca174c304801300a24d141db83f52a1e1a4c07980490bd201bc27d804300ae1b1c16a405785aa1b2c31682d68093006400d8013001a4d141fa950f01e60edc101804c804707942ec85d30c12138c00691972b2a17dc61c8c6f0375006e2ec85df0c12004c02f804d09c6003400a80090036462403489ab00921654382815b100204e4aca854908de48540114049a6de1f72011c1e5001200542ec85d30bbe138c006801902aa200405f86d68037177c028805f09c60c7a009c05100be013400680dd09c601242e985d90036015c31f85e90046004c8e084c10bde17dc02e8661076101768c4806905a5008e02485d30036138c2ec805f001a037402b863f0bd20b7402680192336008c8c48c7b2262450c1d24023803201242e9801b09c6176402f800d01ba015c31f85e9233601740118051009a0ec429086d105a6239c02940578036006402b80490bb2174c011805100be013427195a5076214843688c9f2aaa17a48cd82d311fa4aac029d48700a603aa00dc00d0092138c077859509f647640268049001a138c02f80ef0b2a152c031802301ba0b741d283a71136006c010406389fa07fa00dc04900a2017c00d85b30b5e17642ef860909c603bc266831e80bb006402b80490bbe008c028805f009a138c8f689e507621484368813680af01242ec85d30c12008c02f800d01ba00640f280c903fa0bdc009801b013e16e42cc854d03290126026805f00a2012402b800d0032327c02e80f323aa51c4050841505a20d8c0d2405d8092013402f805100ae327c27182d313ca0dec0db405789c61b2c35384b9036d012602f830a8047017c011830b001a008c00c8ed30012014402f804d01ba066c45f84e313ca0b4c36581b680470064769800900160134271800d0ba6176402b8023244e153420a82030c0a17a2011c0570ba6182401180191da6014402f804d001a037427182dd00ba105400680dd0c7e00244f2869d0ada0e9c120932109f60bdc065834f045e012202ec00d0749015e00684e30225008e00c8ed30016017c026800d09c6008c08985d90ba6003406e84e30a96155c16e863f0bd213048e085ff0bee19c4388841506ca0b62011c0191da6014402f804d001a037427180570046068c913837124e206dc29082d28047) (ReplayFast.packedGroup 6 0x5e7e98fc70a6e3d2200ac589000247dc2328ab6802322d455c4005800a002e00685930021002655f80f9176100160058047001a00544da801b00123bfc96683ef12fe263c3558005002d00260058009008e005405b401b8016011c00a8033253225fca4c800d008e26d47a78c931331005e07b804c802b0054004800b008e00cc00380d7001a53bc065803507de4a6463a92cd0e2600bc435858322e60d245bc8b7716da52fc52b40158036002400580470066025406b800d002a021c01c80370cc6052415581d718a6002400580470066001c013813d081e4b341dc8efc802b0024005804700660254003800d002a052496b8017004e4b341dc8e6b05da4f0404740178012002c02380d718a5005600d80090016011c06b8033003a005c25b801518a60fbc03f842e802b007400b800b0066003400a868f00fa39ac02186c4803b0084011800b0012011c0198007001a005499b868f004e43f43498e6b00863a6c757801d1d11010e56c885900a1009e006868f00121c4c0178e991d2a0a9408d80c2802b002c0418009008e00cc00380d7001a0fbc94c92cd048a2d2438980148047002c0198009008e035c62983ef253210bc02481328043002c00480470066001c06b800d0bda081c010802f0d9e005462983ef0c52189200ace991d1a3a2c1528d5f0186097c00a40218016003496690fd07de1a4c7a7868f096e18b200dc00b008e003425584ea8017002400587130012006406b800b001a006a005c399012a175c005839903ba4f8487e804503b6047c0b0851d0b8e060401092cd07de31a41df8c0700323bfc207800d0a4a49d4065919b020e1aac12389790085002e00581b700124a04011839924ae11e40e64023801606dc0049281004e0064006871300961044212827d228a0a144628023026200bc2f682331bd1012e0048713001606dc9408019001a1aac025804f005e263c7298259209d013e38986ab03624232025c00d0d560a9414681b105fe420c70b82612069009e004800b003206dc006809507360e649308bd3009610442098027054a0a3417f80f08097002404a800d07322f4c06b843507760fbc14380cb0d1e1aac07489b5054a2e8c0178c211d31006e00380ab004e285c1528d5f297e014a005c009001600642cf85a70bc2001c32a800d00960e6c1cc8bd30cc6046400d84a90246015427f852d03824c2c02785830a3e008c146824f04ca073c9af8e0680ab17c4a4d404b8012006406b80070caa012c1f792cd0e26013c055404b80960774379861f233d012e006868f0032002406b80cb03b6001c44c806b236a012c055802711d60424028c2ff1601002e004800d0016103c77f83990032076c06b8181259a025460383bf07de032c2ee85d70b7202ac123919b020e080a027c00901ae00340178027054a357c061801587d61b04029400b809600542ee804b002a0034027865d0bee01548a28bcf0bae003400c8029040a16e446084c118ea002c640805080ab00241e283c70856104c0ee81db023e06742ee85d72b39013e006804b002a046433185ed0bde187430f8019005217742eb80550a4e002406b9145009e08142dc88c10982029463a82cf02ed013e3678ce70f6654040c54015801a0064027861f00aa10d400a83bb13d64d7a02ac00d0822104c9af80f700a1013e04a800d00320e6c5e780150822104c07280f7269205da00ac095001a198c95d84a90012006406b839b086a04641dd83ef280e0b440659349002a00bc6298c2e80971904004800d040e1972021c04f06dd006e24f800d0cc50026025800d0cc6012c2c480090b8e005c27a849f0952041436c86df11a5002600c80430096003425b800900360e641cd85890b9a17249a383f104ee00b404e40438096003425b801b07360e640218009190205f463380510e82034403391ed114e314c139802f1b29010e322923b0f6654041b54009801a012c00d839b073212dc2c48c670012010c9a48ed300a248ec63b405182ee4aec1694043801a012c00d839b02fa12dc2c481cf154e4aec02188a7131e413484582591ca1010e2c48aa700960e6c1cc84b718ce00bc078401b809612dc2c481dd00a2191400d80430de5006e02580510c8a12dc00d92e30de5006e02580510c8a003425b8c672532019c00d40518096003432e861f0b1212dc0ed81850d9e1bca027c0ff131d012e2c4804f008e012c016934729464df40df803327d24f8463b8a1a8097013c006804b014e02cc0c280d48097013c019805d000211942c4804b03ae058c01b805102c1012e027805d006601542c48533033e06fc02b802f009601c202ec00108ca16242e685c7002e13d44a39581037e24f202bc589008e02aa02ac4ab184d013e02e804f0732162402a8bf526fa1e0402b81c1092e15a202ac055009e0e6c02e92d9073200bc7b88dd104da3e5202ec04f0732162428381b680ab0064055404f80aa01742c481db030a077408f80190052319c2e6800d009e17249a383f1005a051476a91bf010207e4208855b036e2f5c98c8da2809f047c2e68161008a010c0db855b009e379a02ec58903b606140ee814d00b9017e0d88ec480bb13d42e6804f02421bca02bc0450cca118a02ac39b00a35264024404d97ae3b9a024c019009a012402840538e0e2db2028c00d0d5631d45eb8ec4809b)) (q (ReplayFast.packedGroup 6 0x529401e891707aa0c848aa9153242a057c00186f9062201bc29294a311a650dc00b8359006d0026007801b001600542528008802b003c00d8bb10016007c5c5830100421dac00180150af202a41c2810b157d0086007801b17622e2c180868f04162c1200fc01b003e008400d924929d22b3c310876a8043006c00788bd167d002e007801b097a002c0108025115e2cfa012c01b29d252fc52540218036007e25e88af1681002e007801b000e002c5d88945160a007c5c580fb0f2600e455f401f801e006c0008bb100522d54004866919f21cbc0688ce316f1002e007801b0032001c0578029037a213ca2593610cea1d9458087a504fa002c5c383ef253245ac01f8b55018e47e430083572915002e66a801a800f003c00d84bd14e229d433c801f001629741478403000e28da005c00f0036000453884bd00522d546b586ad001628dc67186690e5e295a00fc00f00321a3c0658c531ced006e0078019136a26b400d80ab1372129400f86790b8225bc4cc83e50ad61c7a00dc019134a003c00c89ad136a27044dc4017893a06da008c0050aa500362bc924915cd002e34c86790f5a040485f83a90871001e01288df07be1e5c41f874319aa037477f82f91a4e295a000c0190b9a001c00780190b9e00040b2800b136a32844b740018032002c00080350b9e00ac00c85d7136a000434c8f450d56454c9ba89790d223d0a005c5cd0b9e174c006801718c21c4c005829d002211946078052802f006400685d30bae000401a80050b9e103c3b0801723aa3b4ca3784930f62056200bc00d002e009c00c80010bae1d842e9800526ea006c01094b5242e04d49a394c0803700042eb85d3013600d2006c019002e00342e985d7000200142e685cf0b4e2a240cb873106c61d840228121004e0b4c8a991cd1a69005e00685d7000200142e685cf002e2a240cb835f0ec247ec022937d0035009e2e786ab1722017a00dc019000200142e685cf0e62521c21a83ef0189005e2e985d70b9a000401a8005002e124c0248005081e1d8421a83f102b9005e2e985d7002e1734250929e801b175c04a80008017000400285cd0b9e00b2000c01b0032009c005800d136a1034000877710964e6a000c019004e002c00689b5081a173c10481650001009e07c800b001a2e1c00c800b001a173406b80d90fb635ac07d8ba28017003c00c800b00361734003942910de267a005c01900361734003800b0e4a212c3bb8019112228a407c895280170064013800b0b9a173c381802f071a0de41eb89f9061a0dd420a803a805f00bc019816500364be400c801b01b215aa017c027005e3af400c80270b9a001c29a8ebe805f009c017403b89b606c40264033803217340038703004e002c2e7803300821aac0d88bd7007614fc77c4041a5e6018201dc0190b9e1aac0d88bd71d6500ce00c87030016173400385d305cd009e00c800b0b9a001c2e780f723aa3b4c398803300820b2494082cd058a306c007803b1aae4bcc05d80610162009a020c0190066002c2e685cf0e620de4007803b81a2006c2e68a550fb61a6415240338032173400587130b9e1cc407b803b082a04a401982d08077006400585cd0e26173c07b800f040e3b4c2d68241047e022c5e787b9242500ce00c85cf01ee17343898415059a05aa017c5d51d95006e2e78aa50bae173c00d800f1575006e00c950912dd002e2e980190b9a001c2eb800b002e006c2e785cd0089006e00c800b0bae173c2e680070096065c1b380408017006400980dd0bae173c00d800b0b9a001c250804b0e6215747e980b50181006e00780190016173c2d685ab074e0e9417b83f5268a00cc01d80428017013c017800b0b9a173c2eb84a1026a329c00c85cd0035013e010802e801717342c6800a805f03bc2eb802f0097026c06e402f803200bc2e9859d0b4e003c27584a90a4e0ca4294402f8ba6175c00c802f0b9e17340cb8367000e169c02589d323fe01b4020402f8b9a173c2ce85a70a5200bc0db404b8032173c2e6819706ce001c02085cd0b9e2a24313849708bd012600c80350c2a02dc630819300ea3702023c3fb1881011600c94b51ab5010e00c82368077119c00c81f28073034467c4037882a45dc8bc8425079210ca01ac00501b900ce01e817b03223b62017c06d23fd00b63898304804f415c285905e80430064049400b8016044a00ec00501ba01d45348b4f174a0e443af86a122a205943b18b9d0c2a1dbc55888912996137c7678b2c802b07943f682c680030004002800d002a164c26e86631bb601e44d282fd1f29005600081db06fe001400683b5002a100400e830102ce109c0d3401d937e258200ac005001a2e1c13c89a48003006400283b5002a00cc0eb812d000201cc0068021170e26945be8a5d05fe0072010c021136a2e8c011cabb01f629c2010c2fd004225bc4d6896103e20502010c2fd0042025c51b402182ce0076057810f03dd00562ef80148003006495185cf04260edc00e800d000213aa00ec5c9005a3b52000ceff0b26128400085330a0500062e7800d019e3bfc3348d49000a2f9c01980070002008400e82fd05c500762c9819f00390086002800d1dfe26d40818030803b119400e802108d21a5c318908280431ef43f9847b125d007602d80591ea1005601d8019002a12842c9801b800e) (q (ReplayFast.packedGroup 3 0x31d40688ba32976441448c40018036006400083ef0c2a31d425281e70e5e049400e40058036000c0028ba507be53c2002c00f1746000e00d8019001e000c06e80050022002477f820f0062001c0058b8a800f003c00c801b00060374002801100123bfc1078031297e001c012400b803629d40238b788013006c0048a75171603ec55f40098036003c00488df14ba06f45c340098036002414781528013006c00780228007006c00780090016007c00184a50af20034396868f1a2614047f04003801e000400d800b003e17240cf802900061cb42f084b50025000e0078001003217240b681e526fa4d1c1f88411085e) (ReplayFast.packedGroup 1 0x6000401a4003800a000c5be4001801e006c0018ba3000203e45584001801e006c014800500062df45d184a50c6e0004007801b16da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31159 : (runProg 6 (evenMask 217) (s31159,get4 s31159 0) p31159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31159 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R Z7506 u88 88),(R u1 Z5 1)⟩,⟨(R Z721 u80 80),Z4991,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6054 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),Z6812,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z174,(R (R Z4111 u60 60) u124 124),(R Z7673 u88 88),Z174⟩,⟨(R u93 Z1077 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z6278,Z1822,Z1822⟩,⟨Z2754,(R Z6947 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z356,Z4576,Z356,Z356⟩,⟨Z1221,(R (R Z5503 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2136,(R Z6452 u88 88),Z2136,Z2136⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7169 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z546,(R Z4811 u126 126),Z546,Z546⟩,⟨Z1414,(R (R Z5735 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u112 Z2269 112),Z6680,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3525,(R (R Z7412 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,Z7550,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5039 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u64 64),Z6118,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2553 113),Z6833,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4194,Z7723,(R u65 Z232 65)⟩,⟨Z1138,(R (R Z5255 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u104 Z1851 104),(R (R Z6321 u16 16) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6995,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4660,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,Z5536,Z1336,Z1336⟩,⟨Z2176,Z6496,Z2176,Z2176⟩,⟨(R Z3183 u61 61),(R Z7229 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z567,Z4852,Z567,Z567⟩,⟨(R Z1462 u124 124),(R (R (R Z5804 u60 60) u102 102) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3613,(R (R Z7434 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,Z7601,(R u65 Z68 65)⟩,⟨Z980,(R (R Z5099 u60 60) u124 124),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z6867,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z4331,(R Z7765 u64 64),Z287⟩,⟨Z1170,Z5418,Z1170,Z1170⟩,⟨(R (R Z1920 u102 102) u103 103),Z6350,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7076 u16 16) u80 80),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z492,Z4733,Z492,Z492⟩,⟨Z1358,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1358,Z1358⟩,⟨(R Z2210 u47 47),Z6560,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3337,(R (R Z7301 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z594,Z4909,Z594,Z594⟩,⟨(R u93 Z1489 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3653,(R (R Z7455 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R (R Z7642 u64 64) u88 88),(R u65 Z117 65)⟩,⟨(R u20 Z999 20),(R (R Z5154 u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1762,(R Z6232 u64 64),Z1762,Z1762⟩,⟨(R (R Z2678 u84 84) u124 124),Z6894,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z321,(R (R Z4458 u60 60) u124 124),Z7830,Z321⟩,⟨Z1205,(R Z5455 u102 102),Z1205,Z1205⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),Z6410,(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,⟨(R u113 Z2927 113),(R Z7109 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z510,(R (R Z4765 u60 60) u124 124),Z510,Z510⟩,⟨Z1393,(R (R Z5660 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2235,Z6632,Z2235,Z2235⟩,⟨Z3434,(R Z7352 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4962,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z6008,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u112 (R Z2484 u80 80) 112),(R (R Z6790 u16 16) u80 80),(R u112 (R Z2484 u80 80) 112),(R u112 (R Z2484 u80 80) 112)⟩,⟨Z3712,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7513,(R u65 Z19 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z5003 u102 102),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1567 29),Z6068,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R Z6817 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z185,Z4131,(R (R Z7681 u64 64) u88 88),Z185⟩,⟨Z1107,Z5225,Z1107,Z1107⟩,⟨Z1832,(R (R Z6296 u16 16) u80 80),Z1832,Z1832⟩,⟨(R (R Z2781 u102 102) u126 126),Z6954,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4583 u126 126),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1286 93),(R Z5512 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R Z6460 u88 88),Z2150,Z2150⟩,⟨(R Z3023 u60 60),Z7181,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z551,Z4816,Z551,Z551⟩,⟨Z1419,(R Z5748 u126 126),Z1419,Z1419⟩,⟨(R u112 Z2275 112),Z6701,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3531,(R (R Z7421 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7557,(R u1 Z39 1)⟩,⟨Z908,(R (R Z5051 u60 60) u124 124),Z908,Z908⟩,⟨(R (R Z1632 u16 16) u64 64),Z6126,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z6841,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z4206,Z7735,Z247⟩,⟨(R Z1143 u88 88),Z5273,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1856 104),(R (R Z6328 u16 16) u80 80),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7016,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4680,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,(R (R Z5548 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2184,Z6518,Z2184,Z2184⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7239,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z574,(R (R Z4865 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1468 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6737,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3619,(R (R Z7439 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3884,Z7620,Z87⟩,⟨(R Z985 u84 84),Z5109,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),Z6871,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4336 u102 102),Z7780,(R Z296 u102 102)⟩,⟨Z1191,Z5424,Z1191,Z1191⟩,⟨(R Z1946 u40 40),Z6362,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2871,(R (R Z7080 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z498,Z4738,Z498,Z498⟩,⟨Z1369,Z5611,Z1369,Z1369⟩,⟨Z2217,Z6574,Z2217,Z2217⟩,⟨Z3359,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z601,(R (R Z4918 u60 60) u124 124),Z601,Z601⟩,⟨(R u93 Z1493 93),Z5980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u112 (R u109 Z2359 109) 112),Z6773,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3672,(R (R Z7468 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4042 u126 126),(R Z7647 u88 88),(R u65 Z127 65)⟩,⟨(R u20 Z1003 20),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1789,Z6242,Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z4500,(R Z7841 u64 64),Z332⟩,⟨Z1209,(R Z5462 u126 126),Z1209,Z1209⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6422,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u113 Z2939 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z519,Z4773,Z519,Z519⟩,⟨Z1401,(R Z5674 u102 102),Z1401,Z1401⟩,⟨Z2239,Z6644,Z2239,Z2239⟩,⟨Z3455,Z7386,Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4968,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z6016,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2502 49),(R Z6794 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3719,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,Z7522,(R u65 Z23 65)⟩,⟨(R Z772 u80 80),(R (R Z5009 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z6080,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R Z6822 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4156 u102 102),(R (R Z7687 u64 64) u88 88),(R Z191 u84 84)⟩,⟨Z1116,Z5231,Z1116,Z1116⟩,⟨(R Z1839 u40 40),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6975 u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z380,(R Z4607 u102 102),Z380,Z380⟩,⟨Z1304,Z5525,Z1304,Z1304⟩,⟨Z2157,(R Z6472 u88 88),Z2157,Z2157⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7195 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4823 u60 60) u124 124),Z557,Z557⟩,⟨(R u20 Z1427 20),Z5768,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2283,Z6714,Z2283,Z2283⟩,⟨Z3543,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7571 u88 88),(R u1 Z44 1)⟩,⟨(R Z930 u84 84),Z5062,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1654 u88 88),Z6142,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),(R Z6847 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,(R Z4219 u102 102),Z7748,Z263⟩,⟨(R Z1147 u88 88),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1860,(R (R Z6334 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2840,(R (R Z7038 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z472,(R (R Z4710 u60 60) u124 124),Z472,Z472⟩,⟨Z1350,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1350,Z1350⟩,⟨Z2188,Z6533,Z2188,Z2188⟩,⟨Z3318,(R Z7277 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z581,(R (R Z4886 u60 60) u124 124),Z581,Z581⟩,⟨(R u29 Z1477 29),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6742,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3635,(R (R Z7446 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3975,(R Z7629 u64 64),(R u1 Z99 1)⟩,⟨(R u20 Z991 20),(R (R Z5124 u60 60) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1735,Z6200,Z1735,Z1735⟩,⟨(R u113 Z2617 113),Z6878,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,(R (R Z4359 u60 60) u124 124),Z7785,Z300⟩,⟨(R Z1196 u88 88),(R Z5429 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1950 u40 40),Z6382,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2878 104),Z7084,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z502,Z4747,Z502,Z502⟩,⟨Z1381,(R (R Z5623 u102 102) u126 126),Z1381,Z1381⟩,⟨Z2222,Z6584,Z2222,Z2222⟩,⟨Z3385,(R Z7320 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z611,Z4926,Z611,Z611⟩,⟨(R u93 Z1497 93),Z5988,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3679,(R (R Z7472 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z139,Z4067,(R Z7654 u88 88),Z139⟩,⟨(R u20 Z1007 20),(R (R Z5187 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1812 u103 103),Z6252,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2726 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z347,Z4537,Z347,Z347⟩,⟨(R u20 Z1213 20),(R Z5475 u102 102),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2089 45),Z6430,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2965,Z7130,Z2965,Z2965⟩⟩,⟨⟨Z536,(R Z4782 u126 126),Z536,Z536⟩,⟨Z1406,(R (R Z5690 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2244,Z6656,Z2244,Z2244⟩,⟨Z3462,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z694 u16 16),Z4975,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),(R Z6028 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3726,Z7494,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,Z7536,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),(R Z6098 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),(R Z6826 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4178 u60 60) u124 124),Z7703,(R u1 Z201 1)⟩,⟨Z1120,Z5247,Z1120,Z1120⟩,⟨Z1847,(R (R Z6310 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u63 (R u39 Z2795 39) 63),(R Z6980 u88 88),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4612 u60 60) u102 102) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1327,(R Z5530 u126 126),Z1327,Z1327⟩,⟨Z2166,(R Z6484 u88 88),Z2166,Z2166⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z562,(R (R Z4835 u60 60) u124 124),Z562,Z562⟩,⟨Z1445,(R (R (R Z5786 u60 60) u124 124) u126 126),Z1445,Z1445⟩,⟨(R u45 Z2306 45),Z6722,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3575,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R Z7576 u88 88),(R u65 Z64 65)⟩,⟨Z934,Z5088,Z934,Z934⟩,⟨(R (R Z1658 u80 80) u88 88),Z6152,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z6854,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,(R Z4246 u126 126),(R Z7758 u64 64),Z276⟩,⟨Z1155,(R (R Z5300 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1864,(R (R Z6342 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2853,(R (R Z7071 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z486,(R Z4715 u126 126),Z486,Z486⟩,⟨Z1354,Z5573,Z1354,Z1354⟩,⟨Z2199,Z6544,Z2199,Z2199⟩,⟨Z3326,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z589,(R (R (R Z4901 u60 60) u124 124) u126 126),Z589,Z589⟩,⟨(R u93 Z1485 93),Z5960,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6753,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3644,(R (R Z7450 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R Z7636 u88 88),(R u1 Z103 1)⟩,⟨(R u20 Z995 20),Z5141,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1758,Z6212,Z1758,Z1758⟩,⟨(R Z2649 u60 60),Z6887,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u39 Z309 39),Z4407,(R Z7793 u64 64),(R u39 Z309 39)⟩,⟨Z1200,Z5439,Z1200,Z1200⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z6402 u88 88),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨Z2893,Z7101,Z2893,Z2893⟩⟩,⟨⟨Z506,Z4754,Z506,Z506⟩,⟨Z1389,(R Z5648 u126 126),Z1389,Z1389⟩,⟨Z2229,Z6594,Z2229,Z2229⟩,⟨Z3417,(R (R Z7342 u64 64) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z615,(R Z4935 u126 126),Z615,Z615⟩,⟨(R u29 Z1501 29),Z5996,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u112 (R u104 Z2472 104) 112),(R (R Z6786 u16 16) u80 80),(R u112 (R u104 Z2472 104) 112),(R u112 (R u104 Z2472 104) 112)⟩,⟨Z3684,(R (R Z7476 u16 16) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4087 u102 102),(R Z7668 u88 88),(R u20 Z160 20)⟩,⟨(R u29 Z1044 29),Z5211,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z6268,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2748,(R (R Z6943 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R Z351 u103 103),(R Z4547 u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1217,(R (R Z5491 u60 60) u124 124),Z1217,Z1217⟩,⟨(R u109 Z2116 109),Z6440,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7141,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z542,(R Z4804 u102 102),Z542,Z542⟩,⟨Z1410,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1410,Z1410⟩,⟨(R (R Z2263 u48 48) u60 60),Z6668,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3467,(R (R Z7406 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z715,Z4980,Z715,Z715⟩,⟨Z1553,(R (R Z6044 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6806 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3735,(R Z7500 u64 64),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R Z7507 u88 88),(R u1 Z6 1)⟩,⟨Z722,Z4998,Z722,Z722⟩,⟨(R u29 Z1564 29),(R Z6056 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6813,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,(R Z4115 u126 126),(R Z7674 u88 88),Z176⟩,⟨(R u93 Z1082 93),(R Z5220 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z6284,Z1826,Z1826⟩,⟨Z2757,Z6950,Z2757,Z2757⟩⟩,⟨⟨Z359,(R (R Z4577 u60 60) u124 124),Z359,Z359⟩,⟨Z1225,(R Z5504 u126 126),Z1225,Z1225⟩,⟨Z2144,(R Z6454 u88 88),Z2144,Z2144⟩,⟨Z2999,Z7170,Z2999,Z2999⟩⟩,⟨⟨Z547,Z4813,Z547,Z547⟩,⟨(R u20 Z1415 20),Z5739,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2270,(R Z6688 u64 64),Z2270,Z2270⟩,⟨Z3527,(R (R Z7414 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,Z7552,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5043,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6120,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6834,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4195,Z7730,(R u65 Z233 65)⟩,⟨Z1139,Z5264,Z1139,Z1139⟩,⟨Z1852,(R (R Z6322 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7002,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4663 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5538,Z1341,Z1341⟩,⟨Z2177,Z6500,Z2177,Z2177⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7235 u88 88),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,Z4855,Z568,Z568⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z5811 u60 60) u102 102) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z6734,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3614,(R (R Z7435 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7612,(R u65 Z69 65)⟩,⟨Z981,Z5103,Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6174 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6868 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z4332,Z7776,Z290⟩,⟨Z1172,Z5419,Z1172,Z1172⟩,⟨Z1941,(R Z6354 u88 88),Z1941,Z1941⟩,⟨Z2867,(R (R Z7077 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z495,Z4734,Z495,Z495⟩,⟨Z1359,(R (R Z5595 u60 60) u124 124),Z1359,Z1359⟩,⟨(R Z2211 u47 47),Z6564,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3339,(R (R Z7302 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z595,Z4910,Z595,Z595⟩,⟨(R u93 Z1490 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z6768,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3654,(R (R Z7456 u16 16) u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4038 u60 60) u124 124),(R Z7643 u88 88),(R u65 Z118 65)⟩,⟨(R u20 Z1000 20),(R Z5158 u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1763 u102 102),(R (R Z6234 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6895,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z328,(R (R Z4459 u60 60) u124 124),(R Z7836 u64 64),Z328⟩,⟨(R u20 Z1206 20),Z5457,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6412,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u113 Z2928 113),(R Z7111 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z511,Z4769,Z511,Z511⟩,⟨Z1394,Z5666,Z1394,Z1394⟩,⟨Z2236,Z6636,Z2236,Z2236⟩,⟨Z3451,Z7364,Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4963 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z6010,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3713,(R (R Z7484 u16 16) u80 80),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,Z7516,(R u65 Z20 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z5005,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6074,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),(R Z6818 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4151,(R Z7682 u88 88),(R Z188 u84 84)⟩,⟨Z1108,(R Z5226 u102 102),Z1108,Z1108⟩,⟨Z1833,(R (R Z6298 u16 16) u80 80),Z1833,Z1833⟩,⟨(R Z2782 u126 126),(R Z6959 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4595 u102 102),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u93 Z1287 93),Z5515,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,(R Z6466 u88 88),Z2151,Z2151⟩,⟨Z3041,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z554,(R Z4817 u102 102),Z554,Z554⟩,⟨(R u20 Z1421 20),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2277,Z6704,Z2277,Z2277⟩,⟨Z3536,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3855,Z7564,(R u1 Z40 1)⟩,⟨Z926,(R Z5052 u126 126),Z926,Z926⟩,⟨Z1639,Z6130,Z1639,Z1639⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,Z4207,Z7736,Z256⟩,⟨(R Z1144 u88 88),(R (R Z5274 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1857 104),(R (R Z6330 u16 16) u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7017,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z455,(R (R Z4683 u60 60) u124 124),Z455,Z455⟩,⟨Z1347,(R Z5552 u102 102),Z1347,Z1347⟩,⟨Z2185,Z6524,Z2185,Z2185⟩,⟨(R u112 Z3310 112),Z7241,(R u112 Z3310 112),(R u112 Z3310 112)⟩⟩,⟨⟨Z575,(R Z4872 u102 102),Z575,Z575⟩,⟨(R u29 Z1470 29),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6738,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3620,(R (R Z7441 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7622 u64 64),Z88⟩,⟨(R Z986 u84 84),(R (R Z5112 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,(R Z6186 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z6872,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4343,Z7782,(R Z297 u102 102)⟩,⟨Z1192,Z5425,Z1192,Z1192⟩,⟨(R Z1947 u40 40),Z6366,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 Z2872 104),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z499,Z4740,Z499,Z499⟩,⟨Z1370,(R (R Z5614 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2218,Z6576,Z2218,Z2218⟩,⟨Z3372,Z7311,Z3372,Z3372⟩⟩,⟨⟨Z605,(R Z4919 u126 126),Z605,Z605⟩,⟨(R u93 Z1494 93),(R Z5982 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),(R Z6778 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3674,(R (R Z7469 u16 16) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4043 u126 126),(R Z7648 u88 88),(R u65 Z128 65)⟩,⟨(R u20 Z1004 20),(R (R Z5163 u102 102) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1799,Z6244,Z1799,Z1799⟩,⟨(R u113 Z2713 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,(R (R Z4502 u60 60) u124 124),(R Z7845 u64 64),Z334⟩,⟨Z1210,Z5467,Z1210,Z1210⟩,⟨(R u104 (R (R Z2079 u102 102) u103 103) 104),Z6424,(R u104 (R (R Z2079 u102 102) u103 103) 104),(R u104 (R (R Z2079 u102 102) u103 103) 104)⟩,⟨Z2942,Z7122,Z2942,Z2942⟩⟩,⟨⟨Z522,(R Z4775 u102 102),Z522,Z522⟩,⟨Z1402,(R Z5676 u102 102),Z1402,Z1402⟩,⟨Z2240,Z6648,Z2240,Z2240⟩,⟨Z3456,Z7393,Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4969,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z6020,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z6795,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3722,(R Z7489 u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,Z7532,(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R Z5010 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z6082,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R Z6823 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4163,Z7688,(R Z192 u84 84)⟩,⟨Z1117,(R (R Z5232 u60 60) u124 124),Z1117,Z1117⟩,⟨(R Z1840 u40 40),(R (R Z6305 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6976 u88 88),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4608 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1307,Z5526,Z1307,Z1307⟩,⟨Z2158,(R Z6474 u88 88),Z2158,Z2158⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7196 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z559,(R Z4824 u126 126),Z559,Z559⟩,⟨(R u20 Z1430 20),(R (R Z5771 u60 60) u124 124),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u112 Z2286 112),(R (R Z6716 u16 16) u80 80),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3551,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7572 u88 88),(R u1 Z45 1)⟩,⟨(R Z931 u84 84),(R Z5064 u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1655 u80 80),Z6144,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),Z6849,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z4239,Z7749,Z267⟩,⟨Z1148,(R (R Z5283 u102 102) u126 126),Z1148,Z1148⟩,⟨(R u104 Z1861 104),(R (R Z6336 u16 16) u80 80),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2841,Z7064,Z2841,Z2841⟩⟩,⟨⟨Z475,(R (R Z4711 u60 60) u124 124),Z475,Z475⟩,⟨Z1351,Z5566,Z1351,Z1351⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨Z3319,Z7280,Z3319,Z3319⟩⟩,⟨⟨Z585,(R (R Z4891 u60 60) u124 124),Z585,Z585⟩,⟨(R u29 Z1480 29),Z5954,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2324 109),Z6744,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3639,(R (R Z7447 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3982,Z7630,(R u1 Z100 1)⟩,⟨(R u20 Z992 20),(R Z5129 u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1736,Z6206,Z1736,Z1736⟩,⟨Z2626,Z6879,Z2626,Z2626⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z4360 u60 60) u124 124),(R Z7786 u64 64),(R u39 Z304 39)⟩,⟨(R Z1197 u88 88),(R Z5434 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1990 39),Z6384,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u104 Z2880 104),Z7089,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z503,(R (R Z4748 u60 60) u124 124),Z503,Z503⟩,⟨Z1382,(R (R Z5635 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2223,Z6586,Z2223,Z2223⟩,⟨Z3392,(R Z7332 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z612 u80 80),(R Z4928 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),Z5990,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u112 (R u104 Z2466 104) 112),(R (R Z6782 u16 16) u80 80),(R u112 (R u104 Z2466 104) 112),(R u112 (R u104 Z2466 104) 112)⟩,⟨Z3680,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,Z4071,(R Z7655 u88 88),Z141⟩,⟨(R u20 Z1008 20),(R Z5188 u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1813 u103 103),Z6256,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2731,(R (R Z6939 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z348 u103 103),Z4539,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u20 Z1214 20),(R Z5477 u102 102),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u45 Z2096 45),Z6434,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2967 u60 60),Z7131,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z537,Z4799,Z537,Z537⟩,⟨Z1407,Z5694,Z1407,Z1407⟩,⟨Z2246,Z6658,Z2246,Z2246⟩,⟨Z3463,(R (R Z7400 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4976 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z6030,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3729,Z7495,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,Z7537,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5027 u102 102) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u127 127),Z6106,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2550 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4179 u60 60) u124 124),Z7716,(R u65 Z221 65)⟩,⟨Z1121,Z5248,Z1121,Z1121⟩,⟨Z1848,(R (R Z6312 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u63 Z2796 63),Z6987,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z406,(R (R Z4614 u102 102) u126 126),Z406,Z406⟩,⟨Z1328,Z5532,Z1328,Z1328⟩,⟨Z2170,(R Z6488 u88 88),Z2170,Z2170⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z563,(R Z4840 u102 102),Z563,Z563⟩,⟨Z1451,(R Z5796 u102 102),Z1451,Z1451⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6724,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3589,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R (R Z7577 u64 64) u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z941 20),(R Z5093 u102 102),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6154,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6855 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,(R Z4247 u126 126),Z7759,Z281⟩,⟨Z1158,(R (R Z5307 u60 60) u124 124),Z1158,Z1158⟩,⟨Z1868,(R (R Z6344 u16 16) u80 80),Z1868,Z1868⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7072 u16 16) u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z488,(R (R (R Z4722 u60 60) u124 124) u126 126),Z488,Z488⟩,⟨Z1355,(R (R Z5574 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2203,Z6546,Z2203,Z2203⟩,⟨Z3327,(R (R Z7296 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z590 u16 16),Z4904,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1486 93),Z5962,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6757,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3645,(R (R Z7451 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4015 u102 102),(R Z7637 u88 88),(R u1 Z104 1)⟩,⟨(R u20 Z996 20),Z5144,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1759 u102 102),Z6216,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2675 u124 124),(R Z6889 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4410 u60 60) u124 124),Z7794,(R u39 Z310 39)⟩,⟨(R u20 Z1202 20),(R (R Z5440 u60 60) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R Z6404 u88 88),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u49 Z2895 49),Z7103,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z507,Z4755,Z507,Z507⟩,⟨Z1390,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1390,Z1390⟩,⟨Z2230,Z6596,Z2230,Z2230⟩,⟨Z3422,Z7344,Z3422,Z3422⟩⟩,⟨⟨(R Z616 u80 80),Z4952,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),Z6002,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u112 Z2473 112),(R (R Z6787 u16 16) u80 80),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3688,(R (R Z7477 u16 16) u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4095,(R Z7669 u88 88),(R u20 Z161 20)⟩,⟨Z1065,(R Z5213 u102 102),Z1065,Z1065⟩,⟨Z1818,Z6270,Z1818,Z1818⟩,⟨Z2749,(R (R Z6944 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R Z352 u103 103),(R Z4555 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1218 20),Z5495,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2121 109),Z6444,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7152,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z543,Z4806,Z543,Z543⟩,⟨Z1411,(R (R Z5714 u60 60) u124 124),Z1411,Z1411⟩,⟨(R Z2266 u60 60),(R Z6672 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3495,(R (R Z7408 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z718 u80 80),Z4987,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),Z6046,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6807,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3737,(R Z7501 u88 88),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7509 u88 88),(R u1 Z9 1)⟩,⟨Z724,(R (R Z4999 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1565 29),Z6058,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),Z6815,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z4122,(R (R Z7677 u64 64) u88 88),Z178⟩,⟨(R u93 Z1083 93),Z5223,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z6288,Z1827,Z1827⟩,⟨Z2764,Z6952,Z2764,Z2764⟩⟩,⟨⟨Z365,(R (R Z4579 u60 60) u124 124),Z365,Z365⟩,⟨(R u29 Z1255 29),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,(R Z6456 u88 88),Z2145,Z2145⟩,⟨(R u63 Z3011 63),(R (R Z7173 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z548,Z4814,Z548,Z548⟩,⟨Z1416,(R (R Z5740 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2272,(R Z6697 u64 64),Z2272,Z2272⟩,⟨Z3528,(R (R Z7417 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z7554,Z35⟩,⟨Z883,(R (R Z5044 u60 60) u124 124),Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6122 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6838 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4196,(R Z7731 u64 64),(R u65 Z239 65)⟩,⟨Z1140,(R (R Z5265 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1854,(R (R Z6324 u16 16) u80 80),Z1854,Z1854⟩,⟨Z2817,Z7003,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4664 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5539 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2180,Z6508,Z2180,Z2180⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7237 u64 64) u88 88),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z569,(R (R Z4856 u60 60) u124 124),Z569,Z569⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z6735,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3615,(R (R Z7437 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z7614,(R u65 Z70 65)⟩,⟨(R Z983 u84 84),(R Z5106 u102 102),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6176 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z6869,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z294,(R Z4333 u102 102),Z7777,Z294⟩,⟨Z1186,Z5420,Z1186,Z1186⟩,⟨Z1943,(R Z6356 u88 88),Z1943,Z1943⟩,⟨Z2868,(R (R Z7078 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z496,Z4736,Z496,Z496⟩,⟨Z1360,Z5601,Z1360,Z1360⟩,⟨(R Z2212 u47 47),(R Z6566 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3341,(R (R Z7303 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4912 u102 102),Z599,Z599⟩,⟨(R u93 Z1491 93),Z5974,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z6769,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3656,(R (R Z7459 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4039 u60 60) u124 124),(R Z7645 u88 88),(R u65 Z125 65)⟩,⟨(R u20 Z1001 20),(R Z5159 u102 102),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1765,(R (R Z6236 u16 16) u80 80),Z1765,Z1765⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6902 u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z329,Z4475,Z7838,Z329⟩,⟨(R u20 Z1207 20),Z5460,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6414,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u113 Z2933 113),(R Z7112 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4770,Z512,Z512⟩,⟨Z1395,(R (R Z5669 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2237,Z6637,Z2237,Z2237⟩,⟨Z3452,Z7377,Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4964 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z6012,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3716,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,Z7517,(R u65 Z21 65)⟩,⟨(R Z750 u47 47),Z5006,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6076,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2524 49),(R Z6819 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z4152,(R Z7683 u88 88),Z189⟩,⟨Z1111,Z5228,Z1111,Z1111⟩,⟨Z1834,(R (R Z6300 u16 16) u80 80),Z1834,Z1834⟩,⟨(R Z2783 u102 102),(R Z6971 u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4596 u102 102),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u93 Z1292 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,(R Z6468 u88 88),Z2152,Z2152⟩,⟨Z3045,(R (R Z7191 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z555,Z4819,Z555,Z555⟩,⟨(R u20 Z1424 20),(R Z5757 u102 102),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u112 Z2279 112),(R Z6708 u64 64),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3538,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7567 u88 88),(R u1 Z42 1)⟩,⟨Z927,(R (R (R Z5054 u60 60) u124 124) u126 126),Z927,Z927⟩,⟨Z1645,Z6134,Z1645,Z1645⟩,⟨Z2574,Z6843,Z2574,Z2574⟩⟩,⟨⟨Z261,Z4215,Z7738,Z261⟩,⟨(R Z1145 u88 88),(R Z5279 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1858,(R (R Z6332 u16 16) u80 80),Z1858,Z1858⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7021 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R Z4687 u126 126),Z459,Z459⟩,⟨Z1348,(R Z5553 u102 102),Z1348,Z1348⟩,⟨Z2186,Z6528,Z2186,Z2186⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7242,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z579,(R (R (R Z4873 u60 60) u102 102) u124 124),Z579,Z579⟩,⟨(R u29 Z1474 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z6739,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3632,(R (R Z7442 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,Z7627,(R u1 Z89 1)⟩,⟨Z988,Z5116,Z988,Z988⟩,⟨Z1723,(R Z6188 u88 88),Z1723,Z1723⟩,⟨(R u113 Z2615 113),(R Z6873 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4356,Z7783,(R Z298 u102 102)⟩,⟨Z1193,Z5427,Z1193,Z1193⟩,⟨(R Z1948 u40 40),Z6374,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2874 104),Z7082,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z500,(R Z4742 u102 102),Z500,Z500⟩,⟨Z1376,(R Z5621 u102 102),Z1376,Z1376⟩,⟨Z2219,Z6578,Z2219,Z2219⟩,⟨Z3375,Z7313,Z3375,Z3375⟩⟩,⟨⟨Z606,Z4922,Z606,Z606⟩,⟨(R u93 Z1495 93),(R Z5984 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u112 (R u109 Z2409 109) 112),(R (R Z6779 u16 16) u80 80),(R u112 (R u109 Z2409 109) 112),(R u112 (R u109 Z2409 109) 112)⟩,⟨Z3675,(R (R Z7470 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R (R Z7651 u64 64) u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z1005 20),(R (R Z5175 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1800,(R Z6246 u88 88),Z1800,Z1800⟩,⟨(R u113 Z2714 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,(R (R Z4503 u60 60) u124 124),Z7849,Z340⟩,⟨Z1211,(R (R Z5470 u60 60) u124 124),Z1211,Z1211⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨Z2946,Z7124,Z2946,Z2946⟩⟩,⟨⟨Z531,Z4777,Z531,Z531⟩,⟨Z1404,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1404,Z1404⟩,⟨Z2241,(R Z6652 u64 64),Z2241,Z2241⟩,⟨Z3458,Z7395,Z3458,Z3458⟩⟩,⟨⟨Z671,(R Z4970 u102 102),Z671,Z671⟩,⟨(R u93 Z1527 93),Z6022,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3724,Z7490,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,Z7533,(R u65 Z25 65)⟩,⟨(R Z774 u80 80),Z5014,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),Z6084,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R Z6824 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4175,Z7698,(R Z193 u84 84)⟩,⟨Z1118,(R (R Z5244 u60 60) u124 124),Z1118,Z1118⟩,⟨(R Z1844 u40 40),(R (R Z6306 u16 16) u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2787,(R Z6977 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1322,Z5528,Z1322,Z1322⟩,⟨Z2159,(R Z6476 u88 88),Z2159,Z2159⟩,⟨(R Z3049 u124 124),(R (R Z7197 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z560,(R Z4829 u102 102),Z560,Z560⟩,⟨Z1440,Z5775,Z1440,Z1440⟩,⟨(R Z2292 u124 124),(R Z6719 u88 88),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3566,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R Z7574 u88 88),(R u65 Z62 65)⟩,⟨(R Z932 u84 84),Z5067,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6146,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,(R (R Z4242 u60 60) u124 124),Z7754,Z270⟩,⟨Z1149,(R (R Z5295 u60 60) u124 124),Z1149,Z1149⟩,⟨(R u104 Z1862 104),(R (R Z6338 u16 16) u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2844,(R (R Z7069 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z478,(R (R Z4712 u60 60) u124 124),Z478,Z478⟩,⟨Z1352,Z5568,Z1352,Z1352⟩,⟨Z2197,Z6536,Z2197,Z2197⟩,⟨Z3320,Z7287,Z3320,Z3320⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4898 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5956,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),Z6748,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3641,(R (R Z7448 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3983,(R Z7633 u88 88),(R u1 Z101 1)⟩,⟨(R u20 Z993 20),Z5134,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1737,Z6208,Z1737,Z1737⟩,⟨Z2628,(R Z6880 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u39 Z307 39),Z4383,Z7787,(R u39 Z307 39)⟩,⟨(R Z1198 u88 88),Z5436,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1993 39),Z6386,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u104 Z2883 104),(R Z7095 u88 88),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z504,(R Z4749 u126 126),Z504,Z504⟩,⟨Z1383,(R (R Z5640 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2224,Z6588,Z2224,Z2224⟩,⟨Z3393,(R Z7336 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R Z613 u80 80),Z4933,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1499 93),Z5992,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u112 Z2467 112),(R (R Z6783 u16 16) u80 80),(R u112 Z2467 112),(R u112 Z2467 112)⟩,⟨Z3682,(R (R Z7474 u16 16) u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4075,(R (R Z7659 u64 64) u88 88),(R u20 Z158 20)⟩,⟨(R u20 Z1009 20),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1814 u103 103),Z6258,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,(R (R Z6940 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4542 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1215,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1215,Z1215⟩,⟨(R u109 Z2110 109),Z6436,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),Z7138,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z539,Z4800,Z539,Z539⟩,⟨Z1408,(R (R Z5695 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2251,Z6660,Z2251,Z2251⟩,⟨Z3464,(R (R Z7402 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z696,(R Z4977 u126 126),Z696,Z696⟩,⟨(R u93 Z1532 93),Z6034,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6803,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3732,Z7496,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,Z7546,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5036,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R Z6110 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z6830,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4180 u60 60) u124 124),(R Z7717 u64 64),(R u65 Z226 65)⟩,⟨Z1127,(R Z5249 u102 102),Z1127,Z1127⟩,⟨(R u104 Z1849 104),(R (R Z6314 u16 16) u80 80),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u39 Z2797 39),Z6992,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4615 u102 102) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R Z5533 u102 102),Z1330,Z1330⟩,⟨Z2171,(R (R Z6492 u64 64) u88 88),Z2171,Z2171⟩,⟨(R (R Z3181 u61 61) u64 64),Z7224,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z564,Z4842,Z564,Z564⟩,⟨(R Z1460 u84 84),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2313 109),Z6725,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3591,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7582,(R u65 Z66 65)⟩,⟨Z962,Z5096,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z6863,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z284,Z4314,Z7760,Z284⟩,⟨Z1167,(R Z5308 u126 126),Z1167,Z1167⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7073 u16 16) u80 80),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z489,(R (R (R Z4723 u60 60) u124 124) u126 126),Z489,Z489⟩,⟨Z1356,(R Z5575 u126 126),Z1356,Z1356⟩,⟨Z2205,Z6548,Z2205,Z2205⟩,⟨Z3333,(R (R Z7298 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z591 u16 16),Z4906,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1487 93),Z5964,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),Z6758,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3647,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4023,(R Z7638 u88 88),(R u65 Z115 65)⟩,⟨(R u20 Z997 20),(R (R Z5145 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1760 u102 102),Z6222,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6891,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z314,(R (R Z4411 u60 60) u124 124),Z7818,Z314⟩,⟨Z1203,(R Z5441 u126 126),Z1203,Z1203⟩,⟨(R (R u39 Z2000 39) u40 40),Z6406,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u49 Z2907 49),(R Z7106 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z508,(R Z4759 u102 102),Z508,Z508⟩,⟨Z1391,Z5653,Z1391,Z1391⟩,⟨Z2231,(R Z6600 u64 64),Z2231,Z2231⟩,⟨Z3430,Z7346,Z3430,Z3430⟩⟩,⟨⟨(R Z617 u80 80),Z4955,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1503 29),Z6004,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R (R Z6788 u16 16) u80 80),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3707,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z163,Z4107,(R Z7671 u88 88),Z163⟩,⟨(R u93 Z1070 93),Z5216,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z6272,Z1820,Z1820⟩,⟨Z2750,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z353,(R Z4556 u102 102),Z353,Z353⟩,⟨(R u20 Z1219 20),(R (R Z5496 u60 60) u124 124),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2122 109),(R Z6448 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2996 u124 124),Z7154,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z544,Z4809,Z544,Z544⟩,⟨Z1412,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1412,Z1412⟩,⟨(R (R Z2267 u48 48) u60 60),Z6674,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3498,(R (R Z7409 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4988 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z6048,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6809,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3738,(R Z7503 u88 88),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R (R Z7511 u64 64) u88 88),(R u1 Z18 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z5000 u126 126),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6062,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2521 113),Z6816,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z4123,(R Z7678 u88 88),Z182⟩,⟨Z1095,Z5224,Z1095,Z1095⟩,⟨Z1828,(R (R Z6294 u16 16) u80 80),Z1828,Z1828⟩,⟨Z2773,Z6953,Z2773,Z2773⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4580 u60 60) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1281 93),Z5509,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,(R Z6458 u88 88),Z2146,Z2146⟩,⟨(R u63 Z3018 63),Z7177,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z550,Z4815,Z550,Z550⟩,⟨(R u20 Z1418 20),(R (R Z5747 u60 60) u124 124),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u112 Z2273 112),(R Z6700 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3530,(R (R Z7419 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3850,(R Z7556 u64 64),(R u1 Z37 1)⟩,⟨(R u20 Z894 20),(R Z5045 u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6124 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6839,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z4203,Z7734,Z244⟩,⟨(R Z1142 u88 88),Z5271,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1855 104),(R (R Z6326 u16 16) u80 80),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2820,Z7004,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z447 65),(R Z4667 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z5547,Z1344,Z1344⟩,⟨Z2183,Z6512,Z2183,Z2183⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7238,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4861,Z573,Z573⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5840 u60 60) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),(R Z6736 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3618,(R (R Z7438 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z7618,(R u65 Z71 65)⟩,⟨(R Z984 u84 84),Z5108,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6178,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z6870,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4334 u102 102),Z7778,(R Z295 u102 102)⟩,⟨Z1187,(R Z5422 u102 102),Z1187,Z1187⟩,⟨(R Z1945 u40 40),Z6358,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2869 104),(R (R Z7079 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z497,Z4737,Z497,Z497⟩,⟨Z1368,(R (R Z5605 u60 60) u124 124),Z1368,Z1368⟩,⟨(R Z2215 u47 47),(R Z6568 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3352,(R (R Z7305 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z600,Z4917,Z600,Z600⟩,⟨(R u93 Z1492 93),Z5978,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6772,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3671,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4040 u60 60) u124 124),(R Z7646 u88 88),(R u65 Z126 65)⟩,⟨(R u20 Z1002 20),(R Z5161 u102 102),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u39 Z1770 39),Z6238,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2682 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,Z4498,(R Z7839 u64 64),Z331⟩,⟨(R u20 Z1208 20),(R (R Z5461 u60 60) u124 124),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u104 Z2075 104),Z6416,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2934 113),(R Z7114 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z518,Z4772,Z518,Z518⟩,⟨Z1396,(R Z5673 u102 102),Z1396,Z1396⟩,⟨Z2238,Z6640,Z2238,Z2238⟩,⟨Z3454,(R Z7382 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4967,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6793,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3718,(R (R Z7486 u16 16) u80 80),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R Z7521 u64 64),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z5008,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),Z6078,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z6820 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4155 u102 102),(R (R Z7684 u64 64) u88 88),(R Z190 u84 84)⟩,⟨Z1114,Z5229,Z1114,Z1114⟩,⟨Z1838,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1838,Z1838⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6973 u88 88),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4606 u102 102),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u93 Z1293 93),(R Z5523 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,(R Z6470 u88 88),Z2156,Z2156⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7192 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z556,Z4822,Z556,Z556⟩,⟨Z1425,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1425,Z1425⟩,⟨(R u112 Z2281 112),Z6713,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3540,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7568 u88 88),(R u1 Z43 1)⟩,⟨Z929,Z5058,Z929,Z929⟩,⟨(R (R Z1653 u80 80) u88 88),Z6136,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,Z6844,Z2575,Z2575⟩⟩,⟨⟨Z262,Z4216,(R Z7740 u64 64),Z262⟩,⟨Z1146,(R Z5281 u102 102),Z1146,Z1146⟩,⟨Z1859,(R (R Z6333 u16 16) u80 80),Z1859,Z1859⟩,⟨(R (R Z2839 u103 103) u127 127),Z7028,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z471,(R (R Z4709 u60 60) u124 124),Z471,Z471⟩,⟨Z1349,(R Z5555 u102 102),Z1349,Z1349⟩,⟨Z2187,(R Z6532 u64 64),Z2187,Z2187⟩,⟨Z3317,(R Z7247 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z580,(R (R Z4874 u102 102) u126 126),Z580,Z580⟩,⟨(R u29 Z1475 29),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),Z6741,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3633,(R (R Z7444 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3958,Z7628,(R u1 Z92 1)⟩,⟨(R u20 Z990 20),(R Z5118 u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1733,Z6196,Z1733,Z1733⟩,⟨(R u113 Z2616 113),Z6874,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4358 u60 60) u124 124),Z7784,(R Z299 u102 102)⟩,⟨(R Z1195 u88 88),(R (R Z5428 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1949,Z6378,Z1949,Z1949⟩,⟨Z2877,(R Z7083 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z501,Z4744,Z501,Z501⟩,⟨Z1380,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1380,Z1380⟩,⟨Z2220,Z6580,Z2220,Z2220⟩,⟨Z3378,Z7318,Z3378,Z3378⟩⟩,⟨⟨Z607,Z4923,Z607,Z607⟩,⟨(R u93 Z1496 93),Z5986,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u112 (R u109 Z2412 109) 112),(R (R Z6780 u16 16) u80 80),(R u112 (R u109 Z2412 109) 112),(R u112 (R u109 Z2412 109) 112)⟩,⟨Z3677,(R (R Z7471 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R Z7653 u88 88),(R u65 Z130 65)⟩,⟨(R u20 Z1006 20),(R (R Z5180 u60 60) u124 124),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1811,(R Z6248 u88 88),Z1811,Z1811⟩,⟨(R u113 Z2719 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,(R Z4519 u102 102),(R Z7851 u64 64),Z343⟩,⟨(R u20 Z1212 20),(R Z5474 u102 102),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2084 45),Z6428,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2952,Z7128,Z2952,Z2952⟩⟩,⟨⟨Z535,(R (R Z4781 u60 60) u124 124),Z535,Z535⟩,⟨Z1405,(R (R Z5678 u102 102) u126 126),Z1405,Z1405⟩,⟨Z2242,Z6654,Z2242,Z2242⟩,⟨Z3460,(R (R Z7398 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z693 u16 16),Z4973,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1528 93),Z6024,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6799,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3725,Z7492,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7534,(R u65 Z26 65)⟩,⟨Z776,(R Z5025 u102 102),Z776,Z776⟩,⟨(R u93 Z1591 93),Z6090,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z6825 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4176,Z7699,(R u1 Z195 1)⟩,⟨Z1119,(R Z5245 u126 126),Z1119,Z1119⟩,⟨(R u104 Z1845 104),(R (R Z6308 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u39 Z2793 39),(R Z6979 u88 88),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1323,(R (R Z5529 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2164,(R Z6478 u88 88),Z2164,Z2164⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7199 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z561,Z4831,Z561,Z561⟩,⟨Z1442,(R (R Z5783 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2299 45),Z6721,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3572,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7575 u88 88),(R u65 Z63 65)⟩,⟨(R Z933 u84 84),(R (R Z5070 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6148,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z6851,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,(R (R Z4243 u60 60) u124 124),Z7755,Z275⟩,⟨Z1154,Z5299,Z1154,Z1154⟩,⟨(R u104 Z1863 104),(R (R Z6340 u16 16) u80 80),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2847,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z483,(R Z4714 u126 126),Z483,Z483⟩,⟨Z1353,(R (R Z5569 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,⟨Z3323,(R (R Z7293 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z588 u16 16),(R Z4899 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1484 93),Z5958,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3642,(R (R Z7449 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4011,(R Z7634 u88 88),(R u1 Z102 1)⟩,⟨(R u20 Z994 20),(R (R Z5135 u60 60) u124 124),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1753,Z6210,Z1753,Z1753⟩,⟨(R u20 Z2647 20),(R (R Z6886 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z308,Z4395,Z7792,Z308⟩,⟨(R Z1199 u88 88),Z5437,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1996 39),Z6394,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2888 u88 88),Z7100,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z505,Z4751,Z505,Z505⟩,⟨Z1388,(R (R Z5647 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2225,Z6592,Z2225,Z2225⟩,⟨Z3395,(R Z7341 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4934 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,Z5994,Z1500,Z1500⟩,⟨(R u112 (R u104 Z2469 104) 112),(R (R Z6784 u16 16) u80 80),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3683,(R (R Z7475 u16 16) u80 80),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z159,Z4083,(R Z7667 u88 88),Z159⟩,⟨Z1042,Z5209,Z1042,Z1042⟩,⟨Z1815,Z6260,Z1815,Z1815⟩,⟨Z2742,(R (R Z6941 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4543 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1216,(R (R Z5479 u102 102) u126 126),Z1216,Z1216⟩,⟨(R u109 Z2115 109),Z6438,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7139,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z541,Z4802,Z541,Z541⟩,⟨Z1409,(R (R Z5702 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2257,Z6664,Z2257,Z2257⟩,⟨Z3465,(R (R Z7405 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z714,Z4979,Z714,Z714⟩,⟨(R u93 Z1534 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6805 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3733,Z7498,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,Z7547,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5038,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z6112 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2552 113),Z6832,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4183 u126 126),Z7718,(R u65 Z227 65)⟩,⟨Z1128,Z5254,Z1128,Z1128⟩,⟨(R u104 Z1850 104),(R (R Z6316 u16 16) u80 80),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6994,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4659,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z5535,Z1335,Z1335⟩,⟨Z2175,Z6494,Z2175,Z2175⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7227 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4846 u60 60) u124 124),Z565,Z565⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5803 u102 102),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z6726,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3596,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,Z7599,(R u65 Z67 65)⟩,⟨Z979,Z5098,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6162,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6864,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,Z4316,Z7763,Z285⟩,⟨Z1169,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1169,Z1169⟩,⟨(R u109 Z1917 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7075 u16 16) u80 80),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z491,(R (R (R Z4724 u60 60) u124 124) u126 126),Z491,Z491⟩,⟨Z1357,(R (R Z5581 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2209,Z6552,Z2209,Z2209⟩,⟨Z3335,(R (R Z7300 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z593,Z4907,Z593,Z593⟩,⟨(R u93 Z1488 93),Z5968,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R Z6763 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3652,(R (R Z7454 u16 16) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R Z7641 u88 88),(R u65 Z116 65)⟩,⟨(R u20 Z998 20),(R Z5146 u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1761 u102 102),Z6224,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2677 u84 84),Z6892,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u39 Z320 39),Z4431,Z7821,(R u39 Z320 39)⟩,⟨Z1204,(R (R Z5451 u60 60) u124 124),Z1204,Z1204⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z6408,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R u113 Z2921 113),(R Z7108 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z509,Z4761,Z509,Z509⟩,⟨Z1392,Z5656,Z1392,Z1392⟩,⟨Z2232,Z6630,Z2232,Z2232⟩,⟨Z3433,Z7351,Z3433,Z3433⟩⟩,⟨⟨Z618,(R Z4957 u102 102),Z618,Z618⟩,⟨(R u29 Z1504 29),Z6006,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u112 (R u104 Z2478 104) 112),(R (R Z6789 u16 16) u80 80),(R u112 (R u104 Z2478 104) 112),(R u112 (R u104 Z2478 104) 112)⟩,⟨Z3710,(R (R Z7481 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4110 u60 60) u124 124),(R (R Z7672 u64 64) u88 88),Z172⟩,⟨(R u93 Z1076 93),Z5218,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z6276,Z1821,Z1821⟩,⟨Z2751,Z6946,Z2751,Z2751⟩⟩,⟨⟨Z354,Z4575,Z354,Z354⟩,⟨(R u20 Z1220 20),(R Z5497 u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2133,(R Z6450 u88 88),Z2133,Z2133⟩,⟨(R Z2997 u126 126),Z7168,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z545,(R (R Z4810 u60 60) u124 124),Z545,Z545⟩,⟨Z1413,Z5734,Z1413,Z1413⟩,⟨(R (R Z2268 u48 48) u60 60),Z6676,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3506,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R Z720 u80 80),(R Z4989 u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),Z6050,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6811,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3739,(R Z7505 u88 88),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31159 ok31159)
