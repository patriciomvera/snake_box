import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 96768029491236) (lf 57349)) (node (lf 1368227) (lf 5829873772398985314328) (lf 1368227) (lf 1368227)) (node (lf 8389140541) (lf 954873077803057192) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 1130504671472320532) (lf 17114587351) (lf 17114587351))) (node (node (lf 4899282953) (lf 3285391) (lf 135256305746036) (lf 4899282953)) (node (lf 26941055082509) (lf 864774699660869656) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412128261) (lf 9371954890327439704108) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 140748629696550) (lf 7986798663) (lf 7986798663))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 8707908145663846449220) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 7084369465202851627036) (lf 4362477613) (lf 4362477613)) (node (lf 16040681671) (lf 7822284278442500816950) (lf 16040681671) (lf 16040681671)) (node (lf 16577896691) (lf 81372987424776) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145159) (lf 819754099167117364) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 819741998700740638) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 14362312790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248813248) (lf 972868788372684812) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1335443) (lf 3178821) (lf 17181229094) (lf 1335443)) (node (lf 1026919682161262724) (lf 6641539518842936737816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592287) (lf 1144037459110920232) (lf 4362592287) (lf 4362592287)) (node (lf 17248821465) (lf 11141341222) (lf 17248821465) (lf 17248821465))) (node (node (lf 13624270987) (lf 3375485) (lf 8560118002699601379364) (lf 13624270987)) (node (lf 103915728511117) (lf 123155503644696) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 9371765740242601426990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 140754334122032) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321931657363) (lf 89620801486878) (lf 1153051262549065832) (lf 86321931657363)) (node (lf 12148170899) (lf 10469605404) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 9371954895824997842998) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705476960436) (lf 6125057697579801018376) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 101715094462613) (lf 12215148598) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558581) (lf 10603823134) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 828747552714588168) (lf 778323) (lf 778323)) (node (lf 3326217) (lf 81373390077966) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 134152767569976) (lf 13221568645)) (node (lf 31338833174565) (lf 1143997876691861528) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325167) (lf 810742499248603180) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 15973179502) (lf 1990819) (lf 1990819))) (node (node (lf 94568470126730) (lf 702645109250031640) (lf 8560118003799113007142) (lf 94568470126730)) (node (lf 91276186993368266130636814) (lf 9371657643955939688476) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14564270279) (lf 9371900848231422787630) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 1071964473856475204) (lf 8389501005) (lf 8389501005))) (node (node (lf 7822122132367603810436) (lf 107215269134376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 783713199668396062) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 117660629778496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280234678) (lf 8560081958509419560968) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1302683) (lf 116561319460940) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 810742494416699432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 698139315498287116) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 972878684111699982) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 15571026024) (lf 2617434119)) (node (lf 57728186064937) (lf 95667712540696) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595545776) (lf 9371810775139363586092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241445) (lf 1130534359360454692) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739465) (lf 1143997876692082712) (lf 1153029268558086192) (lf 1006739465)) (node (lf 8781442908838841073806) (lf 774704906136551452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12175328511995280900106) (lf 105565196386356) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 69826438291503) (lf 138005085618292) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84023517546404981246148614) (lf 1008900885470511148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 9371720695450234617886) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 14362001484) (lf 135804250415315) (lf 135804250415315)) (node (lf 14093884496544902398014) (lf 8707908112678497615880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960965571011592206) (lf 14362632278) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056381) (lf 95665833492520) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 16845488142) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 8707908119275567382548) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 129753378816036) (lf 1106053)) (node (lf 29140078370853) (lf 6641530511643681980440) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094009373) (lf 117653516156968) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 1130531059751780372) (lf 17114587295) (lf 17114587295))) (node (node (lf 83572078723204) (lf 3482023) (lf 6789149506826970382372) (lf 83572078723204)) (node (lf 90673421184014633310388236) (lf 954846689524023320) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111478853765) (lf 7084360467899201519662) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 1130511270421233712) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 85770229014556) (lf 140751985492038) (lf 29139004465171)) (node (lf 401449) (lf 100066027552796) (lf 401449) (lf 401449)) (node (lf 16040648847) (lf 864791192335286326) (lf 16040648847) (lf 16040648847)) (node (lf 2007157) (lf 91268592222216) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 963869282075697204) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 9371765731446508404766) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509721) (lf 139653010145376) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293443) (lf 9076590794773249785868) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 127555160834096) (lf 1409359877)) (node (lf 56628540153895) (lf 7895918115857467949080) (lf 56628540153895) (lf 56628540153895)) (node (lf 8523341879) (lf 7084333445201925619756) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 16845766704) (lf 1925349) (lf 1925349))) (node (node (lf 5167489035) (lf 3473789) (lf 1062968270321975332) (lf 5167489035)) (node (lf 130303739076749) (lf 139648178307096) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503909063) (lf 105564793733166) (lf 15503909063) (lf 15503909063)) (node (lf 128108541542600) (lf 1044936279022436408) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108525670547) (lf 10940039198) (lf 1153055660864077932) (lf 117108525670547)) (node (lf 8929043885775664726162) (lf 116558702215196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 109964048269376) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975031351) (lf 8560027915313891016712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094446217) (lf 1144014369366499382) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 954849990743326750) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 891797947497889800) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 96766553096206) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 14497120324) (lf 11074183301)) (node (lf 26940786663433) (lf 7084324427007554584600) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238779568176) (lf 819749695282135084) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 16510050422) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497671) (lf 819744752580083736) (lf 140751985229862) (lf 2080497671)) (node (lf 97318524510375) (lf 85767007567900) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564270277) (lf 9371909855430677545006) (lf 14564270277) (lf 14564270277)) (node (lf 68726792233005) (lf 140754334285892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957885309060) (lf 123158389325864) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 900806791724859422) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 12885917760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 972878683709046792) (lf 1040507) (lf 1040507))) (node (node (lf 10478164980977407000588) (lf 622659) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516157) (lf 94563100622888) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 747682759690207244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 8707908115977032499214) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 16510550134) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 810731500911099928) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1153027620096901296) (lf 1008900880974053420) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443547845) (lf 828753601303609382) (lf 16443547845) (lf 16443547845))) (node (node (lf 149534520999944) (lf 878296495806578716) (lf 1044953872617766960) (lf 149534520999944)) (node (lf 1450033) (lf 783712102170083356) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 1008905279020564532) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 1130533264412213352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421443301511) (lf 13087637548) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 123153624596556) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953151) (lf 78074720927756) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014031999119) (lf 15033172035) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056383) (lf 12080021544) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1130511268139532302) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 129752439291926) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 96768163708966) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 7895909108658213191704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 14227767336) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818524) (lf 1130494776001740822) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 109961364447366) (lf 3211639) (lf 9002758795676143108132) (lf 109961364447366)) (node (lf 97318390292621) (lf 83571205832728) (lf 97318390292621) (lf 97318390292621)) (node (lf 954873085387358340) (lf 98967723868206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 138003206242352) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465157) (lf 89620801191966) (lf 140753059381352) (lf 29139004465157)) (node (lf 105564995961004) (lf 7896071240443822080028) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 12214435894) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 108860778528776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 1144013269854871604) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 8265006123018195828766) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307448473) (lf 1130484879457419272) (lf 119311307448473) (lf 119311307448473)) (node (lf 3449251) (lf 972886380558991372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 135251742343216) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 9371657641756916432920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 95669054717996) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 13288824902) (lf 1925351) (lf 1925351))) (node (node (lf 5167620109) (lf 3383707) (lf 9003074047650059616292) (lf 5167620109)) (node (lf 8707709976289488486540) (lf 6641539521041959993372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 954858784151928878) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 1130537659237564472) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516071190661) (lf 86869740642334) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 963856090486456348) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237829) (lf 105561438388288) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204310421719) (lf 6494001586253917896712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 828746454143238280) (lf 13087801408) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638497305) (lf 9371909846634584522782) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 1044920334828765192) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 127552879132686) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3490135) (lf 135253084520516) (lf 1105927)) (node (lf 57727112241161) (lf 8264916047727113371672) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187618913452080) (lf 100067101294636) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693637) (lf 747687708499165220) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 954852741401444376) (lf 1153052357631524902) (lf 96217938911371)) (node (lf 131403519221927) (lf 85770228793372) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 11677958190) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906717868) (lf 1071965573368102982) (lf 15906717868) (lf 15906717868))) (node (node (lf 47830836387863) (lf 139648916504616) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 86869740421150) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 117661166649416) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347548) (lf 972885280778911752) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 103914386137229) (lf 139648916504652) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 94566321848360) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 118757658820620) (lf 8389402717) (lf 8389402717)) (node (lf 3408159) (lf 101165002326036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 135255500439656) (lf 11208351879)) (node (lf 11745468587) (lf 7084369463003828371480) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 7896161321232462676012) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1130512369261789222) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 900805692213452828) (lf 1153051258790969392) (lf 1204243)) (node (lf 35737416622121) (lf 95667980976156) (lf 35737416622121) (lf 35737416622121)) (node (lf 1663175) (lf 954862085371232308) (lf 1663175) (lf 1663175)) (node (lf 7449976937) (lf 1130537662727225452) (lf 7449976937) (lf 7449976937))) (node (node (lf 118207768879239) (lf 819750800632234030) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407757334) (lf 7084360459103108497438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 139646433460300) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445881521099197104318) (lf 96766418878476) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999903581552459918) (lf 1597564) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1400987) (lf 12214255656) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 1044920335231418382) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 6494001593950499291158) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 129753513033766) (lf 1597575)) (node (lf 125906229436549) (lf 9371648634557661675544) (lf 125906229436549) (lf 125906229436549)) (node (lf 12684992669) (lf 117656066375720) (lf 12684992669) (lf 12684992669)) (node (lf 15101321433) (lf 138003206029334) (lf 15101321433) (lf 15101321433))) (node (node (lf 9597722763) (lf 3342711) (lf 8560081973902582349860) (lf 9597722763)) (node (lf 130303739125901) (lf 8265105198911463276568) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1130533260654116912) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237074) (lf 810734798842003486) (lf 140753864687732) (lf 83418980840616371656237074)) (node (lf 12886352044) (lf 9371810766343270563868) (lf 12886352044) (lf 12886352044)) (node (lf 14295916691) (lf 8265105215404137693238) (lf 14295916691) (lf 14295916691)) (node (lf 134706416615636) (lf 130851011411976) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1261021641035644936) (lf 1008906378532012067) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076626847213796245654) (lf 109961766567966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 977398781112287384) (lf 738675560167014408) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178761) (lf 1108004264985149452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 14497022008) (lf 4630814725)) (node (lf 1035923583015338118) (lf 83567984312344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12819292335) (lf 810742496027377708) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 15570526312) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 3506559) (lf 8707655927592038826022) (lf 95118293049477)) (node (lf 26941189316623) (lf 7895918118056491204636) (lf 26941189316623) (lf 26941189316623)) (node (lf 1477237857281687620) (lf 95665833738286) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 9224444023324234301610) (lf 1130512371275055172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670533) (lf 94568939094056) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025196665124454420) (lf 10469998620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206597) (lf 116561118134336) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 8707610875103090622472) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878684850651272) (lf 13422362691) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107974297) (lf 10604216350) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 1130538755527983112) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 17181032462) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 129755660517446) (lf 4764803079)) (node (lf 31338833158153) (lf 6715398552731947221016) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728441) (lf 7896071249239915102252) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 1044925283906158628) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480967) (lf 10201096216) (lf 1153022671488221232) (lf 10671480967)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 9371765743541136310324) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523735147) (lf 138004280311912) (lf 8523735147) (lf 8523735147))) (node (node (lf 47830836371463) (lf 864785697394393132) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002839869819446395028) (lf 774706002426953758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 14227767372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 114852565098911132447113276) (lf 1044953869933412360) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282651873420) (lf 14227767363) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564861) (lf 95662612267048) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1071941932861472780) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 135249863294996) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 17181802604) (lf 13356032135)) (node (lf 15772016811) (lf 819738703387082776) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 963864886579478572) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 1153049060304551992) (lf 14161191059)) (node (lf 401455) (lf 8264952078723155656732) (lf 401455) (lf 401455)) (node (lf 1958087) (lf 139650057355316) (lf 1958087) (lf 1958087)) (node (lf 202317522370608) (lf 76974940848136) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 118209782145171) (lf 13087653934) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669491) (lf 810734802667208734) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 14228095060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249059008) (lf 129751768203276) (lf 17249059008) (lf 17249059008))) (node (node (lf 319523) (lf 17047249022) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 954868679756480552) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 140754333843470) (lf 1843423) (lf 1843423)) (node (lf 3359023) (lf 1153018271696814102) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 101166076067876) (lf 155653)) (node (lf 1400995) (lf 702645107438092312) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 13422362664) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1130511268542185492) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760605869319544422404) (lf 3375473) (lf 17181868148) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 9371810764144247308312) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 11543740460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 140754334040102) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220629) (lf 10940022812) (lf 1153049061109858372) (lf 1220629)) (node (lf 401453) (lf 819740899189112860) (lf 401453) (lf 401453)) (node (lf 13624729743) (lf 7896071254737473241142) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 8707529810309797806088) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 864790095440904244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 8264961087021922041886) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 139652339056726) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162371) (lf 8707610877302113878028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 107763951239216) (lf 7158066364012550996100)) (node (lf 1368103) (lf 6715326495137909162008) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 1015848) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942040) (lf 16845684774) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 8707691955289546227748) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 1008889887736987672) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027736550504384708614) (lf 864786791067549742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108541542600) (lf 1130511270958104632) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516071190675) (lf 86866519416862) (lf 1153052362060709992) (lf 99516071190675)) (node (lf 16308936883) (lf 85770229088284) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879364) (lf 12214829110) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 6493992579054663139336) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 12214362166) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813353) (lf 86869740716062) (lf 31339772813353) (lf 31339772813353)) (node (lf 778315) (lf 1130504670667014152) (lf 778315) (lf 778315)) (node (lf 3293455) (lf 82472901722126) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 135252279214136) (lf 10000375941)) (node (lf 22542605918217) (lf 6420241640352802766872) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325151) (lf 9371756731943835041836) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 16846274670) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 94568470126724) (lf 711652308504789016) (lf 8707691956389057855526) (lf 94568470126724)) (node (lf 91277957880799342247591950) (lf 774704900767809564) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638012103) (lf 8265105211006091182126) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 1130534361507938372) (lf 8389500973) (lf 8389500973))) (node (node (lf 7822230220957885309074) (lf 109964249595944) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 810734797835272222) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 9371909865326282195008) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1112522164304265398) (lf 8707655911099364409352) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269907) (lf 117660831105100) (lf 1269907) (lf 1269907)) (node (lf 101717040857240) (lf 819749693805658152) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728667) (lf 1130484879725854732) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 1153022669206519822) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 15839461484) (lf 4764917767)) (node (lf 57727649128457) (lf 783709906368053272) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231151800) (lf 109962706092076) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 140748495478820) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288457229) (lf 878288799225069596) (lf 972886382974910512) (lf 3288457229)) (node (lf 8781505959783715651726) (lf 9371720694350722990108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1925323) (lf 864790092823658548) (lf 1925323) (lf 1925323)) (node (lf 17114718443) (lf 138005219836022) (lf 17114718443) (lf 17114718443))) (node (node (lf 87421443301523) (lf 11543085091) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508519) (lf 7084333437505344225310) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 117656066375756) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544365527102) (lf 1153049057083326472) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399830) (lf 14362001475) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 1144009971319816232) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 738675560569667598) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 96767089967126) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 134151425392676) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 6715317487938654404632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 123151745384488) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1130533258775068692) (lf 1843297) (lf 1843297))) (node (node (lf 900803497552822404) (lf 3539313) (lf 972868789983297572) (lf 900803497552822404)) (node (lf 90673421238059478307651596) (lf 963853888912982040) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125907571875973) (lf 810743595539005486) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 891809493645049904) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 107212853706780) (lf 1062977069904658536) (lf 29139004497941)) (node (lf 532529) (lf 819740902410338332) (lf 532529) (lf 532529)) (node (lf 1071978770662473870) (lf 9371810780636921724982) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329415253) (lf 96766150443016) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7896026205551489900678) (lf 12080930868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418967) (lf 864777994974527518) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441666201) (lf 1144037459111149664) (lf 119311441666201) (lf 119311441666201)) (node (lf 3318163) (lf 972878683977482252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 129754184122416) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 8264852997332330070040) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 783720898263105580) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 12349300792) (lf 1990885) (lf 1990885))) (node (node (lf 1946263557) (lf 3506557) (lf 140751985213476) (lf 1946263557)) (node (lf 6936768500368374268044) (lf 1143997876692549656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430036103) (lf 864786794288775214) (lf 14430036103) (lf 14430036103)) (node (lf 15638249672) (lf 1130533261190987832) (lf 15638249672) (lf 15638249672))) (node (node (lf 86321931657349) (lf 10603749406) (lf 1153056760509939822) (lf 86321931657349)) (node (lf 1482805) (lf 954848891231698972) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 954868679756578880) (lf 119311307530389) (lf 119311307530389)) (node (lf 13798732086116386390070) (lf 8707601867903835865096) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 119307280490633) (lf 105564055633984) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772715033) (lf 8265105202209998159902) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 1130512367248523272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490065) (lf 101164599672846) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 127556503011396) (lf 13221666949)) (node (lf 57727649128487) (lf 7379472332187444281368) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047702584) (lf 7822239236948668891180) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 16846340214) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154239495) (lf 864780748853870616) (lf 8707908129171172032550) (lf 3154239495)) (node (lf 131403519221931) (lf 963856087935942684) (lf 131403519221931) (lf 131403519221931)) (node (lf 15638012101) (lf 123156980039726) (lf 15638012101) (lf 15638012101)) (node (lf 15906717924) (lf 138003206422598) (lf 15906717924) (lf 15906717924))) (node (node (lf 1237015) (lf 1335336) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 954849988058611742) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 139650862661696) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089211) (lf 8560117987306438590472) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606868) (lf 1597516) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499755) (lf 963864884028997672) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 792718755963994124) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 1153049057485979662) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 2097368) (lf 11208302727)) (node (lf 1400875) (lf 8264952076524132401176) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 11543347244) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1130504672680280102) (lf 16443547813) (lf 16443547813))) (node (node (lf 149536802717708) (lf 810737553593761820) (lf 1108004267401068592) (lf 149536802717708)) (node (lf 35737416622125) (lf 7822203199355556839452) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285601153092) (lf 12080218164) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911023) (lf 140754334580840) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985504407) (lf 94568939749420) (lf 100615985504407) (lf 100615985504407)) (node (lf 93694038668630720082395158) (lf 95668115193886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 1144037459110920268) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106334) (lf 81373255860236) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 855771350710796430) (lf 15033983072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 1144013269854748712) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 891797947900542990) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 130851950936086) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 101166210285606) (lf 1138823)) (node (lf 99517413499013) (lf 8264843990133075312664) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 116556554731560) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818524) (lf 1130504671606538262) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 109961364447364) (lf 3252619) (lf 1153012775078117412) (lf 109961364447364)) (node (lf 130304007577771) (lf 1143997876692156440) (lf 130304007577771) (lf 130304007577771)) (node (lf 1026930679425286276) (lf 810743598760230958) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 1044931880975925296) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 1071986468182671468) (lf 46732801187861)) (node (lf 11879694508) (lf 8265006121918684200988) (lf 11879694508) (lf 11879694508)) (node (lf 7718232147) (lf 100063880249398) (lf 7718232147) (lf 7718232147)) (node (lf 13724904574675183108148) (lf 14496628744) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301653) (lf 864791194952532022) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 105563719991326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622395033) (lf 1130485978969063432) (lf 123709622395033) (lf 123709622395033)) (node (lf 3482023) (lf 8707754992490189996044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 17181311024) (lf 4630618117)) (node (lf 100617059360903) (lf 774702701744554008) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 783720901484331052) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 16845946950) (lf 1990887) (lf 1990887))) (node (node (lf 5167751181) (lf 3408255) (lf 6789194543922755797030) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 7084261378811794538524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 963865983540887598) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1130538758749208632) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 107212987924510) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 9371909845535072895004) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237781) (lf 1144019866924712000) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310421687) (lf 6789149491433807593480) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 972861642219094152) (lf 1144021520621748288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953443865) (lf 123155906297886) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 1130531058946473992) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 129751902421006) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 17181474884) (lf 1006706695)) (node (lf 31339370061861) (lf 94568200896536) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691389105) (lf 819749698503360556) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693605) (lf 792723704772952100) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480971) (lf 954846689523949592) (lf 1153055656166457382) (lf 10671480971)) (node (lf 131404458762415) (lf 6420241642551826022428) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638143177) (lf 139649654702126) (lf 15638143177) (lf 15638143177)) (node (lf 130307833233580) (lf 1130534361642156102) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47832447000599) (lf 783720904101576748) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 1144001175226744862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672326) (lf 123158724870216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020088513050675347516) (lf 8707745983091911983112) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 846763051944411276) (lf 139646433067075) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1007679) (lf 810743593928343592) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 1044920335097200652) (lf 6510321693) (lf 6510321693)) (node (lf 3440927) (lf 14496727060) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 17181769832) (lf 13355835527)) (node (lf 11611234443) (lf 819738700165857304) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 116559775957036) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 138003206160422) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 900827138327379996) (lf 1153052358302613552) (lf 1543675923)) (node (lf 3288719401) (lf 783712105391308828) (lf 3288719401) (lf 3288719401)) (node (lf 1958091) (lf 117659824472116) (lf 1958091) (lf 1958091)) (node (lf 7449976881) (lf 140754334613612) (lf 7449976881) (lf 7449976881))) (node (node (lf 118209782161559) (lf 95668450983982) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730988573316399126) (lf 810734799445983262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 117661971955796) (lf 135804653068487) (lf 135804653068487)) (node (lf 9408965512754617893054) (lf 108861046964236) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140077751713934) (lf 17046683683) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056363) (lf 100063880069160) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1062934733740933134) (lf 6376054815) (lf 6376054815)) (node (lf 3440941) (lf 6789194535126662774806) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 130853024677926) (lf 1204363)) (node (lf 810742502000967812) (lf 711652306692849688) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564735) (lf 1144031961552699432) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 140754333909014) (lf 17248821471) (lf 17248821471))) (node (node (lf 11476770955) (lf 3449251) (lf 8707655926492527198244) (lf 11476770955)) (node (lf 103915728511141) (lf 117657945423896) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027736550504451858498) (lf 8264961095818015064110) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9076870068535266164902) (lf 1071953478740197424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840614172431630340) (lf 819744752982736926) (lf 140753998905462) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 117659958689846) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615604) (lf 134149546344456) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1261038683667218440) (lf 1008906383028650038) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361651826838) (lf 954849988058906654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627771322520) (lf 747682759421771784) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3211529) (lf 140751985016844) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 127555697705016) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1008889885857480728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819292319) (lf 7822230229749414133804) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 16846225512) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3539327) (lf 9002803832771928522790) (lf 774704907278172292)) (node (lf 61026184060967) (lf 8264852999531353325596) (lf 61026184060967) (lf 61026184060967)) (node (lf 1477220814650114056) (lf 1144009971320061998) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1941613) (lf 138003206406212) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 107213926793256) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 139648446742556) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 954868682440998976) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805189939383) (lf 9002758780282980319240) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 237595) (lf 13423370312) (lf 237595) (lf 237595)) (node (lf 106115288719513) (lf 139648580960286) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 140747891343368) (lf 2056415) (lf 2056415)) (node (lf 3326231) (lf 1153012773601722382) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1543626759) (lf 3473755) (lf 134153707094086) (lf 1543626759)) (node (lf 57728185999397) (lf 783709903146827800) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197728433) (lf 8265006130714777223212) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 13087473688) (lf 972885283463266352) (lf 11745222791)) (node (lf 131403384938639) (lf 774704902915325980) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 864790089602433076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927727) (lf 138004548747372) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447049751) (lf 94568939356204) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248573974) (lf 116556554731596) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089087) (lf 1062968268442927112) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 14228676692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 954858784151683112) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1098963530625744908) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 17181081620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3178857) (lf 134156391448686) (lf 1122313)) (node (lf 15771984011) (lf 864774696439644184) (lf 15771984011) (lf 15771984011)) (node (lf 1613893) (lf 9371909854331165917228) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 1071947981182058534) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013723795) (lf 954848888547205148) (lf 972886384317087812) (lf 12013723795)) (node (lf 3288703017) (lf 98966515908636) (lf 3288703017) (lf 3288703017)) (node (lf 1630351) (lf 1144013269855338548) (lf 1630351) (lf 1630351)) (node (lf 202317522337840) (lf 78074452492296) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 100615985488007) (lf 95665833492515) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091751) (lf 9371756724247253647390) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 139652204838996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304291655872) (lf 134149814779916) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 352291) (lf 139648916504700) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 1008911876090232872) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 10403086356) (lf 17114603743) (lf 17114603743)) (node (lf 3457327) (lf 140751985098774) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286739) (lf 3473719) (lf 14496858148) (lf 286739)) (node (lf 1466531) (lf 6346382606463792283672) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 109959484866600) (lf 4094074909) (lf 4094074909)) (node (lf 2089183) (lf 1130512368053829652) (lf 2089183) (lf 2089183))) (node (node (lf 110511187370119) (lf 3408241) (lf 17181884534) (lf 110511187370119)) (node (lf 59926672416781) (lf 7822320290746845429784) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 139649520484396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1130504673351368752) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496403) (lf 10469531676) (lf 1044953874094161990) (lf 15944596496403)) (node (lf 4362477609) (lf 7896026204447548293148) (lf 4362477609) (lf 4362477609)) (node (lf 16040681615) (lf 8265006136212335362102) (lf 16040681615) (lf 16040681615)) (node (lf 16577880243) (lf 82472499068936) (lf 16577880243) (lf 16577880243))) (node (node (lf 7895918115861830975622) (lf 954862087988478004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 100066161770526) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764553) (lf 1144031961553010774) (lf 119311441764553) (lf 119311441764553)) (node (lf 3187075) (lf 972874285930905612) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3293509) (lf 108863462883376) (lf 1089541)) (node (lf 30239724216359) (lf 7084261376612771282968) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 17046683688) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 11812429872) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3416479) (lf 9002839860469435924516) (lf 1155085)) (node (lf 130304007577741) (lf 9371954879332323426328) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430052551) (lf 7822284274044454305838) (lf 14430052551) (lf 14430052551)) (node (lf 15638249700) (lf 1130512370469748792) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108257235091) (lf 107212987531294) (lf 1153055660595642472) (lf 117108257235091)) (node (lf 12282388627) (lf 1144000075715411996) (lf 12282388627) (lf 12282388627)) (node (lf 12544200348022960848916) (lf 139650191573046) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826975260759) (lf 6789140484234552836104) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 119307280507017) (lf 100066497888310) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772813337) (lf 1144001175227039774) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007711) (lf 882790748243132424) (lf 1007711) (lf 1007711)) (node (lf 3375377) (lf 6493929531958414721038) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 17181376568) (lf 11074117765)) (node (lf 57727112241189) (lf 6641602569237720039448) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 16375832692) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 774708756306296856) (lf 1153022670817132582) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 783712100156768284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490512009) (lf 117659421818926) (lf 13490512009) (lf 13490512009)) (node (lf 7315497005) (lf 1130537660042870852) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230218758660702340) (lf 13086851112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 819741997224230942) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 123158187999296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050110474928310) (lf 9002803816279254106120) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1269899) (lf 123158389325900) (lf 1269899) (lf 1269899)) (node (lf 105565532897432) (lf 864785690750451752) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056395) (lf 10403020812) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 1062968268845580302) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 15973679214) (lf 4765048839)) (node (lf 57728185999369) (lf 9371729699350954491928) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620231151792) (lf 954857684640301100) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676933) (lf 140754334023716) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288457225) (lf 89620666974236) (lf 8707755012281399296048) (lf 3288457225)) (node (lf 8781505959783715618958) (lf 6715398554930970476572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663115) (lf 9371810779537410097204) (lf 1663115) (lf 1663115)) (node (lf 140203773485231) (lf 17181638811) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834835) (lf 11544059948) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508503) (lf 783713201681711134) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 1144031961552699468) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358953199) (lf 8781713103371979554824) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960982613777399822) (lf 14362894422) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 900818886352863272) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 747682759824424974) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 101165136543766) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 135250937036836) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 7084252369413516525592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 622632) (lf 8389107741) (lf 8389107741)) (node (lf 193520556818524) (lf 140754333892628) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 109960357789828) (lf 3277173) (lf 8560036937906308562980) (lf 109960357789828)) (node (lf 90673421238059478307602444) (lf 1008889885857775640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125908377182341) (lf 7896017207143898185774) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 1130512369932877872) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 1144000075715338268) (lf 1099005866923688040) (lf 46731190542357)) (node (lf 106114751783085) (lf 9371765730346996776988) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843401) (lf 109963377180726) (lf 1843401) (lf 1843401)) (node (lf 68727329300565) (lf 101164197019656) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7896026205551422750854) (lf 13087703092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 7822284265248361283614) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622493385) (lf 17046683772) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326211) (lf 972885281047347212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 130853695766576) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 86871619387416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341871) (lf 7822203208151649861676) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 13154607172) (lf 1876163) (lf 1876163))) (node (node (lf 5167489029) (lf 3539325) (lf 8707908128071660404772) (lf 5167489029)) (node (lf 8707709976289488486564) (lf 6346391615862070296604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 9371810776238875213870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638233288) (lf 1071957876786708536) (lf 15638233288) (lf 15638233288))) (node (node (lf 99516339658901) (lf 13087522846) (lf 1153056760912593012) (lf 99516339658901)) (node (lf 31339638464533) (lf 8265105201110486532124) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 963875879145537600) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 9002749773083725561864) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119309428007061) (lf 12886237248) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542185) (lf 117658348077086) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 118757658787848) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 108861181181966) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 129755526299716) (lf 13221798021)) (node (lf 31338833174537) (lf 774702703892070424) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047702576) (lf 7896026213243641315372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 2097307) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154370575) (lf 900827138058944536) (lf 1153049059096592422) (lf 3154370575)) (node (lf 105015240155303) (lf 1008892084880736284) (lf 105015240155303) (lf 105015240155303)) (node (lf 13490495625) (lf 1008901982364893230) (lf 13490495625) (lf 13490495625)) (node (lf 130307833233580) (lf 1130531063107223622) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47830433718291) (lf 1597480) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025301) (lf 1008893184392364062) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1144019866925105216) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 8707691939896383438856) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 10939760716) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499739) (lf 1008900880973791272) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 882790748511567884) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 1153052356020912142) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 129757942218856) (lf 13355786375)) (node (lf 3154485291) (lf 98966247473176) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 94566322110508) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1130511269750145062) (lf 15369543845) (lf 15369543845))) (node (node (lf 149536802717704) (lf 810733699330375708) (lf 140751985311792) (lf 149536802717704)) (node (lf 3288719405) (lf 7895990175650529263644) (lf 3288719405) (lf 3288719405)) (node (lf 12249052438445024641036) (lf 98964368621620) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17114718383) (lf 1130534364192292972) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171548823) (lf 107213927448620) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 783713204902936606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 1015884) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099734106302) (lf 82472767504396) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999886538786652302) (lf 1335420) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466523) (lf 100060658843688) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 1130512367651176462) (lf 8523620447) (lf 8523620447)) (node (lf 3457321) (lf 135249997512726) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 14496874534) (lf 1204359)) (node (lf 125906229502117) (lf 85772107743256) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 1008923970718318632) (lf 12685058221) (lf 12685058221)) (node (lf 23623114846) (lf 1130511268676403222) (lf 23623114846) (lf 23623114846))) (node (node (lf 1006739467) (lf 3277175) (lf 6789194542823244169252) (lf 1006739467)) (node (lf 95119232770189) (lf 116558433779736) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670170696942895236) (lf 7084369475098456277038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 1130531061630828592) (lf 16577781959) (lf 16577781959))) (node (node (lf 83417800140907063963435012) (lf 878296495940796446) (lf 140753327816812) (lf 83417800140907063963435012)) (node (lf 105564995961004) (lf 105563585773596) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 1144014369366573110) (lf 14430150867) (lf 14430150867)) (node (lf 134706483601589) (lf 127552476479496) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759301641) (lf 100060658843683) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 864777998195752990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638600) (lf 10402988040) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3514795) (lf 1044953870201847820) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 107764488110136) (lf 2483200005)) (node (lf 819750800901554310) (lf 783709901133512728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575583) (lf 9371729710346070769708) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 1769627) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3441023) (lf 972874287675736102) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 711654508132024348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259986953) (lf 1008901980485681198) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 140754334187576) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 1144003926154002462) (lf 117110136316053) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 123155772080156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 7896161332227578953792) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310323415) (lf 972868788104249352) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 972878684850667668) (lf 109964249628744) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11511025036863824265240) (lf 1008893186271871006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810587) (lf 1130533257969762312) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 134149948997646) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 14497136710) (lf 1543577607)) (node (lf 26940786647049) (lf 774702707113295896) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744825) (lf 864785691555921964) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 828752501791981604) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222795) (lf 963853888912908312) (lf 8560118009296671146032) (lf 11745222795)) (node (lf 131403519221903) (lf 6641602571436743295004) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564270217) (lf 8264961099116549947444) (lf 14564270217) (lf 14564270217)) (node (lf 15906668716) (lf 1130537660177088582) (lf 15906668716) (lf 15906668716))) (node (node (lf 30238650327059) (lf 878297596391964716) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 6420241643651337650206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996332616565440534) (lf 13422788680) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020088513050675216444) (lf 1153029265873731592) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990878240020267148) (lf 139651063988300) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 417835) (lf 864786790262095912) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1130531059214909452) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 129752305074196) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 134156257230956) (lf 11208417415)) (node (lf 15772000427) (lf 8264961083723387158552) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 9371900847131911159852) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1044926383417786406) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 85767007789084) (lf 1153055656837546032) (lf 10134659219)) (node (lf 4362477615) (lf 9371729701549977747484) (lf 4362477615) (lf 4362477615)) (node (lf 1663119) (lf 123157382692916) (lf 1663119) (lf 1663119)) (node (lf 7449944113) (lf 140754334629998) (lf 7449944113) (lf 7449944113))) (node (node (lf 100615985488019) (lf 11678277678) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 8264952079822667284510) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 9371909876321398472788) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358772929) (lf 14496661516) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1335331) (lf 17046986878) (lf 1335331) (lf 1335331)) (node (lf 2056347) (lf 1144014369366392872) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 1071941932995690510) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 972874286601994262) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 134151559610406) (lf 1335435)) (node (lf 1026919682631049378) (lf 6346391613663047041048) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592311) (lf 15033172008) (lf 4362592311) (lf 4362592311)) (node (lf 15101305049) (lf 11007123492) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624254603) (lf 3187075) (lf 9002803831672416895012) (lf 13624254603)) (node (lf 97318390243469) (lf 963853891463200792) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027664485213765386246) (lf 100067235512366) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 1130534360165761072) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371454885892) (lf 864777994168983582) (lf 8781713156148537688168) (lf 83418980840616371454885892)) (node (lf 3691421747) (lf 963856087936237596) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 9371909859828724056118) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706416484532) (lf 135249057988616) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1261038683667202056) (lf 1008906378532118582) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9076653868811560468630) (lf 963857187447865374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 792718755695558664) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 8707908114877520871436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3440973) (lf 129754720993336) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 10200875032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 7896017206044386557996) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 15838961772) (lf 1925283) (lf 1925283))) (node (node (lf 85771370446980) (lf 1335363) (lf 9076590809066900946982) (lf 85771370446980)) (node (lf 61026184060943) (lf 86871887822876) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512069) (lf 116559910174766) (lf 13490512069) (lf 13490512069)) (node (lf 8389501035) (lf 1130531062973005892) (lf 8389501035) (lf 8389501035))) (node (node (lf 117110136283269) (lf 95668450738216) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 1144000075715805212) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206549) (lf 9371900858127027437632) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144050111280365782) (lf 1153012773199069192) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 253979) (lf 109964250021960) (lf 253979) (lf 253979)) (node (lf 106115288703129) (lf 1144001175227432990) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 140754333794312) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 8707655914397899292686) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 135253218738246) (lf 2617368583)) (node (lf 57727112224777) (lf 7895990173451506008088) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695665) (lf 105564659515436) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443580645) (lf 1130533259848810532) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745353871) (lf 89620399226904) (lf 8707746005082144538672) (lf 11745353871)) (node (lf 7010555477762724118670) (lf 7895981168451274506268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 7896071253637961613364) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 130856380489838) (lf 8523735087) (lf 8523735087))) (node (node (lf 84022336846697872777953286) (lf 107213927055404) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 94568603549726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 1144030862041055308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 1108004264716713992) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 116559172304980) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 1008901980485435432) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 140754333827084) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 1153018271562596372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2751668233) (lf 3211625) (lf 135255903092846) (lf 2751668233)) (node (lf 8633859947400709554314) (lf 8265006119719660945432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 963856087936163868) (lf 1044953873959944260) (lf 14161207443)) (node (lf 3288703017) (lf 810733703155580956) (lf 3288703017) (lf 3288703017)) (node (lf 1958111) (lf 7379562420672666271798) (lf 1958111) (lf 1958111)) (node (lf 202317388120112) (lf 8707502788712033533960) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 118208171532423) (lf 107214061666350) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091735) (lf 7084369466302363254814) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 1144030862041382996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304291655872) (lf 135249326424076) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 417827) (lf 139646433460291) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 12885426216) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 1130494775867523092) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 1153055655092715542) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 127554355527716) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 6420169582758764707864) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 1144024264971190312) (lf 8389107765) (lf 8389107765)) (node (lf 1826975) (lf 138003206012948) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370117) (lf 3457393) (lf 6494001601647080685604) (lf 110511187370117)) (node (lf 59926403915789) (lf 109961363914776) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377215173) (lf 1144008871808827436) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 882802294390292528) (lf 16040927463) (lf 16040927463))) (node (node (lf 46730922074131) (lf 13087506460) (lf 1108004268877463622) (lf 46730922074131)) (node (lf 4362477609) (lf 8264961085922410414108) (lf 4362477609) (lf 4362477609)) (node (lf 14966907023) (lf 105565330604086) (lf 14966907023) (lf 14966907023)) (node (lf 16309182643) (lf 90169080578056) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900690) (lf 963869287243235380) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 100617327796375) (lf 819742001921966110) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764505) (lf 15033401440) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260675) (lf 8707655913298387664908) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3162439) (lf 14496956464) (lf 872488965)) (node (lf 30239321546759) (lf 711652309108768792) (lf 30239321546759) (lf 30239321546759)) (node (lf 4228309023) (lf 139646433460264) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 11812167728) (lf 1892581) (lf 1892581))) (node (node (lf 1946263563) (lf 3441021) (lf 1153022670682914852) (lf 1946263563)) (node (lf 130304812884133) (lf 10201563160) (lf 130304812884133) (lf 130304812884133)) (node (lf 118210990497927) (lf 7896071250339426730030) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 138003206307896) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339626131) (lf 963857187447791646) (lf 1153052362329145452) (lf 99516339626131)) (node (lf 16308953267) (lf 8265096193911231774748) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879316) (lf 1144014369366966326) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826975162455) (lf 972867688592605192) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 119309428007063) (lf 1144014371850010678) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558569) (lf 116558836432926) (lf 35737953558569) (lf 35737953558569)) (node (lf 778267) (lf 1130511267736879112) (lf 778267) (lf 778267)) (node (lf 3408145) (lf 91268994875406) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 108864805060676) (lf 13221601413)) (node (lf 31339370061863) (lf 6715389545532692463640) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806208975238779568176) (lf 7379517379178834346028) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 16846323828) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080497675) (lf 810737553325326360) (lf 1062968270456193062) (lf 2080497675)) (node (lf 91277957943850287122137102) (lf 900805692213231644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502125705) (lf 963865986091106350) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792429613) (lf 1130538759554515012) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957683957892) (lf 117653516083240) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859493557) (lf 864777994169024542) (lf 134702859493557) (lf 134702859493557)) (node (lf 9002984002601856041108) (lf 9371954901322555981888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1024123) (lf 1153018270757289992) (lf 1024123) (lf 1024123))) (node (node (lf 1286173) (lf 1335372) (lf 1286173) (lf 1286173)) (node (lf 105565532881048) (lf 900814488306286632) (lf 105565532881048) (lf 105565532881048)) (node (lf 1663131) (lf 738675560435449868) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 140751985033230) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 16376332404) (lf 9597689991)) (node (lf 89462576903014139050622984) (lf 7084360455804573614104) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1153027620231119024) (lf 963864884029259820) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 792724804284579878) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288440841) (lf 107212853018652) (lf 9002902917461288992816) (lf 3288440841)) (node (lf 8781505959233624260750) (lf 7084333436405832597532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 109963242962996) (lf 15772246155) (lf 15772246155)) (node (lf 17114718439) (lf 17181925592) (lf 17114718439) (lf 17114718439))) (node (node (lf 118207768879251) (lf 11543273516) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 7895990176750040891422) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 15033172044) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953183) (lf 9003074032256896827400) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 86441664369572064459407374) (lf 1144031961552699459) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 1008905279020367912) (lf 1564827) (lf 1564827)) (node (lf 123160135106716) (lf 792718756098211854) (lf 123160135106716) (lf 123160135106716)) (node (lf 3260711) (lf 14496743446) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 17181212708) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 702645109854011416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 8322121768) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818524) (lf 10403102742) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 900803497552822404) (lf 3309941) (lf 8707610890496253411364) (lf 900803497552822404)) (node (lf 97318390292645) (lf 10201169944) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026937276696404162) (lf 8264952088618760306734) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577847527) (lf 118759068229680) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 1144021518205829148) (lf 1108013066178445416) (lf 46732801155093)) (node (lf 105564995961004) (lf 864776895462899740) (lf 105564995961004) (lf 105564995961004)) (node (lf 1835208) (lf 1008906378532192310) (lf 1835208) (lf 1835208)) (node (lf 68727329300533) (lf 107761266884616) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1253401) (lf 98964368547892) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 7896071241543333707806) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493337) (lf 698134917183275016) (lf 123709622493337) (lf 123709622493337)) (node (lf 3416479) (lf 8707745985290935238668) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3408201) (lf 134152230699056) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 711652312329994264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341855) (lf 7895990184446622285868) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 16845930564) (lf 1876131) (lf 1876131))) (node (node (lf 3020136461) (lf 3359103) (lf 1153049058962374692) (lf 3020136461)) (node (lf 8707655931444491223180) (lf 6420178592157042720796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 109962840309806) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1130534360702631992) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 89620801880094) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864357) (lf 117658213859356) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 12885524544) (lf 117112149942421) (lf 117112149942421)) (node (lf 113039213249465437307715638) (lf 1153011673687425032) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 119309428007049) (lf 12885450816) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542169) (lf 963857189998084126) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 138003205914632) (lf 1810643) (lf 1810643)) (node (lf 3178773) (lf 14496677902) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 134153572876356) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 7895981166252251250712) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047669808) (lf 8264961094718503436332) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 2097403) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879698046982) (lf 107212584878104) (lf 9003074048749571244070) (lf 9961448981879698046982)) (node (lf 97318524477583) (lf 10469310492) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 9371954891426951331886) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307833233580) (lf 1130533262130511942) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 30238650343447) (lf 13087244328) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 10603528222) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 13422395464) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056427) (lf 1153022668803866632) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 13087244364) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516147) (lf 11543085096) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1130512367516958732) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 96766955749396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 134155988795496) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 810731504132325400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614467) (lf 1144008871808434220) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 891803996086911014) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 149536802701320) (lf 864780749122306076) (lf 1153049059767681072) (lf 149536802701320)) (node (lf 3288719405) (lf 8264925057125391384604) (lf 3288719405) (lf 3288719405)) (node (lf 12249124504285601153036) (lf 1144013269854945332) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1144045712696983726) (lf 1099008059235991579) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615582834823) (lf 1144021519279570988) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104703966975552176150) (lf 9371729702649489375262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 17046683724) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099733975230) (lf 972859992279531532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552459926) (lf 1015875) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056371) (lf 1008906378532012072) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 118757658837006) (lf 6510338079) (lf 6510338079)) (node (lf 3309867) (lf 17181098006) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 127554489745446) (lf 1335431)) (node (lf 125905692565637) (lf 702645113075236888) (lf 125905692565637) (lf 125905692565637)) (node (lf 12685058205) (lf 14362001448) (lf 12685058205) (lf 12685058205)) (node (lf 23623114844) (lf 1130512368188047382) (lf 23623114844) (lf 23623114844))) (node (node (lf 5033287691) (lf 3309943) (lf 972874287541518372) (lf 5033287691)) (node (lf 130303739125925) (lf 954846692208443416) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026937276495052932) (lf 819750794793762862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 1062946279485440048) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980732527781374738436) (lf 783715955963707422) (lf 140753462034542) (lf 83418980732527781374738436)) (node (lf 12886352046) (lf 864776898684125212) (lf 12886352046) (lf 12886352046)) (node (lf 16309199059) (lf 116560447045686) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 129751499767816) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759285257) (lf 100066497495094) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 9371810767442782191646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638552) (lf 16845438984) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3547567) (lf 1062968268711362572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 108863999754296) (lf 4630683653)) (node (lf 1035927981531652258) (lf 819738698689347608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114341567) (lf 7084360466799689891884) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 2056408) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3473791) (lf 8560081975002093977638) (lf 95118293049483)) (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 11677564974) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 891820488761327684) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 1144001175226966046) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 9371954881531346681884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 8265096213702441074752) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310323383) (lf 8560036922513145774088) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 972878684850667656) (lf 963880277192015939) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719541) (lf 9371954882630858309662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1130537656016338952) (lf 1827027) (lf 1827027)) (node (lf 3211543) (lf 135249460641806) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 127556637229126) (lf 2617319431)) (node (lf 57727649128485) (lf 9371720692151699734552) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744817) (lf 7822284272944942678060) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564517) (lf 882795697320525860) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 10939990040) (lf 9076626843361478115376) (lf 96217938911367)) (node (lf 96218744414351) (lf 6715389547731715719196) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012041) (lf 100067638165556) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 1130538759688732742) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 819749701120606252) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 7084324430306089467934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 139651399532616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020088513050138345532) (lf 972886380290555912) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282651873428) (lf 14228414548) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 94905178124558540946620442) (lf 900815587817930792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 1062934733606715404) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 134150351650836) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 135255768875116) (lf 13355901063)) (node (lf 11745452171) (lf 100065759117336) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 117659287601196) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1130531060959739942) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 107212853313564) (lf 8707908139066776682552) (lf 12013707411)) (node (lf 4362477615) (lf 7084360458003596869660) (lf 4362477615) (lf 4362477615)) (node (lf 1827015) (lf 12080611380) (lf 1827015) (lf 1827015)) (node (lf 7315726385) (lf 140754334679156) (lf 7315726385) (lf 7315726385))) (node (node (lf 118208171532435) (lf 11677491246) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 98966650126366) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 123159530176596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249059040) (lf 127552744914956) (lf 17249059040) (lf 17249059040))) (node (node (lf 303139) (lf 17046683715) (lf 303139) (lf 303139)) (node (lf 9224227824150015983770) (lf 105558217064488) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431)) (node (lf 3522861) (lf 9076590800270807924758) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 135251071254566) (lf 1597579)) (node (lf 1026915284114751620) (lf 6420178589958019465240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592303) (lf 123153624596520) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 16845668388) (lf 17248821469) (lf 17248821469))) (node (node (lf 11476787339) (lf 3219847) (lf 1153018272636338212) (lf 11476787339)) (node (lf 130304007577765) (lf 9371909843336049639448) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 819750798014988334) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047028777) (lf 1130537658700693552) (lf 7047028777) (lf 7047028777))) (node (node (lf 83418980840616371656237060) (lf 878307491057238046) (lf 9003074085033454960744) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 1008892084881031196) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 17180983304) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84122774184073) (lf 1008913531129298998) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 1008893184392658974) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 1130500272620437512) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 1153051256375050252) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 130854232637496) (lf 11074084997)) (node (lf 26940786663461) (lf 83571205537816) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819226783) (lf 98967589650476) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 16846258284) (lf 1990851) (lf 1990851))) (node (node (lf 94567463469188) (lf 734172511369134104) (lf 1153018272770555942) (lf 94567463469188)) (node (lf 61026049777679) (lf 711654511353249820) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125765) (lf 954858786836348974) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693645) (lf 1130533261996294212) (lf 7315693645) (lf 7315693645))) (node (node (lf 6641530511650192507012) (lf 105564055535656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025331) (lf 774706000279437342) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 8265105220901695832128) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280365750) (lf 972874285662470152) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1286299) (lf 116559171977292) (lf 1286299) (lf 1286299)) (node (lf 105565532897460) (lf 783720896249823272) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 698136016963354636) (lf 1728715) (lf 1728715)) (node (lf 3473689) (lf 1153018271159943182) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 17181491270) (lf 4764852231)) (node (lf 31339370061833) (lf 8264925054926368129048) (lf 31339370061833) (lf 31339370061833)) (node (lf 869299194305118384) (lf 864785694777147436) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206178758790) (lf 83571205759000) (lf 9002893910262034235440) (lf 783713206178758790)) (node (lf 8781505959783715651750) (lf 94568469331996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181279307) (lf 8265006135112823734324) (lf 7181279307) (lf 7181279307)) (node (lf 69826438324271) (lf 138004682965102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84023517438318590189256710) (lf 954857689941966892) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 774706005648179230) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1008923970718318668) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 140751984984072) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10551816850382935736334) (lf 116556554731587) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 11677319208) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 10403037198) (lf 8389369885) (lf 8389369885)) (node (lf 3260709) (lf 140751985082388) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899151881) (lf 3309929) (lf 17181818990) (lf 4899151881)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 55531042086981) (lf 1008900882853265452) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161436819) (lf 1008895937198424092) (lf 140751985475652) (lf 14161436819)) (node (lf 4362477613) (lf 9371756723147742019612) (lf 4362477613) (lf 4362477613)) (node (lf 1958031) (lf 864791189114060854) (lf 1958031) (lf 1958031)) (node (lf 7986913395) (lf 1152999579059339272) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782210711) (lf 1144009973803499566) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505339063) (lf 7379517371482252951582) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 123159664394326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304291655872) (lf 17181016076) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1351843) (lf 139651063988348) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 105561438289960) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 1130500273425743892) (lf 1827031) (lf 1827031)) (node (lf 3359031) (lf 91270471270436) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p31825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc2528576a35b01e48d6528f825e17942a251b7888246da946d28d19c6102c61b528d88020fec1fe8c40831740e40cb8fd2830f062c00a81868e430eb43905289a5124a2c803825920754a2e12e826520054a2678a8f0d04b63c1a943d083201e0ccc7ed528583fe011410d5283884217bc906472194da0ecc670471d81ea04fa36ac7210c561c72368c6d50c521b42940c4d50c4549fe3a385db01664844364828b24fb22a43fac8890fe91fde40f87f6a4f719dc350527984da0b12297c52f0b9149de35986eea4eb026405d52738e021c6a938c7010cd21c6a1bfc0d300450de61bf837907ed08f621d843f047949be21c8392a4db03d40c2526b8c4e496e31486ee916f0b143a488b68fe3496c3f8420d83ee00c4143820ca4d3026406f52678bfe1722932c099017d498e3a5877a8e8b463c1fb870506511d063a086330e89496e45288b2825304a492d52618402497e34b823ca41310cc904481187ae207c408436d86da22d4401c89b1005497634787650e7d125e2398669092e179429f8450a4b7179422852598e96463a92bc2ad056a09cc05e41f1887e07c292ac73f0e7a0e442bc5253870a15e20ecc1bf03b1494621986eea49f026405e524d838a06fc05e524b840609cc011524986c608ba923c43308bd1e163cc8785104e127a922c0170c85490e342849f88da127a920c46d00ca1282446c881111948fe18f83f6a47b08043498642a47745843cc456381fa158c28e52398d2601ac11c523780ce48623eec7dd113e1e6a91ad16110f548ce13882dc908f226c42351558e8e4552918c47309a2010424a522f8d0e1a923c7c78f245b218c308522b8ba21d42241c46b090548a6236849aa44f1f6c912c89d104d488e9119225202e08fc803522584ae092c7ff5223a00240a41229010a44307dc106521f80d2022a3a8c7470ea11d4e3a384070ea5487634386a2a4370cb43268035041d201e0fc806106c208b43f1c3b50fc62274403521984e2027c06f521782da180c0f940c38c12110c3b840c18182002c06151658876459290ac74b0c021ce43b75213837a109c0a781e2a3c3107c8f0521188161b243ab520f880217442f5920d8c261134905c86910d6206a0f7c1c103dd11a62fd8468a41309c418682e2a40f176c360915488d31d2c3ba8149886e1dc20a1c143001a0522233c1ff007e19ac1a58220812711a41ec84668123024c0048090a40b012c24852038a36480627d8578a3ff027405f51fd8ae217228fdc6130ec647e68a48860a32f0c348cb47bd91361ef28fbc4410ee547d632f848ea3e7193410651f1840208e229cc201070208ea296c52d0a7217228f7c68d047547b6100868d047147ae1c891d885af027c16b80dea3d3197435251e7864e0fda8f2c31f0729478e0258144a3c310042264809a3b620228eac1bf23a944ce8998b2101662b7a3b9c74b0ee5202e440880a846b080411a51df88e6125a447c47303fe013401147b18cca123a3c5c89f0f6115be3c5888e89ef13c427b856f0b9137d66fb8df50b914776336804d0925476e44f87dca3b31c043a140a3838a028a8ebc2cd05920fda8eac5c907c2076a8e2c4fb09f20b8a3cbc7d90c261e5c43647cfa38a1f3a8e9c6d705c547463a5823d0d261a5c3b951cf8d2e08ea8e6c2010479472e07d8182a39303d40c1513d8bc644f28e3c41903ad47164588860a38704e40948022a38304940998022a37f13ec74551bd84e20b8a0ebc5e503ad46ee1868a32a373214430941f18c0e070406e81f0a36f1d2c30286ed0ee146d61008699047946ce2098464a34f06fc8d347b391021eca8d8c7010e3146be44f8822a35b1a6411d484b9162212a8d5c7c510c546a645287f090a3228c431484f90d621423c8c791109d469e20981d88fc3209442f87e0a34b10448c6476d8e961db2457c8af0df1468e3fe889b114d468613882de8d5b189c39f46ab8d56189c356519f8f9622aa8cec0a50d7646328cdc68f0e7d22be45788b11105221e03e8f0a8f271e4c443517b881245ea8ccd1491141465e208845ea32b0ef48a25193873a46461f582e6a31f080c10283f6a31b09c4158518b82e606ca8b4c74722d14626122900ca2d710748b55187a2e6112a8c2c8170f8b22943e247aba2e611223cac81b01d61e543d5518381ae07c28c0c47708f217228bfc5110aad454e8a986fca2fb0c2c226517b8bbe1b0c3ab5179863e45de138841507ed45d60dd85df039545ce4518816a2e3105c8b7c12d08a145b618b82b0a2d70c741b651698bbe1d528b3c135037145960e0816b03dd458e3ed9161913a1f8a45dc8bb089220763cb881c90df1e144378624916f1d8c45b87fb91121fea8afc44108661de28aec2c511061fe645887f8a2b703d40115159838207c28abc5150a89455637c875722a72214451c8a5114545460de830b084211340f2914f902a453645887cea29722e43ebc86b0fad452645888aea28f0f6c1ca5145881e117a8a1c41505594506226913f915e22c440a513d8832076289dc41f07fe06ec175844d015e206c0e687cb8f2a1f2a89cc1bb015e073489bc0eb226b1f1445287a6a26702bc0588c6a83af06fc09781d6a26318e431881c103de05b40b5874288a306fc0eb444f88a20f24227512f8376174c1ff81ca8c2f06f42f7842103c5185630b859d0c29) (ReplayFast.packedGroup 6 0x4742989c5fd03d94c4630481f2a32710e48c952e9970a0e8c5bb52b38c0e07b2952c05d057219e411652a38d2212b293fd2b32471492602f9248a40f481c92152558cca124a924d2430d0a0ae4903523b8bfa4562908c5e303a9481e41687eb045947ce8f99099048e42328f9c24f04c2421a8e8c2d123071a4c8f8517b8c0e110c8ac516b8f66001a89cc185031210ec458c60722b1229634c84ac913b1a2c256489b8d2e495244ac0572475224e25a92a291131d1c9034881881244e243cc679249114ee347853a8e5f018c3974877881649fa43ac20123a121ce32d86a490d711b49524721888a1c820fbc1f723e521a63a39210839706ec0e541df837a077a0f2c1bd03c91d663a38758842307dc108420b83ee082a107c1f7041d07360dd81cc839f06ec0e741c98376072242fc3a122d5079e0de81e683c706f40f141e1837a0782118c1f90461128623684a0845b07e4116422b83f208aa42ec43f23051d7e3a4875e8ec31d243b0475d8e921d7240fc74722f51d563a38754894711b425147578e8e1d5a3b1c7490ec51f6640f87d88f9b207c3e647ad903e1eb2407c86b101d21064358868902721ac42047c190d61f023c6c8130f191e8640987a08f13217c3c4482b90be20aa3d1c85f0f4520fe444883e9067222441947ed91121fb23d4c8890f5120c644d88308ffb226c3fe47ef914a1fba1ebc8a507ad20ee452883a906b22c441a47ff91621ffa42dc88111291e1e44987868f0722743c1462590f2189242cc8770c49215e43a862490ab21cc31245ab90b216aa41bc85b0b5520d642a85aa901f21742d547ef90ae16aa270c83709c11e1e41a84e087af203c1eb426f8fde09ba003c787000d1e0e3c180068f131e24003478d8f1a001a96dc1bf25d14b1602f92daa53b01dc94e523980ca4b121cdc475073508f6100823c8ca7080491c420d8ca608322b1c4790ac5490e0329242a42f070490b521b84b6486a902c4732409465e219919682931d2c0a447b188e61ec28fac47323e90b5e03882d6a27b06fc89e41018386040213ec20304f91dae3a5876a8edf1d2c3b747718e961dc211bc201046d074e0df81d283ab06fc0ea41db837e076a110c1ff044108760ff821c843f07fc10f449188e6124235cc74f0d7112b623a84ac86530814194451d88f2147210dc1ff043507b60e081ec83e707040f941eb838207aa8b4c40d22d1124e2398492891f11cc24751cf80ea473a413c605104d21c634a88708a7301d429c51ed80e247b290ac43d2429030e3a580c2a36b01e48da51dd88e64772987c3eb07ca0e5224dc67708da15fc24d530d8a2a15da985c163004508be33c81f9246a08ba11cc06b04020b3c11c42b589ca1722157c2af07ba0ad2984c01b0175131e26384750ace0e6a983c66525c145e621c91788fd7204c3f552e5849e4b92982c37507ed4bd634792f4a52f093c94b5249849e492491ad2350d41473e1008391239d4c0e2df8580a60308041c18697046d08ee100823b04720dd48eb52ff8a464bf64318845914a211229dd2af0e7914be29d852ea5f707e415f822c890b11ac24252f98c921a8297bc1f9045d4b960fc867925c91e1633b8784a5eb1d9439e525f80ea08041c8925ea3f719dc24f489f8402227a8d6c0d50045227e1c091ac913302742e446b58d6a1722413c6ed23ed15ce2b9882691231fac312881310f114ae29585c88a0f141c2e4487188ea01dc2ba84ac8f7717b48fd40058cf61abc39688911132227c40988710f7618940028160a5e719542908712a52b01640c880f306d2154494a92c4901b18148c047b9916220341eb479d8f7222043ce52f1882a0d6a24ec46d09394bbe0d5803d01154b0e03292c325894bb610091aca5d7067c04751ef840247ba2a5c03d0111151e2a385af0a954b0e96187ea892b11cc24a52e98bca0752973c65d25ab1a2435248239046227c03292d48f6b22743da52e586c208ba971c5bf0aed4b86239804709250cf61a2833d07ed49260fc9248a5bf03cc0b051ed859e47b296ec6350c6e008a959d2b31055209e2b685c88f331e6441352db8cfa127a96cc173036d4b5e3028772871f0e241c783f686fb0df41fb4897913e21c4312472f8d0211b4952855110561cbc42f8896904b080411d456f8ade209296ac82924854b4e0fc805724931a0c92452d188d600b424252cf8f8a1f42966c27907ed4b2e0e881468a7b14f438c52c983f21a0c1b4822ea58f1a3435252c583f21a1411745398d1a14e23c7c5ab0f1e215a961c813105a490a960c1af01214afe221860903dd4af643f86a0a52f0d8419887e3252d4aee00480190cd214d424a4799913a1e6404152b985420a441fb52b7a35e20a295ac7410e861a3c23452b390be1fa2958c68f0eca4974957c6390ddd15fe350922510f515f62be85b70afd4ab62c392ab8a2a15ea954c59b094a165a953c6690a6a48c2952c6810aa21282951d27b00b221fc041879f90be1e7a90fc1a5243d0e6e34a806d09590e661cc83e307354a8601d92648d531974354521b83ee486a94fc71906461b5294bc1f9252d4a7631f86330ad212b294dc00d0012060a94cc009030948ee0fc824d045a48ec04152978cf20184117529582c21f9c26cc8810f710d7626c809086b30d741ed8358a52706f43a485ed085e1d848a581e2a523)) (q (ReplayFast.packedGroup 6 0x23a61ef83f1056252441f383df07e20ac447484ff05ba2554a498dc91b7e371c15c828312a5524e1f383df07e20ac447484ff05ba255414282f912a552460e181c5043e07fc3168022a91f1084225495b838607144ad895d0045395e72b823f04aa366a72bce51049236626f9cdf304ae092c7284df39cb208fc73a49559bae13fc0718df291d3070c0e28201004618b44aa8dd711d2087c72d48e9837e0a044ae80b111d125564aa828312ba1b044b649558c5a11cc4aa828512ba13a410f8e5692ab087c6e34953838607144aa8953004552361418dc6a91705440f053638d3201e49b154898696087205ac0b50399521e33286630a815216101820105b9520e2e991a2a90305dc0be8022a8ff15f42c085150b3551f613b82e2a8f70bec03e80eea8f310ec301817f03dd51de2e99462a8eb180c0b681eca8e7180c0b681eea8e3174ca31946fa356184a3e7c7cf0c2951b630a80eb28d71eb4436428d8f2e0792144c28d07960a22a34c58728ad519e8a4914d085e50f40f286d728cb031428553038bfe4c0c28552938a2a17fc2528585252215e4391814b2525518e20480af039951862f685ef172d15862b085c88a4f1444293545f825a0d62a2cc3fd05d65162a2ecf2b215a094484742e58bfe12ac28542e185ca0f94170545b825e4b6aa1bc417286d21a62e791b910d15166136828aa87f1ce4a1f5457825e150aa2ac171036d514e2f19170a27f44fc3b05451886e1dd4a22544f8d2e08daa26c26d05da21daa25c51b020151262198312a88f00f404654118bc6104c22884370eea17eca088462a88b103c1de8462a88701c411a544190e222941ca5421a842229aa1fc173072d50f621785f50ec550ee2fd8622a87313940515437825a074aa1ac667043d4ff608193fca55f18cc95754338bb61d5aa18c0f9285f1c0c28e542d8e0a03da8e9c0c523a51fce3028148866b100c18e83a304120cd43f9828ca857199c10e53d58bc24f52a14c7f90589509e13682ef051550962ed88688fe71ff43f954238e220cdaa10c8470a4d507e119926ea83b108c3b0534588624d129f4c4070e221d52427c84f0aad221645786f90b464fa4442541b8dba1d8aa0cd1730ead204e40984eaa827178ca0954178d8213aaa0ac14b0365504e89e8451008602dc0908022a82306b4311540f863a0cde20383370ea950363348492a8171a4c11b54098a320402a03c243216d501615894038556199c1105401825a0d5a37dc7930df54f76208830d27b94ffe28a8578a7fb1c241ab53fb8bee162431153f982060d629fbc07100454fd636e88aea7e71b043a853f18b124fbe25581710af94f1631593c4a7db17e431148058ff620129f5c34d0da922be4578762a7d320ec27753e78bfa45928d1c10b03950cde8d18336a7cb10dc3ba8464a7c7168c27753e1827611429efc80f11714f762198464a7b7178c98f53d98e521d829ebc31d0f714f562fb93d4839f044c0e753d58b06188a9e9c83f0f91213e42788b89027204c45553d18cd608729e7c8a9107e13ba9e6c2ab279709d436553c9809649529e3c6630e364f1631c86caa28b10c41db9144a787012410d53c182961c8c1cb53bf8cc208729dec5e3234d4eee2f181d8a77310c41dd8462a76f07949dac0eb27671ea43ea53b1833e49b29c3c03f043d20269c3832f1011456e037915a81ef03dc19451cd80e247329d7c6610d4919562908654a75b19b426492e0a30701c48c153ab8f3e21fc9d4c6790d414e9e022821ea72319b49c8538b80924e2a9d2c60322b14e8e0048220a597010c96553638cda01349b14351809219ac1a88220a74321342a9539f808e12429cec029032e224a9cdc66d009a477a35bc6b704f94e660168082a72f19cc35053958ad212fc4525393869608829c8c04d09294e3e27885658aca157c2e452bd8f3e4af29a3c2bf268d4e3625e92e0906f14dc9024507907e20da281c5030a0d4e2e3309389869208829c3c32f0cae083a9c2c31f072d4e0e25786aa901320241da53818cfe08b29bfc4d30d554df69bd823b0c4e088410f833b051e475c1fb837b04694dee14d834304354de634c91f0a6ef0a3c1fb537580d6023a51bc361146d4dce030836125ed4dc625880630afd16ae42385aaa6df19ac110534fa69e21f29b6c31f08720e5a9b5c5ad0af54da6313821ea6cf059c08053658cc2087a933c51524cd082e105932b0fb54d8e41291f1044245e410f53618cda08829afc41108be4d761f282b0a6b70104266808ca6b319b410f5357853a087a9aac069034602229a9c03f04354d460358088a69f476c107534d8c0e07ba9a5c64d0d414d2633c9326a68f19e4128822ca39b0b6c34991cca3070b6c8c14533804605d406f452b8a6614aa8f5c69723d54d161dd845ea6870c7c1a9427984f2190a9a0c65d258d4b1695b92c48a7f14fc8ef533f8c621b2a99ec43508c922c621a88b0a6771a1c4395339856e0c4a99bc43d07ed4cd61528312a667117418c53318cca477a997c37703114b9603092e4a65b17842a1532ba44a490a2bfc677093e192c2bf53298c124562993c64b0d414c9607a92c306be062232ac65509094c8e32f8492a6430c7c1aa531f8826114298ec43503d54c6e21d81eaa6330c8408051f380d6023284ad1f3214242241259094a62f4adc250531580d6) (ReplayFast.packedGroup 6 0xec1424bd780ca3712261c0390985014e0298953a49a239a3f0c0192489130e24187e12441014e7128e351c7a014c261868d12a5130e2618e3d00a64cec0048bd701ca3792261c00900a638f411184c326762f5c0728dee8987088c2618e3d1b4a014a6e2c685240d369600485c70b7a254c343850b17af0fc41f382df11ed130e029868b1c7a196c26145498fb61ed40b0405380f638f44738053095e4c1c6f38e39096e369472d42db83fe011401140539c72014c27c8dd900a615241f883e705be0b6c7338e9b1d1e130427d8dc517ad0b6e07286f505b5376602984f907e20f9c6ec82e31781376624c80c505b61bd48df42db8b8e16f42da85c309f637d2029c8e71bb2014c012924c80a7493472980450012152413f805323b607dc70e405380a620a48fd8e3080a707140e0805900ae014c7378deb05b6037a729c1bf018137664738dd91d16016492680250cee15240df80451ca6030413f8e549bb315240df8dd900b219dc37a924d01820094022827f1cbe39560fb849fa44e127a728c64b090537c625e92549bcf3a4c25b8e869b8b0afc6f34873a3721d5a2a4ce3d0a9221cc72a8df105520a144ad80711b8937c66f88e9304ba394a6f8c26304aa39626e2ce5510e6371413180e51be1374e25791dc9b8b21cc749825d1ca60aa4473487390e6196c99f42a9808a0aa26d6d1c517811b4e72b8e671ca6090c6ce45499c7a4b7c2de83e71b8a36b4a1a8dd30a921b5c3b986d31b32398c22e87788da7196c14f86d310e5374e32d92d48a934cec2a48edc9ba3013496e4dada5be15246d64dc59c7a152496f8dd11b8a36b26e8ce3d1ba6152496e804525be378c6d68def01c237426e9cdd31ca9378e038948c9ba74b7c73a8e511cd200240388de301c23a046e94e69a5be39d472881bf291a378c0708dd3054a0302728c25d1c3936867348db11b36093c6d04d999ca236646cd82411b413a060df81c52909398e73182431d0139d673a94951b614bce39c839c8adf15bc9794de39be209746f14e55a5be36522a4d2df1b2a070c2da85c30382395433392dd053e0124004804d043a0c64a499489076e0ef42a48e2d1c8a37ec0c185211c1e064454a5493a6fe3aa671582651c7139a6a498ea89cab4dfca4b4e519caa09641268e509cab39a41218e54a92f387412e8e389ceb525c73a82431cb1525e128825d1ca13aa675482511cd152566cd82451b31524e132824d1ce952460b981b4a91b07140e082cf01bd521615280ba8553199c154821ea5bf523496f94351c414b7e96f8e2b048e0904a42548da5be38ac71c825b04c2521670e93791c494b7e96f81af1c6950d632d92c6a727135c3555379807e4b7296fc09109aa38d215cc1c3038a0ae296ec29f286945ae33593929da3487428547dd8fba486a760c6691bb53ade1f883df037e071405e80c1008a0ab26f9c4b3093d375e01d808c9b9b0e0411a4dc9869215126e3c5f503c9371671082511c7136fe2ef840d0ead2f1e8a7844a978301e49bc495b92b6399c1318e7492b709241288e92927745ac08d48e7850a38946e280e301ce377c0338d94857318b43178022850b0a146e682b911cb199402084cd09250ae67608e2507e20f7c1f388e703fe08041558df31272239414082b911ee13fc16f42b9840237241f394851b7e0ae449e48e5837e23940ff80af1b8d239e49d83df07e23734473803f05563b447608e251bae371471682811c6a13545e3895b09f23ada49dcdcd11ce00fc7688e2504ae3872473ced11b9a38940e181c50046239c1308257049602243168bc11c3a3884715822107722092473c62d11ce24ec110494192b638b249dcdcd1c4a0f9c044830b1281239e0df88e707e20f7c155893b015e3712768ce391d83373414285c707e216f41f3865b09ae1a9c343868d0d160b7c47b850a928346544a0493b8386071449c893b004537366e68e391d824dfc6d644c389861a9a760d2df1c49370671684b31c6136a61ef83e708bd369627c8da5096e12d46e04da59b5212c46d24eb78dea390272dc6f51d81376637a8ed09b9b38946ca86f51cb6376427f8dcc9cb738940738d949bb7132429a848e9b9b03940738dbe9b8313e475b4d8f8d6648f261dc6650992124a5e0c1c3038a4b72369c6310da5254e32d84d30d45223e0e183e707da07040c2818d034e0e52142c2851c491aa61968bc0850b38f41ef83f10562223c4a992df1b2a1aa40208e2d050a396a4adce31096238e2354cd8f008200fc01e895b0dee374c61d868709ae1aa261dcdc11b8e37341ef85b507da170c6ed835b0a9230ea96fc0e71b893a5e27484b70905396e2748c6a987714841998c3a9baf00fc70e4dcb8bde0a324aac54d06be01540c892de92a71bcc72048e98ace0e5a447c3df07e20ac4a48888f07be0fc415881c307ce0714474895b12a60b7c10089690045254e4ad895311ee171c0e185bd038a2554100802308ea142a4adc95b291a375a4adc281050a396a4aac955057a0ae473d49558b8e16f42da85c31bca0aec6fa48f7838a070406f48e987be0fc41588e9711ee372a447c3df07e20ac44748e971b96223c47bce53050e070c0e2895b09d23a1c2398023040218bc7338493099a36741218938911f372c74b83df07e20ac40e181bf038a07fc44780231d0e13a44ae80af11ed))) (q (q (ReplayFast.packedGroup 6 0x8a8e9d43d23a6371a8b6c16d23f143667268cb59c9e45e2596d19f1be9267e376899e8ebf55243be830b299e0c2c20095110846113440b88a30ebe50cc65a4abb91461f1420a85df249a37d43ab83eb22d91d7eaa4830b08025444211844d102e228c20a877d0ebe50dc8b79033053a172ca97945e8ebf54442119549061610042268815229a53b440b91490efa2aec86c8b2d29d22e0c36e904529260d8c3af50d9882a4934583831721b22b32596c4010846113440b88a32a3a54f43e28415040a0f8c1f583211202177c6fa916d0ead2406211844d102a45245838901244e2cb41bf9216aa3b1c24a8e4b378b9645c2577c74f04ea0fda55dc41f05ea105418f8401089a205440b914d2292493459b954d15de2aeaaa6c31f0876394c0b583970e461a5c3b085e903e603648f84367837a45343fc83670f7153b62fa94ec9577371c55d530b82d24c2aaa5c067011945b605286bb22d92bbe55d80cd15dd55263ad9510a927107c163949323c1551e20a83f706a6084c925437f81b20dfaaa2c1b9036a01a4046528f8b0e145494755438bbe1d5aaa0c817102a1d1c0dd924d06361ee2a9fc42b03c946b606d91aca2ef070c1909176aa73177c20695390395035e16083d506e5034606b80d0aa7b084c0988358a95f033421594aeaa7708948095539a33e45a2a9bc7f50f9153961a98709053a5392a9acb071bce343aa99c28f06a954c6934800924c954be38487548adf1bfc2b7552d8c124592a95c71906ad50a61369429293d54a609381370045549e38c8358aa4b347c1d48aa0aa474614226552182d647e2a8fd14f089954768b48b34aa370d649ac8546aa235444a8b55198f0252aaa8bc7812a2b0c2ca555329825a2cd243ac87500e24ca2a89c26b07ed544674d8d88aa1f41fc83986f120f1543663e949d16692a6654c815b1455542e1f583dd06a9034606880229a3329d468c815117051d662eb8758aa131b0c63e456f8ade1952449c19704ca224aa83c35506ae5416024821e8f831f0440d49c5989e0ea4528499f8882530413880dd23f2473c17349498802267c4e28949286645cc73a550389c61ae25cfd433173d54061908022a9ff267c1d38948a1b30e9c86c5429a8521f0a1b3c2c106ce077aa7ec40b0bbe527c8cf8756a9f71c241ad54b38e6e52ca381c2df29f60b8a2b6c74b23ee172434a87030ada1d0aa7cc45129f2076213cd18f04f20fdaa78c41f29e153ee0388824a9f3010c05f54f783b211440219264a9eb461422754a785fe529aa79c22505e64042a78c41d193546f622091bca9df0c8c1fb54ed819a0792a75c15b03bd53a666580cd1765539e31586270e8553963aa85cb03b5538ea4c835aa9c30fdc8c782750c85537e60e807d154153768a78446a9b7105419d9376a9b3006c0c454d78e06190aa6ad4c71a89534e3609078a9a301ac11a54c78f02531aa67c3152065533618594cb863240caa64c09f04f9531e18594c5a36e52aaa61c33b07ed530630484430ee552fe389888d10ad52f6361902aa977175c3618756a97304ec0ed54b78dd2190aa5ac2f523c152ce3998642a38717948e154958d925252a58c81d0895515e2c89456a95f17cc0f254ad8f8a379aa55c317206552a6a4e8b36a94f1004a128877115a0f4440e844ca94b10ec1fb54598fea51629abc04526ad4f8620b93e0a947056ca50c5f303c5454e360915328671b04a19549f8bbe518aa4ec81f0bbe467ca31549b8766113aa4cc3eb0565525e15782b304e20c5aa4ac0b30515524e3fc8814a91b105c228547b816651ea3ddc7490f7515fe258857ea91719a4247541b885a506a8bfc5eb22fd083e32b820e9be701646f9543f887a50faa34c51528d152262f9948aa803105ca0051a3880a468a9a3c057268d4cbe07d932e84df07ec137478788de1e1a270c46f09c14a5e0c99296816b102405a52618bea4982913c429244d37d62068df49bcb01b46f253e98bae4fa232ac0370ca94ec603493b0a7c317949f051eb8ad647aa9cac07727294a9612592a490d7018c4355485886a48ea42ec1c110b950d620981d6a3f3181c8fc453f8cd214fa9acc04d26b1229603c88a4a7fb10bc8a6914927f9504e21a9472a7fb17d493081e30e46052c2bd53f78b9e184a05ac5dd01694f662fe858f0c454c6e8ee93070555470e22881d90132470a988c13903b549862178760a49b10342ef87c51146072c9fe9168a48b175c086840d0395489e2f893d8a4431764a3152078bea45348a481e306ca1d826f3c5dd1bcd47e621f80dd03e546fe2f686109dbb1064a094e9b8f0246da749c5b303b53a3e3c080c29d1717ac743c5d30c213a060bf931a9ceb0e9c2274e6f83ca4ecc0764e69882e075a49dc095005e24ea733c5f302a2078a731c3031101396e2f787490c261eec43086d7229a482406281e49cb3184472bd1f90ec1395630484430edd394e0b5843b0725387616f82e301324fda6fac5df039937be07587a50f4e453441d93e303c937ae03892609bcf02c40e6437188864c421b7c371079e0dba11ec23d03dd37962628dd68a7f012c29f4ddb80d203d40cf818885b7070c0e282da8acf159c3a04dd98c421dda447c07710e2223a107c333041d37163328dda911f15a44474da580de0632261c6590985254e0a78e0e80a7014c6ca89530012) (ReplayFast.packedGroup 6 0x1054a6d829d06923a4a3b3cc1d01ae54446a2845d1c9a11748108e4f29b6403c122824320e64e4c78f47378f521efa29eceb51dd6096c73242c59d6a3bac1328dbc81af361cabd80d70a7a0b1418f8201082a118c3bb8737072e1a5c3b291f1003201ac3b3835526824a223b3c74b063e105410a828f053e52cc90b83f68e6f01d41c891d125ad1cce7548d94858b0c7c5ee82c511fe2d348f48c210e961054abf83f705260b5c7d986c118150b1617482c5184218240f791590722460ca6042c5885a0b14605453daaf6105429e8462844f089c9818cc2844f089c69080cd176e4c0c36e8bab0e5244aa29ec0d72816513c96b8776844f3bfc7e582651f85035eabd8415044e035c60e8463063e0e543bb87670eca1d2c39987370a7a332a39bc31f072a1ddc39b83932a3222bcab98d988a7b0c7c1c9841502de05943e9954707ee18b48c0828f2a1614f41a947d3838a388472080df057e377a06bc227183a035c3e98d1e8453019c11480888fa7561c5d99013044a297c03e814f1e1a3f9403491cb2a31035eabd841501ae118a3b6c6a5245e1a243b640d7983a089c1748d870eee035c68f436780ce0234114c00b01bd035e6658bb30e96105411280cd20263e9c30280d70296056c1b28d7f203e1d9480d82292652040c1128e21084e10342ef91750f861f341b388ad04d61d5c1fb86f10682405c9c990348453404c0da81b10b1608a4aa540d7884e077c3ea87d30ff6200c16380d70dae357aac7c587036956366908c9aab134a6c0348088999f14742e44cc39936330c6678b690f4717cc217922702b61e8a690cb831a4247a6215914aa06b40d412c824d1ffd40d678482411e0d394e729824f049a3c52729d01704ca3c224cdcbdd17de2d3461084252295089eabd81c1044e0c7c1c98e532a3222be20a831f072a118c3bb874b0e6e0fdc1478355183a47a4944449fa0c641943789060844f55ec1138c1d1a3e127c66548838d121d0c2f4c62b0d49127ea22822520261ddc24f8f0904ca096480b8fff042a48bc4cd86a4893f27ac20a81c11c46463c6f782298426021c7ff86ab04b6405a113c27f065617a452f8bdd193601f41d58f0d202602449a68229044e12bca8c806906420224abc8025042601048019035094a1964108849f206d17a660e95891a3d0b1636e86c1115e222437c85e90796220c8ac87f90589562e1a083f6ab130894809958787562a82a8cc41500d254640445581863e05acac08e52ab0b431479e8259212537be30381ef1bde4562ac1c25b1ffd56061cb869723e201c40f5551984265462abfcde31bbd55f603880751f4555eea888d44aaf301a40c455778d1e4abc39f4abb881a2aeaabac03b055555ce6d082150d4955c621b8462aadf01d48e85547882a0fdcaa38131249555b61fb956b80de4862ab4d40b289e1db2ab3c00d0311559617182dd0d26558e0358824aac308d4a21807503d5557e00980bca2971b74a76914b287954462229510aabb20748be555b8be2506aaacd29b26a952e62f294b8aaaf17d49095555a602502c8da82352886554e03a9302aaa3513c8da823500ea15f2aa7cf2f048a3d8aa88c30b2a21553620e83a908955446a88875b0efa393472790332a9a45e418b554d819e54443ad877d2a4a55261e29044aa831df4a555535829e3f8aa97c77b206554768ba916929f7040ca7d5519807a0d4a583cb07031154466c48e9b2a3121d6304844310e92c1e19080f506a5284e50983a9160d53fe1f5835a858b031416254e588021d52a67c7390ee5498e9318e4ea9270dfc8ac53c18efe411290bc5c70d71475609a8358a2ef1054a4c8352a2df0ee4a484def82c60dfa6b5c5d51bdd357e3918772996b030c3048443182b13fc8ac4367a29a03341b385a503c92e7ea918de6933b17cc8a8499b8d125302067c0cf1b0d25261ff8de6819f1004067839f1292108c225881711462666a198d669293033c1cf84010f020c2c2278817114640cc18b91b7286635aa480ce4f231d23fe5ee80cd16992176033806f0365047e0d381ee819f033c18c830b02331e048194003823e000c08c47a3a296078a3afd2612782078a358c7c505fe205c2264267840a5402067c75f2a221d6c3be8e4d019e0c2c096841504ce0c7c8bc83530b8216cc2dd85c51d420a748ea4267884610042268817114620548a4914d082a04b4138894904ce2e7c6e3943d018a1b5c35892ed05ce0b841f194e528011ac640b88a308022e7c2118815229a17d40f1814b22924984391943d0dae371c06294332292343c98192271abd099e60a885d208a0e9c4cd40cf861654443ad877d1c9a1d7c65a95110846100422688170f8a20548a4914d0eb61df420a827f0ebe0adc067904504ce0e9c5838b83133226742ef95411bea072c2fa8dc7287a00bc05381e301921b6413780f30f11099e5f792071699033e2008423089a205c451951d2a7a105421f80cf06ae493409188ff1201033e2008c15087e0774211844d102e228ca8e953d10321fb43e28271082a09fc15b8205064224042ef95411bea1d5c35880a5014e1aec159826f040e1e8c13394ff01ba033a133c1dd056e034406783a72a69033e7e180e1019e01741334c15887e108c226881522922fbc9138c1501ba485a42ec415087e50dc8b780b7017216b42d9885d22ee)) (q (ReplayFast.packedGroup 6 0xab4022936e8ff71fec1848bdc9b8f53cc81d4d6b808a010c1a94d478e5235fa372c6e5296d34de5c89567017d341628584a50a1d32061fe828a98b70d5c02483549723004c00480be942717d421781e2938b10bc9034877807647ca331c42f1b8d089e2588bd6819f21dc0f880ce81af56d401f8352819f361c06788771d36089c067c877019e10e418f80d7081e0edc8a28b9114261d2c4e281bf27c24b348eb8663072a1ce42cb8c7d0d86418a5c8c40f019e0edc18f80d72a1a04b45db94369427103c06783b710ee10e4ad040cf819e5354113c0d7063254ba067cd1f1766033c1de80d72b5e089c50986c317221174368902a9723033c1de8b91044f1ddc5d98c1d1542053c03e82269427035cad783bd10ee29445e68a1308ba46da509c14f00fa3f8caac8f0a819f284c0678781172346dc43b4a1394262e4406b8c7d0d861b4481e4b91a5ae3072509c0cf1a3e2ecc20788770882117c17480d7138a4f840969171286e16b42d88bb707d6284c63e4b13818a3d02509c427088235dc6b38d6b018a1bb47a049c581ae5432067c0cf2b8227145c18b9114560ea49e049c5ab82033c3be9045138a549468249c581ae271462d8a1327c22c4c6a383a915492c4e213840b240e2054450959d297634da509c9c51902109c90387c3293e284c58955c190ee103c21995a18eee118a7a0cf4105cd033e06795a10eee5112ad0c8770866033aa97cc5b2a5d3cf61278f3c8cc7198cad053f98e124fe2a54c6610cba0d62640d4a91901316e185830318b52eae0a9814f17554ece9d981deab7f18e431887428cc7198c366421984320d62adec6970e8556ee13b943885bf080c10082de85c346b417055b98c021dcaadbc417297204ec5db55b586a656a410f55b38cce1b32966c74f259956c60bd8175004551f6375807505b90b86170947d0466008aa77c74d29dd56be184830317991bae37582e282330c5408c4f079e2a3c241228f06ab23564452f46b7813e1adaad6c77708c956ae0598d66aabf146c2e449c5938a316aa49c6072302524a9d3c3fd0899362e11183929ad71b146b548779b0e332c17c955f04da21dc6b34d6b816635aa5dbd5a9274e0d4a5dacbb71b16452c5da475f8bea10bc3af559fa84a49f4acf475fa29a45243af55a986a619ac1ab55a78e461602ad2c43b0729529618f94a4ab47162c28755a186aa199ca83559f81661b241445401a8020f8ca225537aa6e0a2aacec4230899566e0378182ab33019c0445597a2e61132acac3152a5d564e8b99168ab2301f45ee5587886a4562abfc7c70f7a0662abdc6950e7d55ce9da8dc6aac3181c8b2555f81ae31f2aa7c435232942de12d90b6976f10ac2168bb69e673ccc790825b1e6d551e2e085b30a85394e7298f0d2026094481d55358c124602401c687100554762b58772a8cb20ec3d484ef01d61374a325511a30a112a442c2f9085a1b744425135a26a03baa03c5d92a2142669348009249d2fee185830917f5421e742803b2abd3d06976850a82d305a49594f239e464264a038f409e473c8c128825d210d54662ec83ff2a2304340e554f3848a404a375c6eb104a0b72067c0cf1a894d060b7941e9e633d1c85f8243213d3c8e79182451e614ca621a8462a5af561c68f4fa78d261bba2f4c6890bd21cfa0e4c0b10391089e78f95591fdd035ea8880d7044e10cc6a245b98b723e9605b80a29dff10346f34227aa22035c11384371a893aa61bf92b2910f10348ba4227aa22351406b822708aa114c60e8ccb05e640ca113c227110d326ea818642910f1ddc049422781ae10d421884571336221c8da82372816513ca21823529a21a3403a8226910f035c21884352b1a266c22b9021044a332a06bd57b082a035c186888708ca0edc64d82710eee1c0e37688270d2e1c0a64dc0d7061a105423280d7061a035c8d086ed0eed221e8cb80d68fab0c7c1c940d7aa22035c3ea88871a8a0ef41db94d1046a510c03a95612a3230741798d1f154253a45d9814f1f49221ea8888871a892da6206951c91ff01a403381ea910f1f5406b8ea919360edc1de8eff16d21fec44380671f5223fc06694f317053bfe034806f2651326e20a83b7077a4d0477f92d705560abc90c8fa716d32f7464d8a5f16d2053c1848fe29f4f1fec7d38fa92676488c47f52d7a4d23a1496b951997ba326c52f8b6900fa053c7824eff877a0edc9a0821301123bfc443c8870ff628ec5f7953516994d0694d81830112006c06f93299dfe4b5e44387fb11fe3ea2754cea914eb181c90b4887a9e60bcc4438a74a42f07bc03791589f97105409b80b903a53f0e0448e85007a074a754d34d19963aa406b87d5076e0ef47e187fb1f9544ae450902da292489a7e5d0111e1640041218c1c9f8709fc1958091011212bc00680250082062425287fb2022400481190252486196441491db04213aa606b87d5077a084c0448ea91dfd3e9e8088fa9057e40b277fcbdd14be01f41848f0a9d531f541de82130112035c1db87fb1e163074a79807d14e93a4e3a587769d0b00ec0444d5f8b5a16c42854d219b3e3a141328e9499871c641aa4c2180d2060a457d22f0d4a200e34487728ff70bcc60e47d5aa22035c20a845f1a891d9e01d808a81af035c3b395111a8a0edc22e8235288601d40f594e91f711f4eaa78f3c8f7f) (q (ReplayFast.packedGroup 6 0x2b9c56c82f515a52b9e17f82ed15cd59263e288630c2952a60b987d4a11752a48455647a3ba123c902866906b1197632e866106a9591684b84909a7717442e68d3aac871ca46a054e3809a538ab20c5ed1cb142d61b18bf0a12f105c09b804703a5422e10f96409e6b425c85a82431e7d0c8619083ef0646333a793d08b1e6a08fc793508b84aa09248455641ab6a4a7c1ac4797ac56523a11ec69724be08f20f0c5ef0f2e0782b1fc31f087a0e4a9b3c32126cd58f6210844cac270d24b09563b8ba2174c2e78b229b8f371c80156398016002406f56378c0a5304221887103dd538620a94e0ac6b17442e985cd165558ce6978c5d016a2c52b18d061202a093c81c55e5972657945a74ef981ca038c77c562f9d6e0a12b16c2ff060a2f3ab15c3ff07fa1004570562980da589e01f808ca98717bc3cb81e2a66f52cc3b950a1807e552a846c34329853d2e3a5831f266d3cce622947116013c967a590891e4a091412e8f32a1133d2c132824f1e653c96792825121113d2e8468f4b048209647994f4ba182090c7a5508da14242341268f28ac4b04c4091837ea9c71054023804b29c5588e25686330a3958860918131235953fe330865d24ae0abc156804329fd587e17f8b3eac3b17442e78ba2ac3751345d056199f1630a2b0bc5d12c2b173c6b65613a3ba0d2c2a356118ba2173c698560f882e06fca80d18f2a020fdab06c8410c2530a661482f305da2f12614cc2905f62f52661c1ff040a330aacbc4012b2e5392b05d60b05ea0c145a0560b96c60bcc5a34cc38c8218bc66155ff968e0bec5ab55e7882e06fc31c94c929dd57961d38b84abbf10ac6e54915924a2454a1289329ab717442e785cd1ab555a62f784210519550e2df850aaa570d5c38094e9ab5254aaa6fc8410c293f0603f84ba9f170bd417f8c309e933f047a480e11f15536600994d8a98b00540048146a66b02d48c293a68fe3509c3f8941aa4b70f0c23151d9886211928ccd22f0d0e496a5fdc40d0f8a228c6fa9543014a579247fd41b233250ca3fdc8ff0ff62feca6247fb819e1fea867d2852786074a68cc3f706ea0b723fdc8ff086e579c209846511fe10dc8db87fb2ad21d2caf384130c0a1dbc18995df1a320f0ca1a91d919ea30746658d1f1b0e359c6bb82250d821c448674d19837e4cd414981d3285a0fda3fdc8ff242a46dcaef83bb2bfe53a43fd8bb329be332c6bf842b0be639ba402c8051a31581e2009150a3b3581c8ec56098cd61c6a8ecc7010e36189c8ec56078daa49c4a34c5e528d1581616b838eabd317940ec55df91fe579c20995709b4b57a4aef8642975758046d24a99ac02566a402cbab15310e2e05c812b03a50dbe1e0904481f70e2c07d42c3844a0b0c402836e9f533dc478580e11f51571621b95c48edb19843b65579a07655e2b01c03f0111580600d801501bd535e8c094d70b9157fe65a88feabfb0e8c68f55df8fc2007c06f55918c0a13e40a440fb81f656363828328839f10142ec81cea62308d4a688075036145d61048c1c917722ec913411182b6044260ac17100ce06da4ccc1f1062523fe47f8d88858f1044219830d058d23fe0678cf511fe2fec6a2842307f6113440b88a313312ed62f2841901724c424cdc0b1226a379a47fd1750822033c47f95e7286a4f749dc899b182a1b545da90830e2235da4cdd329208a56341d1899a982b0eec21a95df1a3d23fe8ba93dd2bce23fc66591e9176523fe8ba8411019e4ca447f83c3182a564247fc4351e3e23fc7e155fb886a4d32ad5c0cd1cdd53b621694ec964f042c593553b874654ea8bad17518fa033c60e82092b5657eaa24d44908c557ee7bf9285201d42fe15f90be933326646c355f9818a3412afbc17f23f122460fc8891045533362008756976b2ed466655f58bca499a0b4c37f02d2008aaf9c26d08060f5aaf8c413267935a61368c7c9a0b17fc6824c7faa1235a43628c7eabdf0ebca7a91a2a9bb0e84a6e55ed8d6e1f424cec0cd133957ae33386caabd3007400b80de9b1710f430295e30dc61dca1eac3d50636362c16055e7966a361ca6a8d66abcb1aec15753d7884a4f5aaf1c6050c8652cc3738772a9ab1034a6a55e18e0e146c19455dfabbe51cc3a04d479a8e347aaefd4731a8e4212aeec01b001a02f2aedc01b0179474e8a6914923a5576606e9208abaf1ddc9ee55d585f203aa5cfc3ff173d2c9e0878b26aba7101ca1955d1aa5e467c9f455cf875e54448d154b18d6e52c2ae6c4ff03d5305621d86dd20fe181c60a55cb807602f2ae4c6c11109571e31386eeab8b104423255c38e72209aae0d14d2292198ca1e80c52b811e563ca844eab831b5c17355738e021cfaa67c43d299d4c26057842f2ae51a2e3458642a597010c98492caa2eb033c67a46b7881a45d216cc2d90d6d0db60219274822310a4394836d244d042608481110f1956be138918d055a0114ab3c66104415566164930e858f09c48ce88b30fa2474a161c2c707a20b0a956c1730bfe4ab28bac7c5114645d41989168aa5f10142ec8113039554962ef81132845543620e844aa33b10342ef87c5114646728e9c42f23a553ce01e813ea9ab3bfc8cf9432a947109ca5154bb8c4e1c6a8cecdf5233a1d5aa5bd44f28161dca9b0c7c503954b360269360a40f197438d503b801a00540444bdd8562) (ReplayFast.packedGroup 6 0x56cc7624d218dea3482047c4d50356023a768cdc90a72199c76286f11d97119c7754ec588ce3bca70bc4d5035602426e4c5391b923b6270ac6f11db537263788edb2b665b3a29cc6ab09a63724330849903e61d3c3a685bb07d216cc3a583ef0b8207fc70a8e170e4615dc5a285411d223aec77085391c0e4e2c753825f184a305c4a687290c862fc434683948a73148432a8821244a21ac70c8c110492097c73985391d4d385e33092d50d56134c7714e158d56134cad98edb0d56134c3308b451b9248bc76f8ebb0d5e198435286890ce24b1c236874b0ca23b847718ee71ce61bfc3bc81f9112e11743f28ea7049a4b4a5a2c74d06a22d126f4c6c11c7d37266e48661093217142dd84d7243a42842854dc98d56134c6d74b45aa8e1c62403c74f0d9507ce9c181f288cf188474941f39c765b340f98e33096a365a0f9d6cd095e00fcb1384672ace4b349b788071d9a3b54765809100d65ad40348e171ce2019c6f685bb07d20fbc0c781af03563a940f98e04900f5b3423392cd007e559c9b7962700ce01a40358807096238ea403c4af0122063c2dd83e907de3af47368de91c2a3b14b5a8ecb258206ac7518e0303e70cc40f94467895e119c04847e385624d62233d62700ce16ec00c96cd0e9e17143a681ff0fc6119c76686612da2190a233d62700d25b3470b806b1ce2019c6f6818f065616ec1f483ef2d6a07cc75281af08cd07ce0f9839f049e0d841c98b45019a201a3f1d627031e0cac034806b1da212c4b69839f2daa1f8c1f083ef1c32372470a56d587c20fbc7398e6d1b9306ac6e447e386c2093c3f156d387c20fbc23381af03563a8c6e4d2a706ad119eb6684af0b6617047658ea72722119c6e44ed19c76589c03396cd095e17142dd86611da15b46343850aad7738ecb5d84731c5d589e2579626ad9b5b44b6496cd1ba63af2b68d6cd095e3b0e8ee84f91d861bc437a8ebf2b663a22b67c6f51d215b36b6584b7095e5b323f5c7eb046104260848624ad9b58a46cb56cb9c765b260ff86610d1523a697688e91149598e02a819527313da63a7874d08ea3da229bd3910a6e598ab63c74d0e961a5c39e557b8e9a1d2cabd560989621952158c04d07e60f8415853ad8e9a0d2cb0442b1a75a30ec158527f8e9a1d2c39e873f0a9a0d7c93f56c59a1a0ea4694527fa4fe4902345c74f0e9a11d43454dc3808a0a749324027804e00a46e156c38de241da74bc0270c8e3a5ab60c4e909055afe71f95b38e9e0a7cad95399896e4e62b5ec5790e815ae6b5c8e88ad7712c47194ecb9d9612c475d53279d4a01947354ef18e9e1d340ff84730cda190a348c4750e9e1d340ff8ef10c8619c434893272d731bd476156b78dea3bb2778c6670cd63bc433c86f71cf13bc637b92f91de15ad633b86791ce15ace0359626ad6318742b256af8cd2455ab56c6c12ced5aae32584b124f55aa620981d2ad4f0d0407b431188ba0c427ffcf0704ba09447ff56a589e2499ab51c6dd0f755a86066828cad3f102c3619676851b17bc2e8828cad3b17bcb3b533788724cdab4dc10d110e5a668d58e8aab0b17f421a81eea5d700d432b8210a47301a401e92ea8fc71f8c91c4f2fab0a09341208f2eaac700c41978210aa47135c35352418d0a4902809c35f2ac5400e801901304863c3201cc039042144bea91912ea27f108c2f8913f26cd5836b06941cad2f104caf45329a652024c2088312ad2b17dc9ff5693a98a511ab48d54b0a154bf603591f097a31b145e845278b9a17ac29392fd0c1d5a3e0a7968d884e530aa43c5e303b5455e2f0858322ad1ad6a4386cb0e9e1ad2b45d1a3259e399ab44c301274d5a1e21b8776ad0b100418086c328324e9ab41c3a108915a069f48711284159fe2169640acfb086c10e80090c4e2092b3dc81d089d07262ee81c8a8030ef4a0054578bca515ab26c3ff2c9953ae21394eaab77104c99453d98bc24f62107c035041d520e202948281ab0354add567987e2014c35d83df0561396e2178e5a9c3b0b7c70e54678bea519a299c06f0a6559de2e88872a88301dca20567588523252b34c3ff2cd13cd62f68bba9e4f3c9c79a4ca18846107c20e8ca0ace7102c3aa490b8ba2174c485567188120732b37c5ed0bde2d4ab36c3d9072d5936204964c96fb2df49138b96acd734343948d50acd354440e6479d82461e72b33c5d30b9e2b22b32c5ed0bde17ac5d856638a6a0d5aaefc0cd2bbd59868cf9424acbf1084733565d8bde10bc72c553f819a54faaa1c5ff0af114fe29f950a8b6f16dcaa1565b80ee12b27d4c013001202ea7b4c6990c853bee2f7946e9937081464d4ef99f523be477d80e71ed159662a285430e2e4b8287dcb9103b1326e1f5832319351ae68e7857684f709ec35c4f51a1f63d42b2bc5ed24193d5e1ff920c9ea33d447ab8f58acab189c256560dac1a22e261ac2f505fe30d2b29c2ff17a14b8e971850aaca31854905844eac9f108c3dd5247881e491ab26c40d18bd52e620b94b8ac9710bc5f154a59e1640a41289010a20b0704a524d9f808e151a690cd211b3d43f61ff81cca1f743ec87e84b322093d5e2588f56a1f712d425b90faac3f173c2e68cb0abff51c4559559dabfe0c14b0f4d9f9d1a367c74a857f1d114d9e200959c95cf49940e9457f80b215fa3cec51b26cd057e3ce815e95a7))))) (q (q (q (ReplayFast.packedGroup 6 0x17e42e4486f8a1a14e431d862d136a1b2c6f44651837e241a29cc539112621bc3288e34912711d471984b1104638ea437c86f08ee11e430d861f0b9121be328906a904712bc31a862d0d451a1e3438886904317cc21081e2900f598405a47e3877252a23f0c1fb03fa0f5a3e3c42b2d411efe2ef88131b7d1d86207875d863e0edc926469ba9aa272a29cc53908e6186c30f8e2f1c5a460234bc103110d1a463e388470a491a36211844a8d0f467c6df46718e12040ca9c466b8e9617ec8c046518c42393431086190c3a393c8c0458d965a36fa29cc47320a514de87585511fe912861bd9304890b401481382551e25120e2fe862287eb409c78980e51f5d0fbe20586c30ba21d5a162c4132385009e328802685631a7c5a742a98a8650342a241f38d66571c365402d983a1a7c6a940019c6e000496683e107de00b42648536805b07cc000802d0e9e11cc3a6866d247a013461d82c483e70004778802d0d1a38ea016c00126b20ac400084c908ce00b49608dbc805b0004154937f1c761324778847b005a3b0c34d402d8002119c6e88ef308ce3a0c02b937f1c76191c36b800109924e4496683f507d24d643df81f30e9609446028c07158e177c016822f08521eea154c0011de21a2471d800105523744778868f058b119c77a86f11de50aa63f18000811f10348c38dbe80030004241808f05520b1476642a98cc25b246d584d7243a0aa4769408f8906023c00081f3090a3ae4766846b0ca21984250938b275a381476a865510421a9433886870d121a347698ed71ce21abc37f81f910dd128600083e907de3a9425086890d1a3b5c7388395049a42d2250c0011d4a1984047874f0e9a07fc32184a1129e1b044a244a18cc2000412f824d1d1a39c48f693571bda03846e74485ad96120e24180011c6613e472144838de2023a154c03f0dae17142dd9690811f000404788071d9d023eb64808f1dd20aa4ad98dd51d2a039c162c2611b65023e27c96bf011d09862629628811f0fcc1f4808f1b5a38a41258e22811f5ae40f981ff011e0984b5b86671ed21a42130c64b03e64e5c74e408f811e201c74c408f90f645840ff86f51dda199c7b48e7d254a13ec6fb40338d821b0c635402d9806163460e402780665b02000c1f3004e00b4000808f058a3aec753848304ca093c1308daf1ce63a44ad993151db61bc476f44839d4e3b8c324867725f221f443d91af22c24894b0483511c0e36bc2418e73239e4dc470c448380ca4b9411792411c320d7c2a68dda858b023c00081f3090a135423382c51b7a19dc97c887b244a120a162c467090a1354016853905891216047802703e61d2c72786211aa6355c6aa85d10bda183443088632292228c3b0875d07921bc43ab448386a23b22000c08f0e9600043258ebb1bb23b22000c48310fa21ec43f91af0f3e2d140008e4686a319dc6f94001a44a00b401381f303fe19ac1a884a100023b1c7518e03090a13546d384e980b200a40cb8082890b48943a7874d1286190c34b92431cd9000633581f30e9a1c6428f8485000247ea241cb450cee00b40f984830d4212861a8866b0cee00b401381f30e9a13a47598ea31c0200dc38c851f090a208491287e123d65b1c709854d00c612823f0c677093207cc1f4874b07de4c9c73584a104a215346d1874110d60e4a274c265049e388c1a8866b03e61d3c3a681ff112636e46c891eb0d2e1c64b638d930c8616142c381931199120e0f98eb10d4209941278db7112639fa016c823275a00b42338ef6805b009c72588230a7207cc3a6874b08ce00b424186770fc21cf439f854d0ad60e0c2748e6d1bfa384432a8063262d1f8641184670d2e3a0c41181f30a72119c016848309d3208c9d6846700ca07cc8fd8829235e1f82241cebd1c121954410922509061a5c9218e7689071d343a5873d0e7e15341c192411ced00b629c81f30e9a1d2c2b78349035a4f0c32286270cce0f0c39e83830a9a2f9444d8ebd1b663ba473b802d24fe490412488291d2a46bc14e848309d237525f2c4d50121226e6de8e8304a249fa411c027093207cc3a685bb0e96170475d8ee3275a3b844118e070ade189c39e92530e7d208e24c874d0b821d2c2dd889b1ce6208c32a4bd7980a30043888be4968b3b843358b4491271354b594027804e119c71b48798e9e1d2c1688fa690d700fc26a921e804f009c29c8eeb1dce3bd476488071de621ac37b8ea090d7201c779864b03e61d3c3a5886b0c4e1bbc27f82b705a237e4741805f17ae21e41288eb51b7a1354960486b8c9607cc44993571bba13a47288821235e489443e886b24f6386c6908dff2ade3a0a6ffc24f04a23ad46e4d3551b7934863a7874d002200fc91e8dbd04a23a0a449c0250066087c14e8ddc900f1d3caf54027811e009c37a86f11d4256cc77947e19dee3b24b048e0c8adf01249c44027811e009c3138467100e3852047c5391d963b62013c5390e9e1d340ff8dc91da2190c008821f011e3b2c37893ad06a214e424c81f30ade348474495b3053a3afc7558e0b004e192c449456f89aa26ea047c1ff0e9a1d3c321801104421f8429c849907c20fbc71d86f11bfe15bc1ab808f1d1336d4ad98d208adf1bc4195834903e615ba6ffc1f30de20cac96983490adf3b1437a95b31bfe3a242b78e9ea5a7126429c807b1a42) (ReplayFast.packedGroup 6 0x44b104e4780225402719c0112c1d38be00895289c5b0044ad84169802205a2712c0112615388e00895e29b1700446c54e1d80223aa2170c01105c11b9600886e49bdf00446f74e1b802246b21bfc01106fd034600880d084f3004413c4e19802252ca70ac0112385384e0088e1c9c23004476e4e0d80225202705c011238114ce00885329c13004492546438022190a011c0110045381e33c80570c9a09640158e0725ee382404183a5269e4ea2704c64d2579381e33c864d04b248d20afc055032203cc0af8dfc9c0b1ddc3fd48738ba217b44394e038bae5a02700c041092137f601580550105374630587769b9f0e84a864dcd8b761d2c2e0957b2d7937063a685b30b821c6c36a86690a8536ce36a92710a85363e6c786c30d8230e26c7cced0d8a31024f8c74f13e12f9603592ee968b38dc233c4671c9d27fe1678dcc93f357cc40b49f18cb61b2a4f5c6270e7927561ff85d31df607324e5c3af1bd1270e28a85830a8126c6185920c92f310dcadc494d87d60f741a9492d84120a22483ca3d17d20ebc5fe42db8022199c6c7428580220b6c1424893801a4a621bbc1b906ee06ca406d04d0a4241d229cd4a50a723c5412490168a73098c1258f08802314e400889ea8f9f0ee49b64771860a113a34dc55120a905ae21d816b07724e12346c847107911ce1859650802300444d8868d0d36182c48389f913e206fc2398401101a24b2346c9f1084617b42e88401241a0c144a6463f8ba646fc905862c8c6b0fec31a463ba29a452430b8b45283918d61d7844a8c5b0ffc346447388e6224a23bc43d0ee111d62a89024803310bc3e78e668023275400c80110a7227ac49689f9139610bc8a585cf1cb625e200cc9d508e618ec31a862d08ea11dc31f8dd10c0a00644e149d58a7211cc4ea8893818636cc6e889f10bca224c28749d593f227544ff86dd12f127fe4ea853913d6373c3dd842d12f1275600884732bb1273e17c842d27e9270e6d2850a803311cc008896d241206fc208863500321d2c41396051049007e218801e93830edc8f249bb8bda506a4dac42d2d4526ce7df90bf21e525b6219830d234111e680f907d057e3eda008c0111ba1007e1db9384802314e42878479136618b431d86cd20f2004400f80bf08f218ec31686cd1ef2224c4b680b3139d26ce2f28413003e53e24bec42f1ccd25be3e9824304ba43324aecbe5201d245684a891504a6095c11f90c0922b245412090b6928b512404949418eee56ea499c1af034615f2328c41326890fce1f98650924b175c288810f2d01247e12a823f04ae3cda48ad0b3048a4352485c3bb232d238e0a281da919f16b42c044c3ac92520a141c283098519ae210968888f325744b686c5139d11ce23984ff22f611cc6e8866b0e96181427f81bf23021bb4467850f0c7618b436585e508f2224c7d9897d019a24ca467c63b0c5a1b2c23c90788fd7014c3f58e249173107c226482388224f923f5c6f71c7114e629c89f08ca3000415644fd8fd620b223cc65113e111ce23c84fd1046143430e8621136a11cc8c086350c5a1a8c23a96ba88e718d4316847508e62504a91847508e63702437c10d0391208e43786350c761bbc0f889eb0dae1854aeb882290df27ac31a863b0dde07c430a88631146218427e86d71b9e22e44d9886f13a922e623a84770f76519c211891e90df37b44ff482390c2218c8a488a3122a50f44b789fe8faf0c344a244798dae37f431d86350dde238c41181f1137627ac43785ed121622e43eb884127ee26ec4f585ed08ea11cc23c8925085e078c0a595431386399c46794571382243e2e6861090df37f443789fe921750f449648e39bfa26ec4f5863b0c6a1bbc0f886d711c6243c4ea94d513fd238e48585ed0f76184c1e4842f10c6238ca5689249bff104c22f4dfd8dda13fc8bd8faf12f203344964df988420ffc8be4df7861603b26f6c401286537a6b2f914f291d37760a88fee9bb7174c1ff9282901b0c2c3a592830b9620326ecc5d108024a0a6ead20b089536ce0e08db29b8337046ca4dd1920e1a6e34d89f09103174c4404dcf8ba2173c4e74db988565a2a6dbc42b2b5536ce3a595349b5f089480c434d869a150a690c40f1a4136b622194729b5712cc78a4da78efe1fea6d1d09d2122092479647ab880e1eac9f44d93a2e64fa26c8d1850395348618f83b706ad30eea6f88aa980b1004aa64c01863e0edc218839297cb3c7c1219020968b052c391857c965b40d480149bd90c6228c9f449b5936a18ec316847708f226f436586c11c7a3bcc2e44ac78b7a188a4f2c6c51ef119ae0df85e30cd5276e18691a492df2754a12896e92bb1b04361895c9377143441145378a6e438a4c6c5f70af1208e41189ba92d310d49d2494f877a491a4a2c4332465250e2f1862291b716b4228482391b6208c83048f38aa23dba46dc8f308e6236a479c47520a9236e2589048919b436c25990e2913718042e4489390de14e43c08777086e276c31f862d0e3214e431d88930a9a165c44d86cb119a1c444f5898d0bd60ef48ca943728be5a7c14e8968919b194483a489b8d36241a449c63b0c5a1b2c4e584af08ea11cc360904d20b211fc4f2858b11b613542698f1720da01f424d486f8c7618b436590630ca31b044e545398a1a14e434d865111e6178c23b847910de)) (q (ReplayFast.packedGroup 6 0x10544c08964868b177c1cf84450ef227d42118727082a0d141a3894b22ae5a144af408f8212240c47c839f12420ee44c3808f1da61c241ff8ff713d9023e4eb862f0c821c6408488f9120624841dc8987073e0ffc2ec844b102e1f140e5810317f6023c358896a811f18bc32087191206042447c892107fe17641cf83b9130e112c40b87c50396040c5fd96690b1207fc0478965050e40124c3c41b28e626124a5c5d907fe07fc2259669011e205c3e2888702062fec855828712c9248631786410e3624844c389ec924316242fb85e11386455c0d084bd27fd23e608489031242252c4f688f908361084a398928929718dc317820103fe0ba4352894a930f275cae8898a91f3177c31786410e360ffc2269597102e3ca43e288f8924308040848cc307b252a4a398985082a240c22281ff13da232e46585df07fe113445e95969043080c1028e411c860fda084c10913da208448148c992e60334490482190422324210841d12524f9c4d048c9811e1b044e34821873e2784a4e8965118a262c35b83a10fa226849f38f2d1252052c41048c5882a19c2084c8d7120604244f688c5119223442ef898112ca10544c5830b2bdd26062ef8e7e919323441d7898b082a52744b248c58042005c0c28445118a26041cf8f2d119126062ef83ff1252235c2108de92b9e261a462c20303fe26044438df50206029470f870922d222b440e88c51902113c20a82e9055523160108017030a177c100839f2c7e19c44c28415118a30144d049818042005c0c2844504021f344568dbf1c520e7cb1f8671082a2602714c7cd115a36fc35d87c5102e080c0ff8c81089e0ba48a14e1f83fe0d645fd839f1903320421089289903177c1ff88c513c237a4b428912918f231c45f953897f708140ff92f0918b5a144624ac78b6a2b1a45ec709102e38a41ac4671840a07fc1aa867106a507d621183ff0bbe07d2393c42307fe08140ff85df1fee53ec71d41f59fee4fe471d410992060ffc31b81f50c821cf45fd89f5084622f44f689e10be2320408488d71fe6387c316808f1fee205432791490ec6507435787270e4a52fa084c5f113da177c45e842307fe07d49f38929291e2f1c0478ff71c7659a440a814b02b2193c8a691491dea0794930943d1316025439387250d5e0422640c9ed040208141cf8399072a052c64083d90876330c494898b2bda078a661c20503fe330a5fdc90313ea07fc4f689e11342489c39488b317f61f14a4f8964a06b1b0c4b244838ef2120a77ac201040a07fc1dc87d507b2330e1a98135198526064c0903507523bd2859c5d129c90bae17584469fef564c22548d1838223427f9c3ff2a2254627efcf5f1ff606447ef4ee188760804102817f25e52616210841d123523e644388eb8206455a468c74b0886463a45fc8eb117e2342475c8eb11f22612465c30b06062562464c8cb119126064ac88c50752255a464c98113260ebc4644e9988023b821b0cff706c23a647f9436186d20d848594ff7a1ae0d847fb50b58412427284ac5d12ce526ce36b89b3057a0aec7dd5091899a13542a350358d862692794c9ed118f231c4c54da384963ca212acda304aa42ec1218f44929724544a54f3b929618dc31781ff04021a9491148c78e22275a12ac255047e3cea45fc8c7022622fa7ffd009066641d247cc10b11f132061008017004208140c295a50311112645488ad0fea207464083d108911a9e286893f0c6e18bc100800f002e07fc04686a71e0f3ffc78390170486401a80cc6370c5e08040ff900f2042091412190732a463c7a4c1d00f208a0cb44c1500389ee4b8a7fac959001e007447780bb1fe302bc7bc4fbf8d86244a25ec62f001e12f42494f6f8842108c49a49cd902e1f144a489cc97f717c489f941d05d22fec4594f69863a549279bc4f90af9260e197953891d7043408788ea9197260c1d283a11195260e46383a913053cb631b82010c8208141c98399087a1cf2784c315205d3bee0708f1e9def570440a4ef58d862372778c903015e2592776c43904e20b8c0df841907ee0c9419382dd016e02e40114ee3816602c45714ee18bde5ab276fd2ed12d93b76076946b0c253b668e988609daf004c00480bc978f2f1c0f14ed5863e507a769c13522ad3b4618f83b906ad3b3e20f82eb26693b3621082f52a3e54fa765c5cf25053b260a894c29d3b10fc74e4ec78dda4822762d46b01d93ad620985e327763ad42284ec38c0e3af68ac92171c293aee2f5890e9d731cd439886429d6b561474694849d6717bca9f4eb18802506422646b187fe02bc35896709d5317b4753c5cd1d4b46e49f44ea3894a550a16ec27105ba463416d82aa9d4317ec3ba84370edd3a7e37691bc9c770ffc6c8862c9c53040c3e288868f8306743e0844a9c3f108c4f8c3fb0bbe573a12bc0011c520fcc70f89f104ae38ea74ec5fd247600440f743658bc650ea153c6e70dc6190a14bc297054e0fda1b0c36506c242f274ccff706c63fc274ac087010a008a748c64b00ae09449d593989d1b026402180109d1345641ec81d89cff0bfca7a94629bfb06446fe4e77851a0f24b3b493b910e24ec6fa4e738bee4c32349c69305a2128411b47438e863d2c39e40118022456a162c011058939c600893369cdb0044a704c9b8022326a133c01104cd39ae00896249ca3) (ReplayFast.packedGroup 6 0x15c02690431baa41c4041901f045a381a041d069097e392472588a509e25ac42874057809a410c83489dd206237548388fd91c9219dc33c867320ba407c83e84bf135a4e54452931505a240347f6854d1e3a46d490d8055032203cc1af8548809b27748188dd520e2013433b8e5d20b9013683489dd2062392402b901f03d23c74041900d009a19b44ab935700e23df40708fb6810741a426489dd2062015c80f906903d23c7414391d120fa3754838825d01063df498396c2850f3754838825d1fb241a403c807520ba3fb425a8dfd0f3613248ed92bb1a3107a602084d1035e4dd2041c9dd2062015c80f90691fb2020c84092a71e3a07a42988dfd01c23fb47db957d13fd07a66ea90711fb207a414387b68107015c80f90691baa41c47ec820f0fb61ed4041856503d312bc25a905d113e4bb445289551fd9020e7ec820f23b621f46ea934b20e1015e6ea90711fb2020c80682450d4207a478e8057008e3df43cf9081041e1f6c0708fb726562fea3cfcec120d114c63cd8287a3b614c202bc083201a1a840f48f1d20d2015c84086690a6a132424a405780ae375483882451fb241a410787db09920a1c69b41e983d241a2350c083201a41a41168565845e3c72116c4af1baa41c4122822300ae12d482e8287008e13e47be85310fb64584350822c8a6341a47ec820f041a42046e29076850f41a47248e4b1be241dc3cf827f050e3df49708627273e2e448ff85310aca12b23cfcdd520e209147ec8035044607dc3ed9161045a13e4350c4fb08f1020e6e98082845f12bc9604083a0d23754838808304a208ba041c9dd20620134336821f1c9208844af93571efa45ac84090691baa41c47ec8083045f3c740f4c4d12581020e3248057005e1a84117887b10fe0d7c8b0879f045a020c07082b7031e06447db8fed03d22a6272ec6790ce6407c83e807923a11e163c284e89c8701b40464e3b89f238a483b4e238a6a4e424eec9dd1f6e375483889e18dea27824eec9dd01ca133478e49dd9baa41c47118f1d0dee41dc98389dc9c4701047114e298de241f2711c6f724aa41da70fd1dd201937a6247858f0a1d37569bf90689a6f4cac82e4d19841e4202661d07119031bd44fa4bfb89f641724fdc4fb1f6d27d627c907c93c313fc83e49dd81ce3df24ebc3bb0e81273629485c883130034004818893975a64a4149c384ca4e724e0c1d125950b7e21c82de852f000414b49bf87f6272a4d6c00126c5269613296628caf195cab1453d800214f24d0c5831ce5265e21889c08cb317844e140398cb200e2199c33325d50fce1f083f29327000472e4987800239824c2c0011cc90f5621c8d18879f0f3c1ea42e18382524a16fc2df05c12606a6c8d368e071104381432187da0c824b8c43d1c4525ae205949492bf0004a6d495780024df24a5d3e12c8924be000908c92430e7c84448f98c023ae43b748dd8a2a161475148d78ba2308a465cdd50c21231e10182050e9610dc1fb458d81621632462c44107ed1da631e862f0d95112e20082f723c2205c4519433056e112c0ee876920fe13fc4648fb88ed307741009021056e005c00e82bf01be3ee2225c2b70c7a18dc3b486ef089641fa3b4ccb512510b4e37a86f11d61008601086d70c7a18dc31786cb0d4a543a010c2d320fe008422b8f3a80430b4c100901b07b2005c01087790882110c21e876920fa2314463836306d240fc7f58183034211442f18780918f106c4c98971134a0bdc200844d102e228ca198996918b1e0404789ac917f18f431b843724a10b4e79d863d0c6e0b4c3778437062d044618e8110917b1b7411290d0900f1084a6e94a28fab462480f47278bda273a358c3fd1d991a5e21196568ce310146f344bd8a52158a225c6dd13e90d3622b8780868b0fec76541f5834e0f120a0c40d0ba244bc199959682131174810408f801e0084084808f03ea160c0a08345117e160c794862f0c821c647eb434592060d14047810903ea160c3938696868b023c08481f50b061a5c1cf834d120507d6047810912060d144f6844b097a080410281ff0d6207d433887d507b20e5439c89f48fab07fc3ea898112ad1f561ff841d2a1a22f47fb46b18d62235c1d489a08d631114100820503fe19c41ec87d5072a1ce449788ca8d2f18bc00780210c8207fc0a09526897b27b40478109120618bc00780210c821a5a225c9ed011e0424481862f001e0084320869713da0d144628902868b0e7c0478109120618bc00780210c820d1438d813f22ae231c1a6c44b11b90d1604788d702120d1439186b10bc2145473984bd069a270a358c39f011e0424481862f001e0084320820503fe050438c835b0d62112e47c8ff313b90d16403808f0212240c317800f0042190434b89030212023c403844b08360d142fb89210a2a15ec497874b0d6239248c7492f883a108c7b7817f134d248604789030e4f18bc00780210c8208140ff81410e321ac41ad444b873e0ffc2258ff7102e1c243e288870206455c4638bfb0e4e491446b48078212240c40388f98842108c20e892f13f63b844d248eb8e1223aa403c39f07fe27342254727937e201c4af434593da023c08489030c5e003c0108641068a1a5e38d813f22ae231a1a2c39f07fe08140ff83450e721ac4468898508963fdc40b87090f8a1a5c1ad46b1873e))) (q (q (ReplayFast.packedGroup 6 0x3e00e800f0176074435380bb001e0074317863d0d9608740528419037e0ba4010877908021d2c468918f0836113440b881911461ea4a1988c901d5074620c81bf0efa1d2c1a6918e8043003c20c81bf003a02ec3bc915f24b1007600780bb003a0084047814191de53544d540218ff6406449f901903fe403c7278e4d0402408417486370c5e19041028903089600848c792b91cda0a8c7bf898b20f208344c181410fb60e7c20e9161089e08ac40c86790cfe1bea00ec00f037e10640108900801f003c81a862f0c7a1b3483c400f801e259200bc5d72b2d003e317863d0d9a1b0c0078f790166271a007c62f0176087c3208203003a0c548af8017001e1de43a58e330e36081431b81bf04f21b0c31e86cd03fe07447ea8fff1315087e05d8315045a023c10f422d843e0ba4481949d12c2376c188421f8c5e18f436689590d863fd205dc21f08b61044007801d082602ec317863d0d9a3bc481a8f9e843f08ec15c863d0c6e0a1c46386ef043e254449e86dd1041087e143823b0572463c13188c7045a18f431b86ef040208bc10f8769059a1b044e886dd12e508be22e822e845b245c49a8911045a117411c42b984c60704494428784c618f4317830d0d9a0a1c0e08fbf1c790a1e317863d061a1b34131823b0402463c14382b9059a1b0c188c1f112250b364c98e7904823aaa15cc1f112210a1e317863d061a1b3422e82391de61b0c49c42638c5e18f4131830d0d9a08ec143918f206a38f2143c62f0c7a0c3436690351c7d098e0ee823b0c7a18dc31786411b4a098c0668ddf1bc2463a131c63d0c5e1b2c4b986c11c7e38f48c7423b8c8218bc31e84350c6e10cc6d28437086222fc22b823b04c6080448d8911117a245a131c975019a1b747e6423b8402269c49a897f12a203341128fba847318dc31782011d06261412286a51dd508be100800f0382463c2dd8e83130a07bc1218dc8845b18f431b820103fe1d6c37786dd043e463c7568e7b0482397a10fc9871d5e090473e421d840607fc20c82b28437174475841e98a2a160c2bd41939f723bec7bf41618a5e123415c40d59ae2379c59e4083a5da1ae203cc21304cd01361c6838707ed002e02690511baa41c400584af096212dc82e8f1d20d201e4041903101aa09843ea40799baa41c40269051001612dc78e84b120ba01e4130900c80f301e4821800b095e01348288dd520e212c482e819320d212dc78e8161034a06ac7f68fd924361f6c8b09373203e0354041903082c301e4821800b095e01348288dd520e212c482e8193096e3c740369069010640c406a901f25de022c7ec800d24361f6c8b093731fda15a427d913881073754838804d20a2002c2588c8120b901e66ea9071009a414400584b71e3a08bc834400b8106002c26090688017013482880791e3a002c6ea822d20e1009e46d81ee8017009c83b816103d2407c6ea90711c92392c131826504ba40c4821800b201907a66ea907104a209141258f1d201a4de481840279baa41c4013903104c6058678e807980f2020a013c0831baa41c4013901f04a20582013c0831baa41c4013900d04ba058678e807989aa41a2013cdd520e2009c8e88e28804f3754838804d20a239247258013001201c403580791f6e3c7482e826520864dec0b0829d051e3df43498287004d05869bd821b043e0cec313862923ae08dc13e84a08107058478e81e91c9639246ea907104c640c4132904304a2407c12e900d001641dc378908520fa020c168940b00120c441ba837b26f64dda005c667053e4b7410e800b00120d0c19d823b23ae18c413e84a1046907a66ea90710472417471d82cd1efa058478e823920ba07a415286d0859b058478e823920ba03844fd4239809a41440b08f1d1baa15fc838422d8afe41720f4c4fb03d240c20c9cdd520e219cc4fa4161980637548388161201a096c23c4161845a5acc80f40d590ee2f0406a82cd25da0d7c34c82391f6e22942a6806b040237548388be50ad23f647f680f300b64b0482188e903260c940b080230f6e00fc8ed921b201908b66ea9071045a093c23cd043258241a2116c22d201a11e483b9379206212fc82e84e924923eda274c47920ee3754838822d201a4de44f09030897f08b4806847920ee4de48188dd5198511e6116900d007e3754838804d20a21bdc818826120ba023423c91af004e3df414e8b9088f3019441491fa845b11e482e8dd520e2091425f887b22c2088c27c84fb1f6e017411644bf9baa41c4026934920a111e602690511baa41c41228479105621fcb5544799baa41c403291fa850f4b1483e422da03e41f423c9380809b0134264906883d303947db408384c64744818404d809a20dc834405789ca14ba026cdd520e20134821822d00ae099412784be80af015c82e822d01063fb40f4804d208637548388fd9050e42044e19297097f3c7480f804123e50a1e116805720ba013482190691baa41c47ec92a70a6a3c749c884b509d21f74806422d80ae4174026904320d237548388fd9095e134478e826500b21e12041c08303d341a46ea90710c9a19248068e232101020e02690431baa41c47ec805720ba41a44e18f1d0082487a02bd069097e387c83484bf009a410c6ea90711fb200d412d80571e3a01049539081243e3fb494b8193203e202434c901280af) (ReplayFast.packedGroup 6 0x11bc27643d39252157428f87bf0a1a0f4c23684b9a8221662236c9291d421c8c089855d0a1a11ac238846d08de23c448485d711ea1b0427588ef107220f4388884b1062211c476855909761494a28819111810f4e49485ab08da564482a41cf8226141c2d587bf13ce0d9447e4113839e141c3df89e7022615742ec846b08e222dc1e94113925215743df810d02262354a28898887a7073c3df850d136e11ac236882f09721a7c4a341cf8a0e073c2f983d30aaa17540a888e08bab24a428381cf07a617cc2aa815b135210c40a5855d0bb206ec2d583bb27720f6c4fe882b072d15562ae85d9037615543a389fc87a717cc2ae85d9037624a4235847108da3a843918553101e21343a3884507a6237c29294510226263a0e7c55d0bb2141c494846b08e211b4237868d039e24dc75089310e46248c36084eb11de20e4388884b12321564a2881531185073e28385ab1252157421a87690baa51144e98991016221249e981ce8ed324a4348c69129091a3628389291256521434689a90d2313fc234468d8a0e24a49f387ef0bab1574470869113f9141e28389288b571efc4f185ab120a1a342f88749125215740dd85d911b6204c3b489a3114222cc4f785d52836207c4bb890b12cd1a363ec89288b5724a43ba81c70bc615fc98f810313ee24a4346855d13de175c3a3846b08e211bc49581bd0b5520ae3a38723101d204e238846f0e9217c441a455d902626bc2ae89d913ee1dd42f085fb0c4611a43a5959109e611ac23690471c6227323f7c4690fde24aa407c47108da240a3f7c4ff29091f663ba89f68a5718642f1931f037e1d2c23484f30a5515763df89e31252203c3f7855d0d1a2764a1a892b0fb22362407c55d12091fbe2ae889f12511a363df85f10bea23f42bf89268abb15743ad887f03761d24238846f13de177c206880f115620aa2aec68d12521efcac293e70296278c4d185f10aba1e4445a92268d1b24a42eac1bb0e921efc4f188d90be21fbc4959585029627bc2ef855489db1754276868d0a491efe4e488d112521efc2c4858308d611bc41988d3120220bc41d884911f64ef405284ed0bb6277a424c46b08de02c42ee84ec906724a43df858908d611c42ea88331092149408193db120a22f449e483391a224a43df858908d611bc419883f120213b405280b1277a230249ec5d90f7e162423584710a4a043446f49398956022a49ac0cd2ba91efe49485f70f7e250c3ba89f70a0f1efc2bf892b0f7e4ef405289c90a0e27ba3dfc9c9120a1efc4f7487f90fe24aa494c813135d1556238846d0aa91f0603f87c0923745ec284963691d7228c3e2888711d645a20f4c5f703d1245e5a285c89227110c1ba481390262722488c4930cb1241e902939f290d141e2ed874908d611c423781bd0bea141a317c419227a02dc22880b90c5d240e3b493a0920311ac2368fc0918f1d6c1af88c691f3124424780092ca916ae2d5852491df11ac238846f0baa13ac346852291d304840b44813902627ba46dc74908e211bc2f893df244d234628689b891930c2c5cf46418bc6106489e864108a1204e20085db1025231e3a087290015204e235846f0d82204ca1948bf863e0ee4a1f45558ed221342aa46918bbe11ac238810d0d22491245ec5df08d611c4292810d11b122de4228524913f15fc48247bf88d611bc3df45078a0e13b22aec47108da1ca42ae487f8bea27da43ec401291d21ee18588778bb61b04758485385ea2e7a415d4331391208639c857c90131b046df47bf8d821efa403c7750c451fbe2f987d98fde214c3ec897c87a717cc3f788530fb206f43b483d31ccd1fbe238846d02a215523eec60327fd1f56207923e8fa70a54497413ba97204ec20b95b7052a0d4a39bc73701dd1ede87c8f63049a4332390c721120d1ed6058953f019a0be49da479f8d7246ac338479b884a089417982c08f0b176c8df476988de11c43f745a1a7d2380c45585a11082243a38dc71b074a0ea4670471b94da0e8453f46fb99ea35dc3888d868dcb17f424681ee8d9b184c2f685ef17751ae62e791be8d4f0ff434b46a1a1920da47fd413f804604fc0a280b72bd11a2e20c81d88cf3175c1d18677863a508a339c3e3232119b640d884109fb17b42e8861280cb019427e9242801f003c7614643801e23e2320c00f1d1918f60078e94854f003c1534637801e3ae2317c00f1d3918a60078eec8b77003c75e457f801e3ad2008c00f00210b1600782c48acb003c7384549801e1a2a299c00f29ad14c60078e6a89d3003c72844bf801e38ba246c00f1c5905a6007816888f3003c712444b801e25c21c6c00f1b150dfe0078e1c86f7003c3724375801e37ba170c00f05c10d360078e1a8687003c1bf40d1801e034219dc00f1c310c460078e14859b003c70642b9801e382a143c00f1c2109e6007853284c7003c3214023801e008a030c061259108ee0e981d507b208e62d681ee845f10b445b422d8a561662007c00f1e7508aea2e822b2196090c7b0422b84ba091479c421f87f6201a10ecf2f218a429c1218f4e841b41cc1229020840b09048664203a1f2431412290a6840325bc3e9909304a242ba0ffc6c322a9050621685d12d4502ee2f78ecc811f10547a5401d8296569a007c9ed001e02ec0a0800f003a02ec047878083a345ec010c4ff1d1d)) (q (ReplayFast.packedGroup 6 0x31441584250796337436b840727d20c74a6096ad115a03ec2d3951310210b7e6c08a9b05be234c05d8401105e0c2c46d88f5089920be18588d9105e23b63a188ec91b3100446c88ad103a113c1d78cf291ab1d348f348d385be23bc46a88d30616358443b88f1884610845d848d391e20c2c59788d308422e7c6b048f1888209c40df874b08320fdc37688270e0a23c41748e9f23425814ade48f191e223d62108bac91e321dc6b048ef83e22352317c5e30c5d044e089893a9123044c44840078226001a3c6c1130f191e0e0898782800b044c00248558226215242cc11310b1225e08988968c4b044c31248578226215a3c4c1130f1123b658e94a715b9235616f844501761fb436883150616235418585db0d82529c758841f185d2356a5e8c668fdb1fb446a88df11c3108420f8b6691ab235446fc4010616113446dc81711462366a198d6091ab107c20e8aed193220fe20c86e485bf2a6c16f88388f6b3bfc3e4883f0162177c46a8cc5175a168c3da48d58d8213ba469d4d51739234636e83cb8d820be444486f907960f248ae485385da09b44b542df90a6350405d88d1175a143405d8365277a02949ed84131b06010c6b08d5100fe234c9f0812919e6101ca1988a1115245348a487a92aae50f40778d1b0dae0ba416f48d39aa235849028d7308fa22f2468c36511874ef405288c31b0647a466248c397622e745b385db2b9123069cf9205242122f682986212091227e06680eb0f4a1e9c8a6883b27c654fa429c0bb0afe350205dc0bb1afd0ece20c800e81772a6c6c080bb057b30ec1f740bb913e360415e80bb10a60ecc45e830b0cda360a45ec99f18cd0ece74d8401061650cc33688ad103a113c1d98c1a90a7214c65994b5116f537c40d48b58ba20c2c360866d1d62107c66448538ba20c2c36088531d61227e15e8d40913313947d2487f90c621b435b967a90bb350c4da8ca690a7107c662484d8802174417a86968d4f0bfc35342bd857a35fa424c6d520cd0af615e81f101750af66c080bb057a2a6c3048435107245ec1e992bf242e03142cb906b0c2a219c3d48cc509fe13ec28794c120ca4154257925f202a0aec1ea80ed08ba01f4992818a90732cbc3f6d4d51ac11d0ea4e8c7689d753bc3a142bd9b02360c2e889b51989050620396ac81d303bc15e80e8817735fc0a080bb1d3636042e89665175a13ac27ec421080226c2275c1411a8102ee6c08bad052e100405d8cc4852f1f1c653428d880202ea111c9d51bb6038cab441419afe05045d685ef04460a5c18691971b020a3454586c11cee0b760628ec6851b0a346c085d1037e1d2cb4782dd1a350a5e41c8d80851b17bc2758411061a36042e8861310c646745974223975a17bc0a08223153a2a7c2e8969f1cb6293a111c141175a10cc42481bf044609c4186828d052e3b6427e428d8fda3612111c141175a212420981bf0bde21342e88297085e214c174969f051a597430987bb04462f2c062872310c21b5c22e807d229a3c7caab8fc300d23134035919290a7104c21995ac909b17bc63c8c19109a1ea443393f71ac52136a3d8d629093575c275c5ef09d620e62f78831ad3e31da275cb3128e231e21eac597204d09a68ce8862828305046c085d1175a17bc4248269037e104c3e3884d0c2621844318cb3229a228c36096ad242648ac2038c990e1232348a283b7063e54cc7a54269909217bc2e887c715da1034309886110c645343e288a32426072c8d191691932040c2758c8c828359940a083d51062212427e8861229a4524a768a1304d24984659814b0e465ab400f8407191905065d78b6702822ec21eac8391b090b762f7969f082631dc13883d5018a39dc3608d60852f17bc2e8843308262a7cb4f861318f621844338271061a45343d492131a3a306c184807d01da03bc06280a52412463415582dd064e0a5a426c5ef0f8e5a7c61748498f8e297241ec7c7198920e63e38cc890670334215807d05e639ba3f6c271175e474c43086b91ac509a6a7695571931088e21785d10bda2f2c03e965d0c261eec391886110ce45343f68a132aae052c626936d073230f41118407076209a4378969c90632ebc8f48cc68a57510c11a807526390d969ed85e3037e1d2c2fd84691d421dd41b284f30a5650c42e446e58bc64eec22880430dc920be20b93bb0bc6523409b86e529ee260498946e588761b9404c923a90573f2ca1b809908f108e67e59171286e04b42d780b708f208e41f1810102d1204e21182f72282506a407c2f7083e48323f7c6f32c9d1f663ba91b68f7f433c800466d8cda4d9a3b4c43d0e7212e2346c6e30c8517563848ed08b77107c42945ab8f021fea25cc6050971157625595428ab317acb4f45558802108c2f685078ba226c2276c0990366217401d802287d3180c28a85e5037e07b48ac8e89059a0fa444c422f84da08ba275c7091a4111ae39c846b299d044e08989ee88d714042c0411388d6044a237cfcb068511ae2e8846b08de272430a88631076505a25dc3af08e512e63c0876e824f146c0bb8127263111c621a837483d710fc06881ea88db104c21a800e87a7104c21a85ba839f10d411c931e822727a4494855d0a3e1efc286850702260f4c4f388fd0972073a1e9c1130a0e24a42ae83d3121a178c9de931f014a040c4e9846b08e2) (q (ReplayFast.packedGroup 6 0x18ee0be8129000a18ea3e0cea71b1918ee2f7842119f204fe1fd89b08253352c002c17d000a04fc09493e11ab63f2c9f0842f0bde182cab486112c821eeca6180c510c21c8c36b814b26064aa431d4129885e106409485cb0b9a173c22881031ab24a4c5478ceb1a9e0ebc1fd87c0827f00140be842f0c1604fc9f08d3b2c821eeca618dcb0e461b5c0a580c526064aa42afc77f20d504feb088129885e1064305855f0bca04a45da8451027e4a4c2ff84ab2c82530c391814b28fd157e217860b110646fcb2087bb2986372c43087230dae052c06285ff26064aa49fe400582fa001420c81d71ab610bc46140058832075c6ad800482031b5c981400582fa04041c5841903ae063c21785ef0c1615343bd855f0b1655a430887bb09220324430886310da414c451881d000a35b46aa847d1af1157e1c581dd0abe18ee2ff85ef27fa18ec2d7851b0956237a2afc8610d99040620c81d71a760e2c217860b0ef61f44759866314262144062814b04e222642ff906b2c821eec39186d7260612ac2af80230242114408085b107c60c947a0492b8ba2173c6b84883883216bc28d868b08a202e40a24005a29249848a686172166333443e86ff0c9e271400248519ab632ac644885119491f463e8914d1146218435c87859a6234ac9f48cda82fb05f45dd817d11062e4c3c293e1124e46fc436881d037e182c516892b170a1dec5dc8e4f296a45e45b5492b980a2ee23c2cb9308462e843c28a2d0c6a2dda0bec17d1256220c4988127126d24ee6028c9c926f51e41e0860b0ef6411453683a919ad24c649594791106182c19583c112620cac1e0877b208a0ebc1d08a7892630cac3bd86d5208a420c1d7837e9257352c495817d883204a45da834302f924ae495812719c124ae6a48ea91a71249e2e685cf1735248e2e78d5c9107220c5c98bbb1742173c8df886d103a2ee49b38305169d24663888b9a90a34fa442891be86d708941b54905a816513c4bc49018e222dda47ac167004523c60b38121036923862c588e091db38241fb48e1804618f4a2a48df804602dc34548c38bfe17b41c591710f3a50dc2d780b7004605c425589190b010fa615582af0cb64f2a1bfc711152905f65da83e8824f049c7e5837f068605f41668e09113111be093846e91070e2c0b4484380e6008a0b4d47307c651d40b680d302d223a4a25483d802a00240a247e98f121fa2417c0b900451fde1fe85cf01661b1441e93f70b4613bc421881d0fee20ba41ec3fd10c621b48d4881d105f0a2c1e89688851702cc362828a8fdb01f41d8819a8f6b165c8764785a4161ae2382c5cf13691c0e38e8fd0852f0a5c1848c168c5b09c438145b9871e1c14ade41eb8d6e18b2068ceff23561e12013c43f04e210641c5802703d6034423c85b922b1009e0b18121004d073620281cc852f0a5c6c0469191065302333c06903190b7e02081b8852f230c0e3829701821b440e3883d105e3de214bc7ed0d2210cc46181c7052e0b7c2088271061a240c8cb890b0f6a23842c786671dae1bac04c924f0572367a333c30d04e210444ed82ab0cce15bc96685468f6b4f1c5ee469191861a443da8d608d230a5c3f69485018a1a446c18d6111a23312461cb2f052e1fb446182df286a514c48293db024204ac20993bd28a6178ca1a81bf086617e45a288df017e09dc04e83f70b921c1c28e48df861a2402461c2970fda237c4768b2f052e230c3f648ed8afe2cba46fc365165d22d63bc8e4e8fdb35043f681f111ea237a41cc5e3071610641438451002623a23f6c839052e35043f688ec907320e445a48e18daa24148174839852e0b7ca2991c70daa241418b902e852f20e42228296907335fc14b84010ba2238441c966511e2483241cce9b107123860f888399afe350441c88e1124d20e641c88b5862a1b44417902a9073350441c85d1080222d4491483985be20e4494c44306ea0e2e20c838a924f1744200928310f62e72491c6971ac924663918e58921b0c4c8d949098d821c9a418c0b70b5e05a423c8100852f0a5c4188d40920b33cc3888d72906320c46bf4901a86a23ee36a902e9063240447d81f1106217bc5ad949d157123f6a1785c891f724040f882df286a10cc5d685ef11f61ddca2288fc91f750d42e8861310c6219c45187a911f61814376841308660ef48b8812d286e2edc2d880a507d60c7c58980ea92031044186890103e21744597919d10c6184c2f78bac92070c344a74901861a09c421982df0ca246cc3bb87038dda1c0c4b648598f12216247ec5d10c26218c45188fb87de31c49f48c3c91df4b3ca3b48db84ca3cf246ccb2d11b2394a14dc28f05360fda469c5ad29ed20f641e80b301622b7241ecc67015e2c7214bc2df052e234c5d6883d1afd234e16f843511a61ddc30381ef2652069c83548d98cc222ba469c2df22f654b443a92bf0c1210d4287837509fe021c0a494c12262539c36588d311b2069c22e902691b32364a6a8c09115e394a46ccaed163a2b2c58286c11b5d234ea9694e7086a182489892bf02c645ec3a581c1286a104c415812b236220bca6496a920560fdc6e1845d28be563242ec12d036920be36086c318cd20ae09580b92d510a5e3a38d3f194e34b42e88297289a535442e8b8f18b22c443a584430382182420c91c722ca45640f78d351a06) (ReplayFast.packedGroup 6 0x501246dcdc711b6093cac148dba00e090480b4205849e4082101c203040a093c12d90928f6f1edc46d8f4f04a243124d9d2e70a8d081610290ae93570c3413884112806276a0c5c18b1e2526a64b480028917011c2458938934b189c99f498b8b860f024c3c5091dbd25f646b846b2bbe592c6e5496f9fa6419c290904892af58ec23595df158a2f845f180d117b124e69e682ae923f3b5c3b346cd80fa1b323d0d5df0f422d4a44cc5d10b9e2a423d0c42d0f4120b68da9443281608d4a2795528f4326cc3dd46cd9e46247c6d18f208c2f13cc2e4446b96a626d45a0417980d23f0a032cd5b02f2019423545c18a2a220a1e0c5c12bc20fda123c2731131088e729928917820004147804d0b01078675189392a8505e62358a3517a616845f040f182f23824026406580ca26d4520406580ca16844da8c2680cb26d45f540398b163a8a002c407080a2c5a001c9550072145400180052c76078407889230bde161430980651d4621840a5914d2d1a3acc11191b7192907863018003000a255401c963b0a2a07c4a3c89230b0a12942bb8723196a0f046a54063931641ca01cc2470072182c00281f124c625547269179236e000c2a6963512461b3425784a510c2218c82f914d0f8a017c41687a120d6162c26a84d30992078478f907320a60f144d2822280732554123832b000a09fc49184af094a417c83584d50992018c78f90531052476c01c8317201e40cc10980e701ca3dfc9278fb88447284c4c341e1971a2acc512886f1715047636b95f881e32acc5ca94d5171500be28a857700ee4aaa001c60b000a185c0f081f124c6091c3c08e4d22f2182c3c089230b0a12bcb1d85150a3e0cac2a68e9b094a3a8c82f805f10521e2c017818f026a3f6c00183ff044626ac4d788c8805f25f494d81832392006c0788fdb017a3dfc017811d07fe088c05889aa83c3182c00289570c2e14543c0963b124612bc2c284a51d464a44032905f029625f492f90210d0a07824abc60b03a21dfca8a46178c1626a4931896f0c2e174c11183ff048e255c3bf8e4d22f226bc4ac49b78c163a6a4d7c423083a2e224d5c697174926a60f889a88d2f0c2c34b49a983a2185c1ff94791942256630a955d10d9074630581d08f07107420f8c9c8c2f248c25284af0c1600144d49263135621848a682470a9a26bc3bf8e4d20be26b48bc805f105a1e844ac906b0992135426990531e3e41cc3c183c50c2e26964d29044935f182c74d89ad95e23acc55e49a98c1607c418589a92a8126ae0029635000a26ac30985ef157926ae00286130bda2cec4d4c0051642267c578841f134f21ec59c48b985ea22e24d1c739073124064808bb8932317442e98b16931f0c2c6ed498b8962417a4c4c5ed2c19261eb468d0a925734bc0588b148abf13ec2c043c18bda184c4958e56848f157c4aa82470b0e41aa1c8c48909b50dbe0209254848f1454305836f0782248c2c28065894a417c257835f25223a8c1c28391208a4084342806525860adc12394aa80bf1274921922900be408433e8fb9239a41fa4b0c961130e12c46d54987a0ae12dc7884961a08e412c25a8f0e8abf25842af49858386557a4c1c041009606ca4b3c0c3088657320f0c235062e4084819960b2d1a0784066806492ab182c3c04681997e32c4a6a8aea8b370e847b4455f92aa182c2cd855f0efe001413f84af02863f6c252905f00c620a419986d52105018e2a69229093a1a040318966866746bc8ed86550666414c9cd900e92ff3eb47b980e11e2125f676b806f00d2064a2cdc60b0b36157e4aa860b0abd25de1858dd887830f0438d93c092ab182c4aa497589fe53024b9cf6d1f46038478249719f423c040708f6a928f568c2be48c58e9609c4462449b80de4722243c78120d511ae5ed8b4b0f8e304a094c60108d5001600286010832126c2f28bb512e2161ca34812f251e251c24381db016e05f495593ff24e6129c0944971800a126c30593e112ab1e041b7d21506de1c6e4aa871b1a0d24064808ba692df182ca8b49578c16531a24dc60b09361e0430589588937126c4ab49558e3625524b5c18102f2008a24dc60b0f0241ac2cd84af0f02153495484d30992135482f907320a63c7c32582650935259e005856b1fdd0dbe90a836e92cb1e04841495792ae2586305878112b3568c8354957800a182c3c092152a91255653b83af19ad25466b68ceb151e16846ac493fa30624fa4a7cce11a921c4469c4947928e51a2094c419025a1e74094494b8b5e4daa080c14b0201251ea06928e927f0c7c1ce4635884618d249ed567259a136a46dc8db0f6d24de762861492630004ac5492b885a59d2461c0b71185238e2d7851b11c5248e305850e91eb478c01e84da8b43043c2d048df8c2a51ac07748c381720b32051c5b1014521462db9542905f02dc0be47af8d722e823c1c86d103a57943b88b4e8c770fec6e7417d82e223d2094c1db006f02dc4174005837e182c0be9263000a04a401b863b27c21f44ab480cd1552334cb4791791a4918ee49584210bde1844436881d155218d467c403782fa04a40028419038e182c0c781d707161f4431d832b22e204b43ce94370ef616bc2d680b71fb6008c02881711fde03cc428858b2ad2252c0639053006e04543d789f30f0521460b8857900da06ca3e8c5cd1245)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60646b846a80cb000c028926b245e17fc02f958700ca10c441681f303020a740ed4181800617fcac3841103a60acc02481e10441019600185ff2b0e06fc028926b245e017c17481670302029414e81db105a3e9c43c84e30faa57d46ad806511be01f452e41db82ce403c491820d094a04020c0c5ff2b0e06fc935922f082207cc159800107ee076c0c0882d17820e241c3832683b715bcb544181837e00041fb9439255e49ac2ff8181063e24c403c94b92336076c2558d5b0b5e11ac2c0857710d61eda0c0c221176a00fc3db806480a317fc0018167082210dc90a876f120a1b8c31b805124b608540c080031dae3a140b389691386248c4ae88dd093906060b386e30bfe000c21b876f0c6e104490a925b042a1914195803080a3059c0018437242a24143a5805f082209fc2a681bf07ee060405c80b70422391c02884ab08c606fc084833d067e4f8482f892321061a147ed84a3095e0ccc41442118006059c90a84370822496a0c0c00308221d2c21b805f037e0fdc2ff86e302ce1dbcac386370e62485448281810eda0854b5383c30652076c81d85e50f6e12720c0c05f000610443a58437037e0fdc2ff81672b0e485448281e1037e17fc3b78731242a1d2c1e1832920761a0202fc3e500be0a4413983eb0301080e0d181a1009e05f20c0c167000610442318f7f12463ee40708f1f0352068ca25863c80bf0a3c149829104ea000c0b3820303020cac02f926b0dde48bc347899720f200c4323907280bf0cac147829104ea0f940b392150c861914018c27f0a9a3dfc8078923006212bc252821120be1f6c912805e83c3000c0b3841103a6469c7e58f7f1f7216bc0708f1f2b12385c0f04203905a48547d34181851e09d40b3835d24d61bbc91784a90d1e26a40c0900f041a255a0c0c28f07ca0fac001841104060e740c08fc31e0e27a2101c5ff051e0a44001816708220f0c397820313d11cbe2be857725361454471435d87ca000c0b38411242a496a101c21d06ba080a340c21d093a13ccafa4629861a1f5c11986288caf173c72d465380de472a0b3c1671ba115c602988e705b71aec75b41678006059c18695c30c59059e30587770006104416d8653268a20b4a0981672c0258e427f80c5124612942c5874b086e25e48ca958d0ae2195c01c85c3078248dc49e88dd1ab61b5412a89fd13fe240232bc1712ad623dc1fb4571a8261274a1a85708ca7000c16d941302ce580427f89230b161044305845d08ae3a4c60a88f7243249a41fb877708ae11742ff858b282628d44bc882d0e6a5634a1b857111b2135c46d829f042a326a2b8d63b13cd059e305877712460b6c2c580030822059c9a289dd086e117c0d183f4891714544e9929082cf059c6e8410191ae04020b3c00308ae117449185ff05b6162ca09860b146a20b44ee817102ce122c24e88d909ae021c31e88db1c120a74a1c449d9ab6279a245c58b0a2a4a443b28d0509ca18f41cbc2b903710e0649782aa85b7182c2ff838109fe0b6c1cb944285b70e0427f85ff0c160b6c1cbd4cf0eed0b6e16d80030822182c4f78dd10786000c22a838109ea13fc06289230bfe0b6c3058397093a122c0f788dd106627ea245c97908222a644e6846f04262744911848b027a26ca1cbc38113d211bc55c43818c161ddc49184a50bfe0b6c0018411086e117c1cb882d260245141c094cf0b02237432986e711063be476b91f0872f0b6c001841112462a6c4b4849d072e451439c92910a2a220c0a186d513ea25bc3404397893a0e5c4ee449d89aa134c29c4397ab1214e49bf83f486230a7446d42db8c16000c22b845d124617fc18882db09fe1ddc4bc94cf1bd6236403384d72c06236a16dc2db1ba10c9e4169303270a474493593a285b70c4449184a50bfe000c22b845d095e1d6c2b8882d06be1ce4a67800b262a47440c089df072e4e142c084d309920c9c94482db11ba01440048013000625a42a6883d0daa220c05e868112fe25cc4b8849d0e5e203441486ff235e3dec827906f1d2e3c6a2b8c5ff11b2135426b88db2c0601a44ef89dc862327a4305877728f220b42ff800308ae07bc90b892308ba2a6c4e681c109ea13fc25282e9095e10444bc856b0ae2226c32b8311157128e65018a3929aa28fa55ccc23159e2a7ea6a8c0c8caf0314001841104fe182c2f3946d2072415480a88c308de4cac0e986d50fb60124833865720092a6e4b489e8904305cc410489b8e96226a419c59d0b9e1734b0f892710662a2252ecaa9136a2982340d63b0d02577c55b8b9b29aa2ea251ac17313bd27fe2138dca93f727ec03e8309126d27f664e95df170927ee53095df145911ae61289b517bd0406b37861310c245348a4846b2bbe2f8cb2e8a13287a1c8c08049f78c02533a29fd39b0a7d27d69cd848b2662495a4f9c03f077a24cc11086ad8c561ab24f7d68708bd27b61b39413012127a646b89e797be577c5a749e38a2a150c4f0808a8a87010401e854293c301a403693fe93bf17fca6787391e6d2776252857d1d464ac42db49d99f6a40bc0728f1a93ab3244aef8b7693a736cc2a249c3a5363b5c4e149d18c0607043a594c10bce47f24e6c5ff03de05dc1a1437f86fe2a9a3d0c7a10f762f8a4e4c3e508c9271e83090150496409a4e2c3f7078256342bd49c3abb6060a4dcd0992c72) (ReplayFast.packedGroup 6 0x13ba29ec70500061b44641853d086a180cac380c503de321436083cb20c61b5ca8e453d8b9e577c5ae44e799a2509461844a9a89a2ce2251c4a3095250ca271c4a5003912a620684a889971b0466842198e2e04f410c44a9880e2ac2251cb7909862afa240c6c10d8a2d7a23fc6c10d8a314a111c22315e2130c4048c92803b45248a685ff28ce284c93085bf003911be2e88d6c85170c0c145446b825623a2232c1bf2be90d3e1a78930825316fc0944461877a2172224c4450e4104ee1f5813a87e710c43ea43c18a9a231a002c3fb00090e7621089ae871f000c14b4387861a491a1c0d19704e210cc186967908220e021aec5ff20050cfe1fe8448866710845e34327883e10845b54307883e108c2108b6e85e3174420088ca85b710041ff8b2285af1b0466642cd860e526a15dc5d30b9e2ba213dc48108fe216210dc41f05ee2ee4360821a84933424a128c44848f1ecc003423f86b61aeca4c422990d2509436485a3279d088e503880914c5087649d8cd0842f0bc4a4d420b8d8a082a108c2cd03dd04de20b813703a5082e17786f8840b21a46a4420390c6519443342018006080c61482008407000c1858201862a255481941f3883e52d49d38c82814745641f280a31d11076e273827a832712dc748418188660c34138855d2a86261c3754167861a18b207bc05305b659e2078c8dd0a1d037e0a18fd68113405481389c7047e200c9d7900480a356344764031a3ba4c6c15640038006059c9ee800302ce00c40498089077a014483f903308221194218843508360f94aaa90210576037c06289b903ae587c6e58b6a81bf3ee407180e51efe3c7c6f281a3035e2142044c167006240cc001841108ca10c421a841b0126014483f955520420aec04480c504523c7c12488d71b962d02044cfb901c603947bf8f1f1bca0244ac484d510a101966b78d8d1dfe2cea018c00300a2059c20887f301ee031407889ed00ce00c4a09923701be071426b80652772510c4be9073040a4112018c0f12726000c07b80f100ce0224b1c843502ce1044b01846328f20f0c1958e850061040680a8245200900c6839900f0c9a00c2078c101000603c407b91ed282658e4062805102ce1fcc0c940f180060404a0980f7018a01440b387f30822182c4be80f10776510c8398f1f04a24082078d6390f6e14f4a2180711bc62f04b0280f1128d040607b80c5000601440b387f3020247b40c096390327393478f902112fa09344ae9045051e559c229892e8303000c08086ab094a12bc07b91ed02ce104413f843528f2273423183c3004a0cac109902120be2574105900e820303dc001805102ce1fcc20881011c9a0602080c10101ee000c02881670fe6104421a9479139a118ca2183c304263c1cb33846a820303dc001805102ce1fcc20881bf020206060628e4f1e3e41cc4be825104ca4084822944305ae1282080d5bb28f211bc1e140f7800601440b387f30bfe182c68285bf0b6203dc35584a509ae134c26595430aee497c97386890a821a9431586610e7e3a041c2821d093903de028860b1a0a13942df80f70202143c043803982fa00e2080c0f7000601443058d050b7e059c2ff8411012240ec25284d52a8615dc4b48c2108620e1423140f7800601443058d050b8a171c2df81670fe610444d484f10202064c14e82910bfe080441684a1071e088a028c4ff00a101961dd83bd08a6068c07b405180ca000c0b380512b8a4662032c0030822059c028818100ca10c41dd846080cb01940c0805102ce000c957919b03b613e4499809283b70194957919b24d60604028860b09f2143c2c5929109b614548ef80471df106060288167000610440c0809323b20f0c0ed933b29fe48ba0edc18103b6421c04884d509f201440b3800301260f0c101803f042a4d540f995770af9080e0288167000610444e482aa83b701440b3800303b6080c02881670006060404985710dae20b41e18211042a1f4c0f9841b086a58ec29c87a08423182c028816700060604416850f09f217fcae292af2336084428a85850aed0846b1a846b0d9a2972101c0511df107ce21b868c83c310c446a418180ca49ac917800300a2059c0c081db882247620c0c05100ca07cc1f992af0006059caf88571233620b40c080912b1212940f04181abe213ccafa85390939019602881672b8a000a02fc0c9018e1e22028c00300a2504c02f926b245e01940c0829d1dae47440ed41818302000c02f926b245e0144a09816708224ee47bf89231f7220b407084a5066627cc78f41818006017c10840658006017c935922f255e0144a098167082220ac0eb93b90e3220b4a00822103b5017e2ff800300a2017c0b384110e9610dc90a876f0dc61cc431b806503025774a228e4d0e890606a1c8167242a000c21b84110302085c10a817d1c9a03dc4914181a872059c90a8003086e1044159866508c651147268923040603de1e0803880cb10440df882b03ae0fdca22824702fa0f0407b86d500725aa43558491053a0a94337405180a249ac9178065064e0a7476b8e8523a23c1c0c0432780060144935922f064e10d42188453105a0cce0b39045124641cc81084a5049e0402193c00300a249ac0b38411064e118c7268fb91efe257c11080e1007e3c7a193c00300a2084602f841103e60aca0f0c4d50af9)) (q (ReplayFast.packedGroup 6 0x17ac307886311462ce4ae98afa851702c417c88df00fa2ae2111c411042a0edc9a14203882208541db9320815b17ac05640a98c16080c3a18065044602a474d8b628153080c032874304462e543a385eb2d5a0f342e7860f10c61f1477f8ab311460ecc5b893e1171a14443c784df0d821d44385891d10ca1ef443387930f52211417c86f90db602a45a342238c16173c76483c91d36173c2f596ad0991080e2e782c1052e17ac307886310762184425822300ca1814145848105ba193437688270e4612645af80b30606080a24cc5eb10d22d7216ec4810c0a173c2f5860f10ce1e4c431883b10c2212c21b82f90df21b5c3b9872305ba2d7c059820389de080c2d484990aa50b76a268b5c851718142e785eb0c1e218c8d487c510c2212c8a694af1d920544a4483d1079203146f3828b0dda209c391855b0932142c6af84e505ba104ca7c42dd8da20304b56876285170a2cb568c328447088c20880650582182c16e93e10b2e41ac49186050112128c24e4089886e01f47898fc300d6135c044845d2c610b7611181bf082201943a582c105ba09c446286ed104e16e44b642dd8b9e0e3c2f5860f10ca1ef4430914d05ba2ee41c794af02a2324c3f68be085bb173c1c785eb0c1e218c45195d313a9088e032838f04460b74251c58102cd0b762e785eb0c1e218c3e28861229a0b745dc94af1d922bcc1e48de685bb173c2f5860f10c61f14430914d1dfe26b2111c5cf071e17ac3078863114621848a684a3295e522416e82228adf17bc434443d85b210f2147c28f129910f6adf94c0867745e472685810f0109ce45187c516d108563a58415220a09cc21e831f03822bbc10a821306761234a60893f06e11326655872d1729130624692be8767574c5ca43578d1e13aa074c2770c8d0196032861510da207416680e918490b4e1fe83fb1885053617f87f681d30b0403280e9029a0b4c35c886d103a0b342e786a7179d0b4e2e7829713121ca416985ed0d1a348a1a8c1bf22f22f7a169c705088a0a5c211860b0ef60674668830b241d053603286b910c61f144a4886d103a173c222860b2c9e108c3be906b1246134c166907305a62b42083c3eb07ba0d5a074c0650d7221b440e8635059a2fa2056c20518b902a628885cf00fa0bcc0748937015202b4065814d020e1e3413d86250e1a148a0a6c5110a4a06640a6827a839f10ec1d9419d837e4f848bc85971dcd019616080650c161dfc83589230b2e12bc28f84d30982132426a907320be414c78f83510c964adc9684065839e0b0414b80650b9e17ac2e2860e80cb01942e7876d0e5e15bc16084130c1606742d1456f85820a5c30587770b020edcadd856e8e5f1db41608065052e173c2f5861110ca1ef41d58d250582182c21885810e5e104c3a2476d85820a5c2f58cf9028236322d1cb532d1e2fd22b7cbe30e5a2d4a1d5c1530755019616080651dc615bc5998ae30bd621a459e456f8ade1f144318e8b1b0501961c785cf0bd6183c43187c500c9073e0e785a28ec31ca442741cf8582104c30581cf033b10d43a2419b83360672326cb5510d22db200fc01f132e224c03a926d2b69073e2e782c1052e1cc4326876d086a0b0420987608337066c081814b039d1db616082970b9e1cc43058777136a4f745b547618c161d163bb906b001e165a2d1c7430e8a030416085a30da21d843b1c6cd15c11d862f6886915bd12a62548ade8b47173c2f6861110c2452491380d128e2168c62947458cde17b42e7860d0e8a26d4578474590c61f1443091490bda379c06883c90ec61b74668474385820a5a17ec2fd12591cfeb218d068e6310bc764472f8e5e2eea2d1c5cf0e623a2c43187c5016a168cb19876119051cc63a18d808e5f334c6c1872d88563b22390d1a319b50eae03e83ab03350b0616081f1023a2e84001811d0bde35b4b4f8c6a8ddf2c848d18cea8dc32934a388a0e8dbf107443d46cd8166279208ec2c103e20472363ceff19051a3620096ac8cdf182caeb411d823a19bc516468185fa082484d466f823a17bc0018aa70cc35a7c529464394a602d450a44e385fe0ff4765411d823a138c05982291771138e0018b5d023b17bc2e7861310ce1e4c3d488631076182c08e82c10006138c2f785cf0c2621848a692132b863142271c4e30b43168432144e390ce1e4c3d488631076173c305811d00062d7400184e310c6219c3c987a91076173c3058c85023b02cc362830309de03ac37c84dd0239138e43084e3124519362f68b5d10d22ee2323c439247d171643188a30b8a3632322ccf7284a30fa321cf3527ed18de1fe8aac8c5b10847f945c7969e08245ae45c5a84a32122d1d1a3016a30fa2d0c5ef27ed16061db83868adf37d405a8c868a7b02cc0588ade858314f465b82c10a7a11ba160c53d151e14f4100856f1ada577c00182c1086e0af42ff8b5905f2561c1e980c518ca2734a3685a1014a04dc61c456f800614f42a0cc6b1ada527459042c19ade1504176840b04da10b42f685ff0a9a59fc30887bb10e6218443186df0dc21b1c8a687f9114654fc84a86ff1742561c06282c103f2215c42d872d0f3630322a0c00318d514f629e854101663344114c5cf0451150629e8003186114f62e782012bbe14f4a2682ed01662ee43019587018a03ac3d387a91076219c30985a30d8a) (ReplayFast.packedGroup 6 0x287c4a4883f140d0676a538a528337032c1388401286622b440e88ab0f961d2c4a4830b089e11240478415220a06fc5004105880250cc456881d296a0414a53819d03361b7c52c419d8dbe291a0cdc401286622ac3e586c10bb618bc1858eb1083a252450541058dbe288a065c42110f5029e05380cb154a2a0c5498aab080250cc456881d296a299443d8421146218bca538a5681972a9c0658a7e814f029c5498a1929aa2aaa053c0a7020a2a42053c0cb014e29ea065c0cb151d04165408a1708462322065c42310f5029ea6a8a0c813f2a8c6f68a7c800f027c03280071a22029c69883a908e5029e032809f0c160b0405d80071a221744044886d103a30146974007826e103c00c84370c160b0404f874b00ca066c0e08609000e45ec9f092bf1246485c2cb94d9031200442578e3304ce5aa44c092b9052a0a641ea835b200a55e48318497090a0a0c824400780ca027c09b860b058202ec003963b011221943de83ab1819001eb1d808910c6228c3e285eb0656344c4ca8b030e8e06ecb4d94711bea221c6df91691892029405380ab020a1aec32789db192e2fb403e82f31dba032c003878d111a1c4c35e851309c21e3a0a9c43d04f904de032813705820a5c04f871b1a5e33ac2f58d1107f6107423788ca826f0b040a98297003201940cd860907a604da0cdc09f00ca2e84688846f2d1d04de6b682dd19d5027e04f801900ca182c697861510da207474d8d6d296a32da04fc019033a18240cd81bf0e9645ec20983d3039e0c7c1db83f3013e13046b58136839f01944a8419d83e606740cd81bf00321d2c03282c1039e2e745c58ba32c3a0224431886d114620741f794b516b245e45b241cf83e606740cd8065058235849f08d5b039e3b220f9c0651742019400c819b0e861854430914d1cce10aca4480c510c6228c3a581f2840749f417e41cf884234ba0cec19b0032019416082031ac2067416080650032066c6b08203039e2dcc25d8b8a839f0224430914d003201943058e9b039d080e6b0846f0112218c4518861229a1d2c5d0872d291203140f9cd6d196e0fbc3148c6a833b1744b0e9611137e33b20cdc065164258ec160806500323584044819b02a635b4431819d10c6228c40f8c6a833b0c7c10a841504e5066eb1d82c100ca066c6b0808910c245340ce41cfacbe1cb4651419d9a5e597c5d0419bac7601941608d610112218c0a98b2106be086a0a9d63b058201941018d608033006417540ad8bda10a439481530b3e590200cc065015a0064b088d5b2c7617449f084bb19d900660568d5b2c7611b400c40ad80320194160860b052e022443088632292228c91380ad03361df40ce82751a250676032808910da20740ce8d31059a303a0cec065011221848a48863114626ec160860b07de07cc62a8ca3033a01940e7419b8582019400c8297011221848a49227033626ec0f88c968337006403282c1052e02244309149033626ec0f88cb8833702b400c806505820a5c04488650f7a218c45188612292182c4dd821707de182c0cd81f11855066eaeb8c8b17b201f41d8819a842f0edc4a040ad8582019400c8297011221848a4922710c6228c0568d6d042e09d60f98cfe842f228c3e281c113760fbc0f98b0f042e328c62a831f22f210540008272815b0b040328297011221848a4922710c6228c3e280ad1606344c6fa881f1b7e26ec0528c490d76276c64b40ad80ca0b0414b808910c61f144309149015a2c8c8d18275137633b42c08cb8815b01940448863114621848a489bb07de02244318203081e0edc18f8c6b070e4934574401980ca0b0405685d12c3a00646b141f3884619b466686f30f7502b603281f30159054e91381530ec10bae0328d6e85bb24946ac41cf839e1e12145c0af189109d6a318c6c843b09dc011421b881e35b43ae8d10842f1c8458742038112218c3e286ee83e71cc45d040ad858201946b040a987fa107c17540898bd61842032c5cf058202242228065052e17ac308886d103a218c451860b01521e048db961903e6139a054c08900ca086c2e782c101520a5c2f5861110da20744cf874b015a080c10e40ad842e02b211ec3fd06024a0a10dc08900ca08f42e785eb0c2221848a6965f088a182c3c091b704362daa11ec2c10112360474c8bac84070b342398351075e3242056d4b5184502a60448065058202a46c085eb088a182c3c091b719a2173c40783ff167102a604487430bd61a32044c089058202a405682968153022403280a90c12173c160860b0e8617ac30788611096080c8bd83d303e21b4406c92bf1246165c0a584af20c613fc27d94c120ca4154391823d0d5e19f42ab90150a2607e492188290d7e225a101c0a903e202243a185eb0b9e183c43180c10da21b3445187c509ce1b1c25441d186063172044c08901520744032408980ca02a44cf806501521824160860b040645ec1e980d901a64afc2cb906b124613fc27d84af2982415411e9015248620a48d780890312539c00891df1fa6412432a91b120cd0226257841106be022496142038b9e0e3c2f5860f10c61f141018af11dfe3342101c06501520a2c16e82030b9e0e3c2f5860f10ca1ef458483ab159d080e20885cf071e17ac307886311461d2c8828203044609d438481030a4e4fcc59587170e2a112a16ec5cf071e))) (q (q (ReplayFast.packedGroup 6 0x56344ba415f99c630dca268cda827b04dc06a813d28260a3c0af42138e0e0ca20afc2970426057a147c60b0eee10d448642138bd651c461f415f95aa2bfc1e58afc826f035453680d5026d04f606a80bb19c1047e8bd86090886532416c91312981035609e815f1b5a035408f8443257e052c8bd91952a5a21d41de8239082a18240e0860b08e214c4109953d051e0d4c38494ef061e1c5c45782a729821c8c109832111b62a7c6114321882a084c1a9831b16122ce45678425044a3c941b9803b100245dc45186bb24550c3e304929f29ce53042828320823f035405d815f027a36b417c82970bd608e458a8e8710c61824221860b0f02352455d811f062e43b206ac15f027a110c06a82798626465206ac15f027a02ec06a961922f6031411140d58c1636b458a86090886105c8b280d48447220462e41538212404209ec15f061e054c003843d22f6034c95f840f071e112418f83b7044609e409e842c8893001c21e92bf000655e443a917b0c12110c51c8cb511b2117427f86910a7110f68bd80d30886182490b92bf0006103c3a5860b27c23f2c25f8fc30b2e38cc24696a910ea0a4414a8f27147910b62f596350c22218c50a924d154d054e0af830f22f6054c0628007085a295450b82ed11010f364408c8282a745ec06984430c12485c16084bf079a0edc0a9442d94a6527450a43c9857a2b5a190c5e706410c3e05d800714fd05ae5e2969f17fd057e1e480bb061e352c0af842d087a000c224872302d61cfa224c5d32c8110f60af85ed28e231720afc15f061f10d46e8944482bf2c546a58239025a52342d691650c161dec0af87410e7e002a0afd437172204b4a4685ad22ca105c0eb81dd0a9a05b4a3a81692542425c022830f2c3208d484f8f471fba3cc47fc90e102be2fe423e8bf68493092467f43d58782348a1e6c4351bfe103c303958703de485c06984bf2d52370c9a18b0687971b0c39343c9800e2aa45538909151d0ece22e9010875f489c5384267ac9251da10ac5d313690196676806514dd054e3048443242e4afc0c4826722f6105c9f095e702a653a2061c007155502ee05d8c91017611140e0860b19a2174420083af088612e43c0830b01861b5c37391550d8630c40018415071e13ac2f5920f0c261074431886d193a228c40e82152166113c384839f2a150ebe05d8cd10802174434b8cd2872f001c53040bb81760e5c1c782f5083e483c67b43978176111494688b9102e09ce451864519d5046601d927481ab12e43c095bf04e502ee05d80d505ea111430582390231035606a838f072e0eae20f82f5241d0e5e2f582f5083e0d5c59c40d585ea107c05d839701aa483c14b40d585ea107c1cb962b089a205c3e2844502da213406a860b07561e044b343ab9af62cec9108c8481ab05b4222860b0b0e1f7406a917b0a123a3a1cbc2f5083e58ac22688170f8a0e1e6419477167102ee05d838705ea4f8400184450c161e0418b87b4870f0bd4160860b088a4f843c083150f690d962e6920c817702ec1afc007142902ee1ff860b05ea107c226881b10820b0474580ba86b7174c1ff89b081ab0bd420f962b1172205c3e291a901aa0d6c5718b9f18dd0d6ea3b885316490d5e2e98f5686a31b5c93c41538e960704997815307ed0c062c38396849f101c38885d7049e1444a10424f8e221d62122c00d00120632120c245049e096c12090ca849f42b4127908e848b43dc851824521850b7616e8301049e099479c4301a19609347b042eb85d60c0412c825b1ec10c067a6825d21ed0bae85190ad04ca3caa16ed0f71e9a094486142cd8096124a14fcf5b221609448634299864a0494a044283876e0c7c32e86a5258e1a244cb427d9b121d046a3800a84eb11743fd4273838245ec2218e55018653241ab41fd884622ea091c1230262008a0fdc1fb03fa1ee212bc72914ed086e203840d1411085e364942528b222a2108c603042108361ee827729f102a620f83a1063a27e405441cf81661b140e787f083e7273c0e7c59d11090676062931283370f1c32383c481971b5483a409f95422a3c04f80cb0da22a9ca698775154e176c06586d10d82066c2f193bd082653dc0528b911f662aa40e7819d110a290a0e7c0a50d82073c205942511521ea43fa830322a603bc144825d1479073e360850d0ece292c78b808101ca46ec815419b8d82066a0cec40b284a22a43fa942714c1066e0608f79016602c450240cb951e2a9c36085db019606740cd93bd0afe029c0528a1f110a28c20cdcaa7033a032c36081cf033607cc36e94d507962804062948483e7535450341cf8eea41e47278e4d082211a421b88230d66118c14f82930d961a4c807865b041a28e20cec0cb154e1b042ed819d277a029c05281cf110a29820e7ca6505f2227a0cec19d29aa47a4503419da9aa28645038469019a1b5c1e540cb819606740e7862f1459073e0f88a00833b535455340cb861a03dc1388433154e10440ce875b23a62284ae980cb27b637fc536833d04ae28f20ced3dd0eea2aa20cdd4d51431032e55482c71429029e3ba8ea10bf611a43a581bf0bc60d944a184f30ac1027e55380a714fe032c546809f115a2074a5a8e9b14bd044e07981128197029c53f80cb151d04160df84191189032e2009433115622b43e5881d296a032c082819d0336) (ReplayFast.packedGroup 6 0x5742e9851f0276056a13bd5ff16ad05ae6808d0b0b9a1cfcb2e415b97fa17ac46b84212986232c0ad816a84bf007c1de89b684b317bc308886d103a1dc2126c15b066504ee2f5824d0c222184436914d103a528c683833b08420bc409d424dab3a249c308886d103a0cec5c9416b87fa2f0a098c60b02621ddc0b5906a82470b442ff92ed059e16dc04140e9863e4d0407481228263007c0b581b90262459c0db8441136e103c12686ed104e13a48e782e707d609dc0be94e72362541a126c01f063e4d043a580e9024654ac413405980b21e646f9416b82d607c400f824d026a161c2c881b1052e1aac1cb8258849b182c126840f0866118c3bb8e93003e46540b581f106f6097c30084ef0b16236441286ab059205c494481b10e660d3a12fc01f0c16165423684d32512394ca82834105a2539c12f446d83620e5c122908a86f7182c0b581f1003e0964141d5a3052d09360b581f10c161e048db824c84b317ac46b861110c2218c8a688a309c2528c5f8416b803e0c7c9a0843903e2182c0b5840f232a0a0c2318e930eee03a445f812303623b449a195a926b209642c8871528820dec4b08c031ca6473c12fd1d70b7a47da12cc31f081e56a421c952b29d24794aac863903c20b442de856482d7182c3c083191e3e4114819959d04be17bc46b816b01ca55a2126c01f0c161dec78f90452bca09640d8814b08da09341329021094641ca236c8d7298610bc2138bf484b317bc00f8135026204b4b1a861110da2074236826504b241cc9b2900e88db2ff43358bce81d3071407443a790da20741d38e751a510e9e5bf8c470cd633f219dc33b089d0e5e9448e5300ea0634412800d26d10ceeaf283a71bb2348a124cdcb2ad2109c124428b8b9a3aec28892fe84af02c4145401f803e0cac17b860b0676498c12b917912aa393212bc0ad003e0e3c12b832b05ee46dc4aa833b803e0e3c056832b05ee16040b38256815b007c19582f7015a1d2c305833b06560bdc056860b1d36007c056832b02ce0bda056c01f082a0cac17b8271091a182c3bb93dd015a0e3c001926309d6393432340ad8c160cac17b848d003e1ddc9ee841504e20e3c9318e4d0c8e02b205aca9114aa02d450b4097837a1844430914d10c610bc3dd96410cc6284c3f086af0cf61c942a788550f1e025c3c3413b98a60bec5f940c39582518c5b0401f891a001c44c83970bd61274431886d11462074282801f08da19ac52a82d71499007e003848d072e127443188a310c2453428294a30a120c7c19582f7087217ac1db875f0186001c2468397093a218c4518861229a1414a518509076e130420b81bf063e212c160832b05ee182c7a5827702760a0c00f85972a561c8c29f84bf283e052c9d8807722fe136c7a88a848983001c2468397093a218c45187c50c861302284ca73148e509453c4505944e28bca128a1c872f001c16083971516293c2b78a9c88131024a9b9670803f0c7c207801e89df1ba439a897889d7061c6ee825689cf065451b44e196a20fbc59f44d7863e191c000835489934d8443140c3800e030c52b44c1949a2a4440f8a0e8187001c54988690185128e03a91ee875f0ebc54142578a9a1d0400582571551087610e86ea892f001c55396ad151d123619581f105ef0bdc2518497076e10c424644bb8ba2174c50b449786a6047417b8007094602ec1db831f081e12744318497095228bc9268a00892f0edc20781bf092e04ec7a544a990c24534a574497892e21848a694af1459128e003811d017628b453b94a3229a218424ec5eb1132184a24bcebb0bd618442e88a96891b103c30595a0815b2e140568bba890b3fbc7f2845d1fc50bde1a980bb000e29fc51682f71bb22a9a236ca492d3e2a0208ec29706a6047424282018b9e577a08ec201090a04742e7835301760e3c246846d289a24245b044858582121410080bb06a6125c24cd63b2bbd125e001860b22e216c4a1b95311a0a125c957926b286a1ddc38c9400892f000c246c3bd081e10dc189845e890b02ec5d044819e6a51c2239c2bd16b911be5af8267157d11b64da8bbc889317442e98abe887b48341ab8636885b174c2e68ab6872f001c514422f8dba08ba100c201052d0d4e6488113872e044c66880bb16d60ef42078353197a50d4578837318620e3c2f785d1085a184a1b9c5ef2d3d0d4e1de840f0ba20d4c1c7837315e217bc487842d90c2218c8a6924d29460c7c64e4373871e0c3c06a8c9c86a717bcb4f8c30865317bca38430fa2e216cc09681bf077a103c218831f0ca20a6c9a1411399a202ec187405b80b6044c0e5430f96d625dc65442bb877205cc39d83990d3215f213cd6192b2908e61fe928281ab056cb4640bb817603541878c91195210d48ca82e928260a5c1de82790472560429582bb15e204f42f584350c1245ec06286131dba219c03d87a911b203ac0588bd884f310d413c4321aac204f2187c0d5072d04f666287410016334c3948c9c826f18cca5d40d5827a04dc06a830f12520e3c2f5917b018a2bec2e982f90c26219c3d480eb016233aa187c0d519f2035409e838f026e000cab0874100160b663948cd682bf174c731413d81aa04f417c815f22f6031457d8881187d0a3ea7394c082bf04f430484430e9604dc06a80bb038245948bd92bf02c6057c209811f07ee)) (q (ReplayFast.packedGroup 6 0x3ae305827881870fec08940a9818636b405482970bd635e46ac80eb115621046ad860c81d7509463940a98152030c95f814b088636b43a581c1005207c405d811f052e17ac09d80eb08260fdc07d94c10dae3a9c2f585cd1ada183443387930416320a09dc5eb017604c67538cd081d7182c25c872322fe1e444328eba8187030c0758d791ab2513463940eb818607c407585ed185a32c44348cbe81d735f463a8d5d289a3302061c0a90052182c06181f1017603ac14b941302da1b543bd8169025608ec02292868237003409584ed047503ae05d95610bda17343068ea710c24524072d2271a45030e06180e5282645b46998c61195a51346a640e5852e17ac0f887c10175030e01482d301860a5ca3a947322da031420d80bb186a113440b881911461ea407593e9190e02cc6b840c383e217ac2e69561194200a41698c35241902a605480c301ca504c69c40e581520a5c594813b18e5030e0f880a918e62ca42e9913b197902a605480c3282645ec06280e5023607c46548c5d05da088a08dc0e507fe07c405d952f2ba21f1440b88b919a103960619413162a030ca0980a903e202ec569860b0ed2046c22788170f8a228c9f48386818700a406182970bd63aeca3888630f8a54bc61f40c383e202ec0618add1d7626f457040c383e202ec05484430c12456414b80c51d76218c45193e915e60bb407240a98152030c2e98155282607c409885ed02b651c462b415b8bda108c1ad4131826234f20aac0c3015205542f6815b28e231c20add56102b60f04625415ba8ee1f0c8a492271a2d05566ba8c75027717aca38413198ea44ec66040c3965202a62e680a9027604c42f680c328de54ba098c02902621f144318ebb052e504c6a5413b815217340f880bb2a5e1f1443191bf017654bc3e2881707fe22e46694131aa5e488462140a9aac202a40989413162904c62e68b3b0bda18444309149052e04769138b088153181c8b281f1017604742d285a70bda2b8c58680a915e904760f880bb023a0fec2228ad306c9047620f842315e9046e1d08b0882270e840fe41078c7a1652079c729161103a620581fe81cb0f3459c40c383e202ea02dcd4d0f463422014c05b065600a408e80bb018615645dc40c38656030c02dc0e52c76016a072c0e91cd2007a02dc32b00520474079811300b6046c20585eb01ca041a08dcd4916723b3c6b641079d9a2c5202dc32b0052047407981130856007c074851f0bd6063c56f8c8318ba593402d82d718d503ce074832b003e00a408994350931017e02f8c5081d30cac01480bb023a17ac0748b5d177221a45d040e9803e03a459b963481d30cac01495df0225039647794ae818700a405d8b5c80b72284455914d0f96078c8a68747037a07940fd805a815700049a1405fa8e22c3202ac5ef1672102cb568b208053017c9f0805f00aa00a40f880ab018617bc0728c8328e22ce2072c5ef003e04d420783bd01ae0c7c2e8861110c2218c8a688a301ca51c4b3987092a36161c14b94a3079103962f785d10c22218c430914d003e04d420783bd01ae0c7c07284272946530c14b814b2b1d03963e28ad704ae37d2055c99101ca17bc055811b0bde184443187c515b23bfc62a40e5972a0af45ab405f80aa00a402f80e501d23522072c01f025a01ec07240e981e617bc2e8861110c6228c430914d003e00a402f80e900aa182c4db877b18ba59cc38481310f3a041c0d7906a820f03a4096841701ae517c08383e3007e0d3418c956482630a5ca51816a81d304b420b831f0772035a02fc0f30bde58d430888630f8a017c1c340ab962e51c462f405f81e617bc02a802902620af4074801f077a103c2f796350c22218c02f924d15bd017eb1a84271b96031ca6181550e8e17bc308886311461f140de82b706362b7c4b1840d1bea36fc35e83d70156017c13740e98866007c1de840f0bde58d430888631146218409d94712ce61c24584831f1a420d5400080e88277007c628831f0ebe035c642874b01d104c662e811ba8e22c52079c055005201ec061801f025a07c45c980e588664654b5482e9014a237a061c1f108de07c4239405581864f8402a8d5b2c5a039411c8c8281cb58b46ec4055888a07c402a40c3ac56039406185ed088a07c4ace811b052e007c07995e5117e2b042408b60823758ac2f580c301cb263c0728115ac764a0a072c30505fe2b0a061c44503e25674224843d0c22108c061886280ab2e845dc8b93294e2d72014c029003e04c41dc83bd073e07c430580550bde04548b885cb0c22218c451824902362ff412f877b1e3e41ac2c580e501020e9a08dc5ef0c2221b440e8259089e21f4b2941158052007c09883bd022a01542f7801f02620ee41de839f0c1658d4308886d103a1e5c799825f084e1dec6e58f1f01ca532a02ac029003e04c41de839f03e2567408d8055286e029409d8b9516ae08a45c5413b924e113c40d8841136e16848df8ba48237007c08ac60b0b0e121a02ac01f02620ef40f8959d073e01542f680f3136e5182079c1f10892113c40b80c38f8a26dc0614055ab3a10b4308886d103a113c13b40298656007c09883bd052e0ee40f882b70c1626dc3bd87411e3e002c1cf818f20d607d40d68fef1fb603cc02a85510052417c976902106d21a0c11887e50fce1e2c26c81150236) (q (ReplayFast.packedGroup 6 0x17ac2e880551a5d057e0748aa700060a5c0af816702d6267c668416b87f622e440d88411d7635e48e38b390b7635b20b3c15f07f6000c14b85eb1772585421089b082bf02d46a440e98532008405a8a7f14a6529c54740b5816a03a400180a9861a104441386ed12da03dc05488c4816b057c01480b502d630fc1b98b7682bf07c407440b5800e057c1c785eb016a059c5538407092d059e074830d0ca2059a0afc02105820a5c0108aa70bd6008433040b581d258ec0af82c1052e17ac30988630f8a02d4208830d142a46743388a90816b58ec16082970bd6184c43187c5065602d4370821b2d59057eb1d8021071e17ac044886302be2c840a08b3882bf1f140748021061a10448ce86711ad904c61c7802081d3001c0af8131017618240748003052e17ac0bf83d30416092430688631146574c553417f81d2000c0af8131052e17ac05d8a15080a125a0afc13101d2028c0af8cd115e2535465b415f826202eca9692bf0296504c14b85eb02be17440a0861310c21ffc6888c0d063a109412c415f826202eca968875196a0be46118d232a7608941d9413182622984098815f0f8e28b20afcaa7026303a400182970bd605fca1a815f06a604c465e415fa86a356c21b8003052e17ac0af95df05f2184c4338793174e2d3c5d0813b0d822ddc37e83bd025a465418794370d3a4c44188415fa86a356c0af417f81d205fc0dd8af100060a5c2f585d10537015465b41bb82fe06ec3e38abc837705fc0748003052e17ac2e880550f8e2e820bfccd102fe126455f417f8ba6057eaef8bb881d30a6c05d8609004200a430580e905820f4c2cb86d506fe419a074c02102be03a4503949d148503a60af802101d22814a6a8a4c81d30a6c05d815f004200a410d874709761b0c1f7826d05de2284a7e969f01d2169c2f586d727ae28444bc87391415057e010829b017629545318a17037609b4201815f28e251dc06285a50bd61f0c1b88a9d27ae05fc53c429b80420a6c15e8a6306e6290a15ec7c705310a6e0108a2c853300845534169815219ca051c169024211ac0518013006d05a61c5837507c610640e9883108a1028e303812b024211ac1a180a2823751d40b4816d023509e6693953b184d09de17c830306122efa137d1370399099e1fd83ad060a111a0ead2852786075212fc3db2cd9088e1118d4a84b30e8c1b541d98b5a076212bc3fb1025093652d814114c509260038a891d4e2a420ffc1ff01762882123c1411a9108f62028863296221b211dc4270842341a0f5cb9303d62ee211cc07b282900e628d80388463228c6f68b38845f10042e885ef0cda1fbcb3b42298bae19da111c54d0e7d02a6b6380a882ab0fec0aa421380020a6a105c899013d08161a98c8e815b063c05641ff86560bda07fc0ff042500660c78018800f063c00341fd8b0a122a0f2c8f5028902a61f585b880ab51bc77f402183ca02a40108055286a2d742f781fd00524fdc43188a303fe20240a08ad483ff079464141fd83ca31aa0fac45d205507960f285ef28e207d41b981e483eb02a402a9435167107960548055286a008455e949d1771053634f8b9880ab0154639814d0bde173402a802919063a9461f414d80422d7402ac055004205345d3416b805233da02ac0550bde5a7c014805519ee17bc2e6861310c646a46b68c23023f1b1405982fc80ab0084054805500522ddc36a8413219e1b4408f405582d617bca38805502d70084014816b157a57445dc416b96f252745584165a7864d4c0dc411f823e2ee20a6c5ef2d3e35e208fc5c7174e1b0c38890b081d71aac17540d98bde132430840a9815231740548021172603642f7820481b334bc054c0d918d603ac2f780d90b9e02a430983fb10da2074a4783ad179d02a606c80a881d703ac06cc11f09c6036208fc0d90042053206cc11f01b200845d0842102ca4a3c3848d6d0ba20bfcacb41658052182c36a8ceb1ab225940aec7111ad9047e0b284e3023d0536a538bb8823f03640a6812f25b602940b28021023e05745dc41659ac20ff401085eb023e2e847668cb6823f26dc08f414d9ab608f40108bad0052008449385eb0299057610b8b6a82ab1074b41411f8042047c45b866a823f047c2119689103621043d7411f974a173c08f414d8c22218c4518bb9284a42cc48c8b72822f091c08b413b937a3aea08fc6a7177504562c3918a8227059414c40d98226317408a83290226036208acb150227044c0108267131e2d72089c0210226047c1fe82ff0229047e0148ad515b60c2c1a24113956a053455640eb80422d7206cc021172502a60148c3e809f0e8412640218052182c054805f004250d4238917b0182013c054860b02250086305805f004203aa027c0d901a60ae42878087009d044e2c8850e809f12242a393d1009d03ae8bd805f80be03aca09829681d702a402f82970b0e14540b6855d005251d406982b928f20efc0da405f815200a4305805f03ae0f64097850f0c0e0dd42c88489010e4564a2b854709f6145c903839080bf03ac2f5854d0226174c0f8956100be26d409e411381d617ac08980eb0bd6181c0f8916501762c3456b8b0115ca100c4094113886a181c0f8956122b22c3456b8ae5018a0c0c11740eb8226181c0f880eb086a456406283c102be3212089c1f116762b7c59c83cb15e1) (ReplayFast.packedGroup 6 0x25e5408a79074218fa032c0050042019202fc005004203540554021801e015430580212bae04c402f8e8b10c2452404b922710c602ec35b863f1a0d02ee098805f1d1621848a480e5012f008400780550c16575c02f81311d1621b440e80551a4a18ec6a5405f826217ac00180ab00be04c400183c11615017e2e8861110c2452408e4005800a017c05d809681e7003c1c7830d082209a474540bb880a174c00780bb01aa17b443986110d76218c3e29483039a02944ed80d9a8e2294a06ac4c3040102ee2e9800f017617b430888630f8a520c55340bb880a174c02a8aab1396042c14b80d92bee2ef204bc05f00cb000c1af405f80be001603285ed01aa02ec2e9861110c61f14a418005084618fc11e83ad147d00162e985ed0c22218c3e294831146000c3a48005001e2a04074887301a245a41c7870f012e07c412c40d580ca02ec0988e8b10da207406a8423047a099c61140d5817601943cf85d302623a2c431886d103a228c00785ed0e92000c0028d4910e645a438780972a4207aa05dc0650006001406a842312b1019605580f301760e3c14b806528f2263c13d40bb80aa02ea079c0ab026217ac02a8d4b0436363206ac003162902ee4e58aa88157000c14540658006015458c8c6128e2003c02a81f128c1017e007890b0041000e003805f0bda000c00f820b0c26218c45180ab021201946f68a688157000c00f8a6d001e07c400180ab145a2a3c52985cf0d8a02cc51e824923520bf2055c05f000628b40078a7f0cae2a3a02fc2010007000c055805f001e008401381310176587421185eb2c82184c3948863170e2e044518dec8177035402f800f0042009c138841901762de43368305168502ee0df80ba81ab017c098800f0042009cb0e85eb01e502ee09683b92686000432340ad87822e1202fc00f0042009c05681310bd609c420c81bf00aa017c3098b8b172a218443181410d8245244518b7124562df41dc870909ad02b62e78927286a2e2a055c003001e008401381688007585c09880ab0f46000c056822f1a4502b600180ab015a003c21c81310bd60084138964f131255a430986d70e46031443082e3229a0ba45098dd902961f3c67b40ad8156000c21780ba800702ac0108003001e02b4b2e8e5b0e7d02b60558131085e17ac00780210032184cb2088610e464534509814b0f9e33840078021003204c42f582471a5d02ae05681310bd602ac06a80551a4e1a3468a40ab815a10840078021083206fc02a813b027e04b48bc83b9015504fe677887b19f504ee21080bb826217ac09f40b581aa342a056c1310bd6008420c800f00aa017c6998d4d0c261b040a0886110c633948a688a3025a528c91585d51a15017e01080550cdd00661868650801f015400c800f14c202b400780b50bda02ec02f800300aa0c8202fc05500be290ca388a06821317b4079c423027d02ee05a85ed001e02b405d816b049902d605a800f80aa00640848215001e285409d8021015a504c00781092ac20e3c02a874100160854079413b815a04242f680bb04ae0424b0889b4801f02b40af8153052e104c21a80bb02d6003c553813b1529057e056816b021202ec2f68899053629fa0a9d4130581042602a80190402054c02a860b0eee02b40108055184a104421a93b9267a118c692852b044a04220a9c021071e054c1d581fe82a701540af8aa900aa00841c785eb02a6107c17a83571679054e0568055051a309c179956100aa309c05680bb0a56349c13c822502a5057e0af817f0401057e14c80ad017601540af8297027635ea14cc29902fe0154555429980aa057c14b85eb0fa202b405d829905370fec40742998c0e015414684352b0e07bc0698aab08f20e2c010428d80aa3532145c055167509ee02a80191461096651289cb16e109262f7922c8403015455441ff80aa352a056c20100aa057cb3280ad02d207fcb0e89b483ff001c1a98a1f16ca173c3cf81ff155e50d45b14201815a0154493815f2cca184c430914902d2506c5b541ff80aa0c1c09f416980aa2eea0b3c465052d02b62f7815f015a0d4c0b387470ba2101c14b861310c6228c3aa87570e1e05a40a0809682d30d4c02a81411975059e05a8cb702be0a5c35c8861229a284c21785cf1b961eecb20867b0e46001c392854f0aa229840de85cf0bde1ae443087490f1e137c8a68a1302ae1e8c0a58863108a031c06483530f3e059c654897b15e6327ca1a83bb073232fc5e0827b0a4a0a2c198903682cf173c21785ef027d02d602a8cd2815b1f1c8f4820100aa35c2044c34d011101560b380548113209c376816880ab015405d8089015a2ddc04480ad016a01541248352811301541a980b5083e02ec04481ff061600841c7920f1771022602a8089016909261468cf681130d4c124838f04b2585c044425986a60924254838e849317bc01480210d62291205ac055017602d46a48b9300aa1f1c1a9421b8ba20c2c43f861283770d6c55f417fa38e00820b5c0a30041057e1608003004103a60108a4928e2283202ac00701d201540af8407071e17ac24b405580aa059e05a89b680ab03a40b380a300aa057c0748003052e17ac2e883ab05362bc20b3c05502be03a40018297064e101c2f5850680ab057c05a80e900060a5c09d8d3900aa471c58a4055816a057c0748003052e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4418c81d50b8e4272074c6c306161084a538eb10bae356200bcb5d18e61084388801681ab0224064c0a90bc6031c8e38c5d0d860c640ea8bfd0da21a02063c0a90bc6007c36a894f01aa3174181831903aa42d45fe408981524f9c00f854d1a920fec5dc830b0842113440b91a91ada308c08f8089190500d618581bd0be610848a8948f0666389c8008fcf0192031c40a815703f600d408b40e58152036600f80d58a9a02260df8419050e0e2c4628015011102a600180a919e903469f486c30405033e38885d7019d02a60018065286a1b5437d84130152433c06880590ff6030c17d8209213a1174afe90a48153034400f80650a9a02a4001827c81a3007c032800f0006104c48590cf286a1bec36a800300b2542436891752161030e0018c1c8177000c68f40a385fe1b24059833f284901660018c7c808b0c2c061402980062eca00fc01f0176514c64880bb28a6007c014857f014e03445bb8cf9019a234467540298176514c00f802927ce011406c8cf90be20b64a0e883904e622ca022d3e70bc6514c0c7874b257e45ec22188750146058cb0c831505c21434012812b0da2363c48d9211217243949508047008a1a147a190dd2136090c02c40298176514c00f8cf701aa2ddc2f9802881b302ec00f80d5a8a63382068c0bb28a6007c67b40cfa2561d5205dc01f016b017c055c003019d017e0018cf4803f017c06880b50bc6007c2bf80ab0906163c65e40aba7ce15fc051832b257e45ec0b183430256484495080d51979017e00f80b50a3e017c38880ab06561b5405d80d127ce036205dc57f27ce063c95f917b10ea058c18a96190a1a0d0c48d88c1004a04ac90892a1008a02ea06cd3e91142334c8168c9c81a3007c02f80b501a20364055857f0ef20c54b0c86d127b243c436186c118c9036602f80ab003e02d4068857f0a3e0cac36a87110ef20c54b0c90f481a315fc9f3832b031e45ec221887501460c54b0c850d06ea246c012812b242202949508045008e034406a8d391ab2085c63940d58b1e0efc0dc40d18656147c38886d501773d1485d90e704aa437c34280598966016205ac0031996000c702800300be101c3a3801f065654b403294350daa1bec05a80a318fe1b443a98eef114235a49eb40b58006343ca2680a3189d017e668800f016a017c00f883907f6363464181cf1ad9017e00780b5003e4f9c2a687410afe017a05ac01f001e02d417a92bf22f61904062814b27ce348c20f8155102a1fe43ff885f0e4653041a88c82816b15fc6a440ab8146007a032c0030b5500a60669606803f00a400f8065238e2dacb0d8b5c80cb00a4032801f174e1444055850d173102ae5d393e9114e211c2eb87110a4611f45d04029805210842f98065003e101c055812f0b1e471ca2d8f8b014a113440a8819229a1ea40f1823901dd02ae01485f3003e0c2c21084071d9a11346c98cbc80cb000c5d9801f0052000c2f984071d9a332a02fc223001500a602f802900ca007ca1a8cbd27b6040c04bc5111c050196654805f8052017c032801f080e025c2f888ff1741025e0538bba80cb2e4c02fc02900be4ef405282f9085603342f993b680bf033400f805f238e516c18a96190da254c47de86c30d82315202fc029003e0cac4a786d500be5864784405f9a72016e2f1841908a2040c69786c1049d00a60018bb30006332c00187fb005250d43c040298052007a02ac25b22a500a6001842b019a17cc0de87fb080e1d1c195854d037e35146bb8e051d261bec20982f90bae4fa421b88a1114e22b48a687f90ffa53ac0f38d1f02960eec1e7881104d609b41fb8c7d064a00a46b38c1d0206454c19b825b067100a6a1a96a9036a06c405b8106803f33445dc801f07f62672010c0031995007e6688bb923d2352400780a71b19003e0018d86800f000c6a2400587460442001c00f03e2001c002801f0262017c0568003000a00a400f800f1206017c00381310f4608bc6834003800e0014014801f001e240c00181310bd6017c0108b87172a10a40dd4021800a00a400f800f1206017c0108007026201540ad805a80bf003c002802904e2007c481841500aa182c3be8e4d1c9e191a010c003157e001c0028029003e003c48180030c1604c402a87a30efa4364585400780420014014801f001e240c30581310bd601543be8e4d1c9e45e40038b97073a0d6a003c0050052007c00789030c160154003877d1c9a393c8bc80210ba2263c002801f026200a4007890300aa02d2010c0070ba2001400f81310bd6003c01489030006015456084fd1631001e0558005003e00a4007890300aa2ef44c78d4c800b001c0328021000a527461f400780ca0084079800500be02ec00380968177000c02a8005001e2bfc672898f03e22dea02fc05f012e0084068800502b6336a04bc021000a000c2aa8af680bf04c42f580050006003c02a805f15fd0086002800f00ca174c04b80210bda51c46208e5b03e22de2003c00702b6299a04bc065000a025c0ad8ce2812f015467d40658006001457d405f99ca263c1ad8b7b083a548466c402180aa33e4002c0050042017c2f680650ba6184443187c52906025c05d80f301b102ee2f685d30c2221848a48a7928e2489c1c78a54812f17b42e9861110c61f14a4188612292000c02a80970d6e18fc07483af071d) (ReplayFast.packedGroup 6 0x27c30183d3086a485c4b4857f01a627340ba817b097e05a4065417b83ea065a06ec03712d215fc06e802082eb00f401d96a8817315fc3bb857f003900de14b8005006e57eca6c80b902ea104c303898103a2074a05cc037052e001421a841302f6062405c81d903dd05ee14b8005006e57eca6c841302f603d40e881bb03b105ee2bf81cd2d5105d601b8297000a10d42098189263a234c0f74037886a4d3414b800502ea05ec89c8297000a05d40bd809f0afe0b140ea96a9006e4a840de4197a07a3c5c0cb8fd4837b165c0c583b7037907560bd82c5052e00142bf80d3097e06f20e8c4352b0e00440f741cd816e10d405c8211263e179414b8005015606f62cb8169109106ee21a8a75006d00b63bd802c830302c42ee826e82ff0d2c1e3416b89e21722001c003164d027e001809e82d3000c37d41618006369a0afc0031009056e0018c7e82a7000c96b4141800653c209fc003145504ee0018a508263000c6b3412f8006335208fc003170504760018b74822f000c6744111800629aa084c00319bd041e0018aa081ff000c63440f3800628ea075c003179903a60018b4c81cb000c5f740d980062c7a06ac00315f103460018acc819f3c7c0c88fda81330264ae540c99dae375a063c5e322e200e2009c01309ca0582054c74d0e9e098a051c0a3158602cc56440a3815e02c45e4409787b24d72044c06d0959016e0018b3480a343fc3d89114809f1a6c0054039800a0a5c0328589002e00d418c9026806b0c2c0e8402d80061b5437d9082803f000c37d88fa803b000c3fd401b8136271200cc0031aa5005e00b882b000a0a5c20c801b04e210cc00c898b135602dc0be8181002e001414b94350b12162c016401b802e20ac0028297286a006c2c485f70bc60a1c31180a702e21b5428684910d5612ac9f8801d2aa255dc4288c1500ce11747a8801f0a722f5a00ec005052e006c2c4828702e2005ca09850d27e212ac3558b45286a44f405280a7037e10c432883bb05d24ae414e81b7071201ec00e890111b600d200ec6ab0daa007488682b10d3e00d661291e917bd006e00d80278006381200dc003009e009c00b882b000a0a5ca1a874b086e1ce401686d50df6006c13a8419037e23c4470801300a1006e00282970e72180400b8437296e1d2c4158419037e37fc1cf803500a2006c01c4035800605c401a8085036609540818c0b17de2f9c60f85db281d013e0028282805b000c36a86fb0059009e0018017000a0a5ca1a86d50df6013c013812100b600dc8d385af252200b202dc04f000a4fbc14b404f8006005ca1a86d50df6001414b858b005901160b881ab00da11442d788ce805b000c355802d20dd00d625380851279009e1c5841908a2074c417894a803f007c837401d81de236c3d28b49003a301a00fd02f0dea41ea00bc0650bc6001414b85f70b12188c1438779002e17dc2f185890c461de489e80a5050e05c49f8855d0eca16fc17280c5182a0e7c00f830b0f29007e20c85e308a2040c670841903ae34e46a482291a0d005e0b889de800b0014a2980aa800b007c054801708264f6c090812b277a00142f1802729ee07545c886d11b1e2fa401a850d08664fb4355808d05d60eec22e821c806b164c97781ad01d5009e00f80a9002e4f6c090812b232e0c340d681a9069a0fd200bc017000a33846c786d106160c648154017800a02a400f862f01ca33845bb8421027e0f048e3854d168a335c2fc84390bc606fc20c8271050e23541fb80150466036c28e86170ce5001605480170afe50d49ed80a70206009c002804500b600d49748b8504522e9a01ac017286a02a4013857f014e00149ed8103008a016c090812b277a0294027803501a2345c18186c30669016e2038bf1019e3042027c407003e10cc1389197061a0e7c70981110dae2fc46888309111101166928d7b0cf23092002cbb91846348c0028d8c804f005ca1a801f01524f6c081890b0ca20ba40138035012e3044104959f1ab100d604b8c72804f104c9dc801f12164f6c09094350a9a308c641820919064ef420985e3037e35b410686d129f21b140f08993013a147430d85c8802f007c00b802700b601140f88035073a101c2f9804e808b009c02d80171a0e352c91388b31146574c6974035977601145c24027802e009c8e381d707f200d402d8089018e2e145ae83a101462e82063c5f30842013e027887b1a210226064805b806a005c6a48d2317720c2c10f403583e2007a013c0a90bf6005c2f1801f006a031c02d80891a2e2e9c1d0802718e6028c6ac4089a7d222b440e81f10c762e1202dc4070be6016c0278d1680b717cc0de84070e8e1d2c0df85110bae4fa445088ad106a207426e85c901fe0414335804f18a100d600f8d491a460c2c10f81f11771005e05493e7002e00d404487790daa016c06a8bbb174e0c2c21187ab075a2d3a06ac42101aa21ec6ac40d58e22420a02dc0a9002e00d404486d50ef2253c69c805b18ba1b0c3689128806b178c01a408981524f9c5dc8d49002e02a40448d49002e1de4a66408987f6007c21c8271050e08cc6c6842106163bdc22640358b1e1de49f6401781524f9c2f181c7031e022406a80170a3e04bc8e3831903aa1b44203830b297a2d745e783ad0069005e054808901aa1b5406c93e70bc60c2c00b80e9174e)) (q (ReplayFast.packedGroup 6 0xe9402f419d9ea20062050c0a11085035e02280af81ae030a053c5150d6900660538d57015e34a42118019163623246a74019815e34a400c81d7173100660578d29014e355c0f88caf0032318c1fe81cf1a9d006600c80af1a520c2c0638a870bc6029c20c868b0dca02940de96c50f2a230c0ce40af9aaa02bc5cc8037163653546a740af814e355c5a2801923d232bc21980af058e09c41868b1b23a606fc2f1931f1142465c6a7833d2ba6339a057cc63015e50946a740af8032318ca4e8b1b277a02943618303081622a43d487f51a9e1b44144915320f240ac10380ef08ba4a2c60140a78032079c6948775014e0ba4ae2830318c5029e05780a718c502be00c81e503ce34a4a4280c52b0a052c23486d71d421c8c3ba844308224f742318caf073e0e1460182c31a19029e057801903ce34a46aa80a716360794a4280c508d21b5ca1487d9195d02be00c81e71a5235540538b1b0bbe0f440f58c63015e1b0c20441eb83ca00640f38d292b0a1dd4750844308224f742318caf070a109468641e783ca00646aa830b1a9e21dca5394d5083e318c58d862f195d07960f38b1b173200640eb8d290eea07920f3cb990032029c0eb8d2883cb353c5cc80b11aaa3bfc3e487a9126a46dc65741e1821a55fca0341d982a6027a0ebcd4f084221ec6aa41d593ee162427c882083a7124cb578490837b1d04005966b1aad01ce0de805f00b60134061810700fa0c240858072837b011402c412d861a1044ad7933b0cb606f2022c0450223044402d4045905650d400e8411002e0014096943722e20c3c1de8297016e16c43ce817d004611840d8804500ce54ac191925d05c907462c481b281a30344014411d80ba45840a040ff81823dc4059c53d016603fa06ac11d006e03520e6c18f038e042c381412989ca25ac09440739e1601cc7e741c3a63e1e020ded2c712d906ee23f8d1082db05b461141a78c5627aa0c8c05f020e0ec4061413f823a03a41d8813e82db30443888be88007050c36a80031fad036606c8bd1181d036636186c1179102ce05980af01b1046e08d8910828319fc97d413b81223c7a097c10b021e2ca208dc6590096455a08bc10d032104262f0926681a3034401b806481a304440688108822304c4a6a800e8213003c055802d03e251e409d80d50222081409781090236103420f83a9088e205c3e28949022d04ee016810728f207c4007805b000e05044f8411b840a0bd4084402da826046c2c485871b5a00b408d85890155046e08d850d034d046e0d3811b28ea4f9c8b6816d2826180c9018343027613b40dd413b8a6200f409d41bba8260c5ca3a947307ca0f640b681b321420aacb0c91331f0906b66838bfd125632a41128f80834f36b4a098160832f47748ea419187fe364445c4185882a565c7588709047d05ee086868682ef2e846978b210c5a35620bacfe91e2e06447ea407980f2084a0a9cfd31e2606447f3413b877e06da093cc25182e0f045f840f38bf6201a072c5150a36051206ec8cd1e7d036e79f90e3096a43a202ac8fd2981013601080c3061a0164065804d061a0ba4055800f0816037436186d1022e036c02a903c81bb0134104830d01b7056c368900881af0164104805e81a300dc02d404d809a032e22e801c809b0c340ad801d061a02ac942942b08b64f0c174935302f6013486793bf01963fc406840cb9e2e40f4132906c809b50ac71e935327864efc00080eb02760b740d8967d0592013205cc3b11fa23c34039d03b29e5012602480f70092014c35d962f009206fc7d488e6809303cc06d8049059e0c3403984330172037406581c307be0fb40e281c10046061462d926f01ca1c0495a40cb87be0fb4065800918b6035c9738da081bb0f7c1f691e5024e032c00480d71b42037435540cbab32032a093c1c10386566c072850d024d02e603982cf0092070c2de85c3038210cc05c91e52b36157a093c09102a502e60938175059e0fb4937830d00920f7c0bb80b901c905de310894482eb16f42e1920081af152c06b4073859e01240e183ed038210cc03980f307260e540378185024f15ac71a40f388ba3932039c30d059e01240e181c100e6566c07283c3024d03960e080f301d2254c072412780920b3c16a830d00e607040e1959b05d20314234850d024d054e7158d951c42139c7074127837e07040488e2b1b2a383c0ca8a03143628cc9848a4080e701cc1e1809101bb143405cc1531c5501ce1e180b880e31b4c09380090509012603880490d561fac27d8e3100e601243558e390b7a16d416782d508ba38842348623034e16240d781ad1c1e275c6ca8dfb0016094494a407387be10cc23180710c4238d2038c50f00930f7c219804908be0ef402480530d76070c0e2863d07e20f7c0df80dd004601c4039812702ea0ab493a88e682eb0ef40e181c50c7a24f42c980c2824f1b4cab3895b1b62366c1258d9c81bb014c35d80092c5d01260e182b7059e0b54024834c819736649b28da08093070c0e2863d095e063c012850d003a11747158d951c82012471040b99b324efc6d040498cfe225201bc037017215fc065801d082610d430181ef1186074c0bb941307a625a4a3c89cd024e01240b486d50a1e13ec27f89790ad607941f4845d2082054c06140cb8afe00742bf80dd02b61b4417c80372826) (q (ReplayFast.packedGroup 6 0x1354262857d0a6e0a5a06ac0af003e2ed404f807d1e164e4c9a89222815f03ac05784130f7d02ee95f845d009a0adc1748313015601140c8809f090a02ec01480cd02a23eac14b89a3230627da05dc1c7056e057c48280bb01d2047ca9d80d481ff44d46fa406b81fe16240b9806b0226145495696950bc215742788b450ae6071401182b90a86045204bc1d501fd01ae07f858902e606741dc88bf28a60aec8b79647036e00f4a2380c92a961aac255806b1daa214460087e3062e49dc04b96190249067607f858902e606740db94912d26511c2f180c7002e104c87d419d81fe16240b983bb007206cc90289df0d56067427c84fb047a0c6418b827108720b9c1c18779012908f62c490270b121b543bc8209223103fe032823d0ca2011400380fe847b01940228238803300640b64239a6720132045c0690115005ea2980168467019401b8110845f1dd4ab8422d837e103c8a28431063e0fcc95c809b29f106260c5800a825704ac02d406f80d201bc76b8ef88117178404581890b06278a114c4f72cb5082e016952d041645ea112c0c122663de2111c6c11ab1087e27c9116843b13c49c7822c842f187c48b42058c42074a0facf0702d9020e2fb92ed010626320f3cf1f20a607ec82f41e58e82002c783818b840a305a0b2ccf1021a2bf209bc1e5162904b60408f148257042c05a40bb829e02ea050c0910141049687490db03d6438a08dc07d1b2e3c2c6ca829d05420a442508f0682335aa4b4b814481cf01fc78f40a18d56075a024cf951f1a07ac7c840478316001c1748215086646540958047232e024c22f877507ba01240b2821701421ab42f492730cb2046c55c84cd251102868e289a080930ba421991950daa011c22f83dd232e04ac10a8165043e41048058253009227040518f7a809341040b2900b04a60ba40da81b928fa04647eb81f51ef5011e09582e9000e10cc8ca82150072039c208882304e204b410b85f71316011c36a80490366020c29c816d20cd012620882710866262c0d094c50af61baca168dcd0092079a023c0e7082209c41748007086646544118217131600e40958215008e068411180a0808f09c40d9932d28fa4b3402382aa81cf00e417480070866465410a81250366039c2f080f3043a370409b9573042e268427d84f90ae20d7210ec5e101e6455c10b40e7807204ac1748433232a1b5410e8f1b01ce03047bd4125807204ac1748433232a068411180a10daa3c6c4ec80e706da3dea050c1a100720ba40038433232a08542f08125026603cc10b85f703d21ab46e692731c8a02844ec422380720ba40038433042a1c2410e85e101e6085c2fb81e90cb24ffc356938d09f63be210bc2970e82085a10ec2e9232a087a095c2e9000e10cc8ca943527b64ef40958dff002e1b5401c821d043f0c240b6421da4ca2762003c21f0616001a10ac215043a087e02280ea843b0854174821d0c42024a10ec589042a0ba41dd821d08d23a849f285fb0d1e539cadf83df0c3a13cc054421d87760a5c4eb821780160c241024005800a0a5a0ebc1d7042d011e023924e84373eb40ff8fb0842f3c3c78a81eb1e210856184830b17f90846827905b03d641ba0b0c4c702c1083617496192a964284aba420b8bfa110c401850d09fe0a3c35140a18bc214549ff80a10b910406185810083170c240c542098616253a103c1d300960b7a102cbf10e5230920fcc3d51b19075e0eb904b03f6415a0ebc1ff0402411a0d4cf7303fe3dda0d1c0410926380431381d682c322941cc41598bc600149fd829682af136c0e9414d88ba0c5a071c411277100e601c850d00bf00940d4803927b606bc3558ab900324182012c1610072068c10280252626017caa54025840a4e4c01281af20c2035e0a68b4e812b252c9fd406187fe0c2c4cd4025840a038c0128061008200e40d181af035217e470084930bc206b43158623052e552c02792f50b6d01860208e42804b08140d7806103a637940124061840a1aaa012c0e3040a068c0d781d3052e418427d806d011a00941cd800b114a3f9c7d7901501ae3dd40ab8159012a07e43f4806083a7081c83040e3840a05840d7906b019208140d786ab20c206a401c8205035e074c10381af1eea1de471a80390bee068c4ef861f09e213ec27c856d1f5e0c5c071902683a701040e94207a0aa07ac82442058a1a00e20d6c5e105510586063803882030c2417c8bd480bf06bc0d1803927ce17f40f7843f29a200ec18b81ad035e068c01c85fd03de10fc01d803f07ca0f6495f82ab1f161de4876403980b20ee41dd80390346030c003805f00b6040495f80290842099c40b87c5129204c2080c0590776058206bc8a52c52040202cc2050186011402c83bd008a4d4c06b80cb2001035e1de80d6840b02ac1df4203a1a63ff41b4912c80331a7c00c4201896e0062040c081003107fe25a801883f712cc00c41eb89620062091c1232aa1050626781ea80bb01740a040a9815214ca06ec8930e39036e00c80dd23ea036a0fac2810d51013e0278fe683d7027c2c791f483cf09c4208843307ed01fe03f801883170be45ef40fd8372062c04f40f981f203f40ecc1b303b107960868d3883af01b427881090959018e00c806320a503ae181830901d5016617d8058800705a400141cf80fa030a0dec0bb020e) (ReplayFast.packedGroup 6 0x53e7af9111040243fa0a6d0731e3e08048294145a0be05140f581ff1ea905167b181fb2205014e02983e7232a01c406c40fd834a024206ad0e91e7e07fc87140a79eba443c0ff910680631b4405386ab01aa00dc018815709f60a947898f7501c23eba053c0a7006e1aac06a8031003e1b440ab84fb0ef23a7c08040a7828a00dc35580d50062007c3688411268a011a00fc01f21d100c60a6814501aa00dc3d880a70da24f240ec80fd0cca00c422c8415278a1de41df8385071900c692a8009260e00c490c8ef8814f4f2407e8b4526660a4c1518e3524aa00249e481d901fa053c053811a829f0ddc1be414d81aa00dc0f8814f279203f40a6814501aa053c01b93c901fa4c1c33291dd004e4594368893908b210541df414f8d5600dc0ab891b09f622c43bc4145813e035401b811980fe3c4a06ac02f168a051406a85c30232269411441198d560dbc08840d5828a00dc1b786ab03a6024402f802709e201ac08c81c107da0f9ca2080d4828b024402f836f0d5600dc0da944700da074a0a0d061027f3c4c0ff905482732bc4668817b197903560348245011902160e282b480d701ac09c807300da021435581d280d700e4039903900e600e409f803d036a021c035803f031e050497685750d5640147e99061065a096c90d87df1016405406a800a8283021c3558039010e01cc103413f8036023209cc0ab00e604e44f0935a827301cc0208039027213349024139899a5512098c94f0406341a095cd111a5e2c846ac8d6d0b3633aa053c0ab014d04a61ff963c8243145407940a780ca029a08fcb291ab216346bc40d586c60ed2065c0d5019602ec1df8695008a55ca08dc245031a124407c80fa800308bc0004119842e000208ac20b0001022e045800082270744000408381060002088c205000104260ac8000812b025400041078346000207dc1ad000103ce996800081e303cc00040ed82820002075cac7000103a6084800081cb4fec00040c7818e000206ec8bd0001036e3ec800081af23ac00040d583d20002068cea10001032e32c80008187208c00040bfa8a2000205dd3d5000102de9f68000816b4ad400040b3a5020002057c469000102ae2fb800081431864000409d8b06000204dc58f000101ce2c4800080df17e400040658bc2000202dc593000101662fd8000809b17f400040458eea0002021c623000100de3108000805f187c00040298c3a0002013c61b000100862f18000803f436c1008f3e803b36343948d228037143400040178862451c9a2400f9e2641540fd9048800f227400493228003019405a832b0002001c0888017003650d4013865102d21b5421b8f4500b237fa000c10700020192001c07f01dd00060008233005100060c7800103ba000c14b8151015602d4095805b003a007c0268db90bbe003a00fcfe301ba3f3a00ec0ab06060be403940018156000c0008037031e057c0c381bd07863f92000c02f0001000e06880270006007405a805b2b86008417c80cd030204c200ec54d003a007c2f28e93004e059c09481390385007e01395c300ca02ac017802105f2007a001c0ab031e009c0328437000600bc1e18dfe800702ac05a8027003a063c0ee81bd00ca000c28a812b00b610dc3008e930a1e03c4252858513864a6c2bb871d039a1d9407d8dfb1ed607f422c80cb07ee02cc6af806f243100be174801b005e4ef49ed80a50206005c04f8043052e01140a8873703310116022802f002e006c01b80910d56035c7ac86211ec5010e022802f002e006c01b80af01221aac04d8091013e4f6c9de80430bc6006c0df8d971e0a053c04e80b7017616fc2789543106e028205dc5f7130a0424011939f0956028204ec0910036365c9ed93bd00861b4405f8f17013a03940dd40af808a00bc9ed9239002e006c2098f130b0615a448380a08137035c78a40458a1a00ba00bc02f27b64ef40218413037e005c0ac9453286a001409091ff0a1a17dc22e84570b12085c035939f1316026c0be8023036e01b49c98204805f007401780bb004d00be11c80450156013406582e90036104c01b814b02f23c3409f80cd08564ecc076401b803600bc00281cf013d00be017801b015e162c061801b00fa041a057c01b0102030a017c02f00fa006c061402f805e01ec057809e80034514000402f882600dc074809f00fe00bc06a80db29ee16bc751929b09362b9a06ac02f003603a404f807f003a12942ff807b01d6036c01b849b01a903ae00d85790156170206ac09f082600dc0df80fd08a2054c22a85b30ca655b2017c01b01d2027c00e85ff00f600dc0df80cb08ae03f406a80f52536060c71b80ab028a04640178b9101f64ae2074c01b000e01140ad86d1047240aa06dc07b07e9006e03d93db01d2027c0ac8621015e036c22a81a1000a178c0ac861b0c424f6c0909453002e4ef420981bf29f22d1400d40db81d2027c03d80050bc6056431080af008e186c9de93db0086005c8ff943528a6104c0df81b702fa026c2868b45042e13dc4c5845701b503a6286807e81cb17dc9de93db0086178c0df85c9045a039206ad039032a3f9a057c00507764b62000c0c30826000411c801d004e011404f845d0176064403e81791e19000618484310ca2035400080af082606fc6ff801f176a5a5c04f9567052a046c1bc809126aa)))) (q (q (ReplayFast.packedGroup 6 0x17c00486ab0026075c00e812f0441007635581e4802f1b540b689d88027004402d8de880131aac5e08237046a189c004849503ad001601d80050022004c01b93dc8027004401b80c122663dfa008c01b0d56004c00884fb00ce4d6c0e940138026004401d800501920a5c00e801f03a60e6c0368261114a02244d288b1002e004401c803b011a511c0da824508624c3c1ca82e707b60acc189401f802200ec0208e010926189c0d380890b6e03ec0cf804e8027004401d8005002e032414b801d09f2007c35581d30082124c935830d0025007e00884f9002e00749c9801f08b602dc0328022803f005c01386d10d1e004498a803b007200cc21982cb0e82069c39e938711aa007c71e4033807614ea013c03b061a14ea00ec017007600440028039015e03c405f8001262a13e49c9806508220074011ce0103a5007606086d1099a0c4c9a982b7003a007e46d80d8803b09040518f9d1f263e3c1138f82802f005c01d80110072024c14b8045000a577406080990822465c45893450e82011c3338537236a0d846918d1129aa2c2200bc0170076004401c8093000a007c043803f007a1aac01882af036a44cc01d80110072024c14b801d009210c49a283db2881007e01d80110072024c14b801b00624d7c00f801d268a0f6c7b882772682023200fc03b000a44ca00ec6d1008a00ec3a080471f123e1c019801c802f0044020803b0072024c14b80451b5200145a284cd0926041c0d380c9099a477447282af002744cc0b2806926b50046009801100de005c1dd9345228a19440dc81b71b520f8402580f502de008c02b8146802f005c00d801102ce00ec452801e802f059c00880170036007e02380d4802f004c008801703662d1400d808302d6481200bc01709f622c200bc017034201dc009803b0036046a00bc013007606e40db804b01ea01dc238818c802700440b3803b02ae007c013802f003613c427d8e35114a004c48b88b1036e03e44388077002e063200fc01b0022024c009c16700220eec023801e8023006c037803b02ce0044009804308ba06e40db965b0c4e0b340a840138076059c03288f902a1004601d829702ce055c0088065005e1ec424792050922001c0dc81b300120eec08d94e71caa029c00e86c1006900460b3815723ba2d14037803b000a03c4021845d037206dc16692050096069c00980a700220ae405e8f4902de01d4490818a810703dc029403b82ce01ac01d83bb008e020c0399026810700ec1de8085259a0eec039845d01ca02ec2d7808303ea00ec1de845d01761b540399066810b00ec1dd83bd00e6063c0ab92ed010a044c06593eb012a407478d904f032641ba04ac03b00e6055c1dd83bd010a032c0b68085022600ec1dd807302ae4bb41de85391e0e117422993c301d60254a168212810b01cc830807302ae00ec1de81a102421b541dd92ed010a25bc80e8f1b04a23042042c07300760ef40d081210036006201dc073037200ec00d920502a100ee03981b702e22d1405580650a2a021418040359a221ca46b7400d8036026c0be800d004a1aac0a88065013604d40be800d004a0ee40d9803501f6170c3558b450926189c1148140806b584c03280b70d5600c43bc8027168a002401d85452cb203cc1a39497063200d4b17817501a900ee2df85c30a2a09140f8891b062e03540ab80350a5a538a006c065013602dc018817d0ef204d48b381b5030200340208543007e086401d86ab013a145c8bb894d054e0c6401a9503024a112c48d86668303026c8b38135036a01a403280b7006205f43bc8027168a03ec28a85170a32008c0c085470e2e0a9c0ed844b1226199a0c0c5c30b7e14b40cb417d8136019405b8031026a0ef48b381b500d202341de840f026a003401f803b013a45dc9a186671332553a0b3c01b0d5505967cc88f31f210476811902903d64092005c00b042a0472097c4f1001a0024b1184ad122e189c318962f01ee1b3a08ec4751fc500ae23384f50055027628a809d00ca02ac2a189e1011903a601b8f1e80bb04bc0b24007800e3c5c355905903fe41b2015c029014217240b384bd0c56123a003c0070d563c5c100906c800f00ac0038ee91d7e197c2a44007823a00ac71e84f109f605f400380e9273e47d47ce80e11f91001e71e817923ba13ec27c88a511f2001c115816b00b905f601586ab220101768568fc9223a432c88f8fe100ba458c107411d805638f47a98f611b6a197c247849300ca0024b52889c805700ac08e8f5282f3522c0bac06f09e214b208ec11d1eb505ce278887101d248140ec416b80de13c4297411d823a15a441b817502d1047634e88a51e7236d471e91dd106e23e4795822b1e06019429a852900de140c7b385c91dfa083c28087db023a3d92015ce3d209a418c01588f900ca14a403784f1122d00ae0158569106e05d2015c69d02d205ac452829f218e13ec27c8fc5013e4774889800521524d1c3f291db005607dc070827f01823e5a0b5c1691db638f4055817300ca14540b54173a73e3e5c27d80e11f8905a604f809b00e623e20afc02901424a742788917013e026c2b1415b89a238020acc15f02b2056a0b3c065014214a448b415f82b244820add1270dea43c20acc1590de21bdc8794159a2461bcc87741538156019428a891682a33c4c83082012091) (ReplayFast.packedGroup 6 0xa40048b390d8200340378005013e01fc021800701fa3c7a006c031006e418a004c0290012003c006800f001200b44a487c5102e37e4a6a8bb8801f003c04f802900122c845d08d2f1bf2205440b914d0f8a597ca8c82971ab2035c6b6400f80de00a400480110086004c5908ba11a5e003c6fc84210296205440b914d0f8a078c50994a103be16746b78297018a033487e8097196e44cc8af82710dda3a7c09182e68027006c0048013005a02c44a487c90f8a1ea440b830b01de04a40408b4e802700a4004800d962a2af418584210055002601481f10202004c00d80092ac200340118025162a2c2457d81550462205a012d56103e20404012802da9aa3522012c783173d008e01682972ac2004468883c11ade246c221811506ea05040118206801301bc009801b03e20704014809f00fe00245908d2f196e0ffc45c8815103245243d48df7018a07b48bd9159004a35ba004c01b013e00a40f8810100122c54578841f0055009621d955b0dba022c14b8f1909e6054a004c07f02020022009c1f1020200a4019801b004a00b404f807f006a004c0308136806b35646978cb70bb2045a012c025006a027c03f80911e2500d6037802500861de40378b45038245ec95f84f509fe058c02a403380522c8458a81f115e2107c080802b90ee2ce2014c01b005600a4048402b8052027c03f8f130052027c03f80e8805300140634027804e2ce4014832b004e017436a800502863f5c0ae8015065605b2014c0271af1005603e8014804f009c01482230bbe468c3e688ad080e1d5a014cb29004f1c44087832b0daa001406f40258022166200bcb39021a35e2004c0b101fe33442dd8d48800f001c004818f012100260038009013d001e0038011004a001c008809f002e1aac8394017800e005c01480a100222d1434e8027028a36ec10e402784020372012c837013e005e0678fee800f1aac0a780071ebe4444012911b222207fc8848ee508f62d140bc91dd00de13e427d91192156445c7e386490dfe0974013801725561bc402840278cea43243509347057e1f9c448885b0db21caa012cf5f03fe44247728b4509f61a540b98fc7013e009425640078d56053c7ef804b029e3d7c88881ff221237c400386f1043d00960848ed701c23e6a011c0390121007e5908ceb000a027c0858c0d000a027c03e80b900330c2403e80191e16063c00e401980fa063c00c83c5062e0c641e3801f04e2365404791790ef236f200fc319062e063c04883c7082a09c41e2839f003e421c01187790e96023c88292df056605fc1a4909102ed008e7278e4d0335007e18f81bf020a22d48bc401988ba063c00c801d8036024200cc07d1e3d004601b805b003a00440c780190022016c0f3401d801e016c039818f114a223c0af4011834a004200bc01b1149003e00480170366006c00792050d560542007c01b168a002400781b2802f00240c7805b002e00dc00ccf1f01da05a483981ff20bd005e02d80370d5600240a6400f80ca04cc05b8031000e005c007813f2646418200bc01b00de13c427c86ab02a2419429786f11c71002600d8008802b0c24009c0b1226a0722004c01300d60044004803100da4a8c44e849e80271aac00480110222260c24891dd0926401400890610cd2419c006803920720cbc12d8be8802300dc004400b806e409a004c00923f2006c9c9800b20d6026c009400b80d600248db88a5011201b41cd92a309f6464c130906b0c4e18cc035809b035606bc002829702121c641ac8017025604c40fc823b10f5002600480650052002c27c93930036008a005c011001200a40028025036a006ca23836700da357a004c06b0012016402180b32726026c00a876b08ee131ca73800a802b026c27c801382b6018a004c0b700d6026c02d86ab0012131c0d3800ba462016c031400980b61aac0d5809b000a0c5c012806b0016058412f839925fa5acc319862726861c7c91880088017016c3558005062e009403594d1024e2454b14800b052d00460028317004a01ac0269561257e07bc95994d107b20f9400880b30d560834850874106c224545f84011a566019cab092bf000a00940358297005206d4a2384c50e82013a004c09b000a0844104811c800b0024009809305d20014008803b0052028400a807b034a57ec00c80e30625006600c80af01a20004371868f09e6539c1ef80a8803304f400b8db70be617d46c14017975a02b45dd4015802e0024008805b007600540eb88a51ca6004c04980052b220c4c07185670311005e008805b0d550056008818f01da004402d8015038257ec01588b0802b004404d805b0012004c00a939f031e00641ef88370362057c01580168033004404d805b0012004c00a939f000a00ec0c7846327720f9c41b81b11756057c00bcf1f0352038410d40158022026c0ad4013806e0042004c3bd0022026c36a800908ba016c02f80130032420a009c6d50d56004c096816c80271aac89240098022026c02d80050776017c004803b0052028400989d72b7e02d4a7380af018618cc27980530151004e0688011006e016c355805f000a026c009926b002a075c3d88158802b004c313862b007600440508029168a026c02d8005077a0eec02f800909f612b400b84f1002a01c466740138076004405080290136016c00283bd0776)) (q (ReplayFast.packedGroup 4 0x15046b782c7174100060018007000a027c0328021000200245908d5902f635b2004c001000e000c0108065000a027c09c800901622b3c03e802f003a3c7a004c06f05f20084032811f000a027c2e5889f03e6002445880c52baa1e9c3d687c5111621bc37c800d1675002e36882248003000c0108001018244cc0178f7e8003000c003800b004201942088005013e00445908d591ada303492280190f8600048a68d6f002653b45d04013800a027c03e8d6d081a57ec0a581e080231b0459c800f802e0054611400b899632da003c0071a5e000c010800705b60c2c03285cb1ab22c846b695d1293a33ac635800b089a565c40b87c521fa072ca0380a50206148404f818500224e6c824400b8842107c0078ba0800f000c01080070016108420f800903e22bc4a6a8cd080170c2c0108b9f134d00260108bb929aa2af2003c003004200b458a400380360024002809f00fe04ec03780070012000c05280292266004c65b82f9000a01146b791e9174207044588435242e034c005845d003e3034355809100f24a22009d3dd0062276a001c009000a027c0148007164235b46fa87c90f52006c00183091819003e0f88cb6800f006c0148009000a001c058809f001e00dc08c891f1ee9003e04f8f7f0036247c073400d8dae01140a440078036) (q (ReplayFast.packedGroup 1 0x36c0f88009001a2ce457d86c100162b3c1c0830d00fa0c2476b8e851e1500360018021000e000406d81f100120014032809f29aa003a004cb211ada) (ReplayFast.packedGroup 0 0xc0108065000e001404f80270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31825 : (runProg 6 (evenMask 217) (s31825,get4 s31825 0) p31825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h60 h64 h72 h80 h84 h102 h103 h104 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R (R Z7399 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4904,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1504 29),(R Z5375 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),Z6192,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3823,(R (R Z7486 u16 16) u80 80),(R u8 Z160 8)⟩,⟨Z1107,(R Z5010 u126 126),Z1107,Z1107⟩,⟨Z1730,Z5502,Z1730,Z1730⟩,⟨(R u49 Z2589 49),(R Z6446 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z455,Z4172,Z7754,Z455⟩,⟨(R u56 Z1216 56),Z5127,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 Z2015 103),Z5656,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2921 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z558,Z4422,Z558,Z558⟩,⟨Z1394,(R Z5249 u102 102),Z1394,Z1394⟩,⟨Z2241,(R (R (R Z5860 u60 60) u124 124) u126 126),Z2241,Z2241⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z6964 u44 44),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R Z933 u84 84),Z4924,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1556 29),(R Z5411 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u104 Z2478 104),(R (R Z6298 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,Z7516,(R u65 Z233 65)⟩,⟨Z1135,(R (R Z5048 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1789,Z5531,Z1789,Z1789⟩,⟨(R Z2652 u60 60),(R Z6492 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z486,(R Z4218 u102 102),(R Z7836 u64 64),Z486⟩,⟨(R u93 Z1286 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5701,Z2156,Z2156⟩,⟨(R (R Z2998 u124 124) u126 126),Z6793,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z594,(R (R Z4502 u60 60) u124 124),Z594,Z594⟩,⟨Z1414,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z5986,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3359,(R (R Z7038 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R (R Z7441 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z991,(R Z4951 u84 84),Z991,Z991⟩,⟨(R u93 Z1594 93),(R Z5441 u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4051,Z7582,(R (R Z297 u72 72) u102 102)⟩,⟨Z1169,Z5072,Z1169,Z1169⟩,⟨(R u104 Z1849 104),Z5571,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u56 Z2748 56),Z6554,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z507,(R Z4272 u84 84),Z507,Z507⟩,⟨Z1341,(R Z5194 u84 84),Z1341,Z1341⟩,⟨Z2183,(R (R Z5740 u60 60) u124 124),Z2183,Z2183⟩,⟨(R Z3048 u124 124),Z6823,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4596 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),(R Z5314 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),Z6034,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,(R Z7121 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u1 Z102 1)⟩,⟨Z1007,(R (R Z4976 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1654,Z5463,Z1654,Z1654⟩,⟨(R u113 Z2552 113),Z6388,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4119,(R Z7651 u64 64),(R u8 Z354 8)⟩,⟨Z1197,(R Z5100 u126 126),Z1197,Z1197⟩,⟨(R Z1894 u39 39),(R (R Z5605 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2805,(R Z6644 u44 44),Z2805,Z2805⟩⟩,⟨⟨Z536,Z4350,Z536,Z536⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨Z2218,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2218,Z2218⟩,⟨(R Z3234 u64 64),Z6869,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4682 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5338 u84 84) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,Z7278,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R (R Z7406 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z894,Z4908,Z894,Z894⟩,⟨(R u29 Z1508 29),(R (R Z5384 u84 84) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z6212,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3830,Z7490,(R (R Z188 u72 72) u84 84)⟩,⟨Z1118,(R Z5022 u102 102),Z1118,Z1118⟩,⟨Z1753,Z5510,Z1753,Z1753⟩,⟨(R u113 Z2603 113),Z6456,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,(R Z4183 u126 126),(R (R Z7781 u44 44) u64 64),Z465⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R Z5135 u60 60) u124 124),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u103 Z2022 103),(R Z5661 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2946,(R (R Z6780 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z562,Z4447,Z562,Z562⟩,⟨Z1401,Z5257,Z1401,Z1401⟩,⟨Z2275,(R (R Z5867 u60 60) u124 124),Z2275,Z2275⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R (R Z7428 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z945,Z4931,Z945,Z945⟩,⟨(R u29 Z1566 29),Z5420,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),(R (R Z6304 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3877,(R Z7547 u44 44),(R u8 Z251 8)⟩,⟨Z1140,(R (R Z5055 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u103 Z1808 103),(R (R Z5539 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6510,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z492,(R (R Z4242 u60 60) u124 124),(R Z7847 u64 64),Z492⟩,⟨Z1304,(R (R Z5175 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2164,(R (R Z5714 u60 60) u124 124),Z2164,Z2164⟩,⟨Z3018,Z6800,Z3018,Z3018⟩⟩,⟨⟨Z605,Z4511,Z605,Z605⟩,⟨Z1419,(R Z5296 u126 126),Z1419,Z1419⟩,⟨(R u45 Z2306 45),Z5994,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,(R (R Z7070 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u65 Z69 65)⟩,⟨Z995,Z4955,Z995,Z995⟩,⟨(R Z1628 u64 64),(R Z5445 u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z305 8),Z4074,(R (R Z7617 u44 44) u64 64),(R u8 Z305 8)⟩,⟨Z1175,(R (R Z5079 u84 84) u102 102),Z1175,Z1175⟩,⟨(R u104 Z1855 104),Z5576,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2754,(R Z6568 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z511,(R Z4296 u84 84),Z511,Z511⟩,⟨Z1347,(R Z5198 u84 84),Z1347,Z1347⟩,⟨Z2187,(R (R (R Z5750 u60 60) u124 124) u126 126),Z2187,Z2187⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6832 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5318 u84 84) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z6050,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,Z7158,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z116 65)⟩,⟨Z1014,(R Z4982 u102 102),Z1014,Z1014⟩,⟨(R Z1658 u80 80),(R Z5476 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2556 113),Z6406,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4132,(R Z7667 u44 44),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1201,(R Z5106 u102 102),Z1201,Z1201⟩,⟨Z1943,(R Z5620 u102 102),Z1943,Z1943⟩,⟨Z2831,Z6656,Z2831,Z2831⟩⟩,⟨⟨Z543,(R (R Z4360 u60 60) u124 124),Z543,Z543⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨Z2224,(R (R Z5809 u102 102) u126 126),Z2224,Z2224⟩,⟨Z3244,(R (R Z6886 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨Z767,(R (R Z4699 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1492 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6132,Z2382,Z2382⟩,⟨Z3505,(R (R Z7302 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R (R Z7411 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z908,Z4915,Z908,Z908⟩,⟨(R u93 Z1528 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6244,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3852,Z7498,(R (R Z192 u72 72) u84 84)⟩,⟨Z1124,(R (R Z5027 u102 102) u126 126),Z1124,Z1124⟩,⟨(R Z1760 u102 102),(R (R Z5518 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2613 113),(R Z6468 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z476,(R Z4190 u84 84),(R (R Z7822 u44 44) u64 64),Z476⟩,⟨(R (R Z1249 u84 84) u120 120),Z5142,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u45 Z2084 45),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,(R (R Z6784 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z567,Z4467,Z567,Z567⟩,⟨Z1406,Z5263,Z1406,Z1406⟩,⟨Z2283,Z5964,Z2283,Z2283⟩,⟨Z3333,(R Z7002 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R (R Z7432 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z962,Z4936,Z962,Z962⟩,⟨(R u93 Z1580 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3881,Z7558,(R u8 Z262 8)⟩,⟨Z1145,Z5060,Z1145,Z1145⟩,⟨Z1821,(R Z5552 u102 102),Z1821,Z1821⟩,⟨(R u49 Z2688 49),Z6524,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z499,(R Z4247 u126 126),Z499,Z499⟩,⟨Z1323,(R Z5181 u126 126),Z1323,Z1323⟩,⟨Z2173,(R (R Z5723 u102 102) u126 126),Z2173,Z2173⟩,⟨Z3037,Z6806,Z3037,Z3037⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4544 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1427,Z5302,Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6006,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,(R (R Z7076 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R (R Z7451 u16 16) u80 80),Z88⟩,⟨Z999,Z4961,Z999,Z999⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5451 u60 60) u124 124),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,Z4094,(R Z7629 u64 64),Z340⟩,⟨Z1181,(R (R Z5086 u84 84) u126 126),Z1181,Z1181⟩,⟨Z1859,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1859,Z1859⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6586,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z519,(R Z4310 u84 84),Z519,Z519⟩,⟨Z1353,(R (R Z5206 u84 84) u126 126),Z1353,Z1353⟩,⟨Z2209,(R (R Z5776 u60 60) u124 124),Z2209,Z2209⟩,⟨(R Z3179 u64 64),(R Z6841 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z714,(R Z4618 u102 102),Z714,Z714⟩,⟨(R u29 Z1474 29),(R (R Z5325 u84 84) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R Z6074 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3462,(R (R Z7191 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R (R Z7477 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z4991,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z6416,Z2575,Z2575⟩⟩,⟨⟨Z406,Z4151,(R Z7681 u64 64),Z406⟩,⟨Z1206,(R (R Z5112 u60 60) u124 124),Z1206,Z1206⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5636 u126 126),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u56 Z2841 56),Z6680,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z547,Z4374,Z547,Z547⟩,⟨Z1385,Z5236,Z1385,Z1385⟩,⟨Z2231,(R (R Z5816 u102 102) u126 126),Z2231,Z2231⟩,⟨Z3261,(R (R Z6934 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4724 u60 60) u124 124) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6146,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3528,Z7320,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R (R Z7418 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z929,Z4920,Z929,Z929⟩,⟨(R u93 Z1534 93),(R (R Z5406 u84 84) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u104 Z2466 104),(R Z6268 u44 44),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3857,Z7506,(R u65 Z221 65)⟩,⟨Z1131,Z5042,Z1131,Z1131⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6476,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z482,Z4203,(R (R Z7831 u44 44) u64 64),Z482⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5147,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2116 109),Z5693,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6789 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4493,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1410,(R (R Z5274 u60 60) u124 124),Z1410,Z1410⟩,⟨(R Z2292 u124 124),Z5974,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3351,(R Z7020 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R (R (R Z7437 u16 16) u44 44) u80 80),(R u1 Z45 1)⟩,⟨(R Z985 u84 84),(R (R Z4943 u84 84) u102 102),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5434 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z3885,Z7573,Z290⟩,⟨Z1154,Z5067,Z1154,Z1154⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5557 u102 102) u126 126),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2731,Z6536,Z2731,Z2731⟩⟩,⟨⟨Z503,(R Z4254 u84 84),Z503,Z503⟩,⟨Z1332,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1332,Z1332⟩,⟨Z2179,(R (R Z5735 u60 60) u124 124),Z2179,Z2179⟩,⟨Z3044,Z6813,Z3044,Z3044⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4579 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1442,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1442,Z1442⟩,⟨(R u109 Z2319 109),Z6024,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R (R Z7456 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1003,Z4967,Z1003,Z1003⟩,⟨Z1645,Z5458,Z1645,Z1645⟩,⟨(R u49 Z2532 49),Z6378,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4111 u60 60) u124 124),(R Z7642 u64 64),(R u103 Z344 103)⟩,⟨Z1190,Z5091,Z1190,Z1190⟩,⟨Z1864,Z5597,Z1864,Z1864⟩,⟨(R u56 Z2789 56),(R Z6632 u44 44),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z530,Z4326,Z530,Z530⟩,⟨Z1357,(R Z5213 u102 102),Z1357,Z1357⟩,⟨(R Z2213 u44 44),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3183,(R Z6863 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4663 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5331 u84 84) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6086,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3467,(R (R Z7200 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R Z5000 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5497 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4162,(R Z7722 u64 64),(R u65 Z441 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5122,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5651 u60 60) u124 124),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z6716 u16 16) u80 80),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z554,(R (R Z4412 u60 60) u124 124),Z554,Z554⟩,⟨Z1390,(R Z5245 u126 126),Z1390,Z1390⟩,⟨Z2237,(R (R (R Z5850 u60 60) u124 124) u126 126),Z2237,Z2237⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z6941 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4728 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,(R Z5366 u84 84),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3536,(R Z7342 u64 64),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R (R Z7400 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4905 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z6196,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z165,Z3826,(R (R (R Z7487 u16 16) u64 64) u80 80),Z165⟩,⟨Z1108,Z5011,Z1108,Z1108⟩,⟨Z1735,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R Z6448 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z459,(R (R Z4178 u60 60) u124 124),(R Z7758 u64 64),Z459⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5129 u102 102),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u103 Z2016 103),Z5657,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),Z6759,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,Z4426,Z559,Z559⟩,⟨Z1395,Z5253,Z1395,Z1395⟩,⟨Z2269,(R (R Z5861 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3317,Z6966,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z7424 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z936,Z4925,Z936,Z936⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5415 u60 60) u84 84) u124 124) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2484 u80 80),(R (R Z6300 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z244,Z3874,Z7517,Z244⟩,⟨Z1136,(R Z5049 u126 126),Z1136,Z1136⟩,⟨(R Z1791 u39 39),(R Z5533 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6496,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z488,(R Z4219 u102 102),(R Z7839 u64 64),Z488⟩,⟨(R u93 Z1287 93),(R (R Z5163 u102 102) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u44 44),(R (R (R Z5705 u60 60) u124 124) u126 126),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2999,Z6794,Z2999,Z2999⟩⟩,⟨⟨Z599,(R (R Z4503 u60 60) u124 124),Z599,Z599⟩,⟨Z1415,(R (R Z5283 u102 102) u126 126),Z1415,Z1415⟩,⟨(R u45 Z2303 45),Z5988,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3388,(R (R Z7053 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,(R (R Z7442 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z992,Z4952,Z992,Z992⟩,⟨(R u93 Z1595 93),Z5442,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4055,Z7583,(R (R Z299 u72 72) u102 102)⟩,⟨Z1171,(R Z5073 u84 84),Z1171,Z1171⟩,⟨(R u104 Z1850 104),Z5572,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u56 Z2749 56),Z6556,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z508,(R Z4276 u84 84),Z508,Z508⟩,⟨Z1344,(R Z5195 u84 84),Z1344,Z1344⟩,⟨Z2184,Z5742,Z2184,Z2184⟩,⟨(R Z3049 u124 124),Z6824,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4600 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5315 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z6036,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R Z7127 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u1 Z103 1)⟩,⟨Z1008,(R Z4977 u126 126),Z1008,Z1008⟩,⟨(R Z1655 u80 80),(R (R Z5470 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),(R Z6398 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4124,(R Z7653 u44 44),(R u8 Z356 8)⟩,⟨Z1198,Z5101,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5606 u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2827 103),(R Z6648 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z539,(R (R Z4357 u60 60) u124 124),Z539,Z539⟩,⟨Z1369,Z5224,Z1369,Z1369⟩,⟨Z2219,(R (R Z5805 u102 102) u126 126),Z2219,Z2219⟩,⟨(R Z3235 u64 64),(R Z6873 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4683 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5339 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6114,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,(R (R Z7295 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R (R Z7408 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z904,Z4909,Z904,Z904⟩,⟨(R u29 Z1509 29),(R (R Z5385 u84 84) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6216,Z2435,Z2435⟩⟩,⟨⟨(R Z189 u72 72),Z3832,(R Z7494 u44 44),(R Z189 u72 72)⟩,⟨Z1119,(R Z5023 u102 102),Z1119,Z1119⟩,⟨Z1754,(R Z5512 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z6458,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,(R Z4184 u126 126),(R Z7818 u44 44),Z471⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5136 u126 126),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u103 Z2029 103),Z5662,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2952,(R (R Z6781 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z563,(R (R Z4458 u60 60) u124 124),Z563,Z563⟩,⟨Z1402,(R Z5259 u102 102),Z1402,Z1402⟩,⟨Z2277,(R Z5868 u126 126),Z2277,Z2277⟩,⟨Z3326,(R Z6985 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R (R Z7429 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z958,Z4932,Z958,Z958⟩,⟨(R u29 Z1567 29),(R Z5422 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3878,(R (R Z7551 u44 44) u64 64),(R u8 Z258 8)⟩,⟨Z1142,(R Z5056 u126 126),Z1142,Z1142⟩,⟨(R u103 Z1809 103),(R Z5540 u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6516,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z496,(R (R Z4243 u60 60) u124 124),(R Z7851 u64 64),Z496⟩,⟨Z1307,(R Z5176 u126 126),Z1307,Z1307⟩,⟨Z2166,(R Z5718 u102 102),Z2166,Z2166⟩,⟨(R Z3021 u60 60),Z6801,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z606,(R Z4518 u102 102),Z606,Z606⟩,⟨Z1421,Z5298,Z1421,Z1421⟩,⟨(R u45 Z2312 45),Z5996,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3397,(R (R Z7071 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R (R Z7447 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z996,Z4956,Z996,Z996⟩,⟨(R (R Z1629 u16 16) u64 64),Z5447,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z306 8),Z4078,Z7618,(R u8 Z306 8)⟩,⟨Z1178,(R Z5082 u84 84),Z1178,Z1178⟩,⟨(R u104 Z1856 104),(R (R Z5578 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6576 u44 44),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z512,(R (R (R Z4302 u60 60) u84 84) u124 124),Z512,Z512⟩,⟨Z1348,(R Z5201 u84 84),Z1348,Z1348⟩,⟨Z2188,(R (R Z5751 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6833,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),(R Z5321 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6054,Z2329,Z2329⟩,⟨Z3456,(R Z7162 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z1042,Z4986,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6408,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4138,(R Z7671 u44 44),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1203,Z5108,Z1203,Z1203⟩,⟨(R Z1945 u40 40),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u103 Z2832 103),(R Z6672 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z544,(R Z4362 u126 126),Z544,Z544⟩,⟨Z1381,(R (R Z5232 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2225,(R Z5810 u102 102),Z2225,Z2225⟩,⟨Z3258,(R (R Z6902 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4700 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5351 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6134,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,(R (R Z7303 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R (R Z7412 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z926,Z4916,Z926,Z926⟩,⟨(R u93 Z1529 93),(R (R Z5401 u84 84) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6252,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3854,(R Z7500 u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨Z1125,(R Z5028 u102 102),Z1125,Z1125⟩,⟨(R Z1761 u102 102),(R Z5519 u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2614 113),Z6470,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z4194,(R Z7823 u44 44),Z478⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5143,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u45 Z2095 45),(R (R Z5678 u102 102) u126 126),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2970 u60 60),(R (R (R Z6786 u16 16) u44 44) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z568,Z4470,Z568,Z568⟩,⟨Z1407,(R (R Z5265 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2286,Z5968,Z2286,Z2286⟩,⟨Z3335,Z7004,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z979,(R Z4937 u84 84),Z979,Z979⟩,⟨(R u93 Z1581 93),(R Z5429 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3882,Z7567,(R u8 Z263 8)⟩,⟨Z1146,Z5062,Z1146,Z1146⟩,⟨Z1822,(R Z5553 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z6528,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,(R Z4248 u126 126),Z500,Z500⟩,⟨Z1327,Z5182,Z1327,Z1327⟩,⟨Z2175,(R Z5724 u102 102),Z2175,Z2175⟩,⟨Z3038,Z6807,Z3038,Z3038⟩⟩,⟨⟨(R Z613 u80 80),Z4552,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,(R (R Z5304 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6008,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R (R Z7077 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z1000,(R (R Z4963 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1637,(R Z5452 u126 126),Z1637,Z1637⟩,⟨(R u49 Z2529 49),Z6354,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4095,(R Z7631 u64 64),(R u103 Z341 103)⟩,⟨Z1183,Z5088,Z1183,Z1183⟩,⟨(R u104 Z1861 104),(R (R Z5585 u60 60) u124 124),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6588,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z522,Z4314,Z522,Z522⟩,⟨Z1354,(R Z5207 u84 84),Z1354,Z1354⟩,⟨(R Z2210 u44 44),(R (R Z5780 u60 60) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3180 u64 64),Z6843,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4619 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1476 29),(R Z5327 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z6078,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3463,(R (R (R Z7195 u16 16) u44 44) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R Z4993 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5491 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6424 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4152,(R Z7684 u64 64),(R u1 Z408 1)⟩,⟨(R u8 Z1207 8),(R Z5113 u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5640 u60 60) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u56 Z2844 56),(R Z6688 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z548,(R Z4386 u102 102),Z548,Z548⟩,⟨Z1386,(R Z5238 u102 102),Z1386,Z1386⟩,⟨Z2232,(R (R Z5840 u60 60) u124 124),Z2232,Z2232⟩,⟨Z3263,(R (R Z6937 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z776,(R (R Z4725 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1497 93),(R (R Z5361 u84 84) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6150,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3530,Z7332,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R (R Z7419 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z930 u84 84),(R Z4921 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1553,(R Z5407 u84 84),Z1553,Z1553⟩,⟨(R u104 Z2469 104),(R Z6292 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,Z7507,(R u65 Z226 65)⟩,⟨Z1132,(R (R Z5044 u60 60) u124 124),Z1132,Z1132⟩,⟨(R Z1786 u39 39),Z5527,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2626,Z6478,Z2626,Z2626⟩⟩,⟨⟨Z483,Z4206,(R (R Z7832 u44 44) u64 64),Z483⟩,⟨Z1254,(R (R Z5154 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6790 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4494,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1411,(R Z5278 u102 102),Z1411,Z1411⟩,⟨(R Z2294 u124 124),Z5978,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3352,(R (R Z7021 u44 44) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R (R Z7438 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z986 u84 84),(R Z4947 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1591 93),Z5436,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3886,Z7575,(R Z294 u72 72)⟩,⟨Z1155,Z5068,Z1155,Z1155⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5558 u102 102),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2734,(R Z6544 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z504,(R Z4256 u84 84),Z504,Z504⟩,⟨Z1335,(R (R Z5191 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2180,(R Z5736 u126 126),Z2180,Z2180⟩,⟨Z3045,Z6815,Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4580 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1445,(R (R Z5311 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u109 Z2320 109),(R Z6026 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3430,(R Z7106 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3738,(R (R Z7458 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1004,(R Z4970 u102 102),Z1004,Z1004⟩,⟨Z1647,Z5459,Z1647,Z1647⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4112 u60 60) u124 124),(R Z7645 u44 44),(R u103 Z345 103)⟩,⟨Z1193,(R Z5093 u102 102),Z1193,Z1193⟩,⟨Z1868,(R Z5599 u102 102),Z1868,Z1868⟩,⟨(R u56 Z2794 56),(R Z6636 u44 44),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z531,(R Z4334 u102 102),Z531,Z531⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨(R Z2214 u44 44),(R (R Z5800 u102 102) u126 126),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3211,(R Z6864 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z722,(R (R Z4664 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1485 93),(R Z5333 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z6090,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3488,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R (R Z7483 u16 16) u80 80),Z141⟩,⟨(R u93 Z1088 93),(R Z5003 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1712,Z5498,Z1712,Z1712⟩,⟨(R u49 Z2586 49),Z6434,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4163,(R Z7734 u44 44),(R u65 Z446 65)⟩,⟨(R u8 Z1213 8),(R (R Z5124 u60 60) u124 124),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5652 u126 126),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z6733 u16 16) u80 80),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z555,(R Z4413 u126 126),Z555,Z555⟩,⟨Z1391,Z5246,Z1391,Z1391⟩,⟨Z2238,(R (R Z5851 u60 60) u124 124),Z2238,Z2238⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z6943 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4730 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5368 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3540,(R (R Z7382 u44 44) u64 64),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4906,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5380 u84 84) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6200,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z176,Z3827,(R (R (R Z7488 u16 16) u64 64) u80 80),Z176⟩,⟨Z1111,Z5014,Z1111,Z1111⟩,⟨Z1736,(R (R Z5507 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z6452,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z460,(R (R Z4179 u60 60) u124 124),(R Z7776 u44 44),Z460⟩,⟨(R u8 Z1218 8),Z5132,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u103 Z2019 103),Z5658,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2934 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z560,Z4442,Z560,Z560⟩,⟨Z1396,(R (R Z5255 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2270,(R Z5862 u126 126),Z2270,Z2270⟩,⟨Z3318,(R Z6975 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R (R Z7425 u16 16) u80 80),Z35⟩,⟨Z941,Z4926,Z941,Z941⟩,⟨(R u29 Z1564 29),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3875,Z7519,Z247⟩,⟨Z1137,Z5050,Z1137,Z1137⟩,⟨(R u103 Z1796 103),Z5535,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6500,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z489,(R Z4220 u102 102),(R Z7841 u64 64),Z489⟩,⟨(R u93 Z1292 93),(R Z5164 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2158 u44 44),(R (R Z5706 u60 60) u124 124),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3011,Z6795,Z3011,Z3011⟩⟩,⟨⟨Z600,(R Z4506 u126 126),Z600,Z600⟩,⟨Z1416,(R Z5284 u102 102),Z1416,Z1416⟩,⟨(R u45 Z2304 45),Z5990,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3392,Z7056,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z993,Z4953,Z993,Z993⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨Z2522,(R (R Z6338 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z300,Z4062,(R Z7587 u64 64),Z300⟩,⟨Z1172,(R Z5074 u84 84),Z1172,Z1172⟩,⟨(R u104 Z1851 104),(R (R Z5574 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u56 Z2750 56),Z6560,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z509,(R (R Z4280 u84 84) u102 102),Z509,Z509⟩,⟨Z1345,(R Z5196 u84 84),Z1345,Z1345⟩,⟨Z2185,(R (R Z5744 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z3050 u124 124),Z6826,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4604 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5316 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R Z7153 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u1 Z104 1)⟩,⟨Z1009,Z4978,Z1009,Z1009⟩,⟨(R Z1656 u80 80),(R Z5474 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2554 113),(R Z6400 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4126 u84 84),Z7655,(R u8 Z359 8)⟩,⟨Z1199,Z5103,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5607,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2828,(R (R Z6650 u44 44) u64 64),Z2828,Z2828⟩⟩,⟨⟨Z541,(R (R Z4358 u60 60) u124 124),Z541,Z541⟩,⟨Z1370,(R Z5226 u102 102),Z1370,Z1370⟩,⟨Z2220,(R Z5806 u102 102),Z2220,Z2220⟩,⟨Z3242,Z6874,Z3242,Z3242⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4684 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5342 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z6118,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3500,(R (R Z7296 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7409 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z906,Z4910,Z906,Z906⟩,⟨(R u29 Z1510 29),(R (R (R (R Z5387 u60 60) u84 84) u102 102) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6232 u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3847,Z7495,(R (R Z190 u72 72) u84 84)⟩,⟨Z1121,(R Z5024 u102 102),Z1121,Z1121⟩,⟨Z1758,Z5515,Z1758,Z1758⟩,⟨(R u113 Z2605 113),Z6460,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z4187,(R Z7820 u44 44),Z472⟩,⟨Z1229,Z5137,Z1229,Z1229⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5669 u60 60) u124 124),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2963,(R (R Z6782 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨Z564,(R (R Z4460 u60 60) u124 124),Z564,Z564⟩,⟨Z1403,Z5261,Z1403,Z1403⟩,⟨Z2279,(R (R (R Z5872 u60 60) u124 124) u126 126),Z2279,Z2279⟩,⟨Z3327,(R Z6994 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R (R Z7430 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z959,(R (R Z4934 u60 60) u124 124),Z959,Z959⟩,⟨(R u29 Z1568 29),Z5424,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3879,Z7552,(R u8 Z260 8)⟩,⟨Z1143,Z5058,Z1143,Z1143⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6518,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z497,(R (R Z4244 u60 60) u124 124),(R Z7852 u64 64),Z497⟩,⟨Z1321,Z5178,Z1321,Z1321⟩,⟨Z2170,(R Z5719 u102 102),Z2170,Z2170⟩,⟨(R Z3023 u60 60),Z6803,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z607,(R (R Z4542 u60 60) u124 124),Z607,Z607⟩,⟨Z1424,(R (R Z5300 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R Z6002 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3399,(R (R Z7073 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R (R Z7448 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z997,(R Z4957 u102 102),Z997,Z997⟩,⟨(R (R Z1630 u16 16) u64 64),Z5448,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4084,(R Z7622 u64 64),(R u8 Z308 8)⟩,⟨Z1179,(R Z5083 u84 84),Z1179,Z1179⟩,⟨(R u104 Z1857 104),(R Z5579 u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6580,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z516,(R (R (R Z4304 u60 60) u84 84) u124 124),Z516,Z516⟩,⟨Z1349,(R Z5203 u84 84),Z1349,Z1349⟩,⟨Z2189,(R Z5752 u126 126),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6834,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4614 u102 102) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1471 29),(R Z5322 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z6062,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3458,(R Z7169 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R (R Z7474 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R (R Z4988 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5479 u102 102) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6412,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4139,(R (R Z7672 u44 44) u64 64),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u8 Z1204 8),Z5109,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1946 u40 40),(R (R Z5623 u102 102) u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u103 Z2833 103),Z6676,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z545,(R Z4364 u126 126),Z545,Z545⟩,⟨Z1383,(R Z5233 u126 126),Z1383,Z1383⟩,⟨Z2229,(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),Z2229,Z2229⟩,⟨Z3259,(R (R Z6917 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4722 u60 60) u124 124) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5354 u84 84) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z6136,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3512,(R (R Z7305 u16 16) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R (R (R Z7416 u16 16) u44 44) u80 80),(R u65 Z25 65)⟩,⟨Z927,(R (R Z4918 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1531 93),(R Z5403 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z6256,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3855,Z7501,(R u1 Z195 1)⟩,⟨Z1127,(R (R Z5039 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1762,Z5521,Z1762,Z1762⟩,⟨(R u113 Z2615 113),Z6472,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z480,Z4196,(R (R Z7826 u44 44) u64 64),Z480⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5145 u60 60) u124 124),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2110 109),(R Z5679 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2982,(R (R Z6787 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z573,(R Z4477 u102 102),Z573,Z573⟩,⟨Z1408,(R Z5266 u126 126),Z1408,Z1408⟩,⟨(R Z2289 u124 124),(R (R Z5970 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3337,(R Z7016 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R (R Z7434 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z983 u84 84),(R Z4938 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1582 93),Z5430,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3883,(R Z7571 u44 44),Z267⟩,⟨Z1147,(R Z5064 u102 102),Z1147,Z1147⟩,⟨Z1828,(R Z5554 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z6532 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,Z4250,Z501,Z501⟩,⟨Z1328,(R (R Z5184 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2176,Z5732,Z2176,Z2176⟩,⟨Z3042,(R Z6811 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R Z614 u80 80),(R Z4556 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1437 u60 60),(R Z5305 u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2317 109),Z6012,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,(R (R Z7079 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R (R (R Z7454 u16 16) u44 44) u80 80),(R u1 Z90 1)⟩,⟨Z1001,(R Z4964 u126 126),Z1001,Z1001⟩,⟨Z1639,(R Z5455 u102 102),Z1639,Z1639⟩,⟨(R u49 Z2530 49),Z6358,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4099,Z7637,(R u103 Z342 103)⟩,⟨Z1184,Z5089,Z1184,Z1184⟩,⟨(R u104 Z1862 104),Z5593,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6592,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z524,Z4316,Z524,Z524⟩,⟨Z1355,Z5208,Z1355,Z1355⟩,⟨(R Z2211 u44 44),(R (R (R Z5786 u60 60) u124 124) u126 126),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3181 u64 64),(R Z6847 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4620 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5329 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6080,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3464,(R (R Z7197 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R (R Z7480 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z4997,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5493,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6426,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4155 u102 102),(R Z7686 u64 64),(R u65 Z434 65)⟩,⟨(R u8 Z1209 8),Z5114,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5644 u60 60) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u56 Z2847 56),(R Z6700 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z550,(R (R Z4410 u60 60) u124 124),Z550,Z550⟩,⟨Z1388,Z5242,Z1388,Z1388⟩,⟨Z2235,Z5842,Z2235,Z2235⟩,⟨Z3300,(R (R (R Z6939 u16 16) u44 44) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z830,(R (R Z4726 u60 60) u124 124),Z830,Z830⟩,⟨(R u93 Z1498 93),(R Z5362 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z6154,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3531,(R Z7336 u44 44),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R (R Z7420 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z931 u84 84),Z4922,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1554 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u104 Z2472 104),(R (R Z6294 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,Z7509,(R u65 Z227 65)⟩,⟨Z1133,(R Z5045 u126 126),Z1133,Z1133⟩,⟨(R Z1787 u39 39),(R (R Z5529 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2628,Z6480,Z2628,Z2628⟩⟩,⟨⟨Z484,Z4209,Z7833,Z484⟩,⟨(R u29 Z1255 29),(R Z5159 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z5697,Z2133,Z2133⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z6791 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4495,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1412,(R Z5279 u102 102),Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z5982,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,Z7022,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R (R Z7439 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z988,(R (R (R Z4949 u60 60) u84 84) u124 124),Z988,Z988⟩,⟨(R u93 Z1592 93),Z5437,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3963 u60 60) u124 124),Z7576,(R (R Z295 u72 72) u102 102)⟩,⟨Z1158,(R (R Z5070 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u104 Z1845 104),(R (R Z5569 u60 60) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u56 Z2736 56),Z6548,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z505,(R Z4258 u84 84),Z505,Z505⟩,⟨Z1336,(R Z5192 u126 126),Z1336,Z1336⟩,⟨Z2181,Z5737,Z2181,Z2181⟩,⟨(R Z3046 u124 124),(R Z6817 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4584 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,(R Z5312 u126 126),Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R Z6028 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,Z7113,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R (R Z7459 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1005,Z4973,Z1005,Z1005⟩,⟨Z1650,(R (R Z5461 u60 60) u124 124),Z1650,Z1650⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4114 u126 126),Z7647,(R u103 Z346 103)⟩,⟨Z1195,Z5096,Z1195,Z1195⟩,⟨Z1871,Z5602,Z1871,Z1871⟩,⟨(R u56 Z2796 56),(R Z6638 u44 44),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z533,(R Z4336 u102 102),Z533,Z533⟩,⟨Z1359,(R (R Z5219 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2215,(R Z5801 u102 102),Z2215,Z2215⟩,⟨(R Z3232 u64 64),(R Z6867 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,(R Z4666 u126 126),Z724,Z724⟩,⟨(R u93 Z1486 93),(R Z5335 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R Z6100 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3489,(R Z7237 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3794,(R (R Z7484 u16 16) u80 80),(R u8 Z158 8)⟩,⟨Z1091,Z5007,Z1091,Z1091⟩,⟨Z1723,(R (R Z5500 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4167,(R Z7748 u44 44),(R u65 Z447 65)⟩,⟨(R u56 Z1214 56),(R Z5125 u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5653,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z6743,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z556,(R Z4416 u126 126),Z556,Z556⟩,⟨Z1392,Z5247,Z1392,Z1392⟩,⟨Z2239,(R Z5852 u126 126),Z2239,Z2239⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6944 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4731 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),Z6184,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3566,(R Z7396 u64 64),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R (R Z7405 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z883,Z4907,Z883,Z883⟩,⟨(R u29 Z1507 29),(R Z5381 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6208 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z182,Z3829,Z7489,Z182⟩,⟨Z1114,(R (R Z5018 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1752,(R Z5508 u126 126),Z1752,Z1752⟩,⟨(R u113 Z2602 113),Z6454,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z463,(R (R Z4180 u60 60) u124 124),(R Z7780 u44 44),Z463⟩,⟨(R u56 Z1219 56),Z5133,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u103 Z2021 103),(R (R Z5660 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2939 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z561,Z4446,Z561,Z561⟩,⟨Z1400,(R Z5256 u126 126),Z1400,Z1400⟩,⟨Z2272,(R (R (R Z5866 u60 60) u124 124) u126 126),Z2272,Z2272⟩,⟨Z3323,Z6977,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R (R (R Z7427 u16 16) u44 44) u80 80),(R u1 Z36 1)⟩,⟨Z944,(R Z4928 u102 102),Z944,Z944⟩,⟨(R u29 Z1565 29),(R (R Z5417 u84 84) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R (R Z6303 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3876,(R Z7521 u64 64),(R u8 Z249 8)⟩,⟨Z1139,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1139,Z1139⟩,⟨Z1800,Z5536,Z1800,Z1800⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6508 u44 44),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z491,Z4231,(R Z7845 u64 64),Z491⟩,⟨(R u93 Z1293 93),Z5173,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2159 u44 44),(R Z5707 u126 126),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3016,(R Z6799 u44 44),Z3016,Z3016⟩⟩,⟨⟨Z601,Z4510,Z601,Z601⟩,⟨Z1418,(R (R Z5295 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2305 45),Z5992,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3393,(R (R Z7069 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R Z7444 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z994,Z4954,Z994,Z994⟩,⟨(R Z1627 u16 16),Z5444,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2523 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z302 8),Z4070,(R Z7613 u44 44),(R u8 Z302 8)⟩,⟨Z1173,(R Z5078 u84 84),Z1173,Z1173⟩,⟨Z1853,(R Z5575 u126 126),Z1853,Z1853⟩,⟨Z2752,Z6564,Z2752,Z2752⟩⟩,⟨⟨Z510,(R Z4291 u84 84),Z510,Z510⟩,⟨Z1346,(R Z5197 u84 84),Z1346,Z1346⟩,⟨Z2186,Z5746,Z2186,Z2186⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6828 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z671,(R (R (R Z4610 u60 60) u102 102) u124 124),Z671,Z671⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5317 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z6046,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R (R Z7157 u44 44) u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z115 65)⟩,⟨Z1010,Z4980,Z1010,Z1010⟩,⟨(R Z1657 u80 80),(R Z5475 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2555 113),Z6402,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4128 u84 84),Z7657,(R u8 Z365 8)⟩,⟨Z1200,Z5104,Z1200,Z1200⟩,⟨(R u109 Z1917 109),(R (R Z5614 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2830 103),(R (R Z6652 u44 44) u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z542,(R (R Z4359 u60 60) u124 124),Z542,Z542⟩,⟨Z1374,Z5229,Z1374,Z1374⟩,⟨Z2223,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2223,Z2223⟩,⟨Z3243,Z6875,Z3243,Z3243⟩⟩,⟨⟨Z750,Z4691,Z750,Z750⟩,⟨(R u93 Z1491 93),(R Z5347 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6122,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3503,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z907,(R Z4912 u102 102),Z907,Z907⟩,⟨(R u93 Z1527 93),(R (R (R Z5388 u84 84) u102 102) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z6234 u16 16) u80 80),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R Z191 u84 84),Z3848,Z7496,(R Z191 u84 84)⟩,⟨Z1122,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1122,Z1122⟩,⟨(R Z1759 u102 102),Z5516,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2612 113),(R Z6466 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z4188,(R Z7821 u44 44),Z475⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5139 u102 102),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z5675 u102 102),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨Z2964,(R (R Z6783 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z565,(R Z4463 u126 126),Z565,Z565⟩,⟨Z1404,Z5262,Z1404,Z1404⟩,⟨Z2281,Z5954,Z2281,Z2281⟩,⟨Z3331,Z6996,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3653,(R (R Z7431 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z960,(R Z4935 u126 126),Z960,Z960⟩,⟨(R u29 Z1569 29),Z5425,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3880,(R Z7556 u64 64),(R u8 Z261 8)⟩,⟨Z1144,Z5059,Z1144,Z1144⟩,⟨Z1818,(R (R Z5548 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2682 49),Z6520,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,(R Z4246 u126 126),Z498,Z498⟩,⟨Z1322,(R (R Z5180 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2171,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2171,Z2171⟩,⟨Z3025,(R Z6805 u64 64),Z3025,Z3025⟩⟩,⟨⟨Z611,(R (R Z4543 u60 60) u124 124),Z611,Z611⟩,⟨Z1425,(R Z5301 u126 126),Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R Z6004 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3412,(R (R (R Z7075 u16 16) u44 44) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R (R Z7450 u16 16) u80 80),Z87⟩,⟨Z998,Z4960,Z998,Z998⟩,⟨(R (R Z1631 u16 16) u64 64),Z5449,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4088 u102 102),Z7624,(R Z326 u39 39)⟩,⟨Z1180,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1180,Z1180⟩,⟨Z1858,Z5580,Z1858,Z1858⟩,⟨(R (R Z2783 u102 102) u120 120),Z6584,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z518,(R (R Z4308 u84 84) u126 126),Z518,Z518⟩,⟨Z1350,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1350,Z1350⟩,⟨Z2205,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,(R (R Z4616 u102 102) u126 126),Z696,Z696⟩,⟨(R u29 Z1473 29),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6068,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,(R (R Z7190 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R (R Z7476 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1065,(R Z4989 u126 126),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z6414,Z2574,Z2574⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4146,(R Z7677 u64 64),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u56 Z1205 56),Z5110,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1948 u40 40),(R Z5624 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2835 u120 120),Z6677,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z546,Z4368,Z546,Z546⟩,⟨Z1384,Z5234,Z1384,Z1384⟩,⟨Z2230,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2230,Z2230⟩,⟨Z3260,(R Z6925 u44 44),Z3260,Z3260⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4723 u60 60) u124 124) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5358 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z6142 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3524,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R (R Z7417 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z928,(R Z4919 u126 126),Z928,Z928⟩,⟨(R u93 Z1532 93),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z6260,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3856,(R Z7505 u44 44),(R u1 Z207 1)⟩,⟨Z1128,(R Z5040 u126 126),Z1128,Z1128⟩,⟨(R Z1763 u102 102),(R Z5523 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2616 113),Z6474,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z481,Z4198,(R (R Z7829 u44 44) u64 64),Z481⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5146 u126 126),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2115 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R (R Z6788 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z579,(R Z4478 u102 102),Z579,Z579⟩,⟨Z1409,Z5267,Z1409,Z1409⟩,⟨(R Z2291 u124 124),(R (R Z5972 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3339,(R Z7017 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R (R Z7435 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z984 u84 84),(R Z4940 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1583 93),Z5432,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3884,Z7572,Z281⟩,⟨Z1148,Z5066,Z1148,Z1148⟩,⟨Z1834,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z6534,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,Z4251,Z502,Z502⟩,⟨Z1330,Z5186,Z1330,Z1330⟩,⟨Z2177,Z5733,Z2177,Z2177⟩,⟨Z3043,Z6812,Z3043,Z3043⟩⟩,⟨⟨(R Z616 u80 80),Z4567,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1440,Z5306,Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z6020,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3424,(R (R Z7080 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R Z7455 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1002,Z4965,Z1002,Z1002⟩,⟨Z1641,Z5457,Z1641,Z1641⟩,⟨(R u49 Z2531 49),Z6362,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,(R (R Z4110 u60 60) u124 124),Z7641,Z343⟩,⟨Z1186,Z5090,Z1186,Z1186⟩,⟨(R u104 Z1863 104),(R (R Z5595 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2787,Z6596,Z2787,Z2787⟩⟩,⟨⟨Z525,Z4322,Z525,Z525⟩,⟨Z1356,Z5211,Z1356,Z1356⟩,⟨(R Z2212 u44 44),(R (R Z5787 u60 60) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3182 u64 64),(R Z6849 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4662 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5330 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z6082,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3465,(R (R Z7199 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R (R Z7481 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5496 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6428,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u102 102),Z7718,(R u65 Z440 65)⟩,⟨(R u56 Z1210 56),Z5116,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u56 Z2853 56),(R Z6708 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z551,(R (R Z4411 u60 60) u124 124),Z551,Z551⟩,⟨Z1389,(R (R Z5244 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2236,(R (R Z5844 u60 60) u124 124),Z2236,Z2236⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R Z6940 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4727 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z5364 u84 84) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3534,Z7341,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R (R Z7421 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z932 u84 84),Z4923,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z5410 u84 84) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u104 Z2475 104),(R (R Z6296 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7511 u64 64),(R u65 Z232 65)⟩,⟨Z1134,Z5046,Z1134,Z1134⟩,⟨(R Z1788 u39 39),(R Z5530 u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2647 56),Z6484,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z485,Z4212,Z7834,Z485⟩,⟨(R u93 Z1281 93),(R Z5160 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R (R Z5699 u60 60) u124 124),Z2136,Z2136⟩,⟨(R Z2996 u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z593,Z4496,Z593,Z593⟩,⟨Z1413,(R Z5280 u102 102),Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z5984,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R Z7030 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R (R Z7440 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z990,(R (R Z4950 u84 84) u126 126),Z990,Z990⟩,⟨(R u93 Z1593 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4050,(R Z7577 u64 64),(R (R Z296 u72 72) u102 102)⟩,⟨Z1167,(R Z5071 u126 126),Z1167,Z1167⟩,⟨Z1846,(R Z5570 u126 126),Z1846,Z1846⟩,⟨(R u56 Z2746 56),Z6552,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z506,(R Z4270 u84 84),Z506,Z506⟩,⟨Z1337,(R Z5193 u84 84),Z1337,Z1337⟩,⟨Z2182,Z5738,Z2182,Z2182⟩,⟨(R Z3047 u124 124),(R Z6822 u44 44),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4594 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5313 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z6030,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3436,(R Z7117 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z1006,Z4974,Z1006,Z1006⟩,⟨(R Z1653 u80 80),(R Z5462 u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4115 u126 126),Z7649,(R Z347 u72 72)⟩,⟨Z1196,(R (R Z5099 u60 60) u124 124),Z1196,Z1196⟩,⟨(R u45 Z1879 45),Z5603,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2802,(R Z6640 u44 44),Z2802,Z2802⟩⟩,⟨⟨Z534,Z4342,Z534,Z534⟩,⟨Z1360,(R Z5220 u126 126),Z1360,Z1360⟩,⟨Z2217,(R Z5802 u102 102),Z2217,Z2217⟩,⟨(R Z3233 u64 64),(R (R Z6868 u44 44) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4667 u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3493,(R (R Z7277 u44 44) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3799,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u8 Z159 8)⟩,⟨Z1095,(R (R Z5009 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1729,(R Z5501 u126 126),Z1729,Z1729⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4170,(R (R Z7753 u44 44) u64 64),(R u65 Z452 65)⟩,⟨(R u8 Z1215 8),Z5126,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5654 u102 102),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u49 Z2895 49),(R Z6747 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z557,Z4418,Z557,Z557⟩,⟨Z1393,Z5248,Z1393,Z1393⟩,⟨Z2240,(R (R Z5854 u60 60) u124 124),Z2240,Z2240⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5371 u84 84) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6188,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3572,(R (R Z7398 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31825 ok31825)
