import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 1044926379994775590) (lf 57349)) (node (lf 119307280490633) (lf 810727102864588816) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813337) (lf 100067101294636) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 1044943975603830854) (lf 1810587) (lf 1810587))) (node (node (lf 22541129293831) (lf 3539285) (lf 9076843038133824847960) (lf 22541129293831)) (node (lf 1368103) (lf 7822284261949826400280) (lf 1368103) (lf 1368103)) (node (lf 516127) (lf 123157382692916) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 101164465455116) (lf 7852597349) (lf 7852597349))) (node (node (lf 96216999387275) (lf 878296495538143256) (lf 96216999387275) (lf 96216999387275)) (node (lf 846771849111306380) (lf 7822239228152575868956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15637979273) (lf 1071941932593037320) (lf 15637979273) (lf 15637979273)) (node (lf 15906676909) (lf 1062930883168043028) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 1008922871206674499) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 13154607172) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753864720572) (lf 15838576688) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1204363) (lf 3178801) (lf 1071964470836232240) (lf 1204363)) (node (lf 1269907) (lf 117657408552976) (lf 1269907) (lf 1269907)) (node (lf 101717040857240) (lf 123156845821996) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843421) (lf 1062977065811017832) (lf 1843421) (lf 1843421))) (node (node (lf 1138699) (lf 3539291) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 711654505716105244) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 963870383332311094) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 8781325797102559870990) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175837705) (lf 774708756708950046) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169870) (lf 8265096193911231774748) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 1062934733606715404) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902830) (lf 135249997512726) (lf 16040902830) (lf 16040902830))) (node (node (lf 47832447049751) (lf 6420151563962208682000) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 963865983540641832) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 882795697320525860) (lf 65426915254343) (lf 65426915254343)) (node (lf 3187075) (lf 130855037943876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 936857586492817464) (lf 10000343173)) (node (lf 1288063580369010710) (lf 86871619387416) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1564843) (lf 105564793733166) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 82472499068936) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 24740152582149) (lf 3342697) (lf 24740152582149) (lf 24740152582149)) (node (lf 57727649128457) (lf 85767007567900) (lf 57727649128457) (lf 57727649128457)) (node (lf 55531042086981) (lf 117660629778496) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 7969741115451901263886) (lf 15638257863) (lf 15638257863))) (node (node (lf 82814444134824463330082835) (lf 13087146024) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189365777) (lf 7084324430306089467934) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 1044920335231418382) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 8560181045397803286550) (lf 7986896947) (lf 7986896947))) (node (node (lf 118209782145171) (lf 6346391609265000529936) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633258007) (lf 1008911876090232872) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1071947981182058534) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522827) (lf 16510484598) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 972891882009591878) (lf 2617434119)) (node (lf 1466531) (lf 783709903146827800) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 7822239241346715402292) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 114358336487432) (lf 1892581) (lf 1892581))) (node (node (lf 702640716170477700) (lf 3187075) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538393350181) (lf 6715398554930970476572) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575395639430) (lf 14362214486) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551783976) (lf 936831195797438484) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 46732801187861) (lf 954862082686738484) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695639569) (lf 819741998700740638) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327403610181) (lf 1098963531162615828) (lf 64327403610181) (lf 64327403610181)) (node (lf 1103514964915290292) (lf 140748495257636) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48929945346057) (lf 6420241635954756255760) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669463) (lf 783720898263105580) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 114361558589496) (lf 14564384981) (lf 14564384981)) (node (lf 3424537) (lf 747687701318516772) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286727) (lf 3211559) (lf 8560181054193896308774) (lf 286727)) (node (lf 972861642219094152) (lf 7822239221555506102288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542185) (lf 8265006130714777223212) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 1107994370387132486) (lf 1728715) (lf 1728715))) (node (node (lf 9740061023700435124228) (lf 3490135) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 105563317338136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 7896071254737473241142) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 118756651761676) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 107212585173016) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 864776895462899740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638143113) (lf 698139315498287116) (lf 15638143113) (lf 15638143113)) (node (lf 7584211047) (lf 972891878654148628) (lf 7584211047) (lf 7584211047))) (node (node (lf 7822230220957885309074) (lf 117655261069347) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 783720896249823272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 1704091) (lf 134705007206597) (lf 134705007206597)) (node (lf 210015311806574) (lf 17180917808) (lf 210015311806574) (lf 210015311806574)))) (node (node (node (lf 1089541) (lf 3326257) (lf 127557308317744) (lf 1089541)) (node (lf 10478164980977407000588) (lf 702645107438092312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499755) (lf 98967723868206) (lf 499755) (lf 499755)) (node (lf 1810589) (lf 1099009161364930670) (lf 1810589) (lf 1810589))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 57727649128487) (lf 7084261378811794538524) (lf 57727649128487) (lf 57727649128487)) (node (lf 140750441922748) (lf 12214730806) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 101164599672846) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225005488064790536) (lf 954849988058832926) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 105015105872015) (lf 117658213859356) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052438445024641036) (lf 698139315632504846) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 70926084202601) (lf 936839992024809494) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 84023517546408279848181766) (lf 83572547584016) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 819754091852234792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1062939682415673380) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 13960265798) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 9076689898154307928120) (lf 11074117765)) (node (lf 855771350710796430) (lf 954846689523728408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 11677564974) (lf 1400987) (lf 1400987)) (node (lf 141302345474257) (lf 9127198728) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42333143932933) (lf 3309933) (lf 42333143932933) (lf 42333143932933)) (node (lf 1400875) (lf 85769423487004) (lf 1400875) (lf 1400875)) (node (lf 11953940561512599404548) (lf 116555749425228) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 972855590743572494) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 94568603549726) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839151123) (lf 698140415546802196) (lf 5839151123) (lf 5839151123)) (node (lf 16577880275) (lf 1153035863883513878) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 711647911062257680) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407855654) (lf 622632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 101165472088112) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 130856380121176) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 8781623065464292442182) (lf 10134560903)) (node (lf 55528894341157) (lf 95667712540696) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548461) (lf 7896071253637961613364) (lf 1548461) (lf 1548461)) (node (lf 1876131) (lf 7969885227341442498568) (lf 1876131) (lf 1876131))) (node (node (lf 774704907479523460) (lf 3383707) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59926403915789) (lf 7895990175650529263644) (lf 59926403915789) (lf 59926403915789)) (node (lf 13356277897) (lf 698140414741495816) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 108861583835156) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 85222217875478) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13798700558169410289718) (lf 13960003622) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48932092846101) (lf 774698305845559312) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015642742935) (lf 783720900679024684) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 891820488761327684) (lf 14564384921) (lf 14564384921)) (node (lf 3391773) (lf 1044925280483147812) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 1107999868683468838) (lf 1138821)) (node (lf 972878684850651272) (lf 7822284257551779889168) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11511025036863824265240) (lf 94565516804140) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 130855843618926) (lf 1810525) (lf 1810525))) (node (node (lf 84122371432583) (lf 3277145) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338427527) (lf 10201169944) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 963870381587398710) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 135249326424076) (lf 15906709733) (lf 15906709733))) (node (node (lf 783705509597364358) (lf 107212853018652) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189316623) (lf 864776897878818844) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874094915720) (lf 747682759690207244) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 909419) (lf 101165136543766) (lf 909419) (lf 909419))) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 963864884028997672) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 15838961772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105473) (lf 127555697705016) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 135253889826864) (lf 4630585349)) (node (lf 103914386137229) (lf 7895909108658213191704) (lf 103914386137229) (lf 103914386137229)) (node (lf 516123) (lf 8264961095818015064110) (lf 516123) (lf 516123)) (node (lf 123160269340830) (lf 76974940848136) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 31339370061861) (lf 8264852999531353325596) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 105560633081920) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 118756785979406) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697043081) (lf 107213926793256) (lf 114908697043081) (lf 114908697043081)) (node (lf 855780147877691534) (lf 783713199668396062) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5033746447) (lf 738675560569667598) (lf 5033746447) (lf 5033746447)) (node (lf 62129722695729) (lf 972859988790083606) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87421443301511) (lf 6420169578360718196752) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 98963563118632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788950) (lf 91269867372582) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3514795) (lf 130855172161606) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 9076770962947600744504) (lf 13221798021)) (node (lf 8191210140077751713934) (lf 10200875032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 116559910174766) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 118756383326216) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 86321394720907) (lf 3457393) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234443) (lf 6715389547731715719196) (lf 11611234443) (lf 11611234443)) (node (lf 14295801989) (lf 15033172044) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 8781541969884674048014) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 107213927055404) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 8264925058224903012382) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 85222083657748) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 11006246948) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 783705503087001616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 1008923970718318632) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 118757658394672) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457297) (lf 135255500439656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 9076843028238220197958) (lf 11208351879)) (node (lf 99517413499013) (lf 8264952076524132401176) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 963869282075770932) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 9076870015751124008968) (lf 1892515) (lf 1892515))) (node (node (lf 3154255887) (lf 3506559) (lf 3154255887) (lf 3154255887)) (node (lf 90673421238059478307651596) (lf 7084360458003596869660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143175) (lf 85221278351368) (lf 15638143175) (lf 15638143175)) (node (lf 1071986469458493610) (lf 130851816718356) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 86321931657349) (lf 13087801408) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308936883) (lf 864777997390446622) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 1044920335768289302) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805928128694) (lf 135251071254566) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10330573028832560988168) (lf 94567664025616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651925158) (lf 7822230229749414133804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 972885282054144068) (lf 15101272217) (lf 15101272217)) (node (lf 3359007) (lf 7969885242734605287460) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 114361557778480) (lf 1138823)) (node (lf 221203) (lf 1008885487811264528) (lf 221203) (lf 221203)) (node (lf 106115288703129) (lf 116559775957036) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 1071975468972752984) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731907717) (lf 3391835) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981061849222) (lf 963853890657894424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806492703664705601592) (lf 7896161326730020814902) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443613413) (lf 1062963870664851468) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187857) (lf 107212853608476) (lf 1187857) (lf 1187857)) (node (lf 34637770711055) (lf 1008892084881031196) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996939) (lf 891797947766325260) (lf 5167996939) (lf 5167996939)) (node (lf 16040935654) (lf 118757322850326) (lf 16040935654) (lf 16040935654))) (node (node (lf 47830836387863) (lf 1597552) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447589) (lf 810743593928343592) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 17181139072) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70926084087873) (lf 108864805060676) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 1071984262045827120) (lf 2483200005)) (node (lf 990895282651873420) (lf 6641539518842936737816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548467) (lf 7822284274044454305838) (lf 1548467) (lf 1548467)) (node (lf 1585337444088905816) (lf 6124958618387998687240) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 15944059559947) (lf 3178857) (lf 15944059559947) (lf 15944059559947)) (node (lf 57728185999397) (lf 783712100156768284) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 954868681635692608) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 140747018862606) (lf 7986798631) (lf 7986798631))) (node (node (lf 114358941237384) (lf 10939367464) (lf 114358941237384) (lf 114358941237384)) (node (lf 1071961176664227982) (lf 1008893184392364062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 183623408467982) (lf 882790748645785614) (lf 183623408467982) (lf 183623408467982)) (node (lf 13577380161132323209264) (lf 9076626829067826954262) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 118207768879239) (lf 702640711807500304) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 100063074762792) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 114360350629926) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 15570960488) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 1098992671441977412) (lf 2617319431)) (node (lf 417827) (lf 8264916047727113371672) (lf 417827) (lf 417827)) (node (lf 12953559221) (lf 123156980039726) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 140746616209416) (lf 827459) (lf 827459))) (node (node (lf 95117487743109) (lf 3211639) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839052807) (lf 123159530176596) (lf 5839052807) (lf 5839052807)) (node (lf 13282160193960349040680) (lf 8781623034677966864398) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 29139004497941) (lf 11677319203) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 8264952079822667284510) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972369477) (lf 114359612375060) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662517) (lf 118758262374436) (lf 16443662517) (lf 16443662517))) (node (node (lf 13745439023113) (lf 79169937801232) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 15033172008) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549287205854937112) (lf 134150821412912) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3162391) (lf 135255903092846) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 1071984268622545000) (lf 13356032135)) (node (lf 1026919682631049378) (lf 819738700165857304) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309023) (lf 8265096207105371308084) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 936830095748923404) (lf 1990851) (lf 1990851))) (node (node (lf 25840603750407) (lf 9664225296) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739125901) (lf 810733702350274588) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638077637) (lf 114359612276744) (lf 15638077637) (lf 15638077637)) (node (lf 62129722466349) (lf 738671705970737172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235077) (lf 13087146060) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 86868935409694) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 11141341222) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248919773) (lf 13288128560) (lf 17248919773) (lf 17248919773))) (node (node (lf 119307280507029) (lf 783705507516235792) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 7084369473998944649260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558296054108602394) (lf 1098986071620747332) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3490079) (lf 9076870031144286797860) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 1071947978161651750) (lf 155653)) (node (lf 119309428007061) (lf 810727105280507920) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558569) (lf 864785691555921964) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827027) (lf 1062958374113345606) (lf 1827027) (lf 1827027))) (node (node (lf 22541666230281) (lf 3359063) (lf 9076870059731589120088) (lf 22541666230281)) (node (lf 30239724216359) (lf 7896071238244798824472) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 12080513076) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 107761535320076) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365063) (lf 783709901133471768) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062952877763674276) (lf 7896026204447548293148) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638143185) (lf 1098963530357309448) (lf 15638143185) (lf 15638143185)) (node (lf 130307833233580) (lf 1071938082557001748) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136283269) (lf 116561319690324) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 1008893185466564638) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 13288128539) (lf 134704738771141) (lf 134704738771141)) (node (lf 140753327849660) (lf 15972810800) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 1597579) (lf 3211569) (lf 114362497417264) (lf 1597579)) (node (lf 1269899) (lf 1008885488885170192) (lf 1269899) (lf 1269899)) (node (lf 105565532897432) (lf 11543642156) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101304989) (lf 1071984265065775208) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 57727112241189) (lf 6346391615862070296604) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304824) (lf 117659958689846) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 9076473702282449567758) (lf 15369543845) (lf 15369543845))) (node (node (lf 1224988445433233416) (lf 878296495940796446) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 91277957943850287122137102) (lf 954848890426392604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458639373) (lf 1071941932861472780) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407344877742) (lf 140747555733526) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84022336846697872777953286) (lf 6641512492847125954576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 1008901980485435432) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 891802896575283236) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 134153572876356) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 7969885253729721565240) (lf 11074084997)) (node (lf 1288063580369010702) (lf 810731499300388888) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1564827) (lf 954858784151928878) (lf 1564827) (lf 1564827)) (node (lf 141302345490641) (lf 936831194992132104) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 24740957921293) (lf 3178861) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999369) (lf 954848888546983964) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412128261) (lf 1008911877164236864) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 828740400520232974) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 1335336) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 774706002426953758) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 1062934733740933134) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 972891878788366358) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 6420178585559972954128) (lf 100615985488007) (lf 100615985488007)) (node (lf 34638307581975) (lf 105560632983592) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1098969578946330662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 17181573248) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 1107999870830952518) (lf 4764917767)) (node (lf 1351717) (lf 7895990173451506008088) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 100067638165556) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1044909887320358920) (lf 1925349) (lf 1925349))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055082509) (lf 7084333436405832597532) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027382981) (lf 15033303136) (lf 14027382981) (lf 14027382981)) (node (lf 15638249700) (lf 9932505108) (lf 15638249700) (lf 15638249700))) (node (node (lf 83418980732527781374738436) (lf 13087703092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446929) (lf 7896026205547059920926) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972254741) (lf 10403102742) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 11140464678) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846103) (lf 6641602564839673528336) (lf 48932092846103) (lf 48932092846103)) (node (lf 100617327796375) (lf 7822203208151649861676) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764505) (lf 1071957876786708536) (lf 119311441764505) (lf 119311441764505)) (node (lf 3490073) (lf 7305658340891777351716) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 8781541983078813581350) (lf 548871)) (node (lf 972878684850667668) (lf 819734304535265296) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 864785693971841068) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 118761215713368) (lf 1728667) (lf 1728667))) (node (node (lf 9740061028098481635332) (lf 3539287) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811120685952352403462) (lf 954846689524023320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 8265006136212335362102) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 10201096216) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763625100) (lf 7822284264148849655836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874766020804) (lf 698140415009931276) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 925807) (lf 90170020102166) (lf 925807) (lf 925807))) (node (node (lf 7822230218758660702340) (lf 14362001475) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025196665124454420) (lf 864785690750451752) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510330671253) (lf 14496235547) (lf 121510330671253) (lf 121510330671253)) (node (lf 210015311806526) (lf 108863999754296) (lf 210015311806526) (lf 210015311806526)))) (node (node (node (lf 872488965) (lf 3391797) (lf 129756331606064) (lf 872488965)) (node (lf 10478164998020038606868) (lf 6420169582758764707864) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499739) (lf 7084369475098456277038) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 1108016360619688046) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 31338833174537) (lf 711654508132024348) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922744) (lf 954868679756578880) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 107761669537806) (lf 7986815079) (lf 7986815079))) (node (node (lf 79724190736521) (lf 10603749406) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458746023) (lf 1008892085954936860) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601153036) (lf 698140415144149006) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856913457) (lf 9076545764274534137878) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421443301523) (lf 5829873768000938803216) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 98961147199528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1071946881670430756) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 118760544075846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 1044949475108126776) (lf 13221601413)) (node (lf 999886538786652302) (lf 963853888912687128) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 855787295240175770) (lf 7896161322331974303790) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 141302345441489) (lf 101164197019656) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42334217805837) (lf 3342701) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485291) (lf 10469310492) (lf 3154485291) (lf 3154485291)) (node (lf 11953940565910645915652) (lf 14227767372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1044913185855242254) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 878300894926897196) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622097) (lf 7084333437505344225310) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430150867) (lf 10403086356) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 8560262110191096102934) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 711647913478176784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 963886874261880872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 107762541953072) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375377) (lf 135254426697816) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3440973) (lf 9002983994349209714758) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 7084360455804573614104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548445) (lf 864790092018352180) (lf 1548445) (lf 1548445)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 783712104586002460) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564335815) (lf 10402988040) (lf 14564335815) (lf 14564335815)) (node (lf 15906726059) (lf 13959856148) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626131) (lf 105558217089088) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 864777994974527518) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 882790749182656534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805189939383) (lf 118758396592166) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48932092846089) (lf 7822194185559232315408) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802505322663) (lf 95669054717996) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 114362363183131) (lf 15101272277) (lf 15101272277)) (node (lf 3440925) (lf 1153011673150652452) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1153035864957255718) (lf 1204357)) (node (lf 1269787) (lf 864770300809052176) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 11543347244) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 134154378502260) (lf 6510321749) (lf 6510321749))) (node (node (lf 9731907719) (lf 3293529) (lf 9731907719) (lf 9731907719)) (node (lf 819750800901554310) (lf 7896161310237346398232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 70922862534705) (lf 1008906378532192310) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443580645) (lf 140746884644876) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206245908618) (lf 878300893853155356) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61026184060967) (lf 105563585773596) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874766020744) (lf 85221546786828) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7449960495) (lf 107762206408726) (lf 7449960495) (lf 7449960495))) (node (node (lf 17044108140563) (lf 15033983072) (lf 17044108140563) (lf 17044108140563)) (node (lf 99517816152213) (lf 1008900880973791272) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 15973179502) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8657969249) (lf 130854232637496) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 140751448047664) (lf 1409392645)) (node (lf 846763051944411276) (lf 8264843990133075312664) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 417835) (lf 819750797209681966) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 936825697433911304) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 26940786647049) (lf 711654510547943452) (lf 26940786647049) (lf 26940786647049)) (node (lf 614467) (lf 12885524544) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 127552879132686) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724123619464) (lf 95668450738216) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664260774) (lf 819741997224230942) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449698319) (lf 747682759824424974) (lf 7449698319) (lf 7449698319)) (node (lf 70926084186161) (lf 1071939182068629526) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 100615985504407) (lf 6641530507245635469328) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 12080021544) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 828753601303609382) (lf 135804250415315) (lf 135804250415315)) (node (lf 3547567) (lf 135253218738246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3195205) (lf 7969885260326791331908) (lf 1105927)) (node (lf 303139) (lf 7084324427007554584600) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 963865985285799982) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564909264) (lf 127552476479496) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95117487743115) (lf 3482023) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 7084324429206577840156) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276495052932) (lf 917580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 972891878251495438) (lf 1908841) (lf 1908841))) (node (node (lf 15944596496403) (lf 954870334929666092) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941055115281) (lf 783713204097630238) (lf 26941055115281) (lf 26941055115281)) (node (lf 16309182611) (lf 828747553519894548) (lf 16309182611) (lf 16309182611)) (node (lf 1675403390463279188) (lf 101166076067876) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7896026205551489900678) (lf 810727101253877776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957911) (lf 117655261069352) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 127553751547952) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490065) (lf 140753058660456) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 9076870049835984470086) (lf 13355835527)) (node (lf 125906229502117) (lf 810731503327019032) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 98963563315252) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 78074720927756) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750411) (lf 3539327) (lf 25840603750411) (lf 25840603750411)) (node (lf 90673421238059478307602444) (lf 7822230220953321111580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564253833) (lf 828747552714588168) (lf 14564253833) (lf 14564253833)) (node (lf 1941613) (lf 134150351650836) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 116553870311491) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 105563719991326) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 1071941933532561430) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805122822326) (lf 140748629475366) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10330573028832560971784) (lf 7084333429808762830864) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925142) (lf 7896017206044386557996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638552) (lf 1044942876092203076) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3408159) (lf 8560181053094384680996) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 972878680487821360) (lf 1204359)) (node (lf 221195) (lf 79172354015248) (lf 221195) (lf 221195)) (node (lf 864792845495992472) (lf 963864885774172204) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820701) (lf 1098997066737025112) (lf 6241820701) (lf 6241820701))) (node (node (lf 10268778629) (lf 3440987) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806492703664705601584) (lf 8265096208204882935862) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906676933) (lf 1071971069919608844) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 10469531676) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 85769423781916) (lf 61026049777679) (lf 61026049777679)) (node (lf 614411) (lf 114359612309516) (lf 614411) (lf 614411)) (node (lf 131407344877742) (lf 127553416003606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 5756068777307456864272) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 864786790262095912) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 747687708499165220) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 13960249412) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 1108016358136594480) (lf 4630683653)) (node (lf 8117414155484147122316) (lf 711652309108768792) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 7896071250339426730030) (lf 1548459) (lf 1548459)) (node (lf 193522637217884) (lf 639585917098639368) (lf 193522637217884) (lf 193522637217884))) (node (node (lf 24740152582155) (lf 3211625) (lf 24740152582155) (lf 24740152582155)) (node (lf 57727112224777) (lf 810733698323644444) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 116561118134336) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 6125057700878335901710) (lf 6912794663) (lf 6912794663))) (node (node (lf 114358941221000) (lf 13086851112) (lf 114358941221000) (lf 114358941221000)) (node (lf 8781505959233624260750) (lf 86868935114782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 183625824419854) (lf 891797947900542990) (lf 183625824419854) (lf 183625824419854)) (node (lf 1990771) (lf 936856484699471894) (lf 1990771) (lf 1990771))) (node (node (lf 118209782161559) (lf 702640714223419408) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 12214255656) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 972868789379727398) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 15839395948) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 1107999870696734788) (lf 4764803079)) (node (lf 1351843) (lf 774702706307989528) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 11677859886) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 738665108900970504) (lf 843843) (lf 843843))) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 12027736550504384708614) (lf 14227996756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 9076870019049658892302) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 46731190542357) (lf 13087653934) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 810734801861902366) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327403610195) (lf 972862741596012564) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443547861) (lf 127554355527716) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301653) (lf 963849490866176016) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505339063) (lf 917544) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549291054346977304) (lf 135250333057072) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3277079) (lf 140753461313646) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 1099005866386817128) (lf 7305658333200028598407)) (node (lf 1026915284114751620) (lf 8264961083723387158552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 516151) (lf 116560312827956) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 82472767504396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154370575) (lf 13087408144) (lf 3154370575) (lf 3154370575)) (node (lf 103915460010125) (lf 98966515908636) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027366537) (lf 972862740790706184) (lf 14027366537) (lf 14027366537)) (node (lf 59930162339885) (lf 7305658332095684329492) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 117110136316053) (lf 622659) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 10603823134) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 1269808) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248919741) (lf 1703984) (lf 17248919741) (lf 17248919741))) (node (node (lf 101715094462601) (lf 95667175669776) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 7822239236948668891180) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1107993270875504708) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 828753594659766310) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 7305739406784581795878) (lf 90119)) (node (lf 119309428007049) (lf 98965710602256) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558553) (lf 7822284272944942678060) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 1071965573368102982) (lf 1827019) (lf 1827019))) (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 8265006119719660945432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575599) (lf 864791189114060854) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 108861046964236) (lf 7047258149) (lf 7047258149))) (node (node (lf 96216999387271) (lf 83567984533528) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062944631225090188) (lf 8264961085922410414108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564335753) (lf 1107970729612066824) (lf 14564335753) (lf 14564335753)) (node (lf 1957999) (lf 7305739396888977145876) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 14227767363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 123155906297886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 13288824902) (lf 119311307415701) (lf 119311307415701)) (node (lf 134156258083004) (lf 16375513136) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1071965570347876400) (lf 1597587)) (node (lf 1286173) (lf 123154966773776) (lf 1286173) (lf 1286173)) (node (lf 105565532881048) (lf 810743595539005486) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810645) (lf 1108013062084804712) (lf 1810645) (lf 1810645))) (node (node (lf 5033271307) (lf 3375457) (lf 5033271307) (lf 5033271307)) (node (lf 31339370061863) (lf 6641539521041959993372) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231151800) (lf 1008906379606097974) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 91268994875406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225005488064806924) (lf 878297595452440606) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 96218744414351) (lf 116558702215196) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 1098963530625744908) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 7305649325995941199894) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279848181778) (lf 7084234350616960499728) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702322458773) (lf 95665028186152) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 972867689868099620) (lf 65426915254295) (lf 65426915254295)) (node (lf 3219847) (lf 135253084520516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 8560181064089500958776) (lf 13221568645)) (node (lf 10551816850382935736334) (lf 864774695634141208) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466539) (lf 963865983540887598) (lf 1466539) (lf 1466539)) (node (lf 123709890961617) (lf 90169080578056) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 42333143965709) (lf 3195245) (lf 42333143965709) (lf 42333143965709)) (node (lf 89462576903014139050622984) (lf 963856087935942684) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11953940565911115702338) (lf 123158187999296) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577847527) (lf 891790796242944014) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 1597480) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 8264916051025648255006) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 1071941932995690510) (lf 5704933395) (lf 5704933395)) (node (lf 16443662547) (lf 1062963871335940118) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 6641539514444890226704) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633159703) (lf 12885426216) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1107976778201088038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 127557845188696) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 8560262136579375169606) (lf 4765048839)) (node (lf 29140078370853) (lf 8264925054926368129048) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548469) (lf 864790089602433076) (lf 1548469) (lf 1548469)) (node (lf 1990885) (lf 936849886690082824) (lf 1990885) (lf 1990885))) (node (node (lf 774704907479523466) (lf 3416479) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926672416805) (lf 783712102170083356) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564253893) (lf 698134917183275016) (lf 14564253893) (lf 14564253893)) (node (lf 7449976939) (lf 101165002326036) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 954863182198366262) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494582086001678942224) (lf 8264961087021922041886) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 64327403610133) (lf 738675561106538518) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896983) (lf 101166210285606) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759285257) (lf 6715389541134645952528) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418983) (lf 7895990184446622285868) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 1107986671322202139) (lf 15101272279) (lf 15101272279)) (node (lf 3522841) (lf 9076545771971115532324) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 9076689888258703278118) (lf 77978150488493595035746308)) (node (lf 7969822186296669536392) (lf 100065222246416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 105564659515436) (lf 31339638497305) (lf 31339638497305)) (node (lf 1663131) (lf 127557308735592) (lf 1663131) (lf 1663131))) (node (node (lf 9740061028098951421958) (lf 3178841) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 100617059360903) (lf 963853888912982040) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 864791191529979958) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 129751768203276) (lf 7852564517) (lf 7852564517))) (node (node (lf 6420178585566483398790) (lf 13087473688) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 972891882010476680) (lf 10403020812) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7584210991) (lf 91269531746326) (lf 7584210991) (lf 7584210991))) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593222676) (lf 94563100622888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 14496784472) (lf 134704470204565) (lf 134704470204565)) (node (lf 210015311740990) (lf 13960151096) (lf 210015311740990) (lf 210015311740990)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 130855843250224) (lf 1409359877)) (node (lf 10478164998020038606860) (lf 7084252369413516525592) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516147) (lf 7822239238048180518958) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 1153052356893474926) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 57728185999399) (lf 7822131141761518780444) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441906360) (lf 963875879145537600) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 108861181181966) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059469) (lf 13087522846) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384938639) (lf 123155772080156) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 9529679886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 70926084202545) (lf 828744798566744086) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 100615582834835) (lf 702640709391581200) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 954862082686615592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788998) (lf 1098968479434702884) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3449251) (lf 127556637229126) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 1071971072872398904) (lf 11074183301)) (node (lf 999903581552459926) (lf 1008889885857480728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 8265096203806836424750) (lf 4362575925) (lf 4362575925)) (node (lf 1013431976714764496) (lf 108860778528776) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468875) (lf 6420241642551826022428) (lf 3154468875) (lf 3154468875)) (node (lf 97926681115943859833552900) (lf 117655261069388) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 1071934784022118414) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161436819) (lf 94563100622883) (lf 14161436819) (lf 14161436819)) (node (lf 62126769446959) (lf 783713201681711134) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 738675560972320788) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 9076843001849941131286) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 86871082516496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 1008922871206674472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 108862053597232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408145) (lf 140751984918616) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 8781695123058330501190) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 810731500911099928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 972891877848842248) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238059478307651620) (lf 95667980976156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077639) (lf 738675560167014408) (lf 15638077639) (lf 15638077639)) (node (lf 16040943819) (lf 118757188632596) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670547) (lf 954868679756505152) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 7896071241543333707806) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 891797948437413910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259798) (lf 127554489745446) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10330428896601853558792) (lf 8264916043329066860560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968320663) (lf 6715425585324827770924) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493337) (lf 114362363895876) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473693) (lf 7305739405685070168100) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 8781623047872106397734) (lf 1335429)) (node (lf 237595) (lf 105562780467216) (lf 237595) (lf 237595)) (node (lf 101717107974297) (lf 7896161321232462676012) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 135253890130038) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268778631) (lf 3342681) (lf 10268778631) (lf 10268778631)) (node (lf 1035927981531652258) (lf 8265096191712208519192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11806208975238779568176) (lf 100063074943030) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 114358604922892) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206245908614) (lf 107212853313564) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026184060943) (lf 954848888547278876) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874766004360) (lf 828747552983023628) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7449927727) (lf 108861718052886) (lf 7449927727) (lf 7449927727))) (node (node (lf 17044108140551) (lf 917539) (lf 17044108140551) (lf 17044108140551)) (node (lf 134702322573477) (lf 94565516541992) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 16509747227) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8657969217) (lf 135252279214136) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 1044953867785797680) (lf 2483134469)) (node (lf 990878240020267148) (lf 702645112269930520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11584834534455200006170) (lf 100067235512366) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585337444088905816) (lf 78074452492296) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57727649128485) (lf 86871887822876) (lf 57727649128485) (lf 57727649128485)) (node (lf 680003) (lf 7896161332227578953792) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 130851414065166) (lf 7449927719) (lf 7449927719))) (node (node (lf 936828446616682632) (lf 107214061027368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071952929991475342) (lf 864777994169024542) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449665551) (lf 85221681004558) (lf 7449665551) (lf 7449665551)) (node (lf 70926084153393) (lf 7305739397988488773654) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118208171548823) (lf 6715317483540607893520) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796967) (lf 963870381587218472) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 882796796832153638) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 140750776959046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 8560181070686570725444) (lf 1006706695)) (node (lf 319523) (lf 774702703892070424) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 117659421818926) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214430691536) (lf 130851011411976) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 95118293049483) (lf 3195253) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452171) (lf 774704902915325980) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 1071971070053826574) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 29139004465171) (lf 107213927350316) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672361) (lf 95668115193886) (lf 62125695672361) (lf 62125695672361)) (node (lf 8929188018558074372242) (lf 882790749048438804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1675403390463279156) (lf 108862657576996) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 7896026205551422750854) (lf 819734300642836496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669491) (lf 14362001448) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348761) (lf 129752774836272) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522835) (lf 130857722298476) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 1108004269548552280) (lf 11208417415)) (node (lf 125905692565637) (lf 98966247473176) (lf 125905692565637) (lf 125905692565637)) (node (lf 532543) (lf 12080218164) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315))) (node (node (lf 2080497675) (lf 107212047712272) (lf 2080497675) (lf 2080497675)) (node (lf 95119232770189) (lf 7896017197248293535772) (lf 95119232770189) (lf 95119232770189)) (node (lf 15637995657) (lf 882790748243132424) (lf 15637995657) (lf 15637995657)) (node (lf 62129722712141) (lf 135249863294996) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 117108525703317) (lf 116561319460940) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308953267) (lf 954849988058906654) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771155) (lf 1098963531296833558) (lf 134704738771155) (lf 134704738771155)) (node (lf 17248985325) (lf 12348489776) (lf 17248985325) (lf 17248985325))) (node (node (lf 84122774184073) (lf 783705505100316688) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 810742498443296812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 1062957274601717828) (lf 761939) (lf 761939)) (node (lf 3440927) (lf 9002902910864219226148) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 1107986671322202160) (lf 1335431)) (node (lf 1286299) (lf 9664299024) (lf 1286299) (lf 1286299)) (node (lf 105565532897460) (lf 117659287601196) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241755165) (lf 1108004265991782488) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268844169) (lf 3473755) (lf 10268844169) (lf 10268844169)) (node (lf 26940786663461) (lf 123155503644696) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806492703664705568816) (lf 116560447045686) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906676901) (lf 82472901722126) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854093) (lf 13087506460) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122169894) (lf 10469605404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128656485138570) (lf 972862741059141644) (lf 128656485138570) (lf 128656485138570)) (node (lf 131407344877742) (lf 129752439291926) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650327059) (lf 684626310882066448) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973625493) (lf 95662612267048) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 90170355744804) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248813248) (lf 118760409858116) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 1153052355081388080) (lf 4630814725)) (node (lf 1302559) (lf 8264852997332330070040) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 8265006131814288850990) (lf 1548443) (lf 1548443)) (node (lf 193522637217880) (lf 81372987424776) (lf 193522637217880) (lf 193522637217880))) (node (node (lf 24740957888523) (lf 3260777) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339370061833) (lf 819740897712603164) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728707) (lf 8265105220901695832128) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 738668407435853838) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 116561319460904) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 10603528222) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206673) (lf 114359612325902) (lf 15101206673) (lf 15101206673)) (node (lf 7986913395) (lf 936857584211116054) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 85771570872336) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 105558217064488) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 1044926383417786406) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 15973613678) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 8560262135479863541828) (lf 1543626759)) (node (lf 1368227) (lf 94568200896536) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 7084369478396991160372) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 747672308155727880) (lf 942147) (lf 942147))) (node (node (lf 95118293049477) (lf 3309943) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 774704905331245084) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503909063) (lf 1008923971792142422) (lf 15503909063) (lf 15503909063)) (node (lf 1621353597059760168) (lf 9445804900524521013262) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 46732801155093) (lf 98961147322420) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416572945) (lf 98966650126366) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135158341) (lf 1044920335634071572) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 129753378816036) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945346069) (lf 79172353720336) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 6715398563727063498796) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346960920) (lf 882806692436803640) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3326231) (lf 135256305746036) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3391829) (lf 1071986467645800556) (lf 1122313)) (node (lf 1026919682161262724) (lf 100065759117336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228243487) (lf 963869283820683316) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 90169349013516) (lf 1876069) (lf 1876069))) (node (node (lf 81604190059559036492267526) (lf 878287699444989976) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884133) (lf 7084369465202851627036) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638143173) (lf 1044920334828765192) (lf 15638143173) (lf 15638143173)) (node (lf 110016382146554406048989228) (lf 891794094777827348) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 1597516) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987412517) (lf 116558836432926) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 12349300792) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443613405) (lf 14496235568) (lf 16443613405) (lf 16443613405))) (node (node (lf 119309428007063) (lf 6715425569931664982032) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558581) (lf 7896026213243641315372) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1153029267149291588) (lf 1810643) (lf 1810643)) (node (lf 3178789) (lf 114360349753382) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 7969885243834116915238) (lf 155655)) (node (lf 828746454143238280) (lf 7084369458605781860368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772715033) (lf 7896071249239915102252) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826971) (lf 1098987171132375110) (lf 1826971) (lf 1826971))) (node (node (lf 9739988966106397196292) (lf 3424599) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 864774698855563288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 7822284278442500816950) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 13959790604) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938927759) (lf 107212584878104) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763674252) (lf 100066027552796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638077577) (lf 698136016963354636) (lf 15638077577) (lf 15638077577)) (node (lf 62129856929839) (lf 936849887495389204) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 10604118046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 1703963) (lf 134704738771093) (lf 134704738771093)) (node (lf 8658018415) (lf 16509747248) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 118761215164464) (lf 7158066364012550996100)) (node (lf 10478020865789331144716) (lf 9664593936) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516157) (lf 7896017207143898185774) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 1071986464089030764) (lf 14832803997) (lf 14832803997))) (node (node (lf 80396297311661228071944203) (lf 3408225) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26940786663433) (lf 6715326497336932417564) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 123157516910646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 9529851918) (lf 1892455) (lf 1892455))) (node (node (lf 1225005488064806920) (lf 107212987531294) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 131403384971431) (lf 963856089681149980) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153092) (lf 1107970729880502284) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856946225) (lf 747680004737122326) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517546404981246148614) (lf 684626315713904656) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 11677319208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 1044925283906158628) (lf 65426781003847) (lf 65426781003847)) (node (lf 3260675) (lf 140750642741316) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 9002902921859335503928) (lf 10000375941)) (node (lf 105014031999119) (lf 83567984312344) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466523) (lf 95665028431918) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 91268592222216) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 89464347826477860678565896) (lf 1008892084880736284) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11953868503918561476612) (lf 12885819456) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 114358739140622) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 26941189333009) (lf 774706004842872862) (lf 26941189333009) (lf 26941189333009)) (node (lf 7718232147) (lf 1107970730014720014) (lf 7718232147) (lf 7718232147)) (node (lf 16443662515) (lf 1107999867609726998) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 7084261372214724771856) (lf 118209782210711) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 123151745384488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 1153012774474874918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 129756868477016) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 8707836089169320017990) (lf 9597689991)) (node (lf 29140078338053) (lf 783709905562746904) (lf 29140078338053) (lf 29140078338053)) (node (lf 12684992669) (lf 7822284277342989189172) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 7969876220142187741192) (lf 1876163) (lf 1876163))) (node (node (lf 774704907278172292) (lf 3359103) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416781) (lf 7822203199355556839452) (lf 59926672416781) (lf 59926672416781)) (node (lf 15637995717) (lf 698139315229851656) (lf 15637995717) (lf 15637995717)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 12214362166) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494649641645491191824) (lf 819742001116659742) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 64327135043605) (lf 747682760361295894) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 108862791794726) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 7084324422609508073488) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968418967) (lf 8264925065921484406828) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509721) (lf 891820483057057819) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375389) (lf 9445480653445977653284) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 972891879862108198) (lf 1106053)) (node (lf 972878684850667656) (lf 864770298393133072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953443865) (lf 963864884029259820) (lf 35737953443865) (lf 35737953443865)) (node (lf 999920077649821850) (lf 129756331991148) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 9740061028098951421956) (lf 3211609) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127005875364007) (lf 83570400526360) (lf 127005875364007) (lf 127005875364007)) (node (lf 864796144030826654) (lf 105565330604086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778560549) (lf 130851279847436) (lf 6778560549) (lf 6778560549))) (node (node (lf 711647915559436422) (lf 89620666974236) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189349391) (lf 8265006121918684200988) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044949476048404616) (lf 738675560435449868) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7584210991) (lf 10066722838) (lf 7584210991) (lf 7584210991))) (node (node (lf 7822230220957885309060) (lf 15033172003) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740197) (lf 954857684640038952) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 15570526312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210014640652350) (lf 118759604551736) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3473717) (lf 134154378182704) (lf 2483101701)) (node (lf 85837127663780156267462668) (lf 702645109854011416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 7896026214343152943150) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 1153056754939986038) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 57727112241161) (lf 7895918118056491204636) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 1008911876090331200) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 13959806990) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059465) (lf 94568939094056) (lf 114908697059465) (lf 114908697059465)) (node (lf 131404458745999) (lf 10469900316) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449698375) (lf 10403037198) (lf 7449698375) (lf 7449698375)) (node (lf 70926084186217) (lf 114359276011542) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118207768879251) (lf 6346382602065745772560) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 1008905279020367912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617969311018801217558) (lf 1107975678689460260) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3482023) (lf 129755660517446) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 1107999869891428408) (lf 13221666949)) (node (lf 999903581552459918) (lf 83570400231448) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 954858786031042606) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 13959757832) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017446539126980612) (lf 3375473) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 6641602571436743295004) (lf 11745468587) (lf 11745468587)) (node (lf 15369674949) (lf 14362001484) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 936857583674245134) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 94568939356204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 7895990176750040891422) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309215443) (lf 747682760227078164) (lf 16309215443) (lf 16309215443)) (node (lf 1108019665060905138) (lf 91270471270436) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551489900690) (lf 774698303698042896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407757334) (lf 14227767336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 13959913520) (lf 1777753) (lf 1777753)) (node (lf 3440913) (lf 130857453863016) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 9003056051943247773766) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 7896017195049270280216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 954862082686812212) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 8560262102494514708488) (lf 1892547) (lf 1892547))) (node (node (lf 2080514063) (lf 3473791) (lf 2080514063) (lf 2080514063)) (node (lf 90673421184014633310388236) (lf 6715425576528734748700) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027382921) (lf 747682759421771784) (lf 14027382921) (lf 14027382921)) (node (lf 15772246187) (lf 129752305074196) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283283) (lf 12885450816) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 8265006123018195828766) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 114359612391446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805928259766) (lf 130853024677926) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10330573028832560988180) (lf 774698308261478416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7010591510958326464662) (lf 7084360466799689891884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 972885277557686299) (lf 14564368537) (lf 14564368537)) (node (lf 3522845) (lf 7305793448880598712356) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 891813885987192880) (lf 1597573)) (node (lf 253979) (lf 954842291477512208) (lf 253979) (lf 253979)) (node (lf 106115288719513) (lf 954857686519414828) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 1044953871208480856) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432581) (lf 3359067) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583015338118) (lf 116558433779736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 96718788228421268288241712) (lf 12214435894) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241445) (lf 972891878117277708) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206178758790) (lf 954870333855924252) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 25841409253391) (lf 963856087936237596) (lf 25841409253391) (lf 25841409253391)) (node (lf 630859) (lf 882790748511567884) (lf 630859) (lf 630859)) (node (lf 909359) (lf 13959872534) (lf 909359) (lf 909359))) (node (node (lf 30238650343447) (lf 917571) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573461) (lf 11543085096) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 16510050422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8657838145) (lf 140749837434936) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 1071975465952673840) (lf 4630618117)) (node (lf 990895282651873428) (lf 85772107743256) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564861) (lf 864786791067549742) (lf 1564861) (lf 1564861)) (node (lf 193520556802136) (lf 6051171642093026263048) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1155085) (lf 3309923) (lf 1155085) (lf 1155085)) (node (lf 31338833158153) (lf 774704900767809564) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 135249460641806) (lf 7986798663) (lf 7986798663))) (node (node (lf 114358941237388) (lf 107214597963816) (lf 114358941237388) (lf 114358941237388)) (node (lf 1071961176664260750) (lf 86866519195678) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 183625824419910) (lf 828747553117241358) (lf 183625824419910) (lf 183625824419910)) (node (lf 13577380161132323242032) (lf 7969822184643240591382) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 100615582834823) (lf 7084252365015470014480) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508531) (lf 1008906378532012072) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804653084887) (lf 891803996086911014) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211529) (lf 14497218648) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 9002902928456405270596) (lf 1543577607)) (node (lf 352291) (lf 7895981166252251250712) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 1008901981559586862) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 135249057988616) (lf 843877) (lf 843877))) (node (node (lf 86321394720901) (lf 3277173) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 7822194192156302082076) (lf 15772016811) (lf 15772016811)) (node (lf 6912925767) (lf 1008922872280514644) (lf 6912925767) (lf 6912925767)) (node (lf 1621357445551800420) (lf 1107999867072856078) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605713) (lf 810734799445983262) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 891797948303196180) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 13959987236) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 864770297587630096) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 123152819290152) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 130852286480432) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 135255768875116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 1062977069367787624) (lf 13355901063)) (node (lf 810742502000967812) (lf 7084369463003828371480) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 7896161325630509187124) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 666609713886167052) (lf 1925283) (lf 1925283))) (node (node (lf 3154239499) (lf 774698305241579536) (lf 3154239499) (lf 3154239499)) (node (lf 130303739125925) (lf 8264952078723155656732) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564335813) (lf 891797947497889800) (lf 14564335813) (lf 14564335813)) (node (lf 62129722662989) (lf 140747421515796) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 99516071190661) (lf 123151745384515) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 963857187447865374) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530389) (lf 11007123492) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248985277) (lf 13153894448) (lf 17248985277) (lf 17248985277))) (node (node (lf 101715094462613) (lf 7822203192758487072784) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 98967589650476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 1071964473856475204) (lf 761931) (lf 761931)) (node (lf 3473695) (lf 9445777891021384646692) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 114362363183152) (lf 1597575)) (node (lf 1302683) (lf 116557896908816) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 1008900882047959084) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 1153040262265569368) (lf 15101305045) (lf 15101305045))) (node (node (lf 684626317392527492) (lf 3490139) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31338833174565) (lf 10201464856) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806492703664571351088) (lf 8265105215404137693238) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16443547845) (lf 675618012652552206) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 107212987236382) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957880799342247591950) (lf 7896161312436369653788) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551710789) (lf 1044920335097200652) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040935598) (lf 130851950936086) (lf 16040935598) (lf 16040935598))) (node (node (lf 47832446984211) (lf 6346364587667236257808) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025317) (lf 954858784151683112) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 828752501791981604) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 7305793459875714990136) (lf 9463472261)) (node (lf 1288046537603203086) (lf 711652311524687896) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1564851) (lf 864786793483468846) (lf 1564851) (lf 1564851)) (node (lf 123710025179345) (lf 936830095480487944) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42333143932939) (lf 3309929) (lf 42333143932939) (lf 42333143932939)) (node (lf 57728186064937) (lf 864776894657396764) (lf 57728186064937) (lf 57728186064937)) (node (lf 1613893) (lf 963875880890449984) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 747675606690611214) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 123158389325864) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 6715389548831227346974) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034097808) (lf 972862741193359374) (lf 15034097808) (lf 15034097808)) (node (lf 7986896979) (lf 7969885235038023893014) (lf 7986896979) (lf 7986896979))) (node (node (lf 118208171532435) (lf 711647908646338576) (lf 118208171532435) (lf 118208171532435)) (node (lf 30239992635415) (lf 963875879145439272) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1062940781927301158) (lf 122609976533143) (lf 122609976533143)) (node (lf 3457291) (lf 16376266868) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 9076870048736472842308) (lf 2617368583)) (node (lf 1400995) (lf 7084333434206809341976) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 819754093328646196) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 936839991085285384) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 94568469331996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430036103) (lf 123159664394326) (lf 14430036103) (lf 14430036103)) (node (lf 1621357445551800360) (lf 82473304375316) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 29139004465157) (lf 107214463926324) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446953) (lf 7084369466302363254814) (lf 62126769446953) (lf 62126769446953)) (node (lf 46734814781461) (lf 1071941933398343700) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 135250937036836) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759301641) (lf 9664004112) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669479) (lf 7084333445201925619756) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 891813891691561016) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408153) (lf 140753998184566) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271623) (lf 3424597) (lf 1108016364176457838) (lf 13745036271623)) (node (lf 8412526040113556504708) (lf 864774696439644184) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516143) (lf 117659824472116) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 9395634188) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365067) (lf 107212584583192) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 819740899189112860) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564237449) (lf 1062934733338279944) (lf 14564237449) (lf 14564237449)) (node (lf 15906726061) (lf 114359141793812) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670533) (lf 963886874261880899) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638464533) (lf 963857189192777758) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 13153894427) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753864851644) (lf 15570108464) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 101715094446217) (lf 7084360451406527102992) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813353) (lf 819749697698054188) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 114362498113606) (lf 1810635) (lf 1810635)) (node (lf 3195173) (lf 972868784883105830) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p35413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c38d51b78152037a127c43d086e18b412751b587b60f54225429b8916123414d51b389120fba8d8c143039921d643488e510e942d685a83209633031c58c51af908223028d6c397030909ae129803505d209aa8d5c143031546a60548110a34f02a408647738152038a3b8c7710cda1dca8d2d02b205a1c9481450d1843e4344307519982da46628d1c71714cd468624291168cab12dc30f84d28ca719542fd8652907f23cc21a884f107d467e1e5919d91da20d646f8834a33712dc34f84d30c4e163424f51998c4e127a11cc21d0471465e316864ca32b02a407051938446087407048d591c623528c8c0a9021d463e1c88184a31b097c168802687770eec144518b890a128a8c4c01d0cf5461e364871ca30b12c403284da91af233446b518386da112a8c0c25d0d9219ea8bfc28922fb42e43da517b8d9201ac14b517981121ffe3ff88db91c61eda412c8db104945de36d828722eb42e445c482191c220828b9c08922e3217447087b4a2df006c010810ea2db0b3c198487f91be21fa8b5c6bd0dc545a62388496899312bc264516791c221728b2d16522ce3db414e8f5aa2cf0ad41548f4ea2cb3d447bf82a31ec5458e129826aa2c30974364867b003e0a628afc7450c1d00e61bf8685007209b28aec6830db9456e16780af02194566743811d1d5d455e3af8780a2ab050c0c35153849a123438f40e98a2e185429440e581ca004407450bd891642f28a4d1490c71454610b8479032e09028a7c21708fa03ec121514d8eb61d5c33d514b8c76452624d9147915a22bc425424d843e09323d2c5b1031f1eb43fa41898312004c0c744ad84b6010c350839f04f912ae256843709551e8e00687a50f454516376851ca22b02b4071411580ee04523f0c63b09c31e34263d0a11149058e46f87e0822b12e42e086cb09c1020612e83dd053101fe39586a90dbd002602d812100123de2005c68504d5002609080571e1e0024090811900b201540298ea71ec63e0c196800a801304840048f7a8017443436784b9022a071c270400989720484040807f00b2016c0298f630d9e13b427584e11efe3df42cd84e30d523ddc004800b02c63d442ab85611dc63e140a1804d074a062c26381bb222916262c385f28af315e42c4860e8faf1a4c371400b801600043eb514386ea112a41bd133106d450601081cca1e7423c58e80c715bd42760a181d08efb1e5484e44c78d9e097425c8121010201fc02a80531d4e35ec19684ed09c23e0c7bf84eb0b3616fc2e085bd1efa3e1c879852502c600247c08ee31ea2050c0268027098e02c42b0860f0efa3e1289fc4b704b60144013513d8aae176289dc69b09a544e61678300a26f35143075135a26622ea42cc8a310b1058e2b180070002058a899c8e30ffd441e0a2844a900b01341d2818a80131aa434180090002441c36e80c7118209ac3d5c7ab100902d611180b4898f002c00086830d52131a3ebc683098f1b7487884ca82c71764263888f11c603143eb8162917b22f4448c8cd112144c636386cf06651ece3fd863b0f6622c288dc02103a91fc688d87f0a25f1c1419b512d8a7244ae3d787f6a253229431d50b38d3a1c0a43bd0b310ed449e3738718a1e71aac87951258d9a0a62891c25d053544860a481caa23f050c0e550978c46425a88ec467046d446e47488a4a23305fc0b6802682f305a40bc8026a22f0b3c19b51159ef244347b142378c4e08da889c6cb222312e4270510f89721b3c270510d84ba1b3c14d510b88ba12a242ac8550f8b236c3e2510988be12a2883c6a921e543ee10e90fa90e723a443948c791b6231a882c62108ca1e0a881c8e310a544063678298a1ff002c00086870dfa132446388db10a9220e4748882a1fb1f4c45347af8f5e21da40ac8e51029222645788888f5b1eb444350ed843a43b287dc45d047143e642c88a3100543de22d90d2898f002c00084c721eb176442988e3111d43b631490eca1e7002c000868309921b74878c85311c622ea877c21f0446043a876c46b047143ae4678736a1d31b1438c50e7859e0cca872c6610edd438e33686730e31438633086630e31239e362876e919f239c47488cea1bf020c72448d18f5e234286ec70b0f11436e22d84a2a1b3106484f50d787f2111419d50d584be098422550d3859e0c1a84ec70b21391fa642287d391ca1fa23d8c7b10fa543460a5824c9057239441550cf897612f430750cd8a8616c2865c38f218d43261b690c7859e118422550c588c605cc24f50c388c20c1a860c239046a118c0c550bf82f6084285ec21f0366093285dc7fd217323844034721a132127238fc71f0cd61c8285bc0ef2149044e0898019022922ce4798497109b1ecc426481f8f66207a3d0c7a11166197a85ad0b10f1942ce46988eea16323bc40dc8d3103542be0a18026a15b087c12750ab8a96164a854c843214f23a43f850a5842e1c2c240878d0486428e47887f9915e1fe2850c8e911cd427e22c84a2a13b11d43c6909b8936426647388e91085425e2338238a12b0854061822d21270494848c7e911ca1f32847d08f182603144f8508f8186032c50e508d8ce6198c2358629093e08dc3c281730ec108de10e8175046d127e10e8236893b127c213849ca117085430b84510455422610b84730481421e202846f0939421637884490c1d) (ReplayFast.packedGroup 6 0x1df236fc6e10cae1b7a924c62d04953c2e7ac85a31e1548ee6d1860ea1af122486b5237a1e247ba8a2c0ad2289488e8f78683007622ec908d1030995481e02f83110d5e0a1a8f7c6830db5477e8ef91f2a3b30b7c1bd87bea3ab034401351c9a1c649728d6c48b231f18b4856517f8d7a449a864c623046943063648296a12b433c92448e9855645fa472c21d2181238e22b909491c31abc86448df8d5e48ea469c6af24b122de02a9236915f1c9c90848ad80b247ba451c4b723b122860329206913f12c48ea489d80ca488a44dc491239122660a2918e909f05148d6400b84a6002a115c2150455090e10b824284df094c137426d84a609b2116c215045908be10a822e844f08541134229842a08a2262c4af0989133625784cc848b085c1224241842e090211fc217047d0a2e12a828a850b095414244db8962136a143c255050d05064278140814f213c05347fb909e1fea3f7c84f0fdd1f9642787e48fab22bc3ea486f915e22b2420c8af10dd1f8e45787e29053210441447bd90821ef23d4c8a30f51224e451889290c7228c43147c791461f1a3d3c8d30f4d21b6469886c9023234c40847d191a61f42416c8df1059203e46f880e8f8323943e047bf91ca1efa434c8e510d120ee474883a906323a441847c391c61f0a3cfc8e10f3d197e45b865e8bf322842fc4897913617e241ec89d0bf120ee44b85f88fab227c2fc47c1913217e221ac83d08691efe41d843482831f540a040a78f82029a3d3c7bf014d00363d3800c8f3f1e7c00647a98f52003290fc21d243d49be3119196a39f177c8e751f380ca47ca14dc25d053509ae344826aa28b12ec8a24039857200e286dc48521b544ee25b913aa12f087484b414f8442053a16cc25f05b10a5e12e8296852b097414a451d89761472119c21d046508d610e82348477087411d427f84b609fa13ec25b04f909e612d827884f7096c13d429384ba0a4a269c4b709a50dde13083768aab12f42aa427784b609da125c21f0495094610f82508493087c124512580ea44928f8c07523e1443603c910ca4db111422083f0a4d706ac01351e181fe009a144c6af04aa495c144430b82864782182c30508760c2a934c06d2221499e01d91d6a2f706148bbc02101bd4326154917691bb2374431432b8912432214cc06b04ba45ec364832706560a62932c3790315498e03591fe901b21044065217855a485a930c5fd0b850a6614c925f87a2112a91dc2a924754976362876ca2ef0954189872b22ed496e01d915d21e2475a443c5f9110e16c292cc2ad011e495e8ba86dca4ab027c0088110a24b09741f69124a4a71a0c8dd52518f46217a3eec7dd034d493e12e83df0d9a0a528ffc25d23fd4936453887d91ca21f28ebc4af0d06475a925c7e9092948f6258923ca493457c307814b0aa9162e03c910e8af7162c2bd44cb895e132a923c6810db9491612a8288a42f09543579216a4871194225524182360222880c25d220148fe01681e7011548f62d184daa4771cd436f51dd84aa477291cc5f9110f221c46f889aa2030f7488052378d5e47ba91ac0ad0c1d48ce0399110a4631a0c354872b0db548be0908088a45b1a048dd43bb8e861a7c1dd51ff8d9a47fa36cc6d90f7946be8d787bca457236c0455229827e07740d345778aee183a462c8e311891f2647087c8a4230b9c34385252421201e4038364a44f0b9c29280ce907323a441c8434a3df095415391eea44b1d0c3b65223877247ca42ec85d11c222342ec459984ba44022cac5950bfa16623eec7dd10822252910c69322d5487e3138234a43b1a4c90dc6bf0dc520862228330900f2084403521989060fbc21c84a28fb323843ec521787720a2290ac3e1039d484e1d085870ec1214e1d0842487370e6c1c8844a811f095404745dd90a6158c471888f0bb9484637286fca41f0e840c4520d8cde19c4013520b87a6112a904c30d0221481e25883c523aa47cc8efd1df10c5481602d86b6a4071d1c22543e587ca0fac22548b591c622d432f48dd91462372900c25d05310eee2c683a10ec1023e35c83ba811b1b9c3814001811a000404751ff87be0a628fec4af0062132a84ec1f7213947ee35e871c8b7f16fc30751f98fa61fca8fbc2d70895236e46d8852a3eb00c48ed51f384aa1aec14451f18d8602028bfc25503be0ee48bf808ca3df0c4414351ed861a045a8f5c04722a91ade25886b70b42136a39ec5ab0e7a1da28f4c8bf0db9479e36c880ca3cb16140c351e3a206217a8f0c3a10315477e451880a8e4719cc39145b98b7216d430751dd86260a1a8edc4af0d16158426545cb8e16289a2e4c5c90c06172a8ecc7430d3e19ea8ebc563099523061e287da8db3210446086d8a3ab1adc2d584da8f7746ec02d88bf01160fde45187ba87eb0fd421f83f6a3a700fc09587728073094c01c47db84aa1f6a8e8c013001e072a466c00f03991f6e357806105110ec646687da875b0ec421c83aca39f187c8e6c62b0c99440603c9100a39700fc04f801901c5074e0e98ee503ce3e3a0e9c1e503d63bb20e7c1d30036073a8e4c4092385471e8e391c91eb60adc7c851c985760b0c7a951c79ca6392c15c8e44a38b096c0248276a38729d42078c6ca383050c0c251bf8c3e17ac32651bd8c9e1414328481791a6205a8ddc6ad0db915ee2bd860ea373)) (q (ReplayFast.packedGroup 6 0xc8440f853aa827121486c54118f361e043c193398d324ce4381540f8f361e0aa06c28d0841502e3a4855485bb0b741c2540987ba01d488f540788b24e1aa02c1a10f1e500e8518244a25f03ac8975401903a0c829ffc07505254ff634e8278903b1fe440e53fb86aa09941768433070d4fe613c86a10d3a1e129fbc2cb06860bc29fac46b0f054fce85093c6a7e311ac11b53eb8f2a4faa9f7c62b0ca14fb634c808ca7d711d49f4c70b21d54f9e14691b2a7cb11d43c553e3881245a295ac48325694f8644485b0a7b703649ed53df89024f1a24bc40906be125a9eec70d0f194f6e0698026a7b30db41d553d78c421e029eac5170a4d4f4e3119097093e011c06a8165004d4f4641a87f4a79f1b2414a53cd8c46127a9e5c071066d4f1623393c4a79315340a7500185424002440c7ef11014f1e385878ca78b188c9b553c386024f0634e827ca77f116c9c353bd8a9617129ddc0db21d90f2614183c8a773036c11953b78a7a194a9dac62b0bce193a9d9c5170a754ec60bd83aaa75f01c401353ad8e1a43aa9d5c067022d43ae875878ca75344ac29d53a78c5a42f29c4c76706d64e229d2c45f270d4dee246937aa74712043c593a1a146090a9cfc8770a6d4e7628b9394a7371c5c3c653998ece33829cbc15904554e563c688770a754e4e05b90d2a7230ebc2228302a71f0544115452b8a2e14aa9c6c181093d4e2e38b8aea9083210447847d58faa23c29c4c83f0f1d4e1e24284a88aeb15d430753858c4649e29c1c7670f154e06301858ea6ff114c30c80cb26fb0584117537b820e463a9bcc107066d4dde3618294903f207c43c537590da1fb2444c88911e14dce3508278a6e31474307536f8f3612aa9b6c79b09514dae06d82388fbf1f4c3ef53698f364da284fc4830826427a9b4c48322114d9e0268276a6cb06443b183f2a6c7188c87d536181f6316a9afc62304714d762418417094d4d6e1219359824a4d5e3e887f6a5db122492f833aa2e3016435d808b22e2136a3d3c68f25d910d60fa91b088231a5c1e1c04304f50e0697e838108210efe02a811f01090dfe0f2837f0ffe0002170c25309621edc3da91332172459c8b191f309b60b8416e83c3077e067c21a87a30a361e9a857c06f215d4d5635d8286a6a71d84921c36d24854d46976812122f14d3e0a28376a3c301c48f0534d8b0e20129a5c02f024245e49935349a3c20cb40e38116a68f07ac004c08b00120002915c03103d648ac8ed5345805a48fc46d91d6a687012409d52818ace4a029a0d10300b2095401886830f46132c264851b0c3214ec41ec7af107916060388580a67f1abc36e533d86f209b299dc6af22b94ce633987608633117425143178d0a00bc35780550f6e1ed489990b9001609b445b92bb248a0dac2298317063220e440982f0a66f00b49665335809209ea999c80b07ee0222998c2b30d1a0e0c04287ff04d94c160269304a4cb1a3c932532f8c5e42b2996c13901c94cae3a38376810301d40405329809a1a841d2827ca64f1a1497653258d46014426952d787ee4b5a991c6ad005e4c863429312a63f0b64225531d8062022a98dc1470aa94c6633986630ec14c5e34286a90e564b64976524180560154920531582860e740c553138db202228f4c3f723d14c460f58000a61f1a0c984530d8d1e4b32985c68f22c60b6c3b953098996132430c8543260f14ac436883ca3bb1ad48ee53058d2e4c0e1ce827ca6031ad445652fd87024bf297fc68f09914be635a802b02364be297ec68d04d920de1b683f2882320dc20852fb8ac64b2a97cc31b25ef022497ad17d050d4bce03a92c8a5e30f6421152ef8d9e0a5a17dc39905f54826033812b01524822976c03505c6458a1bfc03b06fe09b2975c06107724912974c87f112d4b9e350827ca57b4af445d52e586da12241f952e38bf6171a970c66104f54b7e23090d2a15705ec85541af835e053a96ec69704f54b6e154927d22ea457296cd13311761b6a96bc8bf0dbd4b5630f859125a7180c32652d1807a1a3c966837f259f216c3d5826ca59b158c26545bf8b7a16fa17dc2fb04ed4b2e347916321f2132a964c6c30d2e4b1e900829704fa0cac13d52c58d4609f2961c6a304f54a7e341929e90bb48f42d1885ca4a304fc051803324a14b0603481fb013d4946258925124794afe0218276a57b44cc1365265807a132c136855724c94aee35782af050d20ce41983caa5730164157923ea50b42e490491f300424a12904c6bb00ca42e49048286a56f174450f51e1865a1b2489150c1828647848d84581865a43022bbc5810aed48f6031923ca56b105c25152b385f24a8637592a0a563120c25252af8b4e4ab631c87c1114d4aae3668296a553175451052a785ae19ea952c58d09a54a8e2048a04a54302ac16c529fa4ce43c436b529d890e12a242ac687014600dc17380cf10aa132294dca9f0baa338294cd0e122d54a5e34886e2a52b0cac21152938fa6422a948c43b04714a3e1e981d0a42f018490b528d8742163a2eec5dd24cd4a2e3639110a513187c2c85287917246ea942c3b303a14a0e0b7814ea5031a2c265527f8336136a93ec311050d49ee21b83f8a4f3117424f5277890e092293ac2bf1ea13d5624582489e173c2c7aa5273815a0382938c36f029d497635f9224a4b30dcc0a746e186b2) (q (ReplayFast.packedGroup 6 0x20943e183650e621c9c7118d231c2213b4702805b26a11f0e2248443290e0cda002c4490886248c1998337124210f41838223043e00143dcc119021d00160268223044244fc1868029000a1ee43e14cff87ba47423dcc7270446088489f80890f6e1ee4881882506ca0b9c68b8d090d0e4cdc2648d1d2912522c2818d1e8f87348c6fb82e7171900161118221227e001467f80010f6e1ee488187c3104a36a469192271bed36a602d872706ca0b9c68b8d091a321a1c99b84c91a3a13aca444cff80ae016c1118221227e087c0eb8cff1b5207340e58dbf07ba355c0f28dde9b7f015c6d491011b7e16ec0f281eb1ab536a639386e51a1636a46b54dbf8e4e1b9468a8ddd1b530b9c29290fe99ff015c02d8d5f1c0a35cc0f291011bc5209e0148d211a1e36ac090872706ca208c41388c507ee22bc6d0804f1a9a00245f0c221043e075c0f281d91b3e35944a7c3dd0395248e491894f1aed2e568d78088929f253c4918b951c420acc15a82970d8633f25cacb951246364c690872704d620044128be10446087c08b8d2e972b253c4918d931a42343c67282b3087a11241838223043e36a45c4494f9a1a2484022843d08920c1c4918d930e4e1b946908223043e253c5ca868904d620044638825115e1bf4a448be119fe34e25f0c315023a0d925cac045171a36824a7c045129e2e546d0494f808a0ad414e894f0a4a37cc4a38db4971b14945c649239246364a4a3c6c3052d248e1118221227e24840268043087a11241838727128e345c6728d090d0e248c68882970d4e1b0c68f82c12909248e1538922928f0b9c4a38b958a4a253e38b8be0928f0b9c3938cf5128e36d414b86c31be60b045ca494786260a9c5c449238446087c18986b500b20a1c4049103266e347408b8d070a6a34642758d1a924310f422483071292248421e8449060e08842218223129e3484491833304ba255c01349239a42088411189471246389c1898dbf04ba009c33782969247251c111821f022e08841118dd504ba009c25b89229b530c5408b8d069a4336a4a468d209b530b8c1738da89bab375418a83111b81375630686070c02182c6998313226d350e111821f022d253e21e8449060e37544a78d12924310f42248307124237546898d43129f367417482210446253c2928dcf1b9612dc013825d1b6213ec67882a1125d350e21e8449060e25261108223292524866a1843d08920c1c110822312420b9417394931a1d24c6111821f022e43bc186811925ed24866a1843d08920c1c4a48221044647b4490894f291224c46fa8e21292709ec12d8667004d24c621e8449060e24c2a48c45112a311cc24c494f8442088c4a78951004d522668d85251bd9248622482210886088c10f8331128e248c01389212912253a491c21f12a2248ca44c0fb1a72149468349318442088c4978931004d47b621e8449060e25241108223096e44fc013892f1c061404710ce21053a0acc6774e219b360a9c6764e039c060ad41548d9a9c07369c14e8dbc9beb04bc8774d43887a112418389490442088c6908dbf1a86009c12d8da905c60a744974d43887a112418389491b7e3484111821f096e12e46fa8e03006e1aec03294891b520b8c347829d22c61ff485c927d050e47b46a14cff825e04324a4c2210446097401386671292348467f827b1b51383e02d86ad0d0647a40444cff85c6383ca488e2129260acc2838cfea9270b8c4985491856a24c24a4c4b709722524172868912a2524c68b8d19007a5254a488d1ea92b199c8b554938cce12dc01a8525292645ac6f9549385ca12e425b8de90d12524639886ad291f0ad496cd2d90015252633384b712920b9c4a8852504f636824a4c27b1a1d251e11082231292251c013548d85ca343aa45c25d0442088ca4682c119ca010ca45548d84460884354825d290a522e01394898cce09eaa43c11921dd52161118221227e345c0148043009a339468492230db6159c45f8d2507ee1a84a4181e529023452a41c223043e00041df8119021e341a8abc62508ca455aa40c39f04f151fe065822ca8fb097c12e8330a8f7189c058860ea8f3185c9cb5477a1da011ca185475837e07140135473842a185c3e054718a9617842c8546f85aa0cdaa36c6150a5551ae3ac875d0cf551a61a980830251516616580f128b1519e245862f038e0932a32c66d0cc21d82a31c5150a1a1b0488854618c2e5132a2fc48b03660922a2ec62f036a092aa2dc62f036a0932a2cc34108fe1c5c85a54578916070c12454558c2e5134a29d0fd0c71514630b944d289f43f431d442984860bce3f8863885df0bcc21482eea89b115c061822ca897121c3ce54498dd21472a23c46b0f0115b62a185d30ad9500e2409402a7eb18a49fa54318c5250c2a20c44f067e5102a22c6a104fd0ce631490c4866b0ce42208334a88705d490f541788c6505aa20c2cb05e150fe2a1883aa87b1864983543ba4da0ccaa1cc1b9041d50de34b827ea86b0d6437c93eaa867188c862543188d6127aa17c62b0bce1932a07c621281d50b63668294a85715440a7542988ba4ad2a13c45f0f364d72a12c45f0f054db622f936ca80b12043b39404a847116420c84a6a84301c4149541f86860b2c37c80cb05e1507616582830639506e386941989021e32a0bc1730465505634e827a903f) (ReplayFast.packedGroup 6 0x1b1c89341159af60b040028449044210f410e8223227e0c0408a8d0f0d0a00bc26688bb117e44cc1fb826d29060de40eb81e103ce342c684804f238113361118221227e343c34291bb1a32138c68d41158d360b0446584cd0229248639a86de919704841118221227e1a6c16088cb07ee22fc03f808d1b55232e0158221043e002404481d703d6078402c8d9f1aca253c6cd44cd8d0a4c9c89a84cc822b00ac160932726964c5c401805b00b20fdc38181150dce38123e2cd7b0f8a0012464c8c90d921b146e248c99c561b346e04115822a1b1c3658e2a9187016c26d47c591960b043e287b707ee440c45f86df118645723e2c8cb058200c446486831242440c45d923122ba13348dd86a70d5e248c08a8d191c0a38246db924107be478469d41158b9e181c3058223222204546e285c71c56349c9a492411a8d045608a91271a461f146b94923a24e378a490c2c100621a0c93384cb23b6155c6be89230242002404481d71242016410e8dc3241e353a490c921124708746848d25074206240eb81f70116015c6854921843a087c09080090112075c0f0805b124250240c483a11ae924866ab91011a9123de110821d009a061a465c8c90d063394679803711960ad41548ced19de23dc93391db19ce4ca468148f7a3fe341435585cf0c0e182c428910322ce22ec36b872b1a021b240408ce90b8e48f48888cf69197232c35586af1a0a47fc67748cb806e1a0c110821d0dba496c45d8ce7220644cc26591db0f4e155c6818ced074201340c648c98d06088410e82bf11921b7492d88bb117e440c89983f71196339467380370f4e132c8ed8ced0aae340c02683a50319232615f86a70d5223dc3db9127119123de35786ad057e088411191032266499c46186df117e0fdc4658ce519ee33bc67387a704ba33b402684b9004d232e01881eb0012520a464cd011a4600c49a348c38d5e1aac35486a70da61cd446188c9224e3402464d1f51192449c71448c991921dd471748c98d321d0c3ba8e2d1b8e231637391809187173c41148558ac6245a413c2a31b39208e25b84b90a211f1e110821d0c02182c0c3928d03091f160f080088f73088410f85bb03991b6634186851b9601446ce44cd8d561b721b3c27106010d9615581eb0115033e1108223241900166bd80051b21021602b81d90109001621e8449060e24840028ceb019e01146c082e706cd033e0148ce5008a010c0208d171a42343c68480cf1a3e141ca448c12819f0ad4005880310b2475c68d85051a3900160028d0c819b016c111821f022e0cb436c8d10800b00144908029087a11241838121019e13341b2805b019a054c6a08d43065a36f436cc2a70d7624c20a9c05b0e6219fc16086ad2625033602d84b102420b9c01480a30db21ee46f98051009e369c6ae8253056609ac3fe880110061e7c3e283f7019a054c04247b98242005236cc7310cfe0b0435686d924810d9601487b902420b9c700873105821f1c3db880910460d941868827009e355c6a18d3b240e0efc6db81d903ca1b248918d6d10530f746ef48279bd2149460847c78cfe183411086070c02182c1119103226609ac91d913f1bd21f0e29284c88f730b9c111821f09c61f0c3e38117065a1ee42928c11104b1cc46c747b99be636d416087b88f8f0b9c69c8d410a4a1cc460847c3824200546f9873105821cee96b9240899b033c09082e700fa2484014843d08920c1c39d94891c1a014439882c11eae094c99387fd1002200c41283f706ca0c346a181351a7a015426683be8e770484173807d087a1124183873a8f73016435789308e7704ec4f444cd805208744f489af11ee522405f804f0f3e054c6ac43678a4a304a067c005244210f43008784814b088c10f832d022d00562928854800b248400a8017087a1124183860d0c0e110c30084470c1642144918333000a033c15982c1057a13340528dab1c460d9c6f144cd888e182c6878d1f1a2a0d9e34b86c323fe1f0a052c6010c1a2484303860b210a112422189230666001406782b305820af41b383370052005400b843d060e048439d8d8f014a1494a4484ed1bd1029617386070c1627a40528ddd1bd244048ff910f09e2171a052c2e7043e2d0c10e8ad50e4e084c34388af1192232c3e3885910520294266473b8e7637cc34388af0a4a1e86464885909911cee35984b105ce1b9436187b91b3e377434b8687115e149433d88c3129a1cec3d047b98d86111c30591f123fe1ee434b87c38cf652043a747b98c0e135430585cd1b4235946d785250b56303a1b3c0511b4e13e47ab40cf800a24843dc80cf097e209c15a8cfd09f233e2067c7b919ca0b9c21e8449060e24842218923066e364c393802904260874111821f19ea1a1c45785251192232c56a8b430f8e216441484cd021e029630d80eb061a04640678367014a11cc22882430fe61f4c3e0855f04551ee6224844312460cdc3dc812f825e36223dcc223043e11242218923021e0cda002c4490886248c19b830d124210f41838223043e00143dc80290f861c9c4628ce5008a010c68b8d211a1e1a1c1b291632266208a462c72705ce0d9441188c5226622bc1358827904e01440228cec904f33d40218da08f87348c68082e7008a2e346fb40058892110c4918333061a248401480051a42209c34491631002)))) (q (q (ReplayFast.packedGroup 6 0x353c6e1869d04f60bfc6f88df31aba38045498e169be3095435782a91a6a344c6e88dcd24a235426e1c60b0c02164430381910b8a370c6f88df5152636941518e169beb38041518da29be336841518df29b8735741518d4c9a9f182c30085910c0e06442e28dbb1b6e36d46a78a938b46158c0ee8a929b6707ec67f92c09b1b0c346c64daf83ce1eea6c6d0b9050d03f607e87b49aeb012c8c94d61889210f410e822301c2039402483028f930884111825d00f2009a3cfc68f007a45e48b1419d8542022207ec2550f9242e4143828501fa196c0ce879e9ab7003c08b4d539a420ba46ce4d438cfe0abc36d4d2f80e2045a5cacb951bd9343e5128797142934166e78e1123ba36e2680ce051ae6370447f8e1899f7375c1538dc099ef42a424c493f8276044a49ec07925dd24ee42284949273205c4244933a11e26f2497c221043a479248fc91f1b620b046de491f854e0abc6e949118a6a36aa487c2bd1b65201e189880723b923fe0f085a322e103360028d7b1a1a04740908d2f00ce33aa002c0cd1b1213ec00248f5807a1a3c67b87a6800b33ec6c480cd1af6112421e800504b609741808e03125e23d41718df504ba3444221947d1a0e0c4449948f5843a243c12d8d0f019624e2002c0cd000a01040148d011b1235ec47a8d0d1b02352c3e2880310b2475c2828d8c91eb010c6bb40059a0235ec1118221004e23d415f86671b1203340028449087a1414682830104fa36046be86010c1612b41ce858f11fe36342b1898691ff356c6b08561130d23d66808d89019a35ec002891111ea180430585050a7a02744a0893f11fe1cd46cc8d8d0eea175c2c7893c92233624066821f123e0874488893b1bea03140778d069a0b19d433387029a03363c67dcd890a0e033267bd0f9099133d66bb82b11af92e7e6cd83111a612e3637391fa929f366c70192071b4d252622484431a8504560218948819b11242218223043e2e345cf8dff022a38440668333022e14d469e40cd971a033470686c3022a11242218297129e0cda5cfc0cd1b1e2e7c3679297000933a66ad81eb1aa52e7e5cf8b8d19f12e7e5c68d7b173e0a9c6dc4ce7811245f48ee4b9f973e2e3468d4b9f9af62e346748b9f000a45fc0158db900b202243da90b923ba38425cfcb8d019a38325ccc13313a12e360668d8f022a35ec0028449087a1a446d78301171a1b8c6808223044244fc22484430d861b0435f80cf19de0ccc02683130a06339c6828cf719ea181c300860b19f6170c2c885630b42312a5c6c5031af6370c5c68449022a110c19b8223044210f46d78301227e371430686070c02182c5cc86a70d861b046ea8de3054e35d45d2870b226d2e666bd8dc3171a112408a8443066e088c110843d1b5e0c0489f8dc504b60874300860b09da0a5c6ea8df1004e09c402685911bc60a9c02c8ab9173202245cf87b502c242e46af93011a5137c66ea8935054e378e6e08db71b8f14d46994d438666350a6e2c02b0062345a6e1c0050d22045411184490886087c08b8cf3066536fe19f834d13dd36be0028da98d221c0c33586e29aeb015499988ac99e71b0c3714ce585661e9a08ac0cd022a363a490c05b22e64812414c59b118504568bf8004819b35ec1108223022a33ac1608d8919ca44fc066802b02422484679882900b602241fb88bf1ae9367e91885351a7135d66c992311b0133ce08a8d8909d63632491c117026523de02a84eb1a7d20a6090802b0446088489f82c1043e38146f492310d0622ec45f910307ee132c00480890aae075c02c805711ee36dc6b68d57039607944144921822a3624672892119d635ec066812100560014160892309d6449c35386c91b6e016449880891a761ed485c88b6924733941118221227e1b4c4914ced9be213ac6f44921800a33ac6bd81151b12339406681210056088c110913f0582016c04483f7117e33b48dd86811bf21dd44908dfc99db33ac6bd81151b1233940668121058200ac70740cd8446088489f8d7b058200143798d1d1a2e00c46768d2309d6367c0668d190d5a016c8b988c299db35ec002872b1b3e33b2066c03109d6367c0668d1899cb36246bd8ceb0582045400286f3089210f41808ce50e5633cc68e8d0f1a4600bc2758d190d5a016c6cf80890f6a459c46180cd1a2e1a6c04640cd80b60b0410980890f6e03348818d070a624c3a679cd7b1b1233ac160811519e635d402d934b1aed33ce6798d7a99cb36246bd8ceb05820454672802b024236a46ba8cf389d633cc6d24da98d5a016c60880891b4a0fdc45f91ef09ee3682672cd7b058234742758ce51b3f04648778b8c9aeb0b0430686070c02182c91d934b262e016402a8e051b6e160469d4d039bd230446d04cf385824d2c98b805900aa38646dd80a51a7d33b61608ced09720884111825b0d3a44fc0138d17005201346848cf3290602140eb87b91a1533ce3db83f7220622fc940923123de349469186ab0d5e1b9c6938d110e864602676c2210446346467286ad00b644fc68b8031172b2e548f74ce98242346a672cd0f1a32304602d9322971b047c0908d06929f04ec877494d80ca23823e2c2b5264d04566bd822104461f1408a8ce519ea44fc67682b5264e44cc45d8223044244fc67682b50d0a46ec67b84e319f1045608a8d8092470014465c511099b) (ReplayFast.packedGroup 6 0x367439dc2ff01cd067e10f8dcf025a044a047c08f003a364c02c80cf043a088c39591dd100e202c16d83f7011200a4073408f803a033c6c8821d044636c46db8dc10e5630446cd82ff0092039a00ec0cf000a033402987c7003a01c4037873b113e023c6d88d111b6e359c01586ad011236e43da83f722ce22fc91e80fd09ee36ea047c0cf000a0074038873b0f8e227c0378053019a1abc0cf8dc5005600b46898d191a16023c6918d09129a23a43408d15077634920cfc6af000a01bc02980cd019e02243da83f7217222fc95d819f062637346b488ff1b9e1c3c6e884f723de372a0cfc00500a6033c35780cd01121ed485c924522ce1edc224844300e20ccc03780eb00fa084c10f8e051ae6340425884db0b52067c089813b09ee4d046fb489f800a014c0668dd31a3e36f4711802b19cd1cee00e8d910dce001403780710f8e014c06680cf11421cec68c8db71ada00ac04487b521724aec460830d1aba382239dc0cf019a001402987c7003a01c40378d910dce1cec4508d0d01d6033c01580890f6e1ed485c91671ac61ab426d84b11b221b9c38280cf0426227c91e85a911464aec8f9830d033e357470e934109ee37ea451c7051b22232489348a19c02347c6de8d7100561aec45080891c4a1ed46c68d5c8e7736443738005003a01bc03887c7019e1cec4518e011b7a35c44508d5d1c49228e3e3801d000a01bc029800f019a033c451880b07ee218c04480011b8a00ac01681d71a32342c684892f0d5a48f468e48a3819e1f1c00e873b1b221b9c002806f00e235744518db71ada230470448a3800a00740378071019e36e46b788a11c291cee002807100a60c3439d8e011b6e228c95d473b800a014c066873b1a3e36f401586bb25ed1cee0028053019a1cea451c00500a6033440583f7011200ac686473b9a3636e401593332575023e6858d111142349a00ec7c7003a380469d8dcd019e34646c892410f6a42e49038db7121e346469d8e050e56033c39d401d8f8e001402980cd019e3504356808f00ea2a4c01580890f6a0fdc8b388bf114634d4695923d1a7e007469e8d4509ee367a00ec0751a561c1400e48a3800a01d46c88535003a243c6b9401d8d5a014c1408d91003a227c91e88c91a0e228c68b91271c31228e14088c9019e36446f68e111c2a1b9c451922d1c25345e14088c91b2213dc8938df69a0f033c9294a938d5a033c1098d071a162a4c3db87b52206459c26d923d0a62347468d84f71b8a4c3c68b408f8d5a00140298d910892110c198808f1b8a00ac6898d071a2222dc29a880b1a46346c43186e709ee136c6ae8d1d0b42349a047c44308920cc403e800500f61ab402980cd019e364430686070c02182c10f80890f6a42e48b384db0b36369c69a8d3323ba47cc89b83b30dce073c0478d5d1a8d023e04487b5217224840478d3f03fa34da6d3c6ad000a014c06680cf01121ed48b384db0b3642e42218449066201f403d8d91043e14d46d38dd71b621b9c8f983b31aba073c6ed8921011e37440fe8dc89b4f033c903871f1bc5353e34184c89a83001402980cd019e374c68f8d41005602243da90b91a9e35c403a8dbd115b1aec4564d4f9a8200143e3807d032201ec29a8e230d9233ee8938d90922324446984b999b9a34d429a8dd681fb36f46e092311b69028e69e8d6f1a3636e4549802b01460c4407e4a93a48234323e3ca931a2600140398d3500f236c402980cf25f21f1c6eb4a93800a110c039844900f20cc4066807d019e1f1c6ea8b988f8f110c0028073089201e41988d91088f1b9c363871c819f364422380cf123e1f1c08a800500f224fe22380cf0f8e0454002891f00e224fc1608d411c0214d44878e22927f111c067891f0f8e045400280711b9a34d429a8dd7121f1b2489347c78f8e374c15d8d9c8f8f0b041598da6819f033c6754447888e1a4490d4447888e033c701811519d6001403a807700de45fc67d87c70a6a37341538db68f8f34d41538d32888f033c701811519d600142238d69054e359c8bf807900e21f1a223ce03022a001406784490886087c94b86c10d861af403d8333088e140c49f4447a52e111c22186c307f2181c7018691022a0014007827d019e33ac487839f260a182c36085cd0c02164c7068419264a353c1538dcd1aa22a4c6e84e0d8412108a487ce0d121e36c2706c2a70556372208ac0490229380e06788271be937f62248443249e4f2c8ff4df59c4236c46ce82a119e1359634d84b71b4a097430682210c0e18043058223009e1f24013923b00ea1ab46b281e10b4648f44308891227a134a67ac1f5013d045634e82ff04f5033e6fa8d7900d6033c6bd8005022a33d26fac0cf1afa0a946bd48278d2233ca067c827019e027404d8df3a3260012413c095019d1f1e69588271ad9033e3e380cf00ce01ac03680691ace35a46958d6d055235c48bf88278a6a35ca067c7c70442087c002803f019e04544138d63039a072c1f08df2904f209c0408d651ad20ad46b8411585fe04526f9c6070c1613d428485c28f8f1f1c6f8c00f007e00126e1c43d0c021c0c34c87808cef088411186750cee009a3e3c7c71b11209e7018dd3104e36c26aec6c50e391f1e3e3813101260012549ca931b011f1e27d81910c0e1804305809f0a0a141c277805300ce01ac2e287c70b22)) (q (ReplayFast.packedGroup 6 0x140258047009200e2042c60b001e364430391f122fe37f42e3910e807337b46ac8f571bc24b44705401d84b60124013400b9b1e00746c8821d0446023c0058029006200bc1bf80e709c623a2005c08f003a364400583170072067c18b8d910972135406787c9014a012c02380491a7237b46e58d551b42015408f8ced0112079c3db93312266228c6fc4039803a023c00583170972033c04287c90096011c0248dcb1bee1cac01c8119023e43bc69c4085803a023c0058317019e08841118085227e138c7ab8e111b9e36e434287c6810b372c6da808500b2372c69c811f0112372c6ea80fc862f364405b80cf04260874111800f00a601e403980e72326227c17f811909c636840448db5062e34e2005c08f003a033c6c88449043a110c11184bf00161834007805300e60cc4223919301ce046416d82ff01121e7c6ce8b9f01f9227e6e788b71b711836005808f003a3644306819f833e36e402c889e833f11242218447033e0cc244fc6af113d22de69e811f266622da44fc0cf1b221124221844712620cc2306c00b0d0612fc04784b9003a033c3068db11b9e016444f80471aa24d142758dd0913f033c110821d0446464c01380e70232096c16d879f1b3918360428dd50c1a015407e8807823e022207ec7b507ee42e445f92bb01f91836699860d0f8f0164470408581d643bc3068119025a1aa43958db900b22e52005c08f0972007403c87c9008e002c08c8d7b023e02148778d28810b201c08c84b90f92012403c8683019e047c306889f0d521cac45d88bf244644cc1fb8563010a022c87787c6900f12e43e48049008e01e405287b9100e373c450c11f1a79201e08c80cf043a13ac07282db100e015408f93451ba1201e69892fb1a7d1ee66a8811f1a51002e00e808f09721f2402480470d9e1a0c0678d910f72002c6a89231224e357a005c0cf011e12e43e4801d008e012434187b900f201f410e88a10f6e440c899928124ce201c05288c11eae002c16d932c9183033c6c884eb1b4a386c451c00b0d320b6c046480780f211242218807066e24f2403c0eb0c1a48c440348a189721f2402380490d061ee403c8089000201540f387c7014a227e30692311af51f1e02a88f71a79183630686070c02182c89b819f1c211ee6007821f117622fc881913307ee132c044800100ae075c0428d4919fe1ee467440858f8e2f8201cc21f1b4235543428df70d521b6c45d88bf22660fdc01c8001010a37740eb8cff1ad51f1e0ae826c8db301646bc437f822a3682047c01d1b22023c37386d906fe00a4018802f005a23040678d91043a088c45080e705fe3d5c6d08d4d0d36134c27b858d1aca36b44a7917524590dfe10e822306fe1f1c08c80e08f8f0dfc0678d91043a088c44f805b01121edc89980e70f8e0b6c00588a08f8f033c02d80890f6a42e43db91332206364437380b7043a1804305822301ce0b6c17f800b0f8e3d5c4a78da104ba1b2425b869b09a613dc6b2914d0b25227e0678d91043a088c6ff9193025a039c69d82db05fe01546d180890ffe002a1bfcd910dce0dfc0248047001e033c16d80d9113e44cc0058d76913f227c110821f0f6e217c044808b023e075c6c286ad09b6166c87781cd1a520764695489f8446087c02d805900aa36dc69d832d02190dfe0248047009602dc067821d043e039408c889f0f6e0224000805b00b2015c0eb8de91aae368c6db8d6d0d060dfc67f8dde913f033c6c89133113e35546d0868504da1c0c1c186991bf1227e8818d910f8e355c9408e070d321c0a3e3c0cf0426016c35680890f6a459c5cc84da8db3033c6c8821d0446373402d86d90f8e02243db91032266227c073804b008e372c6a892811bb21dd46e1489f819e364416d82ff001636723e3c21d04461f1a36cc05b043a088c08c86d90052038236cc119043a088c07081190d5a02dc0678213043a012c02486d91b96367407282db00161ff4401916710b2136c2648517261d023e00e808f0232227c6e68dd700b6464c01486ad016e033c109821d009601246e58d9d01ca0b6c00587fd1006459c42c88a2913f046430686070c02182c08f889f119244dc8c988ff801e43ba464c6ad019e087439588c923260394014804b00920b6c6d0868525b12326356805b016e033c1098031246222ec45c910322ce228e26d852f261d227e067821d1c0a464c6ba80e5005201246f482db1b4648c489a800a811f00740678221043a087c047825d113e23244518e050d521cac47f92310d0622ec45f910307ee132c04480010aae014c02b81d71ada072c1ee8ddf03ca47ac6ab48ff819e364411082231bd212dc02580271182014c99048a3819e364410e822300b61ab404487b70f6a0fdc881913322ce22fc26d88ff1526228c00582db01cd2e66341892f09912a4e05b8213009601246fb8dab0d064bfc497c517261123fe0678d910e5614d49188c111142012c0248d029143087411188a101c2039c09688e985fe3d5a464c25d019e3644110821d044600a4018802f11461cac4608535114201c401384b70e76340a460c60d043a181c300860b04461cec91d48a3843a088c39d8daa91430874111873b1a61227e047801d113e2e623e3c0290f8d227e03888079b9e067e09690ee811f007422484430666023c6e68dd70a6a067c69a47c7805e) (q (ReplayFast.packedGroup 6 0x337c2e98cd89bff05ac0be80269bfb329c2028a9c9bf721b42954df98fd2126a6fbd0a904852e0e0768b829be7111421d84491ba137c608480269bd3059c0134de387520eac026827a8fc71f8c4254de186de009a139c2730605377e1418ebe9bbb453c23e94009bb704541d74dd98f62212a6e0c3331b820cda6ebc2d5067537567dc8f5705463da26e9c04b0a29374686a92a7089537362398dcb81de24ba6e4c0ef16c9371e1a5835717cd371602492dc9b8736d462c4dc180e248026dec04701c536ee11c849f008e1dca6dbc7e9093936d614183471ec536c68ac8f7a9b5b0dc42254dab896e12e42854da781da090a6d2c1131b4935ae2308d6a9b4b3a9c6d1c0f101de2d426d0cbd91b3f020c54e4d9d849a42b403781109b37012c2694d91804207426c7c35d06962e8a3a4c7490cf5363629f8fc29b0b39246ba8f629b0314fc7bd4d778a2a49a42854d7580d60a4a6b9c2cf08c2002c86583009ae310cc18e4d6f81de090a6b6c36306ae307a6b5c3031ad30e3c2254d67830208ea6b2c35d06c62f5a676c62719d9357e42684989abb03ac8564d578916112a378c2d30de135563fd88a29a3b118c68e4d51834209026a6c40f093935260b984630475351e231849e9a8b031ca344d4385664d426a0c6af25b5342e3c98d0a9a7f1abc6a14d3d843a51ea1b2c05906c934ee15a934a9a7311fc9ee4015823a005269bc455272d002601580089a6b0ab499d4d33807a4b2a698c03b2599086e0a4928e8433017c93e414184320502053c21b014d34ae22b8d029a5311ec9c14d27807a4bfa692c06526a9348e01d9280886b01a421a4d1f88ce4daa68ec6272719346e34b827c85f7012417d4d198552481a68bc487231d1ee622e8236885b1a742164397872e1ee233bc69f0ced345602892c29a23117ca074d0d8c52511a685d3df1a13131c31d4d07890e516a682c6150c75340e30e947e9a031874925947e99ff187424c87e928fd33ee11c947701c533b624f823901524462674c17f04753046240878a97c311940bd875f07552e7e227835709292e6630d944c972b429c8508241077a1e2a3ddc61d0f752a4e3cb863893b7119c9e9494f832e42224a4c6170c711e963d282409263100c24e492f84864d5c093491188c608da47bc199048123a63c9863b0fc2229438290a7234203ac12148c98c722306263878a916f174486648a38a2e18642fc48a18366122c1f7489f86660cdc05493ae8f770314116442d80920bfc13f43cf80621a0c3dd86ad0d0646ec01888bb1172440c8b384cb0ba6230a1e6c3cf085a0f323e4d12d047d0a6e14d824c8f8f00bc34287ba8f730514995479f80b24aea39dc69d05fa09ea36cd1032266499233bc04f2549183601e868f09950e0e034814303ea07421bfce39053a38da18bcebd1d7e0a8471d42898332066c5b4401d8442088c00e4213a3ce0a1a051c3b90511023e037811680731a0c470400b801633ac01c8df1012600140518d88807337c46f98df1011e033c303860b00da01ac04a806700d2171401c844308920cc410f89d1133a26fc4ed81991ad2359c1888d2a814b1a3c01e80a4833f065c6b140a5a5020e0c967408f811e14146c440a38262464a047c00b19d5021601e868f22c500e68c980cc8017002c01c84ed010900e601c8085810a361201cc08f0072002c06784b90f92139c05280a321de046436c8d810972088c110802704b6087407382db033d028e25c80390f92028c02c80551a65028e22184b900721f2422483311af6029433b800b09ce1b04067871d014502960058d9109ce12e401c87c91af6033c224844300a601cc19880a30d8246e2051c8a11bda34140189332811f033c01c8d7b010a00140668053003e37fc3e4807700e6028a042c00b014a02140158d910072023c68d40a5810a00bc6bb8d9100720874111873a811f00bc018821d044613e46e2873b1b41021602d80390016033c6c8821d0446029418b808509f2464c09680e702320b6c17f89110f3e34e429a8df6810b0c5c0528d7b0072033c042808f1a7a14d4708408f9b22045412e80b70442088c10f80712322009c08c84b700b6033c04487b522ce1edc88182131c2237b47ab86b325fe1a3c49784da810b016c2248443043e0ccc0428113023202243da90b9011d021669e80851b710c5e005917f1b21067e3cf8d7681fb007c8c440a59b22002c8bf805b019e033404487b5217235ec6c8800b0d2203f467980a481fb016c06680890f6a459c85c800500e201bc07e84db033e47746dc8d670a06168c6dd419f800a01c410f844908860ccc089806f09aa01f46808503027503f635986bb1b81029626a8de31baa4d52047cd9323ba35e201ccd7b001e002c224844300721b0c04780a5066e0a5a052c00f000a029410f9190814b04b46c4408f801600e43618cfa8073023c01c8d91001645fc0078db71b8225246e3408f8072003c00580cf1b220a0402c808f22fe25246ea80a50f6a42e48ee82870d763812052c00f000a011c01480890116047c3dc81e71a7d023e6c8800b019e140c8bf82810052003c4a48d3d010b0164140811f01121ed485c8d048073003c002800b007213b42788047009637b46ac8059009200a406780850f6e440c7ab930d1c15021691f8e0a8073002c276800b1af213c404280cf001e) (ReplayFast.packedGroup 6 0x370c5b780cf1cba1bcc00592949acb359470d4e5d995e0b3c6e18b6f019e2d4424484229c372f041b08cc2995f2dbc0678caf28620e84705c79d1a1932be067879d019e370c1b88caf225a3e22657c11917822a145878caf010603147248e7f1bfb38ec01f917897072e0c7f490011cc52e0e5c182af05763f826becdfd235e2f02645c61b08a231360ad822a96df033c08c8c4d16de370c72e8c8b0656386c6be8ceb057a36945e04c8b823231345b78dc31cba033c7058bc1150a49546454e5d859e469c72dc06700d60cc25b7cc4d087e12342448dc316de382e6fe8d651ee92dbe067811917822a14645913d16dd370e0678db581fa33126cfc1b727cd31360678371189a49a47ba80fd1b490e5622283950605313606783711eea31346c7cda51989313606783711eea3134245811901fa30f45b780ed1c21313662680fd1bf931361b88bc1187a322c9358db486e3363c5e08347187909ce23083a505fe08ea067cbd91b8609cc24282cf16a21bfc38086f30826033c863838f06e231348b5916122c931366e18273090a0b3c5a886f3019e35cc209841902320ccc8d092d100e238ec6cf4b5188c235ac1818601073e1e12139cbd91b86104c20c82731c5e3b2c6e18c4d1af609cc209841908c229947058b510eea0e3c020913723cd38be7659421052601d4124913e9c17370c7658273082610645328b5104e200fc1824a659c92437c0418a6496a3370c20c8119258247ec5a84c4d84e647921c7c461071e38ba5c1ce5b054639722b3c15b0ad909ce6e1841308c2110424384a122ae382c7658f8925de09cc9e7942119e63e0c7538f7f0e522e0a139cecb1eee3d8c62692db0ace09cc8b252ef89a64c940258300a5b73b2c7c18f770ace459490d87871f0d159e1cf839d1f0a159c7714dc3a1b6370a96cc66f0cea1c62968c2cf0d8609cc6e051e788c209c48f3427388c245ac8bf8272a3ff121c25351afa3fe329a6e1c461235e370a705c4610eba1c043bf4dc39b86427c25587912475370e5ec83b31b860a0414a94211aea1b0c7658e0aa40f1afc903876ea59f03141144ecb868e3b2a89ec083032e101c788913d1c954b2e30280d50169370e6e18bd8a51f0a0c62c47a58a861e92713c4811c4e50626cfcd9f1c92394c86382b5071e39128d3c4611c76469a6e4c0ef06c2068474f4ca596ca32946e490a4a3c311ec9f951d1890247828d3c367013d456e1b683eea27f329c54e8da3170a065c74f4e2f85ee112a5a8d15b082610648d38b51250244fc0338ea71c5e03b46da8b64a34f01a403792cea2b7118420984190232474494791a706020c148ad92cb16a32e8c6188a6516a2315c0cb83611e1d4b2e94092a51d4e45fc8b28e2ea34f04648d38e3b25962e8c6188a6516a2020c0cb8e40a51f106420991d1023209c404f928f227f437c9408a4d176e44fc59c51d1823247440e5809f00420434967d2cb251d4b3614e8e44a597437c9408e2f1d4d437e6da834721be29ea961c24d00de42b295dc09f1c76010411952a7a14234a2952cf631d4e0c6c7c1528f974629940418e491d970d8462b4e3b807e027a705cda31c76382c1618ecaa51b01a40e55281868e2f6293ec445060149ae14082951b0a1b0c1618f7ea4d311842518cc49b3b47ec96080690022004c6ce81d0a4cb1b340388296a4ab020c2038e4aa4a3019c04f8011021946a603391a8a47748ec618524f8aaa183a920c4811a520684713523b994a2d948bac47d22e9489e91382b705563d3a913ce47053e3912911d223055a0aac72952239eda0b0c723520f97462f5c5db8b3908ee45d2906cfc71f921c947e252078cca1b8a902c393089536763178d9ca3ff101c54e51fb849247b60339254a27b1184034809f04e244f28f5c06903a1479e01f8300a3cb118425451e1859e0cc487380eb0e0a45cc12151d7802607428ddc28f066546be24384a2a32701ac955518980d648028bcc01901c145d63868da722e7428ca0c5171a3a24b028acc48d218d43362e990cc9acf189c6b3510da85a443414980750b9145362118f96a27f065c787513d80820e9a89bc445075d369654e840f17b103f619c80fd1ada2cb407e8da4a26b1d8c6084da5823203948478e7e81fb359407e4c9b8e3e3e0a07ec0fd07f611d464d40fda25a03f40bd847502a22cb4228849b0fd23692887d24b044d36965968cd90c3608aa07ed10f1c361194887836d07561d743ac80fd02323692897c79d1f2d44b63ca8ce2a21f11d47028c9b965a33442288c9aa1ff05ec1d650f99ade03bc9ac4b9f973e24e4a2050cb9bf21eea849d1f90f7542160618e7e9937492c3dd4b9997323362626cc4d0506326a6aecd5d02493fee062909281fb087c0d988a10916112c1f986cd05a603f414b4ec388a21eea75fc61b04593af62fe85c49c732cb43dd8cd09c6f012c2c84e2f974603b459c4e2d83fa0932715d0a71c5311cc6b74d5f9abe23ca0dcc1b909be1722713d0a30481389660893650481388e3e983571c43211424d426184c2378270ed419225e090a70dcd7b065538666ec81269c2f06c49354b839706315a70ac34b1c21384e0d593c89c23044c7534e0f84420dbc8634e0d8bd2083a6f8c10b1be1382e76194211ff53826076847d0485381e40b87ec9c0b2f642018ca69c0742b40548d9c9c03))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc40b82ef05da02dc1648db5047502ee22e83b326ba0c3413284531322263c22e80cf02322a749878da10f62391405b80c101762e1411d848102a20e343e7882f032a064c40887a9058a0b1c40586d505150c866108b9f18b24fcc19051e5816e43b2722c45d25a239127f0c47b032e1f3e8f282408f631f3c17788190f6251a23e7c72f058e1f3ca344e3984ca3d4258cc0cf19022e7c5ec8ce3165a2c64610845504ca38e466887ed0df23f82740ce81238a3d4aa20c71f18ae40f29eec79527b950b6a3b8df0a84743b4a3b8cfb0ee651baa07c2cb08a61efaa04c71727655006008802103154fdea18947703150df640a87bf06fa0bb29f9c45d2539424e8498d6ea7cf11a422553dd86c63e229e9c69f0ec14f463948f7ea79f008400d8110a79711540ac83851a6d4ebe0238184a7431d342a88376a72f1e449df4d5f88ea357a8cfc47b24761d9c0cd919ea71b516c3b8538388a24dae1b1877ca197008400980e08353429c8508e1c834b114486540078352001c0d253658bc6164a590c15d16414d5e2058dc31a6d315e38b870b18ad4d560c4815b1dc94d460cd9334a6970dcc1f95349890e116c2545345a14e428497b941901d64d129a3c53f1d0d4d16382833aa683039473f533b8c3a14aa99bc43907e5437e24590de9a074fdc7038d02850311e441890a7078e091414080eb066146be8d787eaa2f7011c8bd52198366486299ac47b0ece467c69450018802329a450d45f0366400445053318d3a4c5a996c28d06614c9e1b9844aa6470b3c86993218606203e0248d1a8f9f203c3e75317808609f2191d0a72142369c2228e1c863f0c8c217831ea6271a5c182530f9902103454e52c588aa186c0b0822aa54311bc24c4e1d8902387294ac0410309354623c8d50a50311ec9e3526599c61df466251a782920dda8b8c7d304553b2e02892c4870b1fac4168384879706841e593d10481129624284a49b6b0e5c2254c098026006c04f4b99860e0c0c532c04925cd0e4627785c481fb4a047658ba2819f046406780fd08ca0e441b6848914ca08743148db4947b012402383a68723299419c83911afa30221c8ca65286218a407e8a3d091a087c23280cf02320e448b844a788ca386c25345b98b723df2532ca65019e2e7c5cc517181fa119451e848d094542166538c1f8ece337a604c79d1c3644f47cb4ab1a34e210a51ecc1f147a033c6048423254128f660f80cf147a43b494a8b9f1cfe3084558908501862f648b88a32947b03f42428465019e046494a8a3d043a18a4a188391872236d62258ca585aa33ea51ec0cf173e02dc60f811924ca28f47244c1f9b6a033c07e848528462e7c3c88339194a2e1458c8c1ea61b11d49e351d7889e0bb253dd2ff23ae038a51eca7b183e28f40418b38a613003c0c34de388ca378c3c25301866e0ccc0389190a5ff006400780e287830f043f352fb8902090297cc4650ebe18943c24b9589022e5297bc48104854b6e24684a8a5a3123495d810b00d20922960cda500860e9a842ca7b1c9204645829265210945c608c819701063c3c8b88e48a54335f47ba529581fa49ae22c918a9adb13742894c099ada49ac604528f8e0a03ac19a526b86a62f02934c0750669357e6af878c84bf097c12e8332a4ab4f441e35251a83212049d04da5874e369413d523b8ece1e3a907c3252365307e0779359183d0f0685083c10e0a50621e0c479042e429c8508243078203ac41c82c9066d1dbe3b783349cc7070c0de80269c5f296403a8330983f11e46b743c188f630441e08240973f2e7c5c9835b17ad2e7e1a98361183d296619b83310d92480207ec0cf01fa0fec7318a5906da104c6bd84651c5e18a4a1890ed074202dc3c286f32542112c2368b9e9c5f033c7318a6517312e7e6628c59173e30826cece531c8e0a8c7224d85801e04425cccb191cfd2996067811901c9296692a80cf01fa398c08c841914b21e442508a6500fa36146ce923b251e483a532cbd91c5e299252cc0fd083211940678e6322ae386c62c8b9924a229648429268a4a331645cc81190952392473f8487156203b49288ea69733046493284a91c92121c5cc8a589c37386c68652699466020c5634b199632308292ac0fd24aa108a932ce3b007e006406f4a5994b2020c5c94a7b94f6020c5db4b1981862c6292ac0fd083236d2911c44f09350c86165847f06422e128fdc7f5235f058c0f750c78ece34a42e9854303364f82712cda5266a0e9a07ec0cf01fa1e4462c94591841369e24090a7214238926d2c3a70d420eaa07ec4ab218e03f40678da71b4a3dd2863c4ab1989371e23f80f1103f1c5c28b881e9aaf0db46ab4da79b8e46bc61e481d8596431a190c0ed064220746d347a58ba61e926f1c3a90d3a378a8f2c7f502c607b28d7c34b068230228d3d0a1182145e670382f0839701bc0e5516180ce027a89fc62f04a144f68968cc48643338c23f870d064144de24390aca1bf18bc0e38250a18f1c3c6ee4b9988fe2e1459690c70fce2e62863d0a71b4d1dbe366876ea123121c86c5001a4ca0fca558cb4501862ac27f4c7ed1fc3205c1774ebfa446392c7b282af1f21398e7318341068e2e4a731cba306a62f9a72ec19103dd386e1d094309b871fa424c4cafa12204a23efc7df03e5313630d8c4c96df114475f40cf995e) (ReplayFast.packedGroup 6 0x19446946fd809a4c0a372c6e50e4a1bf202bc05703be4c7298ac04d2629522634191fc9c07380ca444d3f8e6234fa6a0c6af00b222e445f90b922ce0fdc8f984db03364c7202fc05f1a8154666548405198d545e6118c5b067e331aa8ac6610ed9086635d829d043242ec04254f788be53da109c05f05520c4410955138f2e4f92a88c45d0465084e35782129e9f367415d82af1e9d46be0ad91af1899543e38687e0aa1b11cc8a5481d81f62072a85c62d090e0932a84c0310d0e132a3ffc2e505661ffa532c39f14c948be01582a7245d0676017819ca30b01641538088915f1aec8c247a18a4a00dc3d088aeaa0f3d4c7b282a11c9509be01e826e9bf337e48454d099a124f92a82c7930c76131c608550388ba42c2a80c06b052d4c2600d9308a9ff08a4a7ed0fd0c6d1dfe22f877ea9f7493431b54f9832e11e417954f78f361e029a8c36b26a153d61ac9222a7630db420a93b0a9e7116c95a54f18c2e26f2a77c4c70c7953b607d93a8907f0b2c41f8d38a9d7115411554e980e2251aa73c47f1191486620b9218a59f1874967512d8f2e44b23e3c2bb0f8d539622e91fe9c2705a4709539b88fe4e6aa71c69319e551e622a9478a9c3112400586f3087a0c1aa08c02f1ead0b8603282e091d31204474530b8c425042942c06f2509227e01e930a84bf097c44f538988f64e229fdc45327f5430603790c0a9b313449418026a02b11ec6154ed988a25362760c47f12491386270863886370c6c7608ed906263b2218dd01506363ffaa6fc4570459537621b83f2a9b7006400780e6a9b3370c11641af82ce06ba7fece6105423ff2a6bc69f09a5535623988f69ce7123c22540df8032003c06f4e35a92618ea718c8a70c7536d66da8e311c6a04847395125a24a170a954d2a91d5d534e228914aa9a311943c248c1918218eaa67c43f086e0ea2a66c63d228e1272a65c0210026038aa64c5251d0d531e0a381869cbf0a741598e5ea98b18a43c254c3a64a143aa60c4750fc152fe057844a9acf118c6b352838a9a4a0aa5ece491efe0abc7b14d57843e355a67fc45719fd52ee6ff849ea97302dca5bc451045952d630a86131955310e30a8613188552ce379800a835f15440d74acda9662b4c1a58acca9670d5c1a08ae2942f18543098a16a96318a46dd54af8ece3302a56d0a9244552ae228844f15bd2a0e5418a810baa32d2541c5d70ba22a0aa54cd29190d529e30b86150c262c52a52cb7d0ba22e021cac4610729528e30a861312e9340622b83511a015286232946b0f095226a448f7aa93f11f4179549d818a2a8a941c36f25050f0e34e83c2835f0dbc0d7549b88e6126a954cf7b023e393a086c011001e04322bfd2a9135115d62bf8574a93332cc6068d2b162537a60238de8a92f1f4c695539188c24e426cdc69b1b3552065b99481167938c608f811d1c6152567578e870236393aa49c7f104810bce1798240a91b031c0618aaa9bef11cc6fb4d69873235a2a45c06101452a5e6df8a9b0ba22a5aa44ce870242393aa23d447198151ee1b78167029d4ff60da85e90b89456e037807122b527864f093fc9bc343546f0844aa8130c541888f6ea7fb50249fe947b171550265ef8b9b06a627ca80ac315062240524f0d40913c10c6e18d9036a90f29042eb8b7c9697521c5a5834b06ba2cc2a43c9c3138e0d144df4b4b96960d1c59a548588e6520e31d87f1048552062018b68a8ff11f4214547b867a0d044eb54478ba232eaa20c5fd029d50b62398428a83b103c20289d49b7f17542eb8cd493c336fc4f0835113a150261ab834b06ba2e2270cce190939364600c8d90a7fb0d1c19e89e69c3b428485382cf091238729f6c6271a3d4df696291f91aa14dce69587e924454d9e33c86670ec13fa606586f91fd234aa681c0cb0df2340a18ec33d06394c3e68693ed27e94956183804d278135c68a887f710361c341a482831ae24952968c3550e1a507218ec2cb06390e160b0838525894956240819724a949960cc91fb11ed495692a9150a4771f9c69b519d86d6503a8c3d1c526ce08ca1e8c44b07a20cc2895c79f22fa4ae23ffc08b0ffe458a858c62704713b1603781cc9d2f1a7413f4e798b463b121f3c3e7089533a667481ca9c8b189c2c8498f81ba05c411943e787ce263a719ce331d2e079c73c4db59cfe392408d8ea69b474b9c13e869d0efd36160088d849b430044007810e9acb010c04f4ce98042006c0864749a19e1d243074b9f853e3d5a590c37708952c6623990f8879711e41ff836b0795263e0a4882f8e960dda408c47907951f3e0789408879311ec3b3923b233a0f2238dc4550e351ec6a188165285a517a38dc61b26f91b56312858e871b22cc694431fa1620c7a1c3c41709550c860d093348503065c14040bb819e320405d8d65198a113493240fd8c4e119c06e8ce8817702ec9df832101fa5102190cce3064244f2191c47b24750c8605d832117b24efc05d93f50dfe34341b080cf18b21c34a3b8f8325ce461c38d86bd22c90c8605d845b17b20d845968cd108aa1eec06287ed0fa2049494e93bf1b450bb60ac8b20858f44ac9d940bb973e02ec7c442c589120c8a060d37327fa1dfa05dc0cf163232049fa86f3019e34349b987510c5244f422e8bd9043a2e7c6718c2108a6099419084850176329c1b583ff070e)) (q (ReplayFast.packedGroup 6 0x12dc49b84b910aa229c3e9861708ae08ac0a8955b0b9e34ac48994ff120d215633c863b132519d625c891c896f12e449b8679132623f4aa180170046039c33a86670e0600940c384b71212245c77788551f3d245e33a86670e0624247778e8d2a7a032c4a949099212175c4a986f91305242648086f9121123f633c89930972005c01180e70cea199c3818917126e18dc45387d3126a25d448c890111fa34ac4834919922e1c2c48c8955130625044bc4975804a005c0c392d9096e3a3c7d08ef10a4a25d448a49418196373249ad2d91cca3f52411c413106d12e625c8679132619d43378667003e117441186292b22528c381878526ce5594a1883a121da462c098909f0632448c23686e31d7e2504a878934aacb11743149564ab2723eca9c892cab2318a422e86750cce1e443818782a8c3120447b48238c4e1174011882319f52636486892d03322632411c4b90c4e117433a86670e061e1433794310b0e43ec0988822925f020c1a9892e926f24dc33c95911326391448e88fb0c2e18ec45387d328c2255aac8c937002e008c07190ec907f11fc41f4fe7835244a249bc679132624dc722c793133124de49b83870956106433786670dc6007c9008fe6926f19e44c987911c8a24dcac888f110de55a431d5591a502266249bc66f003e117c95a92010cce1b8c00b827b22ca24daac7c3551705560624392d90cde041c19b9277066a10ec04084a2a66f14d4757529f8f224e928e9d337256912e63338017097209ec7ab44b9a53e4b64ac084b920f2474c3858954a3a70b9481444b9ab024b6425c902d05ca1cc44aa44b9ab0212e425b929f0a1e1c944aa82e905ca3a5481191d30a6a3b1aac0c6750cce1c0c96c907d1ccb1c2c4cc4e619cc20ac473247a18d0e1e829b4c90d0bae261a7fec47f0e2e03c49ca46798f361884ac7862b2b024da433786790eda3ff47e0558f8ca2560668886f31b2618fcac0558dab1a12e47d4558d9d5e4b6429a8fbcaaf7484c2554ffd92d21d9c4c64e5f9eae397c7fe5239a4724332ab6c2cf14b1530622d957a9d835064760878ca563105c86d4ff78f2e53027f5c45925613f9e00b866704fa2514ab68feb1fee0aa47f3558b88f61f82a7fd4ff28f156263cb8970ab0f10648ff5585856a3d5aaa0c1072a81560e23994f4ab03002c867557f9a1a161ca184825801620946bd54c99f3653247dd557d8876462a489c6750cce1c0c97c8912aaf745b414c90da90471b8c4114d0388ae340aabccfa91f6e168c78b556b8c2e55aa854d4d5215225428d7c451235d543630b84512a19245e30b8613122d55de1ae892e8fbf31340ad87deaaeb21b445555738baa1fc4a6a557186a2488aab7d1470931525ea4b88a6aa4f11a43c15525813a04e22b2c1610ac9257ea9395249227257c4a58d2b122555b64a2896304ca255a471c61711c555ae31b90fd28f11fc63f88636a9db453c28b94ecaad3185c30a8914aacf24342ea898c9c8b1ee422e862906724d9c7228784aacb008c67d4ddd859603ec6ee4e458cea199c9dd87028acb15947764d55842e150c6aa94d4897b12dc25e8e44a563104c958556388ca0eaa2cbc4b7097a1d7c3128596aac31e7405d555f883212aa9fec62f27f9557604e8210aab712dc25e95598c4a1642aabc21d0c52433aaaac7e9045555261b6841309060fbaa9ec97502b6032c48055079a5653fe87e863c92eb25d40ad8906a4bf11fc2705227a44e541a6e6c15b29fd131e26386349b571fbc45144bb8c4212ec25e8daa9b2719bc92f8d928b8718ac2e14d939b2626626d5c21f2a91364e6d58d930f2a25c26e4c3631b99364e3858675096e12e4285866f0e323f6c6c9953c9b5737242558dc91b56555425184432a79555621e953c9b9312e425b850b0972007c00b84b70a2214f46e4809eaaa73b9c78c4dc9882e07eca859553128a008c00f810f131a24b44b489991b9223eaaa9c4b9097a554631585c4a65f121c997554f88820c028b6c48522d9553631686230c9d552e1728084aa9318b43075547891a516aaa2c5fb093d4936926856a8dab12dc25e86d49c6b11e471a554392ea175c4835541891a42b2a9fc70b1f7954f625d84bd0c861924307553b86c61272a9ac25704b21efa322c6451b1254d47e1553981de4bdaa9bc48d049954d63238641219d54ce22c84a8aa6311d424c529f8cde497e33386e28c8b192c6cc863f0c8a433a6e9c03f1ba5015e34180568fff1a243ff46ab8d564a7a1ebc3d724bd54be0988e3a975b1b9c3758336958719843358702957705740ac8ac294872eb455d815b148549fe85c916724fe49129d8c1fb23d53d667ac8f7d056639429c6c45d270d3e8e316864e9e2b1d7c9d84ef3a74e4e323e1c6870f853b9e7738f150b4a3eca773c5a30b423c822b2c5651dce158477945658aca158c7d15527856a549aa96c61f0c9954ae22f84a2aa5354a47bf82b91ee954a615a82b11f21549ea9282b92031549682582b12051548e1a493aca9ef1884a7b55218aae4c9297ac59b02324a128edc5eb264933d60348cf4a2bb0a9c090805925ea4612878d1db21e24572a8fc12b1c751f0e01b87c2aa3b150c974856caa37078c42e48878a5e20ea02bc8bb117222fc881916707ee1ab401891fd00ae230c26485430a2e1864443530380b600b40f2808a91a7) (q (ReplayFast.packedGroup 6 0x3d3e38b80fb280919c629e91be8b2b13ec28285948cd319c433486e29b3b3d3c6ce8f6d05423d6aa47c191266951d62d08fb4824b03bc09248118ece20428f4c19923d14d5e10b9356a8d70d7c3be53578a2e4c1a49dc7bf1275435622a93569f030b9473f4f5d843a11ac86a4df78236396224ecdf709390b8e1738f5d05c63e02173c2e905ce3d42a26cf531eca0a747ba433789120b3c19b821d08ce112c1b983751232035406e8026a1571d7c855543d8d8248ca6a9c00b0de6354aa04c337118a0cc29edca5901c3006400780e0a7a7121c9b64cf799ee090296cc019001e4b629d6c61d018a3b629bcc471067e4dca9b4c48d231d4d9e8c687e6a66f06642ea82f2a65b12340838248a3f712348fd52d98c5a385c081824aa57b1ecca9c52ab8baa18e268bc45d0c464d7c68b849ea54b15440df85c69a2f542c8518d169c4711440618e2329bd448e3cb894a91ef15b489188f6a3031e5c8c051e5a3ca51b248cc2cf12314a86167911712330cc4869891906014a4e2289555124d37666ec8128a48b429c84451fb8c5a463c00b824ca3d311cc8fd8240a3ab11943c0518da14e453a8c0c47511911e960cc87a4a24721fc3fa5119a3e2440428550cf87ba35d217ec2f705fa112a860c09b012a009a857c2a723b9428e0548047002d421e16193109fab42b47d0c437047136de1ab8db72899201e310862d08d6127c9af9477231e0934054801680ab015440343bf9a3245f41df4f9f8dce1b1c33d4ef18c2618e2777c5430b5d1f2607785170f913b06a4986369d7f04b43b9469f8096366c269869f0f093a3e37480ad0a39005e00b90ae9ccb005ca6c4e63802e52ea729c0172941098600b82609bc3005c6f04de9802e37a26ffc0171bfd391600b8e629c2f005c70b47b1802e1ec26f8c0171be1374600b8dd09be7005c6f94ced802e33b212fc01704bd231600b88c493b7005c4ed4dcd802e51d20bcc01702f1364e00b946a997b005c88c4cb7802e4f6a5e8c01721812f3600b918c9797005c8c0467b802e19ea013c017004d0ade35780590d0a0adc0178bcb248a2f340458401257a4cfa5e6c68523d12f2e3578685056e495a579c04d25912aee264943d09950fce95583f305252a16850939a8db3050c0fa80410db1227e023889e95072134524c3fd2541290e5f88af3019631ba51ec04100d2050c0e891cf0315067602c819c93331cc4343803d05ca523a4c9c7170e16314a4c6c14721a210dc24f498788a2185ca27822c92fb102c85449798a96177c2c7497182b608a24b4c3632295258e00b8489059e0db41958e0f0446538451e802722b64cb24adc26505dd255e00b80d723a9254e7888e4b03b23b924a2ca511766102c5e2492d9576290a492cd9b27a61e1248ec91d124a2f342ea8bca924b175c2e98bd0923b292452685d11495221e54188869233005c34e88c4803b005c00e8004919b004c466490d8f2e32ca47dc21107a60822443ccb7197a174c542486b95b61be45954855a97a215472982a71ed9215616082a91c8d20de20483510939199e9cd90a3229d19161fd82c48b5b0d7424e4017802e199a2cbc5ab1f55125e2268496897b0d5c9114023891606cc20a8836802f008c00b44bb820e517a25bc87f10d5008e2f88d92803f150c3098635114a4284441878b0f1216b42188886802f12dc00b801f2b12264a00fcd93124a007c01184bb097a18fc087958c897b188400b8791219e10f4a598782802f005c4c986451b25005e00b891d0b2e173c42a9369030212f242ac8550b2e2494ab389192aae18bcac98963125a429c226884312a11b561b194cc8b2f12dc4b88017124a247447d890d043a165c4c386131526229445890a1109a2514226844f12c6255c36a908712d20cac9cd895a928b249447d890d0b2e261c3098a931162213400b891d043a11d48a4849906960d5c48c840512b6255c19589688dab0d744a24597802e247423a89531232258c2268499109621bc549861512f9005e25b822512f2005c4a488a70fa625c44c1908b123205442cb40258f3a455a00bc5cf004a005caad86d50ebe06124c1c6171526451c4934979921a25e40ad898692f321549b4861728a6422a4bad293114d2556083848d222d254e0c08596929711342058498928312349bc49358c5e5502493c4512a6124963338d930a7a179425d8025003e07344c68f168ccf12dc3ce86668cdf3ef499b8fa88ccf12dc4c9958925b219bc33386e31fb63f4c4cc872b1f11246625b890d12e2102c4b149159c9e244e7c681e51dd5215625b89708cf303ac42a44b7926a244c33c8993123218ec45288732142266425b92d9122a249c69c8925234224de0758916922b24d448986791326246431d88a51332245448986791326266447484b6922b42843858ec09227244c25b86791326184430b86151a3e245249ac6791c8a264a48cc913096e4d243c8867913262464ab4863b114a42849cd958112b5246625b93bb1225245e38593b29227266433c92d90a7e54fa484c34f08fe4eb2480c7931201241e1b08083024d208e2418822920311fca8748fd890a439a42ad409254919d606d83008973065c71a44b78cf2264c72284b70cf2264c49b86750c2e215445288a721421f4c25c890112aa51e44a5859702a208ac21393c6897319e44c986750c2e) (ReplayFast.packedGroup 6 0xa1c72b80091f4a00d477a82b3014a200a01dc03b050e395c6cb8f870242047c7488eb7009201c4964403b9f82028c1438e5700123e9401a8ef5007613b47d9805b010e1edc8818d231005028e1438e57006a3bd40f281d91f2a47c479040359f8200d436180091f4a141c72b850309da3f2c7d98ee700b647c47ca80a324561f5c7ee4035806a3f0410985071cad084e0048fa523e23c8410988571122140ca718fcb1fba07842b085d8842700247d2850329c63f2c8fa8fdc806b1a241438e5700b63e540048fa51b2e028c10980710b022bcc7c38fd91ebe1acc34784db006a217c7e08e91226604b444f42139d6e3f041438e571f2a140c7e581eb00b600247d280311b2a14c47c3811f057a4c4491587b70f6a3f74881913322ce4ca44618f5f0cae1ffc30687a70ab22aea004c00910b1054e1d0842081470af47c34009801220f47e8400982a600247b887c51f661ab433b8fdd1f8213dc7e580a31ebe0aec3e3922d03d6078445c8f951e42459c03a83dd10524272051c00913323dc2004c00907ee22fc15781530cee3f74340933e80130b847c3922f1d22096c0a98009073a10b47eb867f1f0e1cc41098eb721463c8469f88b922ce1abc99285851f9648f43fe40099f0e3e54161815300123a440518f710d5e0adc9178f5f07ee4ca44a640a38f8a3ecc02d8d3b13323d7a004c15301461f1400440a39f2a3dc415b8f5f04b64ca408a8fdd1fae1a0439880a304263c848518eb680133ecc7ca825d00123f6416185811d6e047c75f8fc109ee3f2a4cccf8705821f147d9805b0d5a09740a986a30dfa3e544cc8e91005604846d7808893333ecc356915d1e4226647e595212a354576160815321463adc08f8ebf1f9616149924ebf9f661ab40a981eb000236be1fb8677129b22fc03fd2471fb9002616086ad02a626647e581eb00fe22e445f916707ee48f429a80091e42253475b499989ee3f024a6d0a31d2123d61608f8685c30b847af48e185c23dc246fc6a30df9054e0a98f86877f044412394be82a70efc3fe8e571f8220f47e882c102a63bd4016883d1fa213dc6d78fca82a720f47e88ef502a63dc4340867f1fba3f5c27b8fcb25721dd41fb8fdf117e237a0a9c1531d6e1e7c41e8fd105821cac96b883d1fa20b0477a8fc109c613dc7d98fcb00b648fa456c32d2371054e77a8153005a21620a9c15310b3395c1dfc4fb1f81054e41e8fd11dea047c0a981e503b23e5479083bf1ee2346440583f723090efe1ee910100ea48047d986c90a6a3f620a9c7fd05820efc7b8811f02a614d47eb890f1fb120f627c8fc09007538c7ee479f8b023f62170cf87033b0b8472b819d088f3ecc2778fc085c3111c17046898f3e3eca223c8031f4a1a3c02c819d1f661abc4cc868911c23f5c18684471fb1200e0ce87fd9f661f162718fc08f3f13b47e042e19fa20b847e0468980b20a74357879f21724822170c19d09da3eca0cec2e1033a148e72b82878a0e3f020cec2e10d7601940178fc1050e3a4401a812122ba1a240ce830d1fae2e347ec4287805e0b8414e84f91f4a1a3c14387b50ffa01548b18eb705b63afa143c6bb00ca42e48ee82871fb20c3438f42e180ca3f4434285231cae00d41708fc08a473f44342894d053a36547e088ad0f8a1ff440190b922ce216468c88af09f63e9447a860d0a4614849d98543107922b67e882e19d221a1435d8065053a36548be8e57005e482485c88ad0f3e3adc186812d015204440378f2124fe0b840455209805e1a143da87fd117202248b1835b0db545f6342829d250e42e49048d191d6d06760ce917d215d3afe75f812d28ee0392929c6ad24a6496c45c8ef522ce33d491e8f20aa7b079c0f08ef521463c82a62c46b298954b620b87709f43092c12485fb1f41543e1cf92e6a9ff16146cd547d8026003c0e843bd827e0ef40ed81a6a64f088465b94e0a5431224a3e92a092bf257c7ab52a189120b3c198828d08d24a8465b8221264d4a862348489059e53848a192a0a29311448a4459f8b3e1f02a6cc3fd252553362288843108a429c3e9908903ba08aa051c06101453bbe2e88eeea157178c855497d889a25f24b8c61b12e1456610f91588dcb19fc372481d86862072917c059245d4d462009350a54b1e4c69c50af80b242ba6a9c0b71aa533d60208cf49ebb18bc95248079eba201a252c45b094925e630f8978a97b1e549864f1588ca3c5298ac1f7262909be347826e9be711046f953178d2e4c5a170c29d05c10df6229837c9ae311dc6b843d189120f42985c69719e54b4622f930a81470ab40514a7b9b2229ea731c4631cc5350e23b92d0806b00d46a1474f8f262f6a1bac3750e9d52ee30a8bc8a9670b1455c454d8a9a1642a51d56f0c7146368c688a48ceb119c33a54a1a5ee0c54a0c4ea58a7a17c48cb494386d60c82334c669128519e633c8ea49db3187476c466984b6097433491649f9f1cd47e74721869a1c84a0d4ea59d4a3ad41898ea69bf311446fc5493869e3c02a02c34101e2238a947c475251d4e063e988a71a094d6622a87baa51f1e5c8a551bf8742107a7fdcffb1d853e0624483f89e03382407693589d1b114430e822a9cfb18b412642e7aa5a187c9c042e385c63a341738f811cf9370e2288dc319153be697b928f283139de77c8e7705d23c027b6c6290469)))) (q (q (ReplayFast.packedGroup 6 0x225e97c875f1bb5218e23a82cb089e24ea42ec89b1289216685390a1294121460629492907b0db4ab145f78f4e17dc7fe48299a0a202e87e9358900b12cc25a87c0900711ac31494228fff1ce4467941888031ffc200840518d91ffe53a83fd15111ff631087848f8f148c94880b48f8b059429146b780ca1adc8f1860c8f8718b41df824c8f7b06cca2f820701fe040c0bc47b1843a263430747a788fe1c5c3f047a188d652c23cfc44f251d1d2616583411b8d1cee1ac950c8e3b0a9c1598fe48dbf16942d08f348db7009c0c2818b01aa42c236cc04d1a351ace23382388d133ec42d08fc88d0f4eec56193f48cff041c19a467b9e6a3ce42d08f368cd30ad413646578cd24c9a2efc6692145176633492d88b6319a486045818cd23e7a2aec66923f50cde33483368a8b19a468b45318cd2258a291c66912ad005e3348016899319a473244478cd2398a1fbc6691ca50fa6334874887c719a46f443cf8cd237fa1dfc6691c890ed63348e16872719a43d8438f8cd237c21bfc66919d90d963348dcc82f319a40bc42fd8cd2364a17bc66919790b863348cb6858719a44ed42b78cd22f42157c6690cf5009e334802685330bf413d4297a4061e02143c0512a1d09761198235086e096e2fd824c84271c5c6ee41e586fe0a9c1598eba833b174c0f74141889a4a3a090c47f216903de2048d00814b152c2ef85c6814312349f340879d7237dc749407f8b32449202bc475278e0d7c45940558bca473201bc3e907c6112a00ac25b004e0b545e692e1052d0026340948a80033e1c7e080571ee2005401b8e5700123e94018807f117e0fdc02a8eb700e222ec881913304ba365c00087c32a963a447af80a9025a46440248111091a37c48ca80e3064a119c2258149028a00d6aa2824c80033f5c02b8f71002a00dc72b80091f4a00c403f88bf07ee015475b8071006a3f4445d91031a9e522445c916704ba1a0c6ca80871fb21aa40508fb309d63f2c8fa8d311fba3bd434c80010232048429f8e910152464402391fb0221000603f88bb220600247d280351fa21a0c6988ef5002a00dc72b8031117e0fdc02a8eb72266015c7b8825d0002421ca9e8f951d221bf46728f5e81431864018805b11860224297854302424c1a043c6c9115901fe02b8f71002a00d47e880091f4a48c47ec86c9010e3f5c373807f065a1c7203fc0351fa201fc7e580a11f8213ac7d986ad0e6a3f7c325808700123e9401b8e57006200546ca8eb700aa1edc3da910322ce14c4a448d4f118618642a1853f260e028e05b81328143005401a86df1fa1021e03f8fcb002a00d47e880091f4a1a0c39886db0d5a3ecc2758fc080ff005401a8fd100123e949188fd900fe3f5c39886de80ff00d400480370b9e232a02bc0091f4a005401a8fd10d064cfc01b8e5700123e9401a8fd11f82015c7d984eb1f9606747af825b00b2005445c88bf21720fdc68c931d245e3adca9e8e9080af00dc72b8059006a3f4435780091f4a00c400a8d9509aa0f3c288807f117222fc6a080572172459c1fb8f211f2a3464461808903fa4bd475b407f806a3f4400a86af006e395c0048fa523de34fc7eb87351fbe1dd403f4037806a3f4401b86ad088d00de7c3801500123e9401a8fd1006e021c39887351fae3f047ef85051f9643c43ba8fdc810f00dc00a80091f4a00d47e886830db63f040048fa5006a3f4434188bb2206132c2ab88b922ce005428284ef1f963ecc8788d31247a3f7477a8f2103ea1b640a188051ebd00de00a80351fa200247d280371d223f0428284ef02623f2c9298fb2802b021c00a8e56810f00d447a8fd0802b00d47e880a1002a3f5c0438f7100d6028c7ec80351fa2365c34e804307863e1c13e92c70e760bdc15f86cf1f2a3ecc1c783d70a6a35d41948eb6810f00d40438fd081473e1c01a8fd11b2e0b0415482b5057e395c7b88f5f1f2a010c39d8298802b00d47e880091f4a3e1c16082a9056a0afc72b8f711ebe3e540518e91002a1e843cf8eb6814712b47ee806b1b2e0bec14c8fd9088e00d47e886a900123e947e085052a5e3f2c0eb81fb0ac2217479040a19ebe0ad47c3408b86e650aa043c2a91f0d00ee3398702806b148c01a8f71010e00ec7af86971f0e42bc8b58fd8810f00d47b882e110160fdc4049103006a3dc40438f9500123e949828ef51a463f745328e91245e3e1a043c0351ee201640048fa500623654155803b1ebe021c404880b22060fdc431836501163f2c0eb81e503be3bd4790814309e24d347d98fdd115e1a2c26491fd0a2e18642ae9238810f00d47b882ab00b200247d28031010e214442d91670f7a0d9404580891f96075c0ef811901463c842788fb3115e166c94240878d1200ec7af80351ee20aac02c80091f4a00c46cb889d1a4a47cc790830d0766021c43287bd06ca4c0c04580891f963bd40eb8119009a050c9a68fdd0d1647f42ab818b07260e8c05080a39d6e047c7c340a180de0efc6744087806a3dc415591f3076a3494186889d00763d7c45780871fae2e347ec90af1f0d021e02c80091f4a00c412a8d950d0e542426485430c32145c04388970f6e1eb41b285b0810f145c790825b00123e942578d950a86130430c88970f5a16c46988ef5010e01343d180a101ee005c75b40878a8a0504451403b91c200d67c3803b1ebe) (q (ReplayFast.packedGroup 6 0x30ba64fd1511605309e0f08f22983f142c3658d76932f118c4b3499186ae1e7a4c5ce0f065607424c3c4751c4521de64f8771183e0002313c7cf10ee4e6a07ec45d0c4e466407e849f0db60e3ca06916c930b33844808c54930331f4a3c8b2692f725ec452411d930e543408e948492ff2a5c2f98f7c92f7429ca9c4977a13e309a4b9c3471bbd25be5a7890116fd22861b688a092db10e44504293a8420a4c03a927692d712349b4824d03560e3a4b3c62326be127c023896589161f0c054918e92c350c42ef90ec92bb1c5c9ce492b9c3612aa387c70f29d924a628b8925a29e03ec38b93a8923717cc7e648b9829222e247cc475089e4e6c19f909a91ab0d34238914a917301d40e848858e2e3fda402c70b1fed1b5e239833f295a453a308d1871ea117e63cd93be8a4f1e6c25344b5a92e3412259c5ef117105ce674852702e6185c25a84b328e638c229cc5cf0415149e2938ce88a5b104c93544b18eaa42b2257c451034233da0b9c5391322246c0b9852d110a05cc29686d70a5a18440b9852d11f211ac31485cf095e12c48768339125223543c885f912564ff42a789251f3117e610b84810bf220140c888eb226a1722494d43102ca51dc87684af09be009c054804f28ba24ac0778eaa91f314b447c817292171afc482c8ad0dc523e636b8885095e12c447c943121da1f1402784df1f3123569fa84af096243b46cd8f989177148c87648ad8d261a44a62452d82e622b423585cf095e12c4a1890ed233214b405b892b11763e6426f837f0a463aac07788f8917712d42c694c512f61bcc30a9356916714b4a1848ad9316175445d48859216175c4c2487b8096466a36bc98b0ba2261232dc237288610e421b80d701a2221212ec25d28ba05c40b287548a5b18bc2a5816d02fe14b469e8365004e137c456452d8c5e152c313821d04963f5491a83648857119c9dc425d836a516ca2e825d087e10dc081849f2882148a0c7c62f0eaa092c36b8fd482e7063c4c58ce9123605cc457842b1255149e3c98996892753bc9ef442b92f6085c31484af096a12cc30a849310761e4443393f50de622cc2964175aaea18d20b9c17319d2246c0ba896f08ea1e5c0a884af096a12c4259842b0c2a18d445288a7107621a429386f3298a19dc6f78de709d637aa215c90511aa18f44b988b1111621344a5895c82eb50c448d4173923650c40b9896f031e262c6748151123605d468389851256085c32d417399d21e5c48d818f12ce50c43cb815102e605d446a896110f6124c215892907fa519c4b248d5895e12d446a4967895e12d4a1893f102a225fc46ac613249a3bc245dd3f1121522be317932f090e43b4a1885df0499222e314854b0ebe06042f085928daf03441b244b78aa206fc0b59270831f246c674818f096e50c425784b502a205d443d86d712e512de0c7943102a205d487680b7096e2612442ce130eaa0ed4124487b8a7218444c0861912ed1fee7d0875582061d523f2d45f0ad21d5607f80268daf53ec2b5465d891a0e3c124465b895e12d42598613115d18463098984831f063c48545af8ad2122c3138249215a06f430285230f8e19622b4c10328ad124e25a84b3042e4ab20c7c18f123510ae25a84b30c7216bc452842b1075063e0c781990ad22614495819b0322259c7aa846b28620dfc03984928b5f12d425994a308624ab2249c4af09623e642c28faa831f33a40c7891b0c221e4424993f31255124e308856912361e442579431092634344b6957f0b1a3e72249c4b1096a16bc44587e5286205440f794770f22343423584af0926466c7bb461199d212c425a85af0f5a22a431c861512f5063e25884b50b5e222c3f287fb042e063c44286110c2a246c120846d12d649e40a881ef07f60c6232cc2f7243d15a62b48ce8809f11ac314869f1eda013c33b84d30d3653122b4cd010c26155c2cd865d095e12d432d8659096212cc672888510f615ac2b4815d03b24ab43c9875511aa22ec68b86d71a32139427484e71cdd346668c8e6909fa39aa68cc4ff0a02419268bc4af0cb6196425886d71a2e414c73384f520b9345e29c85f29a0312bc2588d8b1b0613946bf425b890e096c93c4ced8f2e1262674c53913210f3614183cc896f12bc25a84b3096d339625a84b3107532f63cd8650896f186429484b70ad532de310879b0c9d221625a84b11109029631580a4989b1694608455d88ce425c06a849f01ba157211cc21d093e08e48a28576931b0ecc4c64bd18ee20002457d2e90ad5063e457818f29a92bce1a6877c95770d8c0d24a658c4201524edc70b1abd14e629c899692af188c23390970bbe127a29cc53908ea1e544ab499989a251c24c6c7710ece00024abd3c710ee255a4b1c47f2729221640288850b5d22064408c4c92af12c4259870b0a6d253631686230ca114e64b793d30a7124ee2f5864e8a7314e449548b3816e43ea29cc8b31276194c29c853d11f124ee3c88997096212cc9ef870b273d14e625884b301de14e443c87fb25ed17e610b84b5096617e43fd824091eb188c32648e1813a0822467c1510421232e228909291870ee480348b9813a0832459c5f1121617942e7898b115e222c3fd9460915f12d425881990b5d22b631793bc9147020c20681f2913f11648c1489b81e203bc5a942f585ea35a2128c38f04a1) (ReplayFast.packedGroup 6 0x42be167845b278643da83ecfb91f1a0ab47b441d383a638f472581e91ca10aae7c68e4f05563da283cd1a520f241dc395907ca0f31c9c3989078a1570884883405f80be3da23f8c7f11c112f2e242845b234245b485590e321c247dc5e550ab890a0b3c52c91a10036376a736cf091cda07647a150a3860e1a74180509da742112a84dc02704d202d254cca9921261e5c54c50938f26331a843d18d0c75417631290aaa02b142c0228512a00f100c5064ffd8f3a36327f2c6331fc314fc7db4d8d8c6636327efc63300493f7645387d31d8631227ecc363251d3f4645387d3258a2df27e5c6172579047630b811c9f83185c3098b0a9f67058494940a1859e02827d2c4891f0d3e8630b8f9f8c2a2c727ceccb3018a2c4a7cac04923293e1e20f8e6f1f2d3e064db92c513fd3dc620f8e6f225d3d7e22888d482373ac408d8e889eab144c286869509a53cde33084d29e43119c24f4ef58dfe3afe98c94c49d770d2c1b18a668ddb1bb475bc0b10a3939be73784018802323a755c36317b53a4e1b1834b18b539be2008e6e9d23137c2884e6f94fa102c6314e6b8c2a2872734c3770cda4802542ca851149399e38b89fa940f4a045034e6588ea22944588b95109a33b2359c5c91cc601cc13486b29cc717f49714e578cc21afc26985109c8b391450f4e5386da0fe2722c5d7135138c623a91229c37346c76585109c2f1c5c6204deb88ea11fc80a4dcd81aa3732128c48d04a1377676592e70b1d373606e83649b5f17fc05a4d97804215449b8493186ba24c2524c44d149109a606a82689b031c043b04d4f86e64f9a672c6130c2a332a5c8d0b719612dd622092c317992b16317848d215a09340df838e953318cc6f54a6f8c2618545ba41b98bd206e248ed2b1282612144c782cf043a50c487693e702ca2472531c47d01f625724c2c5e9004e16c4a1c417582ea51b218fc28306921c3418f92a492df115484947b38f66382243bc7a902e64efc7098a210f52365c7c447a982e61e6c66f8a2104721e443d48b2928a230723d4c1730f36337c0b988770f52436ca9692b10f3625bc51047a982e6261484f87910f5228840b9879b04722b146c0498582e61e6c510877112df00046ee8d8090ef05cc3cd823919be2ca430b89848f53353c45387d3153651e463f423982e608e4a14896f02e618a411c90fb016e43143d4845f144221dc24294310c52087467d80ab1497112c1cbc397269e531401dc665007525be0b98239285205cc11c94772862059431490fb016e43143d4821d08be288443b8485059e112c48ec25f21c64d3a43bc77100023734672423982e6117c4b781730f36337c51087a9047205cca18862921f602dc3c8879b1b5e21dc5318485043a117c67d8d4f0156229c455889f102a1f440948b91123a2a645378a4b151a1be44ad491da8d22f5243bc15110ee2e04718863d0c762474a5d81811536020c63f8ca3081a3f8211cc17308be08e44b7c4a90af712ac2418e1b084108e60b99477286218a487d87a9043a117c510879b14c6121486d82cf12de427c1e883d708960ccc0a293f70db6396c039853f0c6245142bd82390a19298e6cb8e1692df1e443cd887712de12141678a629c63229445590a70fa204a454d915101062ed270bc0b719cb2e047808c549723295c0418b9094c7353c45281a9170125be4b78a63214e22947098d4e94c738246728a629c271e4c6704b778042051498f496f96ee18544b74d3da88a10b4a624cdd8e162a6248eca9719bd1ea60b98cdd08be08dc2a2862924f2247487d87a125fe14fc3d4804f24ee07e41c1946299bb24743148173090e43ec10e845f0f4233ec93b80ab14f600dc225889f07a6472c8c3922717a924763148173090e49e42a2821d144214fc69e8d95059e436c48e839b01f924762a285f319ba3dec7db83611239337666e929b1f6d37fe38593949bf737ec3f64df7851e3e0268cc40b02b2443a0b9cce1198228840b99383165105ce6678d19144205cc6f882c717011276077849c82e73304510836302e5374686b828f1ba115be2b794c49be3123440342c781de54e438582c6917322e4198491b952e246a607c0e5181e3a4a1d8c37307f109a606e802684cf099c134865e834f069c006c3b1001937be2c48fcc9a33288468c8d809bd714fc3ce8fc29bd3185c30a8b169bcf020c20681f0931701d44c54ddf8e021bfc1574707a28e341237ac7070dea1cda541c8b1089a2a0a6eecdc706c22f526edd0e306ed373662a834f1b8f4e646504d199a322efc1b08cbe9b5f36bc5c8835b17a536be1b0835318352b1659383611589365e6cb8ba106c2314a6cbc34f068e2f4a6cac48d059e119c4c780350cba0e3c1da92cb215900d60d581650069364e37c87369b1711541164d8381c246426bfcd7f13263b326a0c60f0e9a15522b7c7510add263e233898e8f53117485e8d4128bd197e3d4865e9aff03bc0788b4e9a9f34146674d418bf636ea607cc0f018e031456c4c0f981e030c58b4d3d8e3e34f269fc17101ba544269ec9931f7921d643a852a9a77328c698c1971701348e0a780268abb188c2ae4d1986c60d745e941738e3e264c7c1400d82e6003232fc1730cbd22d60b988b48f5305cc3d447a382e61e8a68bc46712cd34068bb81cc99d3121422d82cf2416436a672ce0922a2))) (q (ReplayFast.packedGroup 6 0x1bee0eb892c87030ae41c0453188c214c2090c0eb02411ac62028c968ae3036409d44c38c2e1144a51418f88ca0bf43c0413f827e1e5c620813f0f2e04fc0c784c1925224320c7c18f16e503d63588869042e145c07a87110f821cfc3b484c111b24f5437d88b4877b0d7c6a6413f898604fc30a8c48827f0ef46b08aeb08e6130c31d88b1109a252c61484c3189204fc4458aeb077a358426184730c76229485382410326521402e88a710fa21a46848ff70d62085c28b87c10e7e256462885d70ae10ef62618a68827f130c09f86170c2a2b9209fc59b098635845758473027e18ec45288a71162429c3e9884d04822214576413f88e629844818a2b0c2a342431d9485114a229c45890a70fa62134120908b296e249c09f805d077a00cc05f800c95d7130c0c78b548ae3185407a871109824f5407486f3016e53147b6875102a215c2442c4512116076c4a844c3831e130c333861516f5130e4428aea8983130c260865e992b325466481970c2638d2168c2d105a614726b0cc4115d732cc0c786150c762294853914f16e527a62028926923b240466d48e9868a35320c7c8e90f2e23a4575891d031e358462488f90bee27a26b0c8e915d6063c6b086151b061e7c1ab89fa9b072bac48e8bea9ac32a644744b2188e22c82575caeb18922c7430b87a696430cfc9114aeb91d2185431d88a70fa6229485086330f3a2a645908aeb191634dc628915718512baea5e8aea964352f45334a998c2a221248ed3bb153123a66598c410c2a240466345bd82b6319a25bc6f90b7908ce31784b70466035c068875505170d9412542338c5e12dc11987fb06ca1d541454737898e4e6a119c46302fa08ca2dec3430e6d063e317821d0c5211ac876943128ee063c0b591990f62365c7478ebe8b6b1854460428ba15a11046d78fd4823f2a6414593bf15320a2c08f92b115320a2c08f94131a0e24742da8da11b0642ba2dac48508b646848b690e121c6231448c8d611641047e54c828b090a116c474811f24d6104c68e85b5059e18cc29f8d891ad20c046c193da823f1e4454c828b090a0b3c08f845b0c6616f4a3390db0a7e3dec6c483d107ae03ac6d08f69215e458c4ee90a5137d16f654c85bd051543de87186ed228a2462590c485059e116c87b90cb164145f6005917d29c123a63c88a9905161214167811f11d2285c31d88a51c8b06a44e648e995320a2c474926b082616d2474c11f15320a2c7228a1711d1391608f8e450f222a64457946729e2289c31c88a5114e42843e9928113fa282496289b48b6b087c2da828a91d3289c47489cc9387270c4e651958e2e27426b2cd6510a9270e07d89fa8517047c54c89c31a0e46543dc94f10515465654c89c31a0e047c50b828aa21b1e4c5134e6b808a134a4e1c11f1532270c8f6932f2319270e4e1811f1cd617848869467231939ae54c89c3023e277c49e8a171cd60a2ca74932e9cd718cc29f8e6b226b3ee4ac28f7a9cd714fca6149c3823e277c89a91ed1cd6270a89ac6332269463650e8615051544d629f9134a2cf3ee47b482a91ef5443e4ee89d113b2286e30a89009387047c54c932f221d0a2e4e1828b120224a450d49c3939624044e1510f8e3e19e4145c9f91a16270a08fca9905164efc08f4ed58b321b0c2874ddba7ea18a46ed42a58f262a7a08fc28b1532116c38f84a9090e0a9454c828b08b612a4243871f1f123f6c0898eb9023e3f0c72c84ef0a6a3ed2763c71718b50a960898633054a14fc8878ed51d8e1cb48b3518581e203bc5aa510f8f26226a26ec4dd0dc5376e14b8dde8e472cf45d3892917911ae647386c50e451ace2eb8cca854b52ec887428b854a1acc54c92b105151ace54c82a5230a0a2ca098d07090a0b3c31986b31b4245bc85793011bb6463a359d1a122da1b248c4853f25510a2e8d28a99054a436c84f94670766461424282cf061a116c16d86330a7e4f9c1eb918d236a33a41b988fd1ed236840008f1721c245ac03086b9051642bc13e8dd5101246541818f57226650c4359808529fe3e6a19bd16d051a0cda8d2ca99054a18cc8d290db230a1214167845b0a7e46346d084211ad20e6c18094312329469615291850b6916f621090da8b6b2a649978109158a18bc242824d059e116c319853f27ce51dc7ca87790e02152c2de93a10b6a4bbc8f3850ca33718544744e69802639a27cac2cf08b63e523bcc7790dfe4dc28c7c485059e116c225518da34253049545185801603348bec6f31ac142d66b48300854b42d41524d659aca45928bbc36122cf0d1c62d510f97b624045d34e0394a2175c5e742a595320a94089862f090e341c8f68e029b631a4498944dd89ba1afc2e442a59532443c22d8db125523dec01f91671ed20a947c684a122c5459e0358d75256a027a8b1cd89053a0aa47ab8fb90d2e0bd413e510f95324cbca5d8791221d45762fe85fb0b89451e289850d0d2a45aa5cfcf69173e3e3289ace4f1ef60a9c7b4512f81625122892c4871a0e519c21084a2a1cb199487251238e563ef2887cba70f662cf20e0d19904d100e67bd8f171ed23e6c7dc8fbd00c200e2045c1c10115441e4808c28a1833dec7578f691eae3ea410c8f9aa16b18cc29f50b19f063de429a8ea69f2b43dc7ca8302a13b4c841835035a03640d41568ffe905f112c84e882f0b8d) (q (ReplayFast.packedGroup 6 0x3d607a852b1ae631ea07ac0f51ae615ec295811f1c061e5c2408bc501de24ba701c797181935ce09f929f0a5525ee3c98c228af703d4886852b9a0a25ec45388690c2a35cc29580f5023e15ec5a44d738af62e1a4bdc57b01ea2732295c0c70df214aa2bdc97b01ea18cc7fe80f50af6229408f813f214250643828485100515ee45387d3114a428407a811f27be15ea5fac4892305173627585cc929f26ac06589c084773664921899481eb08ec07a8adc8ceb10145b4423b9a0a19d4458884d17ea08ec4a793bb169211d4a7a4bf584762e1a33ac0f504762dca0bfc2d7066505b60bf816d04e704040828026847734144a7823b114a429c8a88ca91162213407a8bf52b06300445288b1109a04fc3198467059e036c33a90d30c5235cc1398e0a9ae711cc4a590a722a2318a5fac0f5047622948539151191d2e568fb879d172908ee4a780f5047634125cac62927ea2b0c0c7423b827e22948508c110ec6506438290a725f6064497b80eb1df21224162828d035251bc212843b079e022c291823b0bfa17ec73185cd09e613ac09a431788a22e5418b89510fce078c9224b95a116114418b81e912a1253e07a894f15bb18cc8969092929f03d45ca8add129e35ca56ecb9515ba35ca57cc47312962b3cac18af895bb04fc5ca80f51a0a22c442688a70fa6229485086330f3a2fd47c483fb1c063e5c4a8844f15ba0d7c55b4f9795a62afc1aa8b109c0734ac49393df18152e5607a8e031f2e18cc3ce842317293e5e31986150f3a34142118f9703b7229485392f703b64bec07580b703c604dc09985051f99380e09f80f50c661e744cccd99133135ce9c08b491a562ad25cad4811f2d076e45288a7214e2e543e992fb03b608a4583494f9a0a229484d90a71626253c5834cc986560df263dc79716e52fd616288a493330cac4cac4251f2e0df64a2840d238507269408b3281eb03d409f8bf5277607242eb948721da02dc242910b0f220df22ebc4850632222c21041c9827e4eec242910b0f2243b405b81c9290e0df630a8b870c6a229c4348995169107260e4813e81eb04fc5fa848522161e4430a80f50bae34741be45d7890a108418c437d86fa175c6858cda86fb1854a7c8d7281eb085c09f848517ea0c641fd910b0f22427c66481c91ae20b2407a85d71c06266466d8c7b0902341437c837d114d03d69fb813d01e907be6858c8281eb50c40a890ed016e0ecc30a86391152058c0f78195114a428485388a70b3644a44348615228a03d44cac6f928d903d64ca9419182203d497b5145a7be336a894c6150ed7342c61141c9890a39a414681c9020a0cc419a844505ae0fe43b587189993427c1678cc8a16b2cf41328b489cd31174a8191990a452fd67348bf4a137229445390a70fa645446958c009cd34a7c09f4bf5827e2fd455a8e690c2a2e1c5b4870b2b1539a673484b5169139a6242861508b60b3c29692a1020a195c9f3836906e60b84180826316ba2cf420693ca97ff1c148dd4bf597ea04fc24286151cd2341445288a7214e45445ff8d739a1632a25ffd0a118221d8c85392fb03220b3c1648481042e0b1441183fb17fd0df6415881506f92ffe4158815165e2b7c57d8acb0df20df61aa837d27f52fd65fa813e96a3383c5a886f30e02002c6b98dad05c20414a044bf5890a185468288a5114e429c85081a90fa6454497d8c11059e34dc69581910ec62fd44118d0b17fd2fd630a8d0b17e93bc669b8d2b17ed39a60d488a51a0936be09b8139007e039a25fc4bf0a210c7623b8283063921063c993df108251b26c4c61510de18d26c1c793170d35c6a18845d043a120c44f90ab27ed207e3c98b2e867b0b2c19e881e8f13131c3c44183a9fa34aa09fc183027e35863c98c5a9a9b4eec58e4d3d914e1f4c6958a5c9a1334ac065917899ef0cf471c413f827e060c676c79319a504fe0c187930f2204fc22f929d12522e1a664c45d01b619d492a951095d711fc8ce4ae5884212aa542c0c7018a2b7a3d3c6171639060e0c18c490f4e199c30b8b7b19ca178458e499994ba175c60c46ef818e5272189c6ef0a390b4e7bd8fbd06263da2157ce491dc60764787427585c2377c183830505a62f3413a82ae8af726ec69589ee837f15ec8854183830606fa48bc6150f4d06fe0df813f023e1854457863b150a27ec576945117d5060e0c181bf8c2a18ec45290a721422b943858a1b28322d520c1c13f08be185410f84870c5e22bc997824d28ce03ac07f8191037e54ac1b283fb122e2bac2e785d7123a18942a584d11332183c2c781830a3a4cac377c6ef08952bae31e88a5115221cc0b181ef02a24ecc4cc870b19b6056c9c549998c4a266248bc615225221cc48b91a327652b965c3914f18b5247648e8c5092eb076c4ba4a3d979a426a515c00f1cd125763cb8d08916711fc4ae489788ea33b236ac7990da91c863ca8720895f11e425745e18bc222ca34ec465112d015e3ca805685331a7414c43178c2e53320f2c1e5062d070623381c087470e8c902498d809234f24c1c5d11de119a6342866890bb124442e489f8906227a3e1c48b0f85256622786e0925b166c4c64009855a0022481c797130521de08f887691b3019ca8f48b5a1b60b3c24294e108b642d2442c47319ed007e2e8801e8ed307d451e473f88fe548a388c4071ae1) (ReplayFast.packedGroup 6 0x31ac3d68d1d219a32e225cc615097217542e6863516be4a9c45244b996da12e4644419381e6169c30a813f0326175c1e78975032a30ea2ebc569197e175449b8c3f265a06f445d41938c2a064c66083cf8baa0c5631a82ef914a229c8508873086108ee1aa895a83272dc42e68cbe81e7169c30a813f01e6099c0c98d05114a229c8508873086234144538869114a428411d9541130217ec6db90fb0df231ea0c9c2670c2a32a423d819319c1099e2b481951cd24eec87694311ae2034416c92b3079e3afa0cac1070bad03ce30a80f31a0a229485390a1032a173418b4195827e2e048a88ca2832717543b388c881e704fc9dd80f31a0a229445390a7214220540c9909f21da02dc0ca8b490df22d7485a8b3d06aa0bba0cac63328323be4147828d1cd225fc2f98dbf0e4e1cac7e392971f89064e30a8901032617345aa41938c2a24046858b4e81e718cc9dd845d0c2a04fc079918b213e0fec8c3929b0c7250c445288a902a2429c850816303e601f40c98b7f17a63be47ac828d1cd217ca079c615027e43b405b80f3032717345c340f396fe262460d8c532536085c24082cb29ce527ca3f863909c21d8c0c88193032a03cc45387130e2a0c54411881518fa114ca0782eb0e82099a359c75f27b1169e4bb8a070d66175430a8639114a229c85088731a52169c2188c8c8b4f18542ea8639114e229443990a10862185431c88a70fa6087c5888d371a5624dc6358c0b065630fa218c5170e1643749e385370b4e10c43e046b3890e175430a813f0c72229445490a102c634a44c58ca9150e041c9968981032251f46c880e7026601f40f886b307f655f2543c6150c72229485088730d62085428b870b150e43724c5c6150baa18e4452887321422be459786150baa18e445387d31a6e427c6414977940e087c30a813f12ee32fc58684b50c76240460388a718761f4c2468107265a0b3c69b8331131631a24bbca07027e25dc6708d05114a229c85087d3047626046db8d2b25022c0a6dbd28117f9260624382cf0d6508ee940823a92ef18544c089011652341445387d3043e185425a8d3712ee4cb484f8ce917e5260668288a5114e42843e9939b130214b46294a07940e32562ea86150b9a18d4452887321422e1c57cc51721ba4f1c3858431150f4abc29b4a07827e18546708d0b17012666a578c8e8baf122c85682490bf6175a4bac633126e22cc44380eb0b5d24de30a873691cb1d9c00f46b3820e38bc99646b19a524e6c57045d78ad216bc0de852311ca04cc02082348b9b120499b44938c722294850939b18810c5e6948b6884774e6c617413f827e124a0e3c70b1c4d04fe09f81c701ea047c11d413f827e4eec0e380f50477304c4ac8cd2838f071c07a8cb2827f03d458e80f5038e243407a813f023e08ec0e2831728ce185c3588a1d1b6e304a18bc11f139251445a1423b838e04fc08f80f5141e300c486945116110716228861708e60c5c31c94a312ea0bca0c7cd3718c904fe0e380f5121a04fc07a81c7031e041c86f81c519661ac411d9531109621bc503423b889e114456a41c5827e07140c741db914e1f4c49b418f838e18cc07a879d16f6063c7b89157294e1acc2eb94f91162321457f884d03b6249a0c7c1c70c661e7409f80f51332063c42188a50bae185ca538b0922ae2be20c7c13f038e18cc07a879d1332122424090a72142090c1208c110f1a03ac0c887630e0a435c4ca823b051e455c16a82d70d6636bc0c78fcd0bfa17ec2e645d78bae18e2503c7a70c750716246810721be44fc0e2956c8baf2c7418b8cb2838f071c249c0f51521071e07a8ced092622bc09f80f5092624d408f81c7140d124e07a8b7b092603d46768cd3216e2872249c0f516f604fc24280f5150e442c3c893bb1c16175c64a86b30925382e22e909f230e364e6698bc9182631d46aec3551c712a1e5bd8cd3163a2a0e30b8d0a940f24d450e499b955634dc5ab4937963a34dc63a41c79826514458e40f5838e03d456e489fa22e0b8423490e3123103d609f80f5038e1e4422f92da838f227c70581c70c2a24dc4028991134d24de44f8e0b023e071c07a8d05114e22ac3e988d1133622bc54389371349266e6958d73133624de385835b1b25227e705811f038e2972217c6f906b210ba0e3c615038e3fdc382889f1c16047c09f80f5091a200a44fc1c71c16047c7cb8a82838f03d470581c7126e227c0638d05114e21a407a88af0c661e749fa89ef8de651b244fc8af0c2a284c31d88a5214221cc44f8a06926f22bc08f8c0b1a0a22948508873113e4a045fc489f926e437a0e3ce0b023e18cc07281c7113e031c9a3489f838e382c08f813f01ea123468288a710d2308c56f80c528da341445587d1114e1f4c3178615018a1eec21387e10e4e35720e3ce0b01ea185409f81c71c16185431d88a70fa634ac4de41c7823e27bc4f3863b114a229c85087d31ffa071c94089e4838f087c86f81c7113e0c94aa44ffd935e34dc4f1417f8dda05fc28e4f97a8ce03d2705c0f50c5e550409f4a838c2a2a0c22786150c76229c45887d3109a34ac44b8405160d2a0e31d88b1109a2b7c4f48c00885f113c9b9842f1a1124be5418d0481eb03d44978a409ae7296c6958a34925f03d44974c7b816e51b2497c6151a162a7a2bdca5d1a5628da295c35312b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c6f343cf9a52066c1e74741999e4aac458884d1c6231d238ac92d192d1c4e16a8026831f063c58441db83b64aaa36ac5cd16f5175e09f8085199d060e205844d092902160c18add0109060e2d380850f224fcc09f80850daa175c30a897b0306207a383d15719b5175e2eb85a7827e02142d386d58baa384a2d3ce130b4e360a359ce6f083e3c4232cc19b0ece43322d7c5690b5e03fc1bf865905ee10e406b8523077e4f2234ed1f92931175e04287912691169e30a819909023b022c4c04904bd15de1ad8c0c884f109c3dd418186da060434e8d66888f18cc48d43a9827e33020e2c2d517e9064e314817fa1da03442234085827e02140bf8193038a0ea468288b1109a09bc30a8991172d0ea668288b1109a09bc30a8491023205cc4ae876717763414458884d04de0ea410e832b174d0ea6319834b1a3a25fa0e2c08503263414458884d04de229c3e98ec30c2a26440e28ab684df103c2d641c5810a12440c981191a0a229c3e98ec3027e05cc30a895d0ece2c1c04284910326046468288a70fa63b0c09f81730c2a55cc0bf836d038a2ad48ac8aec838b341445387d31d8622c442688e91595064e0428193038a09bc30a85d5152622c4426847513e2488c1a889de84df021430a81c50baa2a4c458884d08ea46043b3819302fe09bc1d4857724460d445dd45778c2a175454988a5110646043b3847509c2173459f8d1d17f6150c54c8bdd020e4cb40c885171dde4ab429a8d2c875302140e286150baa2a4c458884d08ea0ea4a7a922306a22f6a1d4c17f06da02140c981c504de118c10e8615092218cc54c83a909122e521d4c80517d10cde1a88ac884df18542ea8a931162213445387d308ea09bc9118d2b06a22b2a137c6150baa2a4c458884d15be2e5c2078926838b064c383808508ea04fc60e94f519c1064e0bf80850c2a04fc0c981c50baa46043b3826f27762832137c615038a17548c0876704de0c564028a0a84df18542ea91810ece2a4c458884d08ea138438285cd04de0c541de8c35059e2504599431596ce2554619426f8c2a175454988a7114a428424892a504dd071651093bb0e0e185418a8d051fee24044528705066e429c4aa81c5193e2aba0e2c1c5124e10145b14337985e27a45744315994227a4593419382fe021430a813f0326175454988b1109a0c5410e832b2776443c47483bd13f10c5630a81930baa2a4c45388a52142124418a92a50baa18cc3ce91570be6387c1958aed0b4e314218ac6150baa2a4c453849104df18cc3ce8b2f22ae169c66d419394424eec3838bd5077a103c4938b2682ff02140bf813f092204640b98d051162213471886150baa064c207831483271b542d68bb082ff021409f817f032609bc5024315900a2ec2137c6150baa46043b385cd0c2a2a4c458884d114e1f4c6318b5d04de2fdc7788b2115f60654614426fa7762bec42e8902832731fc0bfc7071c6103f64f38d2b136d03ce855818a810b04fc079808502e618542ea86330c72229485088a710e61e7450a84311f9a3f0c2f984eb09ee141428185571f6a3e9c72c8fd30d5a020c91b9488810b03cc09f8633032608e42ea862901fa341445588a90fa2058c0bf927921da054429f8fb70be616242c285571a3a53147df8f9b085a3d5c306803d10b61eac04282db1a8a1e8497e8e5d24ed021604288a304dd05fe07e817f027e08e430a85cd1a0a22ac3e88b491a8a2cf20bfcd05114a428430a813f047234a42e683a916d243b406a9431027e08e42e685d508ba0874319848316aa0b3c19b90db1ae20f5c0bf86310a7e15dc7db40fd827e08e42ea86150b9a03f4314845d043a18cc18a848724f243b43d08cfb1fca4bfca6592770156175c2c481d1006e531419d8ac3224d0c5609f8615047217542e68314897334346f7943081fb117409f8239043a50c425c84870bae0b3c86d90ab073603f49fb45d78c2a18d445288732142229c49b843113f112e630a8315862a272a1e7c76727c107ce6948a0c83e307cc0f881510322096a1d4c901170d064e079819309720f3c1d486b30baa185431c88a510e642842eb88a68d6718542ea8639114a428469494511802175430a863928a2229c2d387d3259e0544414845f17ee306420986b2875318542ea8639114a428469488a7137a1f4c22f85d52ad634ac4f189e508260db46ab85a713d61d7c97c83a90dd642ca2d3c87d0fa6175430a854302b625c4a3985210ad512e60c985d50c2a18d445290a110e6229c25c85a70bae175430a8635114e21a43e988a5214203143dd84270f1a1c148d089ef1f29169e0c985d50c2a18d445290a11a52169c65489011869169e0c984b90baa185431a88a510e6428445385a70baf10c459745a78baa185431a88a70fa60314967882912e205442d391071905169e209883d0ebe247225cc5d50c2a18d445290a11a5221cc45385a7097210c450544b98baa185431a88a510e64284453852d0bae55ac25c45d78862280a2d3ca27120227ea25cc431137512de31a88a521424e6c5764193827e064a1e7c13f192a064e51087a910ee303a079c5a70c2a04fc07981930972175c1e78c89096e30ecaa085fb2502347c4758c0710d21be48f244b78c2a18cc952870d11de23c4468886f096e18d460393ed110d175e6548cbf1a521d9c9a8819b11da) (ReplayFast.packedGroup 6 0x207462c48d791ae3342474c2cb164224e48eb48d7984250d4671482190420fe2464c46b230d1eae3d58ce290b7105442d48b9813a3832454c8eb2735228e3b890850001228628b943e90bb1c5c9c4485782f20822090c12128bd208e4118cd08ff7036c3aa87fb036228f211ac1710469208e66281c11046338a3eac5430faa0c8a411c8571146204c45083fb10ba2ce441184090a622d6242ec85d1c09228e42b93bb10b122869dd8bd9165a114402b438d88ea0e3242bc85719c5216e24588a090af221c42d885686430dac1fe8320913f03ac3a94887a7e20ce43f4c79d0fd121ee1a8937290d71144431c79513b521763ca92a101d6429242dc795085e308242ccb2d08a22bcc62c485790d62b6c1ac93ea909f1c341a6903c904b51943eb48239672100c5b24813a65a123408381ab0362227a0b3c16702ee009a408c629218a4fc43f4d3f5267234323d6c62508aa11a4a75822d02a202dc2c9877521a51eae3878c5884b30d7c1a68ba284af095c12c88388f4f1d9c53e476f8c4232f23b2c0a9022d1d4e28b8dfe898b131454f47418e1a145c3a04749842a4dfc2a18daa8e8303ec9ca46b98d720002396c35d03491c5630f85928db7100c53e46d588ea1f9c3e988591c411b4621d8ca48c8b34ac3f384750c8a33fa337c36b102117d640990a71c11084e19f82128b9b0cfc1fe836b10c513ae30e86f9019637ec69543cf91724f9a0e0ca9d03822a7c1e785f90f364d2427545538aa61cb49e845539f9e3e0a275c4eb15210f3ea7b8d110d321bcc3cd845f0e0619cc37583cf151e296c2c38a67059611fc2a98a351ae6085422b87e7214e20e41b4800b0896121c8a78a3e8aa7299c52d8a8f270a1d244d3957b276d0f3e548858708be1e6c2a983ce8b0f1e6c9d245538a8a4e1c2758a611476207452a44eb94821c3c53441c183822a7c2758a88895f0ff425744eb92b22972184c61d296d070654f855306120704548879109d5154e544830914d2175c51b44eba78a26a43138a6886132a7c18484eb0aba13144d490b7148113ae54f93c506132a440e085530b9a154c31083090c7a33cc8b5858706690c2632586430aa618842758469059e45f43c2830921a62e640708dfd17ea14442cc8d6514a1161e0758a89146e26a42c38ffa8af317142e4854f11ce1dba2a9c62126f614f453285530c7a1b8c679916b0d7e1b0487380010912073c78b8fa91f7a16ac66e45538a7a299431085790c8217ac3c882cf104a197c3ba84690b0a154c2798139027604142c580b701b2045436a8855299e11b45148a45128a3b622a9c2cf0bea209432f86ff05b6143c04c80930daa12243b886db0cde04041948779004e1b442a98dde8db71c6419786c9026e045486046d5859e11a49f386d5222e04043bc814d004d1b5687190f70c1e05342aa465f9ef63ee43988fba8af3209429e82cf08d218842c285790bea13ac148c469052115e62858d770d9e41f4528430988d21e142bc869f264a0c222bcc4d125f215e4973927306090e561ca8b988c7b11a438086930f0917d623492ef0d3e428a2ebc45115e517367bd858795120d8c4d444eb8de613aa2c2c42517ea108a275ca8914a20d7c9f5440d95360bf64968a7c85234be45cc8784838313ac9e284c5038210347c441c1898a4f1410e84690c421e0c37f8781059e425ca188f891f860bf406a887b05fe19b428e8fa71ec20704a328bf502d6161c2f2863f249d070616d8557038234cc148829d1ee514b616784891a9d13de77185631ef913ae26284eb0e3e1c2c7ed44eb898a11a4310878105fa14b47e184eb061a19dc27b84f909f63bdc7e685871fa63964147912b1ee513ae31082fd059e366423487830dfe1e042c2946517ea161c2f2863f09d605cc3b88fb5000216ac7918d910a3a42522c3cfcd0c9e18b431581730ee2073c00085a51e45161631082fd0cda0b3c6cc84690f061e0434c91570bd63e1c32784890c0618b49f394090b223684427452d8a7a3f0a17ec2cf1b3211a43c186ff0f02377c17e8fa5052d13665168a8102c229aa26bc85d151113163ca8a8889731fa4746440d881a297c75d89a0881b0d341a789a4879f29a452e8d03146d092685093de83e3145c4b141dba14252f20c7c4d709b2197a085c5d70baa0214085890d031e04fc319879d0971063e0ed810b010a04fc319890d0f3a063c8ab94a72556229c3e98cb3163a322c665418f8f4e4aac3a090fd031d076e0858085027e33346568de91009042e09f808502161c54667410b810a33b42eb85d5079e121c22f8085027e18cc0ed8629286251dc133853f0c7a3edc45288a92142058c66985f30b0e161495285571a3a46647df8f9b0d16131442b88d7021609243b2875282171b6c0f8810b28ad076e04287a7010a334c95588a521424a940ed80850a5a31221f3c6250ebe378a1e7c085027e0f9c6678ced010a175436a85f50f5a0f3c5b043e7810a10342eb8ced010a208c2e688230baa021467281810f560f9a2e6d3bb21da33940c0898d1b25103604285d719da10343d385cd2556229445390a10fa64a944cd852d169910365bc8b1b0c2e17320f8cc2513ea2e74041840d03e120f60cc81c6904717341f3c08516f50926235821d21da1e8467d8001049202ac1f347ada482325a3d5c19928c21fd463a8bc9143a)) (q (ReplayFast.packedGroup 6 0x92e2ea8a8882ff06bc0bf84a72122216c125877113320002125c47f04962224419827128ba173c0758fc10e6e380c486833d17891cfe1a188fc894f05fc0d79091142a424c2fb431b8ba25152149c5d1164905fe0d7873f094e05fc4a042678ece2c1a0bfc9750466347431982670c5217cc54b829302fe1c7c081831a894f1cfc4bb879112fe042c51b8487094d25fe0d7897492ef042c4d486271521258e3b38a0c8e7f06bc39f896312eb042c544496388ca1e4494e473f8c2e042c39f459d8a2e167239fd39b11e221bc09f863525362a5c97c86f30e7e29422ced4730b3a14da4adcd2914ed1fee08582a4835f256c0d78c28863b317c18e8baa8bff03ac459442b8856347c4c781650bfe1fea4adc1af153231d24a2c10b14e923f638686f921d520ce2f18888835f23f441981af128a20e20d7c233035e04fa4a2c85b120731544968c34835f06bc0da8889012e05dc2e78aed1206081a49ccd2b14ad240e1fd890291fb20cc2488add11fa4eec2488633127225143ce8b2f22ae4a947d08b2511e221bc31a85cf0ba22224594494588a22bcc54c8cd292734eec49c8941821628da49cc45115e624de0858a9e91fb1e5c47e491d962e2bfc4728b14923332a459388e5164509c623081af28b60364138954e84974314a0b80d701a2092a47ec8f91532304a444c1af02ee06bc0da80970411216654c8a54906720cc6148797106627ec419883906722bb430b8fdd0c7520e60858a6890671e5c41985f7140920ce24886331066343c41987df067253c44de8f5f144d20ce3cb85f68fbf042c4d447ab8ece34a444488b68e231d9c46046f78c2e1e5c4c346f59a522822364c617229119660d892768a930dac23b940f1065151e04b81ff1a450f8e0d6934a872b08ec703822c864710e493d42818026003c0ea425180de4504047422f9dda3b7c0f08e3c83e301dc0e641a78022356a064c0990126009a05fc1a708d202fc117821f01920b3c4a08107091a02846d689190662383c06c82e10d9201d46ef8251072a17eca6840c9845e02fc0d380c926921e4484f829318ae1c7c7c18f6f194e3164141831103e22f5a13ac65911120c8a117c0bf034e11a413a822f059e49ac2428b50845f08bc1f18b85194e2f6462c871119c509d611783e303ae35f43ce822f07c6075c89e914c84b311443ef422f817e069c117909f019108be950832b020a195a064c3e303ae1e7448e80bf22ae44f46c7822f1f12096423a8dc30191096661e8cc306922f02117cb0f10b22caa0c7c4751b85032612c8cd6817f069c05f80c9059e087c4a0810701424cb487192a1234d032664083e30192400441c80bf090a069c16793bb165a329c1b58cd1170a1874140923a819302fc0d38839272e069c41c80bf090a0b3c95081050cae11a4296914304ea0a3c8e88b84817f320405f81a710720f8c2349001019244943d540c9817e0f8c62c8ca719c6337c1b5870d233d02fe62c8c810f56519c6718cd107c6069c41c93490f2234e447788d10f5e4eec596845508fe085447595350fa61c340ac861d045e032405f8bd919be0d2428b86f521d61f0429b86f70a8e15240c747ab99a21eac5c2483987c6075c3ce913d1329208e30e90d48e3b0dac1c241b7836e06b417043e3834e208c23481c1256a0f8c9a493bf0e3e329c6718c59170a2f643858349050603ec80194211d990f8e41181c10f220f8ca0990d908da121c49b43e3834e11a441181c1256a0f8c06c88390e3a0b3c242830304fa19848708dc08e3b20e40d380d901a61e4423492b511fa512c1da9277049a03ac09594210bf61e14973871c8e8312043a0493799c6334462c8741170920e60d3879108d24ad437982ff001620e45e580eb194e334423d875319c520e606c80d311fa0ed493b80eb0256508438ecce31a0e1dc4842871f0e1620e40f8871d1ce123f647e8ce28523189414843e3834e11a441181c1256a53841f18791034e11a441181c1256a24dc68388a2926f338c0d38469256a23f66538cd118b22e1423d874087c70b3c24290af27ce004c515837721c623f20d7d45d035e1d52125c3b50bfa17ec126824b087e040c3aa83e3029d24769dd81a692374b04103485d88a60b2c42e4901a9b6039c0bc8e3691af0dcc0b493c8919f2ac449342dd88a620ac16e87be851718bc145435186a20cfc5d141a7834e338a457d1c5257e04ca41ccd070e3e1c2c3b8903a903b02742f782108cff233c1174611a53247c433f41f18e162e8c0f88bc685932bac47541c788ae507a0d3cc21034e071c41c8d0708be4ad445141c7834e20e40e388d7115e228a0e3c1a71072099c46b41a798422e140d381c71202504c41c41a7970a069c41c845f090a4e943c88bd919a20d5430882c916590b6616c92b32119071e6108b851072207448d8a9d038e24748a887f30fa62cb46958cd0838f2a749c68791194e065c0e3481d92362a7440e91510fee206c62c8d4317b1247664984eb1609246e41c909f1072246c48e8c808593115c37c8d2b1a121f9c16481a8923b070422f89370c4a4fe46ae891c926f06241768ee306aa24765e384eb158d246e41c845f17b218461aa861104ca320246bccd109d62cb241cc8d719890b7e16f883885af0b5c87441a792022e120abc157034d207640e8c30864f112c19383f89203) (q (ReplayFast.packedGroup 6 0x229c07485590c6924760bf954718d11d2651f8023123a174439b8c370e922f7a51fc023123a4cb425d81910f5632143a48bf8923b05fc25d88e518b906be0d984170ad2121c0d74883a65a12ec0c88883116f341c59448838ba218d4452888304ce22da090c2cb0e2e22cc090833f161112de2e884b6898f174426386b092331744a538635114a229c8508873123210c448e4a3d82fe551c25d8af511ca2bba504ca0905921bd24fec8e513f91e2638587889477105ca9548e988be4ad2454c8e9115128d6165833f12231c5c09048e9980a2bac643481d867e0d1455b47ff82f62072140c28129b6446c0734447898e4a0218ecb0705e706843d542638e161ffa011c2f3085624441318379004605fc18e8a3515690c761bc8a3b04c70de4011831d08fa0bcc260842b0ebe4be478a86f3088e244451e8a3f16420cfc474884304c6429c87f8d5107f62c1c67f8c96947f10ac78a8c8f0d3a354251ec3790046130421582f31e2a4904600444788560bcc214c41917c210fca9542f386f2008c0bf82f3085210ac19c8ab485e710a41bc8023063a10ac1798339088e184c7e086d715ad111e1bc80230982166c214842b06720a4c51e42f3804610a42158339294e0de4260831d08fa0bcc241836d0b360a4c21584190c72369c45242f38b360a4ca5382f303422c1a214c379004613042cd817f0852529430b8737063910a61bc8023098210a42e8842b148a105451f8465063a111c66d4a3d947a0c72522c379004613042cd817f075a10a251fc379004613042cd8a0708530de4011831d08fa185c2144a3d88fa10a251dc02302fe2d22517c47b0ea50cde91194f5066d008e215802328263f7a0b3c61715bd008e21583390046059c5a4816715be059c30b876a82cf059c5178167004628d625a8b7a945f008c55a4a2b885e2dea138cd051639055e25a8c9680bb11cc22b8617042e18e4a1684e105e622944538e6500ba1f4ca9a827102ad1cee9c0949882cf28ac0b383f392b22cba106c61707e5059e51581670e76336a0b3ca2b08ca10ac39d8a2f0ba2338451a8ca906da10540dd8167041a369251ac617089e0fca517c61708e6113c31c94a3114a0fec73282c5195128ae517842b150628aa517c42b28262c4a515d413198d28a6a288ab4941726dc4d684732ae10a4e1498b28940f30742e88c1893df0d741ab8b9693cb38ac42146ef8dde52345a14713834222121d6d4a50ba2490464e416786da367c04f816683fb01bc93441f986c62b220e2d0410b56413a04fc2230389008e2158023013e05de99681b1035612ec083848d012e1c4a04fc42b00464cb40d881ab09761234a2d809f021307f49968107091a04cc38986110d8e012c288409f8856008c99681b1035612ec083848d02121194011842b265a12ec246810703f238bc04f8132821308440bb8712804710ac19c848d085627941b681b3004610546cf91b3051e516c85e945f0c0604240b38207029e19740219225075908362f4809b041927a66948c8493cb2794246842b28b625fc0b940fd81fa283a4f3c35906aa275a4f2c48d21b210aa4bfc92d160e3004a288a0c906b000478b85ab1f51206e0a8897e8b4f042c09f85a7106910ae09f842b213e206a49cc13f106a24e451842298c2e514c11449cb8b32462436685c8937745bc76242fd8baa0bf24d0c9df216e2cf20e4c1c91675266e30b8615145d26568b888a6931b44c491942c1857a0b047c8498b866a0cc435e8df29037042c17e881a8e271c4c52c49899e8616ac830409f888a3892035c06b013d0ad67bd82b51f7125fe22b861704551b1e2c586c7066925b631490952989206e09f881a8d8f0cc487190e10d8e37ca1b3c2cf08c20d9a387c10b054a1c3a48dc3471e011c3e387909f02fe13040858a41248229f2387c9750f2e042c299817f0cce29022d3d24114f110ae3198add0f3a10aa260c53302fe130407a8b810b4e116495a87710002371c3878cce8b4f20d42d38a9a888f115c30b82170e1a4a9441f8e2711d60da40c887d3271e246a215d157088d03d6260897f01ea10ac299898912da25fa4c4c97f0a6605fc50d8b86930f11fc39f497f827e130421585330cce05fc5bd49778bbe083a41ac10b151913062608797106925b630a9086906b20d44b644c192da14cc260853312da298c659496d82fe14cc4b68a9916f525b60bf8b72921b04dc9d5813a91db185c3098aac90b7025c01348358cce14ca419c6170c262c8a40dc10b153510a607d84288a670c7461444a780ba055a215c7912abd0c7641c817f16aa316c19c831c87e7399431d415788ae537c05e822b0066055a1e6c1a11c690c765418aec84e314cca1f41afa56a486421c83f282ff06bc0bf827118524244620427182fe20e2042ca73010a31ca0bfc4a704e2341c419848702fe0cf418e842b08b64ad42518afb07f6185c1e6431d99062fdc9cd88ef10361c5c23f82cb0e7e0d0c090831c879b31fc38b847f10b61e2c47787af11da20d463a8bb318c6145c1e687370b4614da47ec96d256917fe2ff945c906705fc502817f106606bc2fb8791269231b2444c7710002216e3b38c62906720cc0bf8a04906705fc41985f70f2209c425394e528621e840fb927686ef1d341bb483395f650145fb44a782fe06bc636433d8f26320a138c17f1289) (ReplayFast.packedGroup 6 0x3a1a0dac1b5021218cc29f80e5165e2b7c1ad8b1d018e3a520dac10901ca26f4513810913e2042450e86330a7e032c37c8e991586449c2e58e9a82ef185c2288fd882af3cbc81385a3204504867a390750b46418a084c1b5003e05dc0ab81210c2e042418d945f0ad206cc1e480ff11ae05e401380970412173c249431b992e30041ff8c34821312ec0848c8e8243055c0da801f02ee196c18d847f28be0f240758ad302422b8a23fcae115a22bfc1ffc47f0e7e32a218dc4bb02122bf20abc1b508ea0ffc0ab831b096e2a645f544b790f64de45d3431b98263124165833f0635055e25d815718010ffe00f865b07fe2b7c5768a35160d0ffe25d8b068793517c2b481b3082e03fc46b885b0f7906d600f81770cb624b423d81b507920ffc667801f02ee307462a873f19c10ffe1d9810919810f2600f8177079230720dac47b036a2b6458b8ae90e7e2c9a0bbd45d020603fc0bc8176836b24d45944177836a178c4704109a65a06ac0d8817708be04248c543c98c2e0edc31d439387fe0f2201ac44d0f19007e1c9801f006a12f4a2c8c50806b007c01a8a1e803f007c01a87a128ba08e4a2f83930ba2184c31a88a5214234a439b8c348727007c01a80230593123410f94310c520e4c2358cfb05aa292a12ec7a128b900d600f825d035e0b2425b8539090e117401a947711761d5432c4539a88e52d439b8c38896f184c164801f035e0974a18947721da059406887e50eaa0ed493b9447096e2664a7344b798762394615431b9222325a164c491003e008c11ac6330fd106beaa0932d020e17ec30281b10356148c3e38235004d03a60118bf6803f03a468381af003e0c6c2ac861708ea1bdca69835d171d03a60d7801f059203a4a2884bc81d30b240bf84b7035e185c10a801f01d2008c4fb8a2113d6284450481b3082e517c9e78d850e2e063429c925e859312dc0d7801f0636156424686170046514431d8c1517e22294453845521421f4c694822b17f605440d9841704160b242e787630f12305a2acd451180912f62fb8be2896f06bc00f831b0dee306218dc01f01d2287a0d7cb25003f03a430981af096e24640bf848d0ad60c6c2ac81b305921d8c00f84bc8ad7008c68389ff28a22fba2acc0230ab215aca288bf28ad7008c2e8945511ca2fb22acc9fd14410c6e011817313fe0c6c5f744bd8f520e1a25bc1af0c2603a448c84750c26008c25b8e2317ed12de0118a04876f11d42288215114a229c45890a10fa62134a89822d124e488c1db82de835f12dc0d780e9097a20ec68388e9035e184c1498639114a42849cd86b115d112f630989b713621c5c683829324bd12de0d7847502fe1134248861301d212dc566914a896f26bc47c89b0835f03a4aa381af116e05ca0d7c6132a8e03a4149897f035e2c4c24681b305921d8c00f42c9882e474a0d7cadf004603a40d786391162213441b8475097a26b20d7cacf132226ca074c1af0592122c074841711f903a61649467096e06bc0748559182a312c47c8cb48ab3185c2ac867f195515660bf845518a223e438b8d5f08122e3a164c4b7042a06bc0bf80e90ab2341c2b58c99182a0b24625456b81d224b464e4559842a05fc2e68559115230e22acc17f0ad60ff42ac456ba8b611b421f81b528ba185c94984c302a2173ca15856b041117360bf82150b9a30e46028cb510ba321a2e6c2150bfe326460a85cd189517fe263855997f623e461644c79a52426452444b7835e03a456b8ae7096e2c044968b1f1a0e23e458544b781d206bc573945f01d622cc58a41af81d2008caa38177020e12ec0d78617096e04cc05b863b21fa362a25bcc6118ee11ec38841af960224b458f40e98c2615640bf81af258a11543f387d3214221144538983096e03a42ff87490e3512de4c1817f0c26220c23a84b7093206cc1fd86390b9e131a441d45b08da06d4a2e849907f64f9454987630b9e3d74107856b812e1d52263c09d041d12de5248c2f16422ff20d7c5590c2612dc683856b035e131a2b5cae9122e2c5a25bc5590c26220ca3384b70ad5220e2ac8613098e15aca2e80eb15da220c4598b089107156456f88f915d921b61fe8b068ad72c3457488f915b11566309886d110615642b58919a89e4b12441c86d2a8e12ec08381770c26008c0748919110624749c092c4923b008c25a8bf29233184c4418c7119220584a6c48838c26260c45387d3297204ca436c6131106551c25d8023147a24645868b03125e2c5a41dcad328b22b8a3d5c02315f519fe10a802318ce301406587ab0b9e027433f8c3911662174075945f190d19fe22a932d09760644643836b1a524cd447583fb0fa619fa3d5c7370c6a30e445284bb214252a23c6c3fd07191d266838a0718aa261c670471b9a0e333a2ffcd070bfe1c6c31a88a70fa64dfc39b8be48e371cdc622456b8046341c63f45598ba215642ff852182c2150c2e882150c6a2294453883b0fa621f438d856b0a421cdc62445ff82ee041c09980b70c6a43f438d45598a861744011817f265a12ec0c88635114e1eaca39851718bd03a63a480e90ab2517ca3380eb195a22cc61d45598046247410a85590f1a301c2ff8bde8f1b37ac9bf87e72142385c3c64559990a300c61b82c985924e6a074c023123a0854aa38cad180e032c9bf85170fce1fb43e9883b10da)))) (q (q (ReplayFast.packedGroup 6 0xd3401a444f891250ea07bc47301ed0ede3ca884e875b166c4cc416788ce059a1cbc61b0acd06be6df8e00832b06bc0ca438586c63fea1bbcadd22790d9e06c8366863b042c4cd4309844214b2050c21f01410bce1bc870e85b30de42604293829a0dda085c1d7021508363cc88d482cf08746ed40fd8442365a074c22116ed028e3658e5680f71e5c732405d8f3225a200fc81302fd0036006807b003e1ee40b3805d003e1daa02ec05d003f007c05186170c76229c3e98d2b1506334a051c00d00f61ee459780a3001a01ec00f87b9216e53c468540a3801a01ec3dc8b2f003e003403d87b9013a2c7437c84810ea6210407580a2803f03a4006807b0f72007c01180fd041a09941aa8ab51fd22dea106caa1096a2cda07ecaa5096a2d5a074c01f170d01ee07e8c1900f6083430980fd257a27c203dc0fd1846008c00680e90526173c03d429381d20034a18845d0c2603f40118635114a01ec85082031a72462c5f540e981fa03a4309891901fa2b7a124c4550491083600f80fd169104961a98f5081fb03f41068125216e336a106c125041903f607e8a1f024b007c16c8125170e184c95e412585b20a4c1ad82f321da02dc309812485270b64011801f05e60c2400f8633004603f446490b505250c263098309257a2d6a184d0ed016e184c1ad8b5d024b18ec45587d102490bce16c8613257a0b6400f8a2885b303f451380fd003e27343098d0a852714fc7ab42498c26058417941ef92ee084207ec0fd0b9e003401181ef00f7027422e821d286251dc876804f1022113c0b280d10a46092420b81f709420e5c22582d904e61b1c288807b0d862412124d43102ca43b4291804f013a083c03b8511120a36a4a3294c483df07bc18e84a7049107be0f78309049307bc149831d165e003422f8217070a0fec20b8acb1aba120401188af01d61d4c124438588a6462c45c8aed037620fc1b58b06863b007c5be800d08be12f410a829303de007c5c3831d08a60fec20b8b69216a1c7218ec453231622e45aa81bb107e0dac5b44293863a07bc07e800d003e529c149891919aa173c1d680f9082e1f9c40d955c863b03f400f94a483df008c00f8b5d294e07ba18bc1390bbe04ea179c9950c7109262298c97163a2f24665836b04ca0e1207ec249089e03f2124c2f3062e09242598b2e84930bcca5386350492229218bc2f30046125a179c0fd089e007c0118b5d0a720eda0bac317170103f6011801f001a130c07e831d02ea1564670800d19b60bcca148ca88ab343b405b86f91b1223c440c823b28522f542ac8d29193915661798bba82eb320c87680b70c2a1be40ba431d96ba2e1c87680b70df2362440c823b167903f601184c30ab2125c18e8b2f01fa336a18ec4c32a0e003422f831d082e120439f918b15d903f606580fc8ab3130c00f802316ba14e630a8ab516fa514c9bf44c38986007c0068b7b2852333c66582f3192d130e006801f0046117c58e8c7519962dec66792b526fa325a259d4a70c72229c3e992c5094f2a0c66d431d964a0c74594449799062a0c57d444fa86243b43e2809127e2013c2f481b909be242c28843b7803e2dea1bdc5d119b508d62e88cca801b00349f88023046a003218dc4752945095e30a87b2845312046ff420d803e2df2084c1ad11ad02f647587f3114e02f431c40fd82c208a2006c01f001a042412b8617041a18ec45387d31f9603f212bc9b715522c24115c6152579042600f800d04ae042408e831b045627c218dc0230636278a084c61702121bbca2794b68213185c01189c50212270212bc25706f63e7c95e437b935e26e468288b1109a282a12bc9ab154608b44c8422b8c2e0422106cb4128a2271a084c63b114e22c442687d3296e422c10a8108801b0834006822b0e76300a115c4b519650836589800d801a308c12b820d001a1b5c62d420d84ae00341158c23041a0cda16fc45105bd0cde654864519a508ae597800d84ae003411584510c2e18ec45288a71162429c3e9884d2112422c4a8819102a20fec25942df910a1694467422b80460b7c56a8acf0456341216fd583109621bc1384257803e2e1c25e805d003e28aa116c6170c2a2aaa115c4731162213424b833680bb007c5a4400d801a32ec0068fc100ba008c48c8c6c82bf1f9c07cd0a7214202f662692fa80bb2c4c006c539089e0034074830918310036227805d061208ac0068c51041a332c3228c9c801b0834228861708e6085c590833f0daa210c6fc822d214e428412b815f02aa02f484482430f16169407c800d24510836228820c8457114430b8473042e1b242618639114a229c3e9822b045a0dec16f43098c2e246202ec44f0c2e008c02e8a43061231ba02ec1d700ba17441db86170c750ede228861708e6085c45288a7076e429c12b87d32112129c121405d83ae0172227c44f15bd12ee1fe8712889f1eac2278843114a20dc6828ac0889f1eaca53863b089e11cc458884d12a2488c41b8a4907f612ea29cc01f0a7223b425e8fd10c7514e60118b5c897b007c55a44bb903a52cc55e433788e60cdc55b44b7816e362a249d0f3126511fe3d4910887ff0dac1fe948e8793202c31d431ba8a2185c50089ff01960c26a278308836b131c58341a3801a068a084c45308ea1e7c8ec8896803f007c9f8810901ca18cc29f81b5211e) (q (ReplayFast.packedGroup 6 0xf360608b11105232c21e4c0c100f61f7a1e3c0c1003e2852115c0c100f608aa1cac0c10e222a9a1bbc0c10bed095e0608376817b030405e422b84562d5406085f7231908ae1ca825718920304115405d889a017212bc0c104ae45d46694395872a27e425989f4872b289c50d8a1c871703040118877141a0684442840313bd092606085d104910dee0608d8c86ef4474006436b9f4203045898a15079232ca19ec36306be277a187c0c1027e047c00642f19f022842175c00d13510b2e060863a8507030403d40cba30a270a060c63306ee030414184590f22360cac3842a81830a0c3c8915701960304886842b0672106440f82eb12f6129443b8ced0a66214416542eb81824434141842b0672207c3a7835301de238a165c83306f61fc2141c0cb067903a621589a2819718cc1bb87fb019643b405b83950f2203a44bd93bf27e635843a7891b1b0503a63c880cb271a114c06590ed016e1e449fa86f3072a117c2548d61090e0b2c1a08d830bea0bc2065c81f01d2185c3c883950e9e33b406593bf12f5032e9ac87eb105a1fb440b80c508aa0d4c13280cb0a560bac3798433284a1dfc31287510716058466d40e9903e185c1ca845f0f22358467693590fce1f4c8538831114e38246c18d0723fe384c9ae83fb2a5a0c3c3a780010c6e0dac23b828301d10e56060910c8713099c5944387925a283219fc9fb139a24a450e431f8bf6180c76586d90b210c7676b8ed30b423b3a179c06903990b66078897283631134204835d092903a62d283c681831e440748add0362030419e41b1a80e0b62060c7fb0e9e1e440d88add05e6341c9d2845f06f212a42208d83103e3584060831d1b460044007809701b2248a18ec6171ac20c0405b93671b1503061bc8791018233dc4bd430f8f2632a2179c0e91c250a967bd820d853a2f52065c45501961be41ca41b1a7762042074c7910c6603a49d2837681d303a40d882f3103e0a9419e85d52ad506c63c98add0f220e1c4968ca8835710e4a6e419589b2041c2de415f8cc248ca083c15902ba2c2a074c7fb27761e44408407b803e04fc0858a9b00f6042c00f80e90b4e18541e68a7c81d3007c215810b01d2185418e8a6d151e291c9dd88c91aba2952074c10700f6007c215810b0c76229453a8a9f14a238740748a5d11923572074c10b152228dc52e80e90af5041e03d8667071103a60af950680f7007c0858a41020e06c4083801f027e042c03d80e90b5e1032083c01f061e041c0d5801f027e042c0ca840c8357007c0858a89041a007c08581ab020e04fc18f8a61151a2954590833f109621bc4c18a8b0b5e111a18fc615041a007c0858a69003e18ec458884d08f1083608393ed079d041e18f820d020e007c08584a714fe0ea45168d05096a229452992a12142256a253c4a7096e007c0858a90896f007c4a0831d021634f431d44a792aa1c1400f831d1fed0836085801f0356042c106801f1511083600f831d003e042c534844d041a2a7a23cc10b16422162223ca7f006a29e2074c01f027e03a4aa0932d032a17ec4c0947d24f2008c8d540e9803e121c179845d28624eec9fb90ab01d21bac75f43d18436128a1e7c01f05e618cc9dd87e883634cb4083821f090a007c09f81b12a56008c210932d003e042c242952b079e04fc10f81070362117caa085fb07a20f749fc861105aa0efc04c8a5d2b1e29421e7c01f126d01ee00f807a8713007c41c431f803e0c3e0858a4083630b3c95083ce80f70c740858a37027e042c41c8a9b02162a4438b873700f64e6a0d5c2f302fe28e20bcc7170e162d4a03dc8eb11de1ebc2ce401f82f206c4006801f059e01ec242853080f706ac0bc85590362185c31d88a521420c3c03d93c7198d01ee0bc81b108a201ea187ca83195106ae006801f059e05e40d884890a6105e6006801f102605e45bd85170362504c29c845529e62da41b58b8721b60fec30b82150c66130c5be9281088e0584475882b0f82156c1c44179801a007c4098b870a46007a099c80516b503d6167848925424f9c080810502f223ea00fc01f0cce00342b394f3003e06c430b8533186a312423c8d052906229c07587d3096e129a00fc1b10c2e00342b38133003e14cc29c841901ea1ffca528736826706c422a800d0ace53cc04e8617042a13040d58b6916f61c5c5c3836b08ee1cdc28b939b1166173c47588ef01d621a43df87af11a204cc18785370e7202dc26a86d3097e14a20d5c00d29e606ac07588b319a62f2418f8c96898300342b394f308b602740d8861716aa30d4683848703560dac62a84a301fe040c29083fb18a2130499a45678ace18cc3ce871f0e2e3f6a2b3c1b10c2e31044028c5a89830644260455988f211cc6474539803e2d72223c1b10c2e111a298c6171fcd148e0d88617001a204c4028b72898317bc42b44bd882a14c2138c44d068a4f8a0d8c00d27762cbc0d88523001a12f49dd82cf090a13040d488a504e1148e00693bb0a4614b63a08aec8a47353400644c3859e12149df941329e6189414886f30eea002c9f38bcb05260404082877902f24d9431841b1801a12f426093bb163a2ad400684bd27762bb445980eb035749dc25381b103560b82260d3bb29e6260455a44bd801a4eec5898b2f1f3e2012259c6151a15129e04e813287271c341b58392892f) (ReplayFast.packedGroup 6 0x2bfc30a88048173021400680c1004610ac0bf82cf003e00cc03d822b004a53c44da876712b902160428617001a0304011842b02fe0b3c019807b0456504c31d88a5114e42844398d2913d210c46544085801a0304011842b02fe0b3c019807b0456504c0128afd08f61d9c2da8b0880f711846ab4033801a10ac115807b010a00cc1bb4085801a10ac11580c1003e008c0bf9413248212f46478451023a0e2a03dc00d085608ac060802302fe504c012807b155212f423a822d072901ee012800d018210ac115924100662bfc654861504ce5412019c00d0856030401184bd02fd0036060807b001a00cc4a2400d8066021411580c1001a047c22d92b51111021605c8033010a02e406380c10c2e18ec45280bd114d031e06380b8810b031c085808502ee29aa063c617006627fc4028a02817b1f4c43990a10456030430b8033017a05dc7618c72817b31ac2188c64817300cc0128afa80bb4a2c2854033818201ec02e803310ee02e4060810b061e2884a288a56817300cc02e802502160c3c518403380ba00cc01280c10b3617542bf80b9146d017602e80330456031c060800d023e1dc422f817f017a185c16784850b9e0094165917d114e112c3e98293277e1eb41c340c791d20176060807b00660174099813f089a39bc44b88450fa60bf4063413f84560304263802502aa06d2099c05d12ea0304006822b023e03a61d68bd080bb0a0c074805d006604cc0a0813f02e5050630b80c108ea43542cd80b90afd04ce12583a881d300cc11580c1001a017407481330c4a11d40bf82cf08d2185c24480c10c661e743c087830fc21d5c5ff8dde8267030495b8829046901761418025162604cc4de4033850600ca01bc5f31dd900ce0608033028200dc30b8639114a229c85087d328f226a4a2a882900ba297201bc141006d059e3858b2e828303041158141129222948508d2902ab28344148c9682830304006811f0ee202f6115802504ce000202ec0c110ee34a453c4033818200cc02e86170c72229c3e99479135202e64148a9080bb00cc01bc025128100ce0bf80370182003405e92b10182185c4a488a70fa6362ca758155006622943198141105202e43ce80c1001a05fc167846903ae12241d986250c661e043c187571bbe0a3c9a2805d036614fc7a4901300c209540d1405d80ba2daa0a0c0c101d211d4364833d144d03a6012836a817b05fc060800d256202f4074802502673e841e38b2e81d3030411580251612185468288a5114e42844398431162102f601289bc806f0094a5380c10c72229445388b121421f4c42680bd089a11d48c0831b09c21d8c1fd84090e0a030423a844d0936031c6948025294e00dc65483630dea09244da4037821605fc0748037133903a6227828f0912030400683e308d20b3c8be91431bbe0c1c2c48302817b0094a5380c10c72229c3e980bd018f042c012822b10ee24e205ec0bd004a0c3c1c340bd817a031c18786330be63f82063c0c102fe4ac400640bd804a529c0608639114e1f4c452887321420bc41e683cf049210c458440258216009201bc475078e06c45274025804a1244319879d01d204641bd4025804a10ac074811901820c3c11c803714e629b430a82ef1a0900de01280bd006e2a7a05ec0e902320c3c012840c806f03a408c830f004a11ac314842b043a05fc3198489017a031c46481330a7e43b436887a125fe112c93b821b006e2e7c5284133804a2a22063c02502fe2a24184821d28ee33a432e40bd81d204641878239004a04cc5208a9114ba185437c80c714a202f440a823a82670094520817f1512466c548402581d2059c099814105d611d4248817f018200346ca863307921854537802516ad0f260bf80c1001a365411588c10ece2da2099c14105d605fc060800d1b2a08741958b570c2a04ca0a0c2eb089a05fc060800d1b2a017430a936b16f1017623a805d02820d7459d42eb82fe03040068d9504560bac1bbc92d16d10bae060800d02fe3654a148b7283e742840ba416781d207cc11580c12482059c30a8c9683e703a424081670c2a05fc060800d059e087424494bb03e60cac0d48843036231d212bd0b718e507ce060942901d2059c30a8b9082cf030495e40e9818201ec0b3817f018203a400681f31b2a1ee417541f3843a0304319800d045607cc4528257004a281212bc0c113064adc50b8a93142107ce0bf90a103e60cac50241678506059c12b87b91351095e4d4817f018200346ca82ea82cf059c12b89a882cf18cc3ce8167045621dc4d289a7133e113437041f3818207ca175c0c1142e0b2c45282eb02fe121406082cf1c89059e686837928ca030450f8983114a4284175817f01820b3c0b3848903e505fe085817f079208ae060800d003e21da0bfc37714d205fc060800d08b6166c1bb92b5120505fe20180c100f610cc1bb822b02fe03045768829189110ce1bb89fa88070ddc201825714d1100e060807b06ee310c060863b114a4284319853f0e3e08ac0bf8d871f7a100c21983c7189e228462344338e1630fa201c0c113e64c344fc43c986ee29a21e3c47500b90dde08580c10bee0dda1c3c92d0ee20004133824919390dde1e483770182003422d801f10ee4ad41c3437786ee0f1c1e480c1003e2a6450e43c781820f1c03d89a4879f030465588291615))) (q (ReplayFast.packedGroup 6 0x11d466d8b87165e4b1449687e71952429c12180eb25424d8208ec61b1f6503b600680bf01731884752404f97ee003405f804f26f64e9c05c8c1d1846300424b8bea809f2d2400680bf009e17b429e8c13042e02e423a8c1d15be308c30e870b278e145c7db8e27018f167c47540b98f2a308a027cb49042e30646098adf0c324b143f388a118390096011823928ba03b4a2d40098146008c11c90ed004a002416491a928b9002608e9431004a07d423590ed0c46008c11c821d0c5650bc0519477222a183c2a785e70f4233ec0558009017213bc2bc400981460474a18802503ea07fc3d090ed08d6188c09f8cfb0156013c3fe80a31586008c11c85e70c4650bc10e84ef224e17241f2833513c20022027c0a3023a50c401281f50f4243b4235862319f602ac9f894652632008c11c85e70c4650bc051821d09de1c642e483e5066a27848584025804608e410e811d0c56188c05190ed28ee4454307854f27e211ac0278025115a1d846d487fc809f008c11c80a304b9009608e90ed0c4611ac0518023047206e43fe8cfb015618ac2f38ac30f421bcca18804f03ee0fec10e9477222a183c2a080b711924fc43278791224e0684063846d03ca00940d993eb093a2e1a012c1b327d22dc46588025197107960f289f1144e50d450e41e5938e28440128a0e837304749f88023047208743158623014643b4a3b91150c1e153c3b085e70c9e013c23588c90f2243843d08cfb0156068420e41b393de15dc66341a1a5da0f5c4f08b830342461475341a193b227744e88741137d013e011804f047104fe0118239286208040fa88ad09b904760518886809f43b4a3b943102ca261405685e927e218a410e820f0b7e013c28840f9801a0472063d4cb01c602ac41740a3818e028c00c8d3f004608e43dc942921ca134ca1890ed1216059406a82690b623a42063c0190f723bd487680d5043a008c11c80a30b6e16cc31493708147008c11c943121da05940dc826880133dd47b18f0f1efe00247c24019804608e40bf82c308ce188c4c78237212e18ac2f3869f1dea00640118239043a14740dc84df012a028c28888ad07d102ee00680ba806b00346534023804650cc0aa402380460794063813f006a07940118df101f104fe01a8c6c81f328145ae80f90f2a320a07cc2570346320a074c62d12d500d601180350f224e340f2803501f21e4409f80e90f2a32a40d98b8681d3166c07440f9806a1e440f280230912188c10e846b27e234349fa86990ec2450c16786d0806b07940118035018f1ee43cd8d1129ee4efc99c403581f207940d080231be2031c5b489cd006a2e1a063d0ed016e11d422680c7064228320d0c0f903ca008c6478a151be234a45b988f103421fe4077823e818f12ec0638ca881f308d422681e5274e03e45c3823b167903e611a81e5004603e45138203184623241ab8e3917b5080e24482cf05860a345ed93450812210c2d640f9846a50c4239844d004609241b1849b10860b1407c82031ef9092622689df0477102402b423583ca331c50a93a7045b42dc5b941a38902068a0f2c00d0b360794451422b801a2f620f2d42902fd06d60068c2083670ff4337403586c600d20d1c0ef0ea505fe0069561144905de0068b848047008c0bb9433185205dc0bf85452866008ca138b5d1e9e318a0bfc177004650cc0bf81a319061e54a19862718e9068ea198a0482ff05dca19802318d905de011811f02ab00340678a24823f0034640410ba4920934076c4371b75008e01180ed0a8a4e9c085811f188211347498c3518b60ff43ca838c8217047c076810b004650c40b290ed27e211ac311862d0b3608740aa87a119f64924056860f12da00ee01d855482ab50c40b290ed27e211ac1a584710c464e9c31683790b36087477a80d50a3a183c2aa87450ffa34343798791006a4fa4654410b81da008c9d3859b0ee215140854141801a5582076c00d023e166c05d80ed0f39047e4fd80c10046047c3c8813f8be2553208fc11f0182008c9d38a0d006a04ce1a68a26823f008c06085451429047605d8a2482170eb400040eda852228a042c00d18b1008e011808516aa27ec07693dd18b503b63c890b718b5031e1b190f8810b008c04280c7170e1c7c1db40c7810a1e445c38d3911e621341388b3c810b4fc404280c71a1a4fd41bc946523720edc51340c78f22289c3a08a1c810b03b470a403383421d9c7514023810a00cc9c293630f720de43cd8d1129ee509c216811328ca12ac14a802303fe031c5aa80ef03ca2e9a063c0c716d20b6459e40c781da07947a78bba8047008c5134033810a00343dc80c118b200345c2800d19a2003410b80bb0f2250c40a880c70a861864671941b121223ac379887d00661f02063c00d19b103060068a24817b003466240b9a69e39ca042cb73142a331c620807b81da1c341a781130e3e3b32019c51f0add009630c9356804727ec4ef83931419007e21b824c801b021423a800d085608ac06080250c2e1c440128085003e05dc00680c1004605fc167803300f632a200fc085004a185c23a800d018210ac1158711010a003421580250c2e0304011817f059e007c019807b0629009604280c1001a10ac11580b9017a34a447888f310de21346828931004a2b0205ec085001a0304011817f059e00cc03d80251952) (q (ReplayFast.packedGroup 6 0xfce1f98bf686631994a8a42d786620b5c19a412f8be20f2404e812f027110362c380b884cb320c59d8265168d102631080b8880f54a47ad92751ea5100e2448820832b289c3ca8a14820f06540838af087e705640ae8b2484eb320c0ac827487d3188c4ab8cfa87c7498432743d78d521ab4357900a8683507450a42978f021e0c14b8d808593056c164425b8682096a1e8c0b901810d462b18350879f08fc062823a879b02f49e28b128793027429e813a878f2afc55c8aa10e420efe20785d715950ede2078cc687531c5c5d243a79dce47a21cacfc91caa078478f43938b2644ec3fe438d8bfa4b4a17ec2fd17890e2e1d7836d08450e1e36f904886f716842d18f4c86e3160ca6b436b881e101c647436982b647a217ec40f080a2eea17bc423074d0bbe0f58f18845f08bc17781d903ce3c62177ce5103ba390207dcb7108fa03ec122871722e50b7649e94e90a2507f65ea892d177506763aa924883372ef45e18b350e822e6a0c1c4511a3105b611b819b02da32a4202800f03ae166c0e78491165e2e1ca6a87f50d66058c0768d1d02a2067466d416d83362cbc5c394d5214e210c3f98473042e289c9e28c23043a166c248846b21da50c466980d102a2355466d818105ee320c205897d03061e44a8b82dd1a1a1a1c987816d06d21d5c3ad922503fa0bba13acc8302ba2c8a0cdc2370336122c4038b2e8337289c11b827519522cbc0cd8405144e075c9bd8491278a166c3b88c5b19b6308c68e87671906107c6f2854884eb2cbc11b937b05fa32a4763827485fb08dc245880685df12246e842958c56179c65b42838c42475213bc6210c9905c62ec862d0c461f140b887551fa9092ea998ae4849318b433841cb8c42193a0dcc1b91915067e30f893a825f04ac0f7412d836a099408f410f98124a52066c1ff10a501c668882ef052a1be417e400f8332066c5b3400586e2088421e821d043e12140078273020a04bc00284a3008e012c09681c100e207346ac81cb08260f741b586fb0c0251c2038cd4b19d607646b1400f887a1214251917d00161bcc1b88221043a043c877800f00e2019c06f8277030a37d406689ad139e26744e981591a4239da087c223043e104c087821f04420dc40e5800b0de601c40338ceb1a22067c6bd82a71af1067e10f82830496067c124436b9bea0dac007801c86e310f424284a30442088c2d8841706f609cc0828005003a012c09683711bea3b5490043718442088c2d8838706e2518a1c3c60100aa08aa1bdc41900161bcc11082230b62112421e821d11fe009c038807306d60dec18191b7019a273c6908d531a250dee20c8221044616c470d83718be208aa1b5cdf51a36247c67e8cef055233c20e1c54503860e1c06041c3838611742a280cf2249096e1a38256835f06bc16141c386f6070c93b8487049a17ec87d825b008e0e1c22e8dbb06d60e3c167837086d7151429f836a83870e1c11c8023090e117410e81c312c244dc2fd90fb24f2011c1df80ab07a2112a1c3c54501710dee2a2811c86e3121c22e821d06e209340a4844a86e3121c22e85fb215649e21b5c71f066e3ef21b3c43924f90d5e0fd854686a343d493342a19f8a168c7d6410d9c9204647b1885505423d444078d1b021a36d219ec4650f021d442f28cc7067a0d2e2f881c0867b336c9e9833d042a186c0ad834b02b6186c24088f719c10d2e5bf8b790a2e547219ed3d3067a2dfc5598527090a120c0bc827516cd0cf610b833d19a62cbc30c8517270a0544a8e433d92562c9a176c1d7044a4d52006c00d05d90cde0068c56864300341a841c1801a070218dc00d06e10c5600685dc861f00345f342fd801a288a178c00d19a10bbe0068a1885d700342ed42d9801a2a52165c00d14e10b260068c78858b003451942c3801a2a7214ac00d13d90a4e0068b44850700345264271801a2eba12ec00d1745095e0068b928497003459c4249801a2eda121c00d15ed08fe0068ac6847700345e34237801a338a11ac51323b6143a109ce59184e3f32101c623218a0022008c011001e0d9c08b41e582b63baa0e3c4512496322a0d0c349068a284a09fc8750f9d033e00680ce823b003445140f7801a2cb207ac00d1f1e392c788820f03c20702076c6231a8d02fe1af8f74809f013c05cc00d017d013e02780b912b2338205cc0b9009e0fcc07680f5170e50d45bd40f581ea24b408e879519a603dc5ed411d92b20cda07ac959190503b602783f301da2d545c387951a7223ac40a81c716f503b602783f301da03d407b8213174d03d61098c2881db084c62440c780e64a2a04bcee70b2e0002027c04f012e11d457d8c7f190611443ca892d15e6318c61492a1113e31d204bc44d01da047404b8b8119c22ca466787950e8221aca358c5507fa04fa04bc00d017e17b423a844d012e1e5407a80c703422c743a980eb25422c1c436894283431e5422684af10c6102409fd0a501d64a845dd40c7842e1e5423a871f03ca2bcc624870b278e145c30e8e27018e3f2207ac79508ea2dec3a980eb0a7a549204bc00d017e17b45c38cd30a2e24b46548109124a316c1678489254226341488bdb04e624fc04b80f4823b04fc6708b2919aa1e5408e840917a904fe0d0813e83cb14b458e41a1834210245e78acb258a06e60ed87e683431e5422689da827f) (ReplayFast.packedGroup 6 0x2e423484090f0219040c780110f0a1bcc005879129ee4f1404c85f10bca070459784b719b60edc1038f07084610c419580fa840f126c0e0418f831e07be04e8010831f02e42f5818e83cb02c409b418f881202e49e281c103ca1e443cd91cf232e063a0f2c0b90bd6194a082c5e502090776660883d16e506de594883d1569069e22881a7098252443f181ec834f51ac59e418f965e331c5c38ce1076e1144854414799a6336c6638b871aaa3382082cb2f19a6336c25b861d095e1fac43f856d19c103ee0c780fa820302e49e284090ca60e343c8879b0b220404252840f028e0d7c08284be828f2cbc5c3836905be3382082c4f71eed04061e681e5197503660ad8cba809f1c2c76340179cda131c0ee81e71c8500460088409009e145431e80170d821b8a00bc04f0a1a004609c80b90ae217c400880d9020a040405c840d05d2009c1848017083e081c2f281ce802f03640828101004e0c2400881470cae11a420682cf05d210246f08261065e005c07e81cf08460bdc1d581c1073e0ada00bc0d90612040c08082cf05d2013c05c84690cc619ac37f87fd06061bc40f781cf0dc6128a008c14702060364082865702020b3c17480b9278a102423481a7031200441308027002e531c307851d0dd21ff40f78302834f17c405c4147820603640828657017211a420682cf05d21024301862b0c821e0c3c0813b05c20bfc184814727ce0ca40d3814f0be246fc91381fc834f17c40e7414788d210fc1b78296820717ac05c40d9817217ac06c40f582f206644c940d98172102423480d9003603d408181470f0a1e0437986ff0c82002c28e813b0c1e0be49f3874d00aa15520a3c409009e036407a8103022e01cc287863d1a5e023c05c801b034e4f149b68147031a1d843a1874707f20e4a0a3c50f278a17c42f281c1030e49740008e5308562664481834d055d03d607a810381a604ea07ac0d9034e023c08b8d2f00e603d41e3872281eb1024027850f0c7a110c21f80b9278a11a4a7b87850f021904247813b0ef20bfc08185f1298e0ebc07a4103a4360fd207ac5f10849006e010801b022d036605c840908d2087c9e9862d01fe040c09d865105c203643e180f5036e10fc12382d10f0a0bfc3bc8147075e0e4e10385f1083d081e10381c11cde254a168c40908d21dd418186a103de183c8af81470ec20e7c10381c1056f0bf44a941ef8c1214740a783a5263106de10f80b927ce052473e40f588820b44868404f809e137c2c181b6809f013c0e980f50271074e9b780b881eb03d40dbc13b081211a434f40f5817210248cb81b7002206dc97c804f03de1d7c234813b0de6002c069811505f211c4a6785df1bc2456c17e80f4836f02e402781ef0812465c2348ecb036e07048e781d306fa0adc07a41b781b206da0f7c1ef0275013e027813a836f44e40d340fb987e12d407d416f80421de20b4c35f069a1d4c5ce404f881206dc234869f01b2137c05c94f702720e341c9804f04e60c240b4816f083d013e09c81b708d2137c06c840901720e341c985df0f0a015417c82ff0d3e034c8cb86f300161e043c894f7278a11dc08b8073074e05ec0278e5f03350e9e05c871f02a20fec9e281c111324f9c24783db072a385c4c983a702f1137e20484690f0a1bcc00587810172190409d80d30d3e15cc3bc41b7881211a40db85830d3e04ea0dbc40908d204ec34f86770ebe137426f8209036e107226fc42509bb02e43cd93b6898f3c2477081e11c7d0da65978ce119b62e1c1b48cc689871e545b944c1833221ac66044bf99b632ec4358b2489774064395904c878f397ca8782aa877f2e841e38bbf077e21aa25bccdb02b62cba25acb71033232fa1dbc3b717b512ce641840b198d12be6698b2f1d1a331a253cfb90e623dea252cbcf03ca2b2a24dc49b19a5128e2dd850e8937320c13a8b2f0c3a331c2059292892f1024310815481771e4405d449586b60d8412b447d86a606d2083c1d7020d11ee4b18a2086d738b421142fd85fa0dac36d8a8885fb0bf4528445980ee4a2a225d0fb00110fa6062933a85b3432c9d742cb9d4e0fa4787409f813e5002164c9670836392a052c4751296210c850840b092225f4608888503221d8c0528172858b0d8c0628cd284d71bbc4a789c8848714941354161845e0702040c199032e2ed2006c00d058a0b2c0b082d8801b0034164824280334f14a19801880ff0f7403a920100fe11ec8f88d6c80ff11ec1ee807503f6433c040807f0bf6181c317928d1b66448488f842108460084242845924f2383c22583251b5d020623d854b0102198488091f1202a134c88c447b8b1647c428983dd03f64ec486781cf18120ba69bd80b884d70a8c13582e91002231c372447183a642fc0e043c1836a047605d847129e611ec08e80b9018211e424283c088f7047405d879102ee199c042411d9a0e04721e0c791006a047c0bb80f705e211541e0935888f302e40aa4477827604e40698d2e823b53cc08e44718172028e19c80a2817702ec1e844619a0e04721ffc3ff144104be29e812e88a703bc0bb425b84b60212224c0cf023d111e059844a821f39240878ee2887b05640618ee322f639fa219c445241d10c62458d57049a06f45ba435785121e9a048c09106ad10ae9cc8ca885c753241718c1288273f5c83f87272061))))) (q (q (q (ReplayFast.packedGroup 6 0x13a496a40b18ee2025a048ce632769022e3298fd31f9a3bdc27d83151f4d015e04e809b024e07ec10281ff07f6075c058862b06061e4402b93a7049a03a48a9841d08da022c0d08e171f05022e92480eb00fa022c7498e18811749240758a2702d206c202bc0b1024e18ac10281fb03fe02440808309013a0254181879104ee13bc2e285510b621824173859b01360fec0eb807d0396022c5e68057016e2dcc23a80b513923b644d540b5816a2cdc9d68aa0816b16b41ae8dd880af166c0fc80b501d6015c4e38aa9018a2daa02bc05713562a841ae8e1880af11d42288499108642840e48057058a38620e5c26b01ca07e2058c09d06120404048812703f608140ff81730162025c27784e90ca61e441c6800107f609dc2fd862d0b2235dc0e5841528ca2ad45be856516b9072e0b981fd12c626642d681f3108502c609380b1274e1dc2058c20505fe02c43b840f1844608842d840b381963842058c127040a03c405881cb06120f6c20a81fb013a498c04d810103fe180c15091c9066216c413e80b281e30f6c20a9263013a0c24080812703f608140ff84fb1d960e3415085b1239202ce0598113015e0cca058c3db040a07ec184809d02e605bc93180950202049c0ff850b0c8619248e480b10b2a153425687750b623c2c059919101e207742d18f6b241a0a8c59d41dd9e3e39ec7868f1304863c72078cf991d0a3d9c7d782431f6102ce6eb80b281630f6c1ea841524c602740b9809b06120404198827d0162502c8b7833501672d2c0788ea68163027418481fb040a07fc15085b10446183c05880b306764f9c07881dc8613049c0fd8205013a13d4283838d2aa20be60b980970662486a0fcce751d123a2c1a88e8281e319e48b280f113a1040604e809105f20404190807d0122027417c81011b922cba080c07d040a049c048809d03f20be40b981fb07f60404184865309de025c3b183130246334a189c795119d0c260808091013a0be41fd83088203040466342ff89de13a427a8c1e820301f4048809d05f208f408083610902372a17cc9bd05fe28520fcc091024e07ec10283fb05f20c0c3c88313162612741ae81f886432c241638b1086270c0c3c8807d024642dc6694123818a03bc09187cb0f9a429c3e9830f884e35ba184c79113ca5242181c62b0ca646f42778ebc85f3027450a82f9013a0bfe51383fb10d50be604e809113790bde38587d485cf18ac27d84e905cd022e04d809503fe022c5e685b1044607ec102862108d250bc8da84ef0b91015e02b8a2685cf0e342e242a1a8f6496420e4091824e080c0ff8623093e10e48648205026203441c68090836318b4126848d092e19348a98e6709f613bc2838f031e6640dc81090252072168c1a841a183620a844eb81a113e50a86066834f173506c65e180cd144d05be1508f1a824f02e4060816f082e02f4115835d082a047c03e84750362210c42490a70fa2049c075945f1c5205da0b7c3d102de08ac08e847d0832047495f812d845604b47a8416f819e10720b0c16f02c10b8625d904a80e31bcc0384107820e136216fcd49089505c60eb837c82cb05940b841a1868e0682168c11904050ade08c8008852f125c1fb4283a7a602e2139c28308f1098624b94d0840f12241934201a616143a0f7c40b080a2ea20eec9e11d9239e474f41b786420c3c1a28256834f0d7c1ac834d1711063e3d4942502e5061ea01941882df0dec7a585ab2101025e04b955282c33d0483285a520e1054e189860e829f19dc28840f181de03c459841478c560f8a082c4a9090a044a081c65500a901e636780790c564442066c35d019904065e18bbd058e2cd207dcba713be0d3c5ed40cd86c20d1c61f400b817214f400540bf80d247ac8d681cc80bb01bc5e6401184120582005c011013a03ec05c801100fa4f1420481c100ba473c05f80cd05d20b3c148800b0f221dd4080838d0132164c0498151086a061c941837d036e069c0ee410182060172005c0bf019a0b3c234805d05221bcc00585850382455c1be8f8c819b02e402e85eb01721c7c05f805d239e070407d80110812465c1c681050a0218f43718cf30d7e16441738435019a4ca43af83f506fa51340fe40bf817201743cd81d326da455c0b7405d8022102405c846900ba4f4c3cd94f70ede074c9b693ef095a180c21f844109060c040e7809305c2054c0a7405d8172102423481470c9a181c315805d02020b3c2c280fb0812041431e86e319e61afc227800105fa07f405f89988203017405c8147081219343159197038203ec00893c5020a18f427a86e30d7e00040278f830d120efc1a4835f1875017605c801121c239ac0a384090c9a18ac9e2929902024c2402e41018172070420491970c9a18ac080414781f602e400884690bca051a0c3c2e104e604da0a3c09309e6142427f86570382129c08290e123921c7c8718001059e16140a38f9119920bf20a3cf9b1f763e347d48683118a234c7b441059f72448c7bd40fb8172063c0a381ef030e070407d8751278a04120c3c409017212443cd81d326da0cf40b7c4830841051e008818f017210248cb864d0ca618ac3cd814681f702e420480fb0c9a18ac8cb818f002253dc0a3c147013a070207dc40908d21e14379800b0f02063c00880b9278a190407d80410402061ca63816e81f7) (ReplayFast.packedGroup 6 0xcd2017cd2711b600ba08ec00d0c3e3772087c5c3001903e600680470bbe050c05f91cf00aa188c8aa40f7917a1b7206bcb3d01ae2f6a06dc17109ad033e9e6800c80db01b494540c3859e4f0c86940bb8b0e003203dc58b0a1d01a6a748138808b0114034400d87a20034161814111d2050405d823708c20b1201ad0ab030a01340238366801b00d40bb8141001a070c08e4035806a033c11e81d70232030c03d80f702b2112422a80db01f2043c08f80830de607e207cc0c301f1047e0ac80cf03ae0464771810f0312020c14882cf04b9036e067844901ee075c11b80bb0232125421e80da80f708f411b8119061a01ea07cc11901f21e7424180f7046e02ec1b0835b069e0f3c12e8257044e0b3c0d487e68187046407c80d10f3900d6067811901f21e7408f80c3006a03da08ec0f7006a1122085c1f50541037603e816103be0bba06bc1a317910346061811901f2030c08c8127037d030e08c80c301a2035c167821d231e070c3cd82e7090a50c48768319028a09a429f823f04e2396c03986bd0399035e06181190c5211746dd40d18386046408980c38f3604640e180c3090a0b9c5d680d101ae1c0a06dd0b70525035e8d0890f22d90346242879b03860b9c38090e11005030e3cd81c30e3e08dc38584531d6903062a89550817306cc4f889e7144d02160058ac280d3012c09d40378ee201a2006c0b902aa00dc060800d046e117c3128085092a4fe409640858172030406880c3001a0a44167808481a308dc186834f066e326a061c0b90182034401b81c301ee030c0608237092a4d02068c6f30172055401b81c3018204740e08159046e034406b8e7f05b23b8a06bc1c306c207e2068c037038602e415b80c0801b003401bc0b902fd00362458a3b017205540e18189001a519c0d78036817b01cc287408b8ba6287a034c47b000100962be931a803f0bfc0a94019838601a404580190c5a188c01281652192127c06b80d1076a007a045c069038609ac1e84069811611e404580ed02d605f403482330eaa067405f853d027101a604580ed02d6265c231935f0382070c03480bd01b6157413480d501ba4924075942102163dd472481df0595042e12d83411c963d9478882a713aa46541e286b91f2503762ae80690386177c03a80dd04b60d047548f65062227441538e4a81bb070c17e8f7481b702f4034808b01da05f44cb846326be188c0e081c3043a036c08580e314f63dd472480ad03d616e205ec08b132e0cf2045c1c10386022c12d80bc8117022c0e081c3017b10941a38f74811743b4098808b018202f44ef40db93c21dcc9b440bd816e070c15982bd017a037418940bd857a0acc4b2841b0582346c7a9408b826201f487681c301b60ba406b91c5017a259420d808b02da2e2c5cd8343178505b617490ed01b6069c098807d01ae02f44b291c50386106c04580d10c4618b40e0816d249206743d886ed075206c20b6c22506ca05b40e940bd85d202f2098d0ed0382093c06d82e9026202f60db80bc8263036c8e280d705d2070c31189650262106c725808b03de1002127c1c103860304034824f08ce345c164941d0801093e06081c31be22782098c8d90262093c9248769093d0d1e0e181708217188c316810a80d30d1c0348cf51c7643221a3c62d249209340338437257502f60e180bc868b06841af8a26867b070c21141cd8a1e53fc289415982b203da070c0e121960732197c53d01710166153805919cd00be01782b301110c9e2398aba864316ac796431b848604ce50a813313f5074e18d862324f2347c68894f703a61a6438186732426137218dccc1199e33843118d1f286a307218ac5f1287a1432189c4251d010c261c5842485ff111c30742f78ee200046ce81b583f62f5206cc0d91625030e06181b482b30564224401b80362f32178c0b716310b9e11b80c127ea1e44162d0b702ed09c6893823e806b00d413887e726b20bc2138c0bb23c208da079c2cf09120cac079423f890a0b3c22d91a1260200146d090d3060235a49e0423b9efa16847bc41f9847609c40fc823e856f0bc406280f6854314141c841f9a6b24dd41f44121824226242d285a11e7903ee0fc811922ee03ea0fcc58703f1008e011823884d7033c15b425b84b63aac5e2425b86ba0d846634043807e010c1b3422b874606320ffc1ff0456090e08c8e93034108ae9e981ff0456047418d422b84b607fe0ff81f8840b39342d08e5083ff1234a2d93a703fe12349b641ff823205cc3b8800113320d740fdc767177507e608c822b01820d741a983c1017907ce406889483bb1f7417541cba3be136a088c0a923222b1408841c986ae00020d8cf931caa077c78f419f8cf6067c82185ab20a1067e2d1838682c3392c7c781e11e21037e46680df1a01049e3118023276a08e2080c93d26ee35d4287408ba44e4ddc8e3405783f6049c02b84172a161064080808b190633845c38bdb195210ac1e5408b8202049c02b819f040a194c28384ef03fe03a404e8419270a07eca85841703ae54b40458161042e07240d8809718fd07265948b25160e2c7430c851705ed06c62408097144225bc6674161956a27345c08b7b16fa08540b080c50c3a150c28b872f260d022e32985070115067e02b879b024d0406093829500ad03a6329819f09f6180c94440b589de)) (q (ReplayFast.packedGroup 6 0x6644e640e581ca0a8a144c2891a750ab603c911100ee0fe2151c4931cfd09d68038a1484c73cdc91942198ee21b143b6874b07dd07de0b8816c81c73c840718f6c832f003c650819716fd051e13a826281e3122c078824c81f7121c0e740af8196013c76e400588b612ac2548483015e1084002806182fa05b2002d3bf08b612a422080af213a2e343488483095610849bb800b000a0b6c2819207252e13e4276866d028e0b1413486030ec2556418f81f701f6399c23d8a211db6417c8418ff900c240ec10c907281f703ec04b8d7e815f116c254848309564efc20c81c1054605b494c92070a0e13b40a381cf015d0a8e00580050a12140c22d84a9090606749548036800b00140058112815f0e5404b8992800b02bc22d840d090a00141679301054645fc99142a3859e1214935917f1ad502be22d80af081a0b3c6d08301116a346a057c45b02260cbc4868db1015e0c1c04286e2853f277c2078a1482d705dc0b5429b8e3e47242014285a17619a213fcbbf03322cd213ac32f0e5e1ccc8144263865e40ac39a90768463109406d823119b600641768b2e8463336c6638c8302ba2e1c8f481d305da2c9a115c32f1c9d057e197813903124eeca1b827f02be08d20fcc32f1ef507d60be824f065e109406d8f8c83e7002c0734107820e09d41ac83f283cb52ac6af41dd88a222120ded2f9084906ee1978fb6834b0cbc0b641a388ea52ac24c410b90aa2f6a07bd157084902fe05f875505e5010621a8383008203c624581bd0961026e42a81b4812b3a3c0f2944880c33cac2d1900c802b226c753400d9136289a003ccc7144e334c0d28b2e8007069c0df809504ee026c277850700063eb41b48f9903ae166c0d3805706d207d400381bb1f561a0c1a882eb112622fc69a8efb23121a9c07b82bf1df9001e81f9043208a0d44782400386d2069c28384ef0216015c0eb820b000e4ca4030800d00063e2a006c1a7013a13bc1a385fd001a172402b820b01e2272c1f5801507ca08ac11882de80c3018482a868b20dd0186341868120ad000e2cd8f67034641548328f4120de01841dc856105d6077444780032421068e35782ad01ee3cfc92b9216800f069c28384ef06d2015c2cd81d7000e098c0d18fe31fe23fcc7f681f31e49068e00384ef00ae068c0fc8f8a84c7069c277800d0b620c0c2e4850701e2272c8c982d507ca1ddc3bd86a483f319840d383030f220da4277809d03ae0ae40fc836f0466035a0fcc1a706061e440df809d053607e20d1c4ef0a0e3eb2003c1a706061e44277800d0b620d1c2a785c9037e0da428380f10216015c04e80070346415483290451e821a3c01e82852012272c8c986cd07d60a6c16a935320de158406b8b7d19b60ac41314285853e01841dc82a325d60a1435a830d0e3e41b2151c809226609b497e83790ec241ba0d1c1a7060613bc1b4805703ae068c1518f8b06df0d1c2a785c90b36239c15c868507ae03dc829906906de00f45dc83810e4a41ac3ba906686df230c79f42a3834e0c0c3c884ef068e153c1b4810b00ae02741d9823303f21a1481f90431e6a401401e82a30d5e1f6c8788809208e44cc99e87608347069c181879109de00342d883470a9e17240df836901e2042c02b809d1396464c36683eb05360b549a981f9207e410c823856103462df20fcc2b901af035c4ef4007834e0c0c3c884ef001a16c41a3854f0b920da428380f10216015c04e859b03ae3fbc7f88ff31fda3c940f982eb1fc622344e5919307d61f641d982d526a6001c7fa85610347332c66d81a3143d042e0df81a703f2152c085955886d313ec12b40f781ee0baa0f9d21703e60baa1b3c4730246334c5e4835f1b95048e23980ef024655dc565435d86ba2dca1b2c9cd170e2ad45b984c315750c160df827685c70c14171430f87d2219c43890a70fde0c3a1aeccb3142a048c589435ba7062c721a9c47311950d3e228949a84af051412b434d88e61cb2060c313015204e2006c0c100190d2e882800c83a7074c0064315862a00321a4c34b00190c0e181800c816b02d400640e981d20032093c12700190246048800c868f5544006407980f20032101c203001902fe05f800c814b029400643438e2a00321a0d3d70019051e0a3800c825f04bc006433da7a6003214ac29500190cde47a800c8207040c0064319871a0032124c249001909de13b800c86270f240064311a76a0032076c0ed001908d611a800c85a30b4400642ff8ede0032177c5f900190b9e2ae800c85c337c400642cb92ce0032164c94d00190b1665b800c85872994006405580aa0032160cea500190af67d1800c856f201c00642a1a6d20032149c97900190a46779800c84e34e14006426baa160032134d4f7001909769b6800c84af50bc006424f9a22003211fd35f001908f69b1800c846f4b440064233a74e0032113d24900190896937800c83f3473c00641ef8caa00320e6d1970019070e8de800c837f18ac00641b78c8200320d8c63f001906be2f6800c835317ac00641a78bce00320cec5e5001905fe30f800c82fb17c400641778c5a00320b8c79b001905b6329800c82d7194400641658c9e00320b0c64b00190566323800c82ab190c00641538c4600320a2c621001905061058057041104c627980c7818e04e2096c0db084a0b8208fd2330b16) (q (ReplayFast.packedGroup 6 0xacc7ab807d069207640a34017865e00bc1598f57032201f400a8016805f064403e8015065e00bc0149411005a057400bc513260a005c0e0415d80fa06740d48147802a0cbc775839d02bd00be0178141802a0702017c32f03c23edc03e832f02760764079832f1dd602dc0d4819d00b6046404487b72266440c00a832f008e05040fa818903161bcc6cd842d03a604f46c38f9b1eae16a4347802f04a6132c30c87a30a324c1a0a0c32f06f20e841ce8f570cd209b4347868d20f613f482c4109979e05740ad8bb303262b2a069c58b00f2171a056c679174d00fe0d4832f027200fc010813701a602b41118061036e056430785550cca19b43398703052e07d201fc32f026e04e401f81f281e70cbc7d440c1865e0bfa030c175034a0cbc1a4816b0352067428480930b9e0054079814100fa05140a6817b00c2042412e84830ee20302084c0150462064c0844061865e051c0308115121e37520bdc16b01e60cbc5ed87351ef50186197873500c105d60b581a50352067404c80930b9e0054079814100fa07040fc873502f6064c0bf8197021a042666d8b2f02ea04220cbc17f002a108c0798141031b0cbc7c6417f82f605ac0fc8015038206940ce832f081a427ca9981372842121c3b88001002a073c19781b505120aa4794417b82d603cc0fc8735034a06a40058237002a07040d4819d0b9e08c20bac259096905ae0d28509065e3ee20b4c5c1242903ce1978fc2817b00140e0406780ce02f204fc047013e03cc6de414d865e05aa0a0c00b03820fec3c884ab065e036c1db834b04e61d7402b840f0e0636a460686e706aa0182051c0a3195104be4408396825b01dc8d8412789862e1a091c771039102460fd8090821b05dc078410999b62cbc8d78cc681fb12dc54f40fba02e0c8480e40cd8ba6336a060c42b032e073c7a340b1836e07040d485cf0ef6183c38f94c7029a0ebc0968230813b0f6407d84228123090c1a24061a05240b43949032802b05f404e832f02720c4c00a85130a2a374c0308263018207ca030c17d06260cbc00a8dd3013a030409c851300e6009c0978005016a042420e401582fa027419780c106320c4c00a817f27e2002c4804015809a05f4197809d002a05041898047027250f47aa404d865e0b0a00ac32f04ae05f4189809d065e04e42ef819102da1e44075812f07f600543ba921d244220940a2943100161054160804d08ea52ac24c84751086429c850824502e901361978005198e26642094015813a0cbc09c8313002a09846cd8314802b0274197813900de04bc0608005083a06b401380450629000e0be80610006083c1048015073a4c149948ecb0dfa013428886630122162c42a4091800a080c0df8293031a051407e40158006083c1fd80b101220d1c2fe80150621024603080b1060a000c04884ed1b3902460588003041e0fec2cc83df012200563c880148163000c030800502e602c46ce858b1e1605bc15d8e411c9a168c72840b18006018405884ed0b16397a058c00505f1028e3ca8c8e80c300144d080578f2a2f1200ac0050406005423a805706c60d6c24e836480af21ac4de4015800a331c1168a1480070274002820302fa015c1058151000600543c8807d014602c46638a1519662c4c1b08060816302c45138cd3170e0d3459740b186be02c44e68a1d137a12e41a740b186be02c458e8123156902c6030835a814700141018b3d178a2f6c56589df064e2f22030c0c5195e4b3a003c09702e5000e04e822702ee093421b800302a6028c6dd400382ee08cc0be827709de000c2cd80b0800705dc0be9153046654dc6ba800504ee141c02b822701d637ac00a879102e6000c003806102d20682030c17d03ae0182003c0050466289c121800680c3135403080cd09b61c241eb9038819b21844328891101a0bac79890351ffe227480d406180ca018c7934015802a01840bb953680c3018404e807d02f613bc0be800502e6049c057835d032a11d41b3836516f502be7e68fb50b463c8a00ac09d034e05f438f811302da141c00a80af0aa60ea40864015822600140e18195019a154c00a41c3822602ba0d3c177028a070a0bdc1a700060c4426a915c829f0ddc5c0400582fa0012086c11302f502ee0278f82800b001402b81710955001616288e903ee053c104800501764ffa002c295000a04340ea84191d9623a417b41f7821a138c0fb41d582ee23a400282950422083c255814302aa075403b8512821b05c414a80050a2a0cbc28884ab0832105c2cc952d04ba12142438001036a10ac23d83610219053e002814f04d100160b880050d2609a2002c6e304ba121c0028ac3049d099e0278eb48477032c76641af8ece325a0bdc0cb1d6902d621481af02f605040bf833920ba02d4160812f062610540058280816b417405a41fb865602e2003cca9198e11bc00340b582e606bc0bd83391e2a00dc3b8825b00020eb40fd842b04ce02d410883fb22ae11443c885ad108a1f4c3dd835a816b05ec0d780b5047508e600094751f99074e0e982388223019c08842df96f61f3c5aa42db849e02743eb82610849012e02582d58352366a15cc0e729b64502025c04b027202a403785df0326039c1b8939085630cbc09d4235865e04ec197823503ae233403b81f1032600840f94263865e054c02a82628547) (ReplayFast.packedGroup 6 0x41c772402f865e00640178021002600c40f9813a80630cbc0e684f3002d00be1978055005a00bc0e68019007e3adc3359233002d00be1978055049205dc10f82610c1e1d642aa402d80160cbc04a8055049205dc10f803b0c1d00a610f81770c1e005400c824903120cbc0e681f5029a0154174801302963a5c15785090161007e38f90e30912262a00bc32f00523c5c00b8141003e0cbc016818c8053007c0a08017065e00a4018802f1f1900c604c8015065e00c4124822522a900c60a1809901260054197928d236206fc19b91c122aa0db400583e6805f0cbc7db832f03d23baa016c1e31f6d00ae2088d150a19007e0798017003e0cbc015802d1eae0c64087832f00023edc15a85a117a900b61978017003e144c80a850b11be12b435181ef065e0c642c98e6a80570cbc00b801f0a264054285814101e600ac017801508460f840869263065e002c68a8dd5065e0b0c0168f170b462f4a017c32f002e007c289926300c21e4480a850b01e60c6401790e506620f841a3402f865e00bc0f78103039a1dc484f840d04fa37547de85350a5e05e411483a8805f438408191c8803f007c015c0170375007e0148099065e007c7ab8697001609ea00fc01f005200bc01583e1240d00ae014801f005e00ac280809901e600541978031203e40c435b85630ac2155c77f830b205d00c6079801f00ca1aec26d8865101a005c197829d003a47741d983192532043c0da907e805f00ac00b802f0ec6172419782a4805f00ac07980650a020cbc0178031243a481c1d9801d053a407c2b0902e8063005c19785c9041a40c2017c0650d76136c42f91030a020cbc017860d20b500be03286bb09b6217c8818501065e486c33e92070766007414e901f007a132a015c5010282005c079832f0ba6168c2d0802b0242055c79d921b053a1a4469982e51e8900ae2e9859b002a00ac0e78283084500ae04c8093002a0cbc1f0810d206246c4179829d029655645e7401f803e0cbc7b4401f80521b0c94b82da803b1aec0e54017802e08ac00f801d005600bc1a4819d002a0cbc3b881b5209e3d1c211808104d62cf2017c01f003a00ac1a484ff0a1202640ce832f0ee23e3478b883522ce01040178d3080570cbc03081b7002a0bfc17e401d80c206dc1a485090132007c0ce832f01e2007417f832f1ef63ee415f8030803b06a400f8349008a024c197802b00390116197801f1f1a0ecc284804181e60cbc78b82b51f72459c0318f570d5a498c256883500023efc26d88dd0e7900ae0158509002a0cbc020804503ea1094998895e808b0cbc7c68509065e0e7489a40418056018404c81b701e20d240ce803180162f6c016c32f172e3c5c7bd835904fd00ae03081b70181007e00f802d033a01840db80410692024c01581a9065e0072016c32f06920c5c48a402b803e005c197802b1eae257c2848e608057007c00b802b065e00b47bd8fb9057e3e32017c32f05d20434080402d833a00541978509055601d4979894705d2233200fc017003e0cbc2848e4e803f03cc00f832f1eae067400a809d0052018404c84ff036e00b40e783b307ba375417f84251ef63e6c7b48fb906f200f414291f2805b06dc086828306d500a600b822a803f067400b802b002a0cbc04e8029027601840498099017e06dc0ac821b0532052c0fa8399003d00a600a819d013a06a498a82fb019e00a2015c32f044608840648cf8805304540fa804905ea35a405580e6803b0424775401781e60cbc03e8147028200a401581390276005c00e850f02ba0b5410f824703ea012c17a8d14803b0cbc03e813900de04ec0ce801523e200b402492dd101e007417a84a125e100b6197807d027604e47b4825500de02dc075805b002a0464a088e5f011200bc3db87b5076642e40e88d25027a1e8c28d82cd014e21e429d870505a5005e00b81748057005c1978f17065e051c03f807d0a2614340798141005600b472f94110d2a04648a3921b008a040c0da8fbd20620164808402d8d2a0054197805103de073402a81ce80570cbc03f807d07660f641f0805d00625044015802d260a38cc6ac817f1d9501761ec832f00fe1a5472f8ecb00a24c141438d1500d2182c0a5817f1ad2017409a40698686134a014c32f005205b2018c32f023200bc8078921202100a60a3801701e600c4034807d065e04ec09c8175048e3da407f83b3021a00a40248e5f005d03fe00a824b084500c607f84fd028e005c0798015065e05ac034817b08460ecc0c58f3b1e52057c018802e8317005421183b3084a13f403e832f07b2062c0cb802f1cbe0a9c6e7817e805f016c08c802e832f50440188ded02fd062e00a8425065e404c6dc817f1cbe015a0bfc2f51b8905ee0ce807d065e3c5c1978139081a00541284175865e3c5a034c0ff00fa0cbc0ba840d00d105d600b814701fe47c4791832f1e5e01f427e81751eae0acc02bc05717b505d6197820082d701f4158415f865e3cbc1538f2881ff05040a3801700fa0cbc287815f002a0cbc0bb82c9027204ec02280ff01e2039c9a4842282bf01f4197813b1e2e05760d48d9b03ea067419782350095051e00a81c1002e0cbc78b807d065e04e409d85df1225005e19780170282077c7c64017802e07e2017d33323e5005e03e832f005e0acc7ab9343002e06a40ce832f005e)))) (q (q (ReplayFast.packedGroup 6 0x4424081bf0f2a2664385878e805b06fc9d192510e1610aa010c00b037e001c3b881771376044c016848908660084199402d8016001c0df877102ee044c19887631b4203ac0088607051e0a340358cf3258e471c02b93a28043002c0bb8113037e1dc4244832d043100560db8eb8802305dc5b9801102ee2e1c00593dd13990046005801102ee2dcc4e68a41000e05540db8b8721da0d8ca5e80b711de3edc7c687d103d604a2008c00b02ee2dcc4e68ab508a24dac5c3400782ee0fec003801500222df40e08ab516e6186c0ad8127252500460058011036206dc00a8007037e05cc7e184810b9e0fec1a4926501b21e5407e401782ee2732008c011084a108c005816d0f22181c00b80911ef5005e005817701ad00460058177000e06fc0b981550382005c00885070042025c0b780af2392049c0cc8f191e3e1ca406640218022007e0bb81bf004d00460058017038205540bb8015000e06fc0b98011119a073c4dd83e101c245540008239040a00ec0ca4017801607040aa8177002a001c0df817309de00444dd80e1002e3f34043808a802f002c6da8194802300440c483a104e50056005800702ee181c212842301da118c11f809f002a005a003c1bd0016180c2fd801f035205b400381bf02e605dc3ba858f068613a421a9578800f06a4003801f82aa03da003c00b0042001c00f81bf02ee144c28a807902da1e4426884cf002200042c6802f064600b40898073246637dc1bf8898805b002c00081bf02e605dc01680cb1d62169474e402f80160fec0df8173083e258c01489991a3a11d49d68388805b01e430386030646435c1ba82070b02531444c4021803e00840e08fb71e2e07847274021837e17ec30180210d96138c912858e8043002c0aa8007003e05dc28884d10382004410983bb032a455c686818505b245bc6da4007803e06fc2fd8603004213b4003925d09f2163a010c00b003e06fc0b98021287a025c0df8021287a143434a921a8043002c00f81bf02e617ec30180210ee249741ef858f09ce472419a831b02ad001e00581bf000d008600581bf02e6007c2fd860302421b0427387d70b1d007e00581bf02ee073c4dd83d907a60f741f08021005a06a401781550a1a1a54005802d037e05cc18e8031003e0cd2018c00b02ee032a017c021035217ec301802f09f2163c4298590805f06a40b6402d837e1b0415640218352002c0bb81bf137623340c883fb0bf600b43c881550a2601dc0f891b10042038c0709495142a26f40ee89cc805b00c40bb81bf039e0f8401780390b1a00b400581c1037e05dc4dd8173032a50c40708001040a00ee08d85a103ce3ba201cc1bf02ee2334301834322ae34348e0402f805e00c60df81770bf6180c2c8812d0a2100be0058177037e073c1f08173047200b6271816c8057002c05e826b006e2f441ab8e41010606d2014c1af199d009e0058c0905e5007600580b88037002c072401980160a7a00bc00b01650056121800b0265004e38f80ba8017005c026800b065e01b4063400b8016013408f80850031002e00d800b09ea005a005c01b00561c7c0268013002a0cbc00b858b0016094401c400b801600641978137022a101c38f804d0b1602b200dc0270455002e005804d02e209740308483005a07f2005c02700520054212846508460ecc197800b005e0fec02680270032004c0b6801b0f221dd40e08193003a066c1e181a30612211c0a8816303da03d40f2401d80260cbc09c87650275006e0138019065e014c04981391ca2006c16e80731c82391c72685a3003900be0178031005b009c00c8013065e04e409d8e4901520454697802c8063002c00c8509078645940429500805f006401780990016505404292972a024592017c02700320cbc09c813b1c920b7408a802da59a391a013c32f0586009c197807d027250f400b4027805e00b4197807d027604e405480190026005401d85130a2a374c0398d9b0d36040c01381170382103426491130062106c06e403b805e00b4197807d027604e405480190026067416a80670a1e045c889803b09120fe4222898c80770cbc03e81390276006416a8067033a143c8898001005e026a018c489076100be197807d027600640178031033a0b5403d4031865e04ec28985151ba6162c34d8102805f209c00c402d80fa00640098015003606740e7802d07ba162c0a3402d80fa0064197813b00360b540ce81390152004c04785df005a04c494c850e805b004c00a81cf0912233419990e70876033c15c401b865e0b0c197831902da04e409d806f0bbe518c6cd877506850066197801b027604e400c8fb71c9e05040f081e71e2e177c775401b83f20cbc00c8015003604dc00b8fb71d5e13a427a8f9b0cbe3ee40e0802d1f1a00bc018926300bd00c618c80d300bd00be197801709ea3ee42748f9b0026005407c81691dd61aac000402d802a0cbc0f181e91e2e03e4775401b865e04ac00d94c9005713a400b401b80360cbc32f8cd2803713d4280812b0132024c197801900260b8c98b802b25be006c8614019803200a6197801709e6393a00cc07d0032139400b4019865e00640ce850f0262162c83c810a803313c400b4013828a0cbc0e6802f03ea00b419781cd0026043401781f5012a005400c8249031205340e08775001605c4014841f1cde) (q (ReplayFast.packedGroup 6 0x90c0d99537054211a40508015068205248978575033a008a000c33d00320b840004021800e2a249c18a368003001c15080eb091a070411981ff2a8e0a44000899907123fec014401980160cf418d80128023001c5978353170d002606880078006001c1628007002206740104007801628540058007143e00245028025016a0702004c00b001211d42488195000e287c50e8019141a009c0e0882326a226f42f08172804f002c00c8a0d07fa11340048491032a289c013848d13f60c6c8b481db1085009e001800b001200645068491032a516c1ff824c8033002c00484750922065450e82330916070415b8823137900260058a27139a00244de886b00324a8c4ef40198016289c24889cd001226f42288af313f628740ca842f13e221ac01384bd00320702013c00b092227340048a27137a21ac13a89de8013002c2488195000e287c00481c1005a28144458181144249045064007800e00240e080258016289c3ca94bd11e621341de800b13bd001e0058a1d0a2e124401380070c32289c1b289bd005600bc10b94bd08d223ac01287d310d21f043798e8d0abe4f52017c00b067d00ae0058a1d144e26f427589f0804f002c01781c1004e2884015800b092211ac0ca82cb218e2832013c02f0382009c015c02b001606e45134027801628745138027286a27c2017c00b143a18642488a27001208cc4de8a0d0b96065410a8a2f0a2e03ac3ea945d02e500b6005844d014900ae00589bc804f002c233823f01aa033c02382e7033a37341458e670e3e04441ca402591d61f4c9c98b6e8047000c6a04021801600da00fc4390069005e0e98b28802b0514a93400f8e8a0092006c17d0579001600282d08013002c19c80050011001e240800b08ea271a001c00b0006003424181bf000e11fa006c00b037e17ec003818f0de6074c510817717a20e24014830f1701001e0018177000a06fc0038011039d001e0058007000602f40bb800d03620a8c78b400d8016001c5138003017a00340b68791107a002c0038016801b002c0038003017a05dc151800b02aa289c001870b1e3e1c7c87093bf00e2023478e4007837e05dc00381b1003e00345e88771001e025c0a784d50f9206ba006c00b003e001c0d88155000602f4002817709063fac006916f1b424584117910b0309003600f8015001a001c01180210016000c0aa8feb036200149df80271812472c074823d2529009e0018155090606c405e8213072a1e1c00083df05ad008e00f8007036206fc8e4809700f20a6a00fc00b002a003400381b102aa000c00281bf02ee180c46681cf13760f747f58027023a008419a90e122d6367459e8bdb058e2f2200ac00d000e05540018005037e05dc00a88cd039e0f647f591ab004e09c400f402182ee1c7c8c28266803f002c0018005037e05dc4dd8db50952116c06f4015800e06c40aa81bf000602f40028015045e00ac00284831fd612a422e8188802b001c0d88003037e13bc04b87710023120c12e400d800e05542558002800f000c05e8177000e06440cc800f002206dc0068b872a7e20d4266824e801b002c00181bf017a05dc8e4953f002a044c07a800d1d69005600181bf239254fc7f593bf02ee2d1c0df83311676099413c81248023000c0df80110002472405e8007033205dca9f8b868023001c2d28fb6801f000c00281bf02ee048a003c00b000600140df81771e2e26ec9548003000a007a001c00b0022001c0078451000605dc9b589cc8023000c0bb8b86801f05dc0018b72800f002c0038177000606fc0118ab48007002c0078a15144e1e5424080030ff223c49e340038016003c0038a27090205dc12081910005003e00790b7198e002c00381bf001e008c077925102ce0d4c669400f80161e440df8007004617ec00795270de600ec669830f165d003e00580ef090235bc0df8007004602e40078cd3150a4d6a007c00b000e06fc01187950d39001e005800f002206fc0b98177000e073c3b880150066028c01640158016001c00881bf02e600e49208a0d216e32a2003c00b002206fc0b98015000e00e460888f10ff2002ca308a9f216e26a2003c0150022120401087f911e21e3c027800b0022120400a80210ff223c460881bf02e613143d2878f0e0a1e440078007091200bc19d843b24da0d0492e8ea91d661ca438384b2805f00bc00a83ed000100be00581bf02e6004400a80210ff223c460884c50332003c74e4021a5ee004200ac00b001e001c0df81770ec6005403c83f508b207c41b983f1091200ba00ac00b0022120401081910062091400a87f70e0a1ebc0c38195007a4ecc669403d802200ee3ca82c7196500c60108191002200c471380398016004407781948063002c00880ef0b95005600780310f0e0054756800b001e06fc0b985a11d61005600780148063003c75a402f8636013c11d4021801606fc0b98763001e001c0bb802100621c7c02780cb005e16ac7684031a5ca036a017c00b02ee1c7c02780cb1d4100860058763000e06fc0b9819f03623c443b181c4801f002c00381bf02e605dc089916f1b4226ec010802f0652162c196832504be003c0d592e50186036c05c80fa805f002c0108007037e05dc4dd83f5001f002c01081bf02ee26ec0758011000e05cc97b87f911e200b40178a9f001e10aca8c8f38805f) (ReplayFast.packedGroup 4 0x1fbc4b84037805a334a01accc7196613ac606400580021e44002403396f62d242758ab48063001c6694017849e1bcc19e814500021e4400b8005833a001200bc0171702001c667402580021e54012402f80021e54597401380264dd40154007861e001a016c35b000d00ae1f48006805304fc0034027920e001a005c00b092500967ce800680474d6c003401f858e001a00dc385000d0066005817280271eec003401181de001a004c0c5000d000e001860e800b000c0b24001800e0004002800900222dcc0b8824f04d21bcc34c870b12123f6c5aa86e705de1c0a008c007216e0026005800700022e1c0778005198e05c422f81051d7100160028001001200446694009800e0014000800927062ad2004d0b7000d00160038001000a002487680b700260d8c00c8b1914810066003800900260d8c000821d003211d49e389590efa23bc4798b49089a1ebc4268b5d05be54ec19586748033001c004801306c60bc48764013800e002c0048001000a2a7c5c38e29214e210c13780d68013001c00480d1198d00260038001001208b2000c33d0032008c000801305c20a8400d8003043e0b84a9b848d059e02840a4838f0086392400f8f7d02c23dea00fc1d703d6079c7ba8ee30736007a011c25b000d00660038003028a0cf410f81651f12))) (q (ReplayFast.packedGroup 3 0x2bec6418c750022006a006c00300021e440a2800d001e0064016802b002e008422b802518190086010802d800600bc589402b80021e448ab8003001e006400b8c6d08aa008601a801380021e4400a80131965006600180010f22331c59784750032336c8ab802a8033331c0018b2f08a200140008791025e1d441a0827308d212cc00e81c6802f1e54000400f80422a7a001c0050b3600043c88153043a34349fa943121da003c747800280271bcc0094005828a005c0028018805700043c88cc719a6320c228800908ea004c0c186f3002a0072012c0010f2200543798025005600b4659402b802600ac22888711976) (q (ReplayFast.packedGroup 2 0x140198b86800b001400080bd0022001ca3087f70fa2009c00f8bc8800f000412786f3000600c4597400180020034093800f005a115400180010f22002c00a80130de6001c01b400b802200740168003001600d42398022801f000c00680010f22003c1a586f3024e00b400380371965003e0018b5d18da) (ReplayFast.packedGroup 1 0x1049e1bcc19e8003000a2ad400382ef16f62d5430e80090051001e000833d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35413 : (runProg 6 (evenMask 217) (s35413,get4 s35413 0) p35413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h16 h39 h40 h60 h63 h80 h84 h88 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z7572 u88 88),(R u1 Z3 1)⟩,⟨Z606,(R Z4829 u102 102),Z606,Z606⟩,⟨Z1416,(R (R Z5451 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z6578,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z147,Z3715,Z7821,Z147⟩,⟨Z936,Z5005,Z936,Z936⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5644 u60 60) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z329,Z4064,Z329,Z329⟩,⟨(R Z1142 u88 88),Z5131,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u100 Z1860 100),Z6014,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u126 Z2778 126),(R Z7233 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z504,Z4655,Z504,Z504⟩,⟨Z1322,(R (R Z5300 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2175,(R (R Z6310 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7648 u88 88),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4891 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5500 u60 60) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6654,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z194,Z3741,Z194,Z194⟩,⟨Z992,(R Z5057 u84 84),Z992,Z992⟩,⟨Z1639,(R Z5694 u120 120),Z1639,Z1639⟩,⟨(R u113 Z2557 113),Z7064,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z365,Z4194,Z365,Z365⟩,⟨Z1172,Z5173,Z1172,Z1172⟩,⟨Z1931,Z6082,Z1931,Z1931⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7305 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z531,Z4737,Z531,Z531⟩,⟨Z1349,(R Z5334 u84 84),Z1349,Z1349⟩,⟨Z2197,Z6362,Z2197,Z2197⟩,⟨Z3318,(R (R Z7449 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7697 u40 40),(R u65 Z63 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z4934 u60 60) u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1490 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,(R (R Z6764 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z259,Z3800,Z259,Z259⟩,⟨Z1008,(R (R Z5079 u84 84) u102 102),Z1008,Z1008⟩,⟨Z1729,(R (R Z5740 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2604 113),Z7100,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z429,(R (R Z4300 u84 84) u120 120),Z429,Z429⟩,⟨Z1204,Z5211,Z1204,Z1204⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,⟨(R u49 Z2908 49),Z7364,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z554,Z4769,Z554,Z554⟩,⟨Z1376,(R Z5368 u84 84),Z1376,Z1376⟩,⟨Z2235,Z6434,Z2235,Z2235⟩,⟨Z3370,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,(R Z7769 u40 40),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4970 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z5591,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R (R Z6821 u40 40) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3866,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1106,Z5103,Z1106,Z1106⟩,⟨(R Z1817 u103 103),(R (R (R Z5857 u60 60) u120 120) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2654 u36 36) u60 60),(R Z7180 u40 40),(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨Z478,Z4443,Z478,Z478⟩,⟨Z1220,(R Z5249 u102 102),Z1220,Z1220⟩,⟨Z2150,Z6222,Z2150,Z2150⟩,⟨(R Z2996 u124 124),(R (R Z7410 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z574,Z4799,Z574,Z574⟩,⟨Z1396,(R Z5422 u102 102),Z1396,Z1396⟩,⟨(R u100 Z2270 100),(R Z6502 u40 40),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3434,(R Z7489 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3500,Z7599,(R u1 Z10 1)⟩,⟨(R Z613 u80 80),Z4842,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1424,Z5459,Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z6594,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z164 u36 36),Z3722,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z960,(R (R Z5009 u60 60) u124 124),Z960,Z960⟩,⟨(R u93 Z1590 93),Z5657,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,(R Z4108 u120 120),Z340,Z340⟩,⟨Z1146,(R Z5139 u102 102),Z1146,Z1146⟩,⟨(R u100 Z1864 100),Z6034,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u39 Z2793 39),(R Z7265 u40 40),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z508,(R Z4677 u120 120),Z508,Z508⟩,⟨Z1330,(R Z5313 u84 84),Z1330,Z1330⟩,⟨Z2179,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2179,Z2179⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3551,(R (R Z7661 u40 40) u88 88),Z35⟩,⟨(R Z693 u16 16),(R Z4905 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6690,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z996,Z5062,Z996,Z996⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5702 u60 60) u120 120) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4227,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1191,(R (R Z5180 u60 60) u124 124),Z1191,Z1191⟩,⟨(R Z1946 u40 40),Z6102,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2845,(R Z7324 u40 40),Z2845,Z2845⟩⟩,⟨⟨Z537,(R (R Z4748 u60 60) u124 124),Z537,Z537⟩,⟨Z1355,(R Z5340 u84 84),Z1355,Z1355⟩,⟨Z2204,Z6382,Z2204,Z2204⟩,⟨Z3325,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,Z7703,(R u65 Z67 65)⟩,⟨(R Z771 u80 80),(R Z4945 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2475,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2475,Z2475⟩⟩,⟨⟨Z265,Z3816,Z265,Z265⟩,⟨Z1042,(R (R Z5084 u84 84) u120 120),Z1042,Z1042⟩,⟨(R Z1735 u36 36),(R (R Z5798 u102 102) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2614 113),(R Z7111 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4316,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1208,(R (R Z5219 u60 60) u124 124),Z1208,Z1208⟩,⟨(R u45 Z2096 45),Z6170,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2933 113),(R Z7376 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,(R Z4775 u102 102),Z558,Z558⟩,⟨Z1382,(R (R (R (R Z5387 u60 60) u84 84) u102 102) u124 124),Z1382,Z1382⟩,⟨Z2239,(R Z6450 u88 88),Z2239,Z2239⟩,⟨Z3382,(R (R Z7470 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,Z7778,(R u65 Z116 65)⟩,⟨Z901,(R (R Z4976 u60 60) u124 124),Z901,Z901⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5602,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3881,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨(R u100 Z1848 100),Z5966,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2713 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,(R (R Z4504 u60 60) u124 124),Z489,Z489⟩,⟨Z1254,(R (R Z5255 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2157,(R Z6246 u88 88),Z2157,Z2157⟩,⟨(R Z3023 u60 60),(R (R (R Z7415 u16 16) u40 40) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z581,(R Z4804 u102 102),Z581,Z581⟩,⟨Z1403,(R Z5427 u120 120),Z1403,Z1403⟩,⟨(R u100 Z2277 100),Z6534,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3452,(R Z7506 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R Z7610 u40 40),(R u65 Z20 65)⟩,⟨(R Z617 u80 80),Z4852,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1437 u60 60),(R (R Z5477 u102 102) u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2329,(R Z6614 u40 40),Z2329,Z2329⟩⟩,⟨⟨Z172,Z3729,Z172,Z172⟩,⟨Z981,(R (R (R Z5026 u60 60) u102 102) u124 124),Z981,Z981⟩,⟨Z1606,(R Z5674 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4128 u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1154,(R Z5144 u120 120),Z1154,Z1154⟩,⟨(R u100 Z1868 100),Z6050,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z7296 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z512,(R (R Z4699 u60 60) u124 124),Z512,Z512⟩,⟨Z1336,(R Z5321 u84 84),Z1336,Z1336⟩,⟨Z2184,(R (R Z6330 u16 16) u80 80),Z2184,Z2184⟩,⟨Z3264,(R (R Z7438 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R (R Z7665 u40 40) u88 88),(R u1 Z39 1)⟩,⟨Z714,Z4915,Z714,Z714⟩,⟨(R u29 Z1475 29),Z5527,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6716 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1000,Z5068,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5721 u102 102) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z392,(R Z4256 u84 84),Z392,Z392⟩,⟨(R Z1195 u88 88),(R Z5194 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1990 39),Z6114,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2853,(R Z7336 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z543,Z4754,Z543,Z543⟩,⟨Z1359,(R (R Z5348 u84 84) u120 120),Z1359,Z1359⟩,⟨(R Z2212 u47 47),(R Z6402 u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3337,(R (R Z7457 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z7716,(R u65 Z71 65)⟩,⟨Z776,(R (R (R Z4949 u60 60) u84 84) u124 124),Z776,Z776⟩,⟨(R u29 Z1503 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2485 u80 80),(R (R Z6786 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z275,Z3829,Z275,Z275⟩,⟨(R u93 Z1076 93),Z5090,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1753 100),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2626,Z7141,Z2626,Z2626⟩⟩,⟨⟨Z459,(R Z4336 u102 102),Z459,Z459⟩,⟨Z1212,Z5230,Z1212,Z1212⟩,⟨(R u109 Z2122 109),(R Z6186 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z562,(R Z4785 u84 84),Z562,Z562⟩,⟨Z1388,(R Z5403 u84 84),Z1388,Z1388⟩,⟨Z2243,(R Z6466 u88 88),Z2243,Z2243⟩,⟨Z3395,(R (R Z7477 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,Z7785,(R u65 Z126 65)⟩,⟨Z926,Z4986,Z926,Z926⟩,⟨(R u29 Z1555 29),(R Z5619 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6879,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3885,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1119,Z5116,Z1119,Z1119⟩,⟨(R u100 Z1852 100),(R Z5982 u88 88),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2731 u125 125),(R (R Z7198 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z496,(R (R Z4544 u60 60) u124 124),Z496,Z496⟩,⟨(R u93 Z1287 93),(R Z5264 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,Z6270,Z2162,Z2162⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7421 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4810 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1408,Z5436,Z1408,Z1408⟩,⟨(R u100 Z2286 100),Z6542,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3460,Z7532,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R (R Z7635 u40 40) u88 88),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4871 u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1451,(R (R Z5491 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2334 45),Z6638,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u100 Z180 100),Z3735,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z986 u84 84),(R Z5043 u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1629 u16 16),Z5687,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2553 113),(R Z7011 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z353,(R Z4176 u120 120),Z353,Z353⟩,⟨Z1165,(R Z5160 u102 102),Z1165,Z1165⟩,⟨(R u45 Z1880 45),Z6066,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7300 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z519,(R (R (R Z4712 u60 60) u120 120) u124 124),Z519,Z519⟩,⟨Z1344,(R Z5327 u84 84),Z1344,Z1344⟩,⟨Z2188,(R (R Z6346 u16 16) u80 80),Z2188,Z2188⟩,⟨Z3284,(R (R Z7444 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z7674 u88 88),(R u1 Z43 1)⟩,⟨(R Z721 u80 80),Z4924,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1485 93),Z5535,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u16 16) u47 47),Z6735,(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩⟩,⟨⟨Z249,Z3793,Z249,Z249⟩,⟨Z1004,(R Z5074 u84 84),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5734 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4278 u84 84) u102 102),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1199 u88 88),(R Z5203 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z6130,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R Z2865 u40 40),Z7351,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z547,(R Z4759 u102 102),Z547,Z547⟩,⟨Z1368,(R (R Z5359 u84 84) u120 120),Z1368,Z1368⟩,⟨Z2222,(R Z6418 u40 40),Z2222,Z2222⟩,⟨Z3353,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7745 u40 40),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4961,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z285,Z3852,Z285,Z285⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨(R u39 Z1783 39),(R (R Z5844 u60 60) u124 124),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R Z2650 u60 60),Z7154,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z471,(R (R Z4409 u60 60) u124 124),Z471,Z471⟩,⟨Z1216,Z5242,Z1216,Z1216⟩,⟨Z2138,(R Z6202 u40 40),Z2138,Z2138⟩,⟨(R u126 Z2979 126),(R (R Z7404 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z567,(R (R Z4790 u84 84) u102 102),Z567,Z567⟩,⟨Z1392,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1392,Z1392⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6482 u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3422,(R (R Z7484 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R Z7804 u40 40),(R u65 Z130 65)⟩,⟨(R Z931 u84 84),(R Z4993 u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1565 29),Z5633,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R Z6909 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z317,(R (R Z4039 u60 60) u124 124),Z317,Z317⟩,⟨Z1131,(R Z5123 u120 120),Z1131,Z1131⟩,⟨(R u100 Z1856 100),(R Z5998 u40 40),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2750,(R Z7203 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z500,(R (R Z4608 u102 102) u120 120),Z500,Z500⟩,⟨Z1307,(R (R Z5281 u102 102) u120 120),Z1307,Z1307⟩,⟨Z2170,(R (R Z6298 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u126 Z3198 126),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z595,(R Z4822 u120 120),Z595,Z595⟩,⟨Z1412,Z5443,Z1412,Z1412⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6558,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3465,Z7562,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7574 u88 88),(R u1 Z5 1)⟩,⟨Z607,(R Z4834 u120 120),Z607,Z607⟩,⟨Z1418,(R Z5455 u102 102),Z1418,Z1418⟩,⟨(R u109 Z2318 109),Z6582,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z158,Z3716,Z7828,Z158⟩,⟨Z941,Z5006,Z941,Z941⟩,⟨(R u93 Z1580 93),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z331,Z4065,Z331,Z331⟩,⟨(R Z1143 u88 88),Z5132,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u100 Z1861 100),Z6018,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7234 u88 88),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z505,(R Z4660 u120 120),Z505,Z505⟩,⟨Z1327,(R Z5303 u120 120),Z1327,Z1327⟩,⟨Z2176,(R (R Z6313 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R (R Z7652 u40 40) u88 88),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4894 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z5503 u60 60) u120 120) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2359 109),Z6658,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z993,Z5058,Z993,Z993⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5695 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z7066,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4196,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1173,(R Z5174 u120 120),Z1173,Z1173⟩,⟨Z1942,Z6086,Z1942,Z1942⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7306 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z533,Z4738,Z533,Z533⟩,⟨Z1350,(R Z5335 u84 84),Z1350,Z1350⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨Z3319,(R (R Z7450 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7698,(R u65 Z64 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4939 u84 84),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1491 93),(R Z5552 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2469,(R Z6771 u40 40),Z2469,Z2469⟩⟩,⟨⟨Z261,Z3810,Z261,Z261⟩,⟨Z1009,(R Z5081 u84 84),Z1009,Z1009⟩,⟨Z1730,(R Z5743 u120 120),Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R Z7107 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1205,(R Z5213 u102 102),Z1205,Z1205⟩,⟨(R u45 Z2084 45),Z6150,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z7370 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4770,Z555,Z555⟩,⟨Z1377,(R (R Z5369 u84 84) u120 120),Z1377,Z1377⟩,⟨Z2236,Z6438,Z2236,Z2236⟩,⟨Z3373,(R (R (R Z7467 u16 16) u40 40) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R Z7774 u40 40),(R u1 Z103 1)⟩,⟨Z883,Z4973,Z883,Z883⟩,⟨(R u93 Z1532 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z6823 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3868,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1107,Z5104,Z1107,Z1107⟩,⟨(R u100 Z1845 100),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z481,(R (R Z4460 u60 60) u124 124),Z481,Z481⟩,⟨Z1221,Z5252,Z1221,Z1221⟩,⟨Z2151,(R (R Z6234 u16 16) u80 80),Z2151,Z2151⟩,⟨Z2999,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z575,Z4800,Z575,Z575⟩,⟨Z1400,Z5424,Z1400,Z1400⟩,⟨Z2272,Z6518,Z2272,Z2272⟩,⟨Z3437,Z7492,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,Z7601,(R u1 Z11 1)⟩,⟨(R Z614 u80 80),(R Z4845 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,(R Z5460 u120 120),Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R Z6602 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z165 u36 36),Z3724,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z962,(R Z5022 u102 102),Z962,Z962⟩,⟨(R u93 Z1591 93),Z5658,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,(R (R Z4111 u60 60) u124 124),Z343,Z343⟩,⟨(R Z1147 u88 88),Z5141,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u100 Z1865 100),Z6038,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u63 (R u39 Z2795 39) 63),(R (R Z7293 u16 16) u80 80),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z509,(R (R Z4683 u60 60) u124 124),Z509,Z509⟩,⟨Z1332,(R Z5316 u84 84),Z1332,Z1332⟩,⟨Z2180,(R (R Z6321 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u63 (R (R Z3234 u47 47) u61 61) 63),(R (R Z7435 u16 16) u80 80),(R u63 (R (R Z3234 u47 47) u61 61) 63),(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R (R Z7662 u40 40) u88 88),(R u1 Z36 1)⟩,⟨(R Z694 u16 16),Z4907,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1471 29),Z5521,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),Z6694,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z997,(R Z5064 u102 102),Z997,Z997⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5718 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z380,(R (R Z4243 u60 60) u124 124),Z380,Z380⟩,⟨Z1192,(R Z5183 u120 120),Z1192,Z1192⟩,⟨(R Z1948 u40 40),Z6106,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2847,Z7330,Z2847,Z2847⟩⟩,⟨⟨Z539,Z4751,Z539,Z539⟩,⟨Z1356,(R (R Z5343 u84 84) u102 102),Z1356,Z1356⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨Z3328,(R (R Z7454 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R Z7706 u40 40),(R u65 Z68 65)⟩,⟨(R Z772 u80 80),(R Z4946 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5566,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2478,(R (R Z6782 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z267,Z3817,Z267,Z267⟩,⟨(R u29 Z1044 29),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1736 u36 36),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2615 113),(R Z7112 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4320,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1209,Z5224,Z1209,Z1209⟩,⟨(R u109 Z2110 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),Z7377,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,(R Z4780 u120 120),Z559,Z559⟩,⟨Z1383,(R Z5397 u84 84),Z1383,Z1383⟩,⟨Z2240,(R Z6454 u88 88),Z2240,Z2240⟩,⟨Z3392,(R (R Z7472 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,Z7779,(R u65 Z117 65)⟩,⟨Z906,Z4980,Z906,Z906⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5604 u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1116,(R Z5111 u120 120),Z1116,Z1116⟩,⟨(R u100 Z1849 100),(R (R Z5970 u16 16) u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2714 113),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z491,(R Z4519 u102 102),Z491,Z491⟩,⟨(R u29 Z1255 29),(R Z5259 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,Z6254,Z2158,Z2158⟩,⟨Z3045,(R (R Z7416 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z585,Z4806,Z585,Z585⟩,⟨Z1404,(R (R Z5428 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u100 Z2279 100),(R Z6537 u40 40),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3454,(R Z7511 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7611 u40 40),(R u65 Z21 65)⟩,⟨Z618,(R Z4855 u120 120),Z618,Z618⟩,⟨Z1440,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2330 45),(R Z6618 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3730,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z983 u84 84),Z5036,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1624,(R Z5675 u102 102),Z1624,Z1624⟩,⟨(R u113 Z2550 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4140,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1155,(R (R Z5145 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u100 Z1869 100),(R Z6054 u88 88),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u63 Z2802 63),(R (R Z7297 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z513,(R (R Z4700 u60 60) u124 124),Z513,Z513⟩,⟨Z1341,(R Z5322 u84 84),Z1341,Z1341⟩,⟨Z2185,(R (R Z6334 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u63 Z3272 63),(R (R Z7440 u16 16) u80 80),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R (R Z7666 u40 40) u88 88),(R u1 Z40 1)⟩,⟨(R Z718 u80 80),Z4916,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5528 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R Z6723 u40 40),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1001,(R Z5069 u120 120),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4258 u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1196 u88 88),(R Z5196 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1993 39),Z6118,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2855,(R Z7339 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z544,Z4755,Z544,Z544⟩,⟨Z1360,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1360,Z1360⟩,⟨Z2218,Z6406,Z2218,Z2218⟩,⟨Z3339,(R (R Z7459 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7734,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4955,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5573 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2486 u80 80),(R (R Z6787 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z276,Z3830,Z276,Z276⟩,⟨(R u93 Z1077 93),Z5091,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1763 u102 102),(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2628,(R Z7145 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z460,Z4344,Z460,Z460⟩,⟨Z1213,(R Z5231 u120 120),Z1213,Z1213⟩,⟨(R u109 Z2128 109),Z6190,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7400 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z563,(R Z4786 u84 84),Z563,Z563⟩,⟨Z1389,(R (R Z5404 u84 84) u120 120),Z1389,Z1389⟩,⟨Z2246,(R Z6470 u88 88),Z2246,Z2246⟩,⟨Z3397,(R (R Z7478 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7792,(R u65 Z127 65)⟩,⟨Z927,(R Z4987 u120 120),Z927,Z927⟩,⟨(R u29 Z1556 29),(R (R Z5621 u102 102) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z314,Z3886,Z314,Z314⟩,⟨Z1121,Z5120,Z1121,Z1121⟩,⟨(R u100 Z1853 100),Z5986,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2734,(R (R Z7199 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z497,(R Z4595 u102 102),Z497,Z497⟩,⟨(R u93 Z1292 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,Z6278,Z2164,Z2164⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7422 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),Z4815,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1409,Z5437,Z1409,Z1409⟩,⟨(R Z2291 u124 124),Z6546,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3462,Z7533,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7636 u88 88),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4872 u102 102) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1460 u84 84),(R Z5495 u120 120),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2336 45),Z6642,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3737,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z988,(R (R Z5044 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1630 u16 16),Z5688,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2554 113),(R Z7012 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,(R (R Z4179 u60 60) u124 124),Z354,Z354⟩,⟨Z1167,(R (R Z5161 u102 102) u120 120),Z1167,Z1167⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6070 u40 40),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7301 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z522,Z4733,Z522,Z522⟩,⟨Z1345,(R Z5329 u84 84),Z1345,Z1345⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨(R u126 Z3306 126),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R Z7683 u88 88),(R u1 Z44 1)⟩,⟨Z722,(R Z4928 u102 102),Z722,Z722⟩,⟨(R u93 Z1486 93),Z5536,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u47 47),(R Z6736 u88 88),(R (R (R Z2459 u16 16) u40 40) u47 47),(R (R (R Z2459 u16 16) u40 40) u47 47)⟩⟩,⟨⟨Z250,Z3794,Z250,Z250⟩,⟨Z1005,(R Z5075 u84 84),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5735 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z7082,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4280 u84 84) u102 102),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1200,(R (R Z5204 u84 84) u120 120),Z1200,Z1200⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z6134,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨Z2893,(R Z7354 u40 40),Z2893,Z2893⟩⟩,⟨⟨Z548,(R Z4764 u120 120),Z548,Z548⟩,⟨Z1369,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1369,Z1369⟩,⟨Z2224,Z6422,Z2224,Z2224⟩,⟨Z3357,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7746 u40 40),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4962 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),(R Z6794 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z287,Z3854,Z287,Z287⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨(R Z1789 u36 36),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2651 u36 36),Z7168,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z472,(R (R Z4412 u60 60) u124 124),Z472,Z472⟩,⟨Z1217,(R Z5243 u120 120),Z1217,Z1217⟩,⟨Z2139,Z6206,Z2139,Z2139⟩,⟨(R u126 Z2989 126),(R (R Z7405 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z568,(R Z4793 u84 84),Z568,Z568⟩,⟨Z1393,(R (R (R (R Z5412 u60 60) u84 84) u120 120) u124 124),Z1393,Z1393⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z6486 u88 88),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3427,(R (R Z7485 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z139,Z3707,(R Z7805 u40 40),Z139⟩,⟨(R Z932 u84 84),Z4997,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5635 u60 60) u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2521 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4040 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1138,(R (R Z5124 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u100 Z1857 100),Z6002,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2753,Z7218,Z2753,Z2753⟩⟩,⟨⟨Z501,(R (R (R Z4611 u60 60) u102 102) u124 124),Z501,Z501⟩,⟨Z1310,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1310,Z1310⟩,⟨Z2171,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2171,Z2171⟩,⟨(R u126 Z3199 126),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,(R (R Z4823 u60 60) u124 124),Z599,Z599⟩,⟨Z1413,Z5447,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6562,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3467,(R Z7567 u88 88),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7579,(R u1 Z8 1)⟩,⟨Z611,(R (R Z4835 u60 60) u124 124),Z611,Z611⟩,⟨Z1419,Z5457,Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z6586,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z162,Z3718,Z162,Z162⟩,⟨Z957,Z5007,Z957,Z957⟩,⟨(R u93 Z1581 93),(R Z5654 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z332,(R Z4087 u102 102),Z332,Z332⟩,⟨(R Z1144 u88 88),Z5133,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u100 Z1862 100),Z6022,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2787,Z7239,Z2787,Z2787⟩⟩,⟨⟨Z506,(R (R Z4663 u60 60) u124 124),Z506,Z506⟩,⟨Z1328,(R (R Z5304 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2177,(R (R Z6314 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7656 u88 88),(R u65 Z32 65)⟩,⟨Z671,(R (R Z4895 u60 60) u124 124),Z671,Z671⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5512 u102 102),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6666,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z994,Z5060,Z994,Z994⟩,⟨(R Z1654 u88 88),(R Z5698 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2574,(R (R Z7069 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4200,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1186,(R (R Z5175 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1943,Z6090,Z1943,Z1943⟩,⟨Z2841,Z7311,Z2841,Z2841⟩⟩,⟨⟨Z535,Z4740,Z535,Z535⟩,⟨Z1353,(R (R Z5336 u84 84) u120 120),Z1353,Z1353⟩,⟨Z2199,Z6374,Z2199,Z2199⟩,⟨Z3320,(R (R Z7451 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7699,(R u65 Z65 65)⟩,⟨(R Z750 u47 47),(R Z4941 u84 84),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1493 93),(R Z5553 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2472,(R (R Z6779 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z262,Z3811,Z262,Z262⟩,⟨Z1010,(R Z5082 u84 84),Z1010,Z1010⟩,⟨(R Z1733 u36 36),(R (R Z5744 u60 60) u124 124),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2612 113),(R Z7109 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1206,Z5217,Z1206,Z1206⟩,⟨(R u45 Z2090 45),Z6154,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2927 113),(R Z7372 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4771,Z556,Z556⟩,⟨Z1380,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1380,Z1380⟩,⟨Z2237,Z6442,Z2237,Z2237⟩,⟨Z3375,(R (R Z7468 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7776,(R u1 Z104 1)⟩,⟨Z894,Z4974,Z894,Z894⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5599 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2508 113),(R Z6831 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3875,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1108,(R Z5106 u102 102),Z1108,Z1108⟩,⟨(R u100 Z1846 100),Z5954,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2682 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,Z4487,Z486,Z486⟩,⟨Z1224,Z5253,Z1224,Z1224⟩,⟨Z2152,Z6238,Z2152,Z2152⟩,⟨(R u63 Z3011 63),(R (R Z7412 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z579,Z4801,Z579,Z579⟩,⟨Z1401,Z5425,Z1401,Z1401⟩,⟨(R u100 Z2273 100),Z6525,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3439,Z7499,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7603,(R u1 Z18 1)⟩,⟨Z615,(R (R Z4846 u60 60) u124 124),Z615,Z615⟩,⟨Z1427,(R (R Z5461 u60 60) u124 124),Z1427,Z1427⟩,⟨(R u109 Z2326 109),(R Z6606 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z166 u36 36),Z3725,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z979,(R Z5023 u102 102),Z979,Z979⟩,⟨(R u93 Z1593 93),(R Z5659 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z347,(R (R Z4112 u60 60) u124 124),Z347,Z347⟩,⟨Z1148,Z5142,Z1148,Z1148⟩,⟨(R u100 Z1866 100),(R (R Z6042 u16 16) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u63 Z2796 63),(R (R Z7294 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z510,(R (R Z4684 u60 60) u124 124),Z510,Z510⟩,⟨Z1333,(R (R Z5318 u84 84) u102 102),Z1333,Z1333⟩,⟨Z2182,(R (R Z6322 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u63 (R (R Z3235 u47 47) u61 61) 63),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u63 (R (R Z3235 u47 47) u61 61) 63),(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R (R Z7663 u40 40) u88 88),(R u1 Z37 1)⟩,⟨(R Z695 u16 16),Z4910,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),Z5525,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),Z6698,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z998,Z5066,Z998,Z998⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5719 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z383,(R (R Z4244 u60 60) u124 124),Z383,Z383⟩,⟨Z1193,(R (R Z5184 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1949,(R (R Z6109 u16 16) u80 80),Z1949,Z1949⟩,⟨Z2849,(R Z7332 u88 88),Z2849,Z2849⟩⟩,⟨⟨Z541,(R Z4752 u84 84),Z541,Z541⟩,⟨Z1357,(R Z5345 u84 84),Z1357,Z1357⟩,⟨(R Z2210 u47 47),Z6390,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3333,(R (R Z7455 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R Z7708 u40 40),(R u65 Z69 65)⟩,⟨(R Z773 u80 80),(R Z4947 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),Z5567,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2483 u80 80),(R (R Z6784 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z268,Z3823,Z268,Z268⟩,⟨(R u29 Z1056 29),Z5088,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1737,(R (R Z5803 u102 102) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2616 113),(R Z7114 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4333 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1210,(R Z5226 u102 102),Z1210,Z1210⟩,⟨(R u109 Z2116 109),Z6178,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),Z7386,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,(R (R Z4781 u60 60) u124 124),Z560,Z560⟩,⟨Z1384,(R Z5398 u84 84),Z1384,Z1384⟩,⟨Z2241,(R Z6458 u88 88),Z2241,Z2241⟩,⟨Z3393,(R (R Z7473 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,Z7783,(R u65 Z118 65)⟩,⟨Z907,(R Z4982 u102 102),Z907,Z907⟩,⟨Z1553,(R (R Z5605 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6856 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,⟨Z1117,(R (R Z5112 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u100 Z1850 100),Z5974,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2719 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z492,Z4527,Z492,Z492⟩,⟨(R u93 Z1281 93),Z5262,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z6258,Z2159,Z2159⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7417 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4808,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1406,Z5431,Z1406,Z1406⟩,⟨Z2281,(R Z6538 u40 40),Z2281,Z2281⟩,⟨Z3455,Z7513,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7614,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4856 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1442,Z5488,Z1442,Z1442⟩,⟨(R u45 Z2331 45),(R Z6622 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u100 Z176 100),Z3732,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z984 u84 84),Z5037,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1627 u16 16),(R (R Z5676 u102 102) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),(R (R Z6974 u40 40) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4156 u102 102),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1158,(R Z5158 u102 102),Z1158,Z1158⟩,⟨(R u100 Z1870 100),Z6058,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u63 Z2805 63),(R (R Z7298 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z517,(R (R (R Z4709 u60 60) u120 120) u124 124),Z517,Z517⟩,⟨Z1342,(R (R Z5323 u84 84) u120 120),Z1342,Z1342⟩,⟨Z2186,(R (R Z6341 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u63 Z3273 63),(R (R Z7442 u16 16) u80 80),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7667 u88 88),(R u1 Z41 1)⟩,⟨(R Z719 u80 80),(R Z4917 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5529 u60 60) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2456 u40 40) u47 47),(R (R Z6733 u16 16) u80 80),(R (R Z2456 u40 40) u47 47),(R (R Z2456 u40 40) u47 47)⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1002,(R (R Z5070 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5732,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4260 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1197 u88 88),(R Z5197 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1996 39),(R Z6122 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2858,Z7344,Z2858,Z2858⟩⟩,⟨⟨Z545,Z4756,Z545,Z545⟩,⟨Z1362,(R Z5357 u84 84),Z1362,Z1362⟩,⟨Z2219,Z6410,Z2219,Z2219⟩,⟨Z3351,(R (R Z7460 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z7735,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4957 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2487 u80 80),(R (R Z6789 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z281,Z3843,Z281,Z281⟩,⟨(R u93 Z1082 93),(R Z5093 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R (R Z5840 u60 60) u124 124),Z1765,Z1765⟩,⟨Z2635,(R Z7148 u40 40),Z2635,Z2635⟩⟩,⟨⟨Z465,(R Z4356 u120 120),Z465,Z465⟩,⟨Z1214,(R (R Z5232 u60 60) u124 124),Z1214,Z1214⟩,⟨Z2133,Z6194,Z2133,Z2133⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7402 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z564,(R Z4787 u84 84),Z564,Z564⟩,⟨Z1390,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1390,Z1390⟩,⟨Z2249,(R Z6474 u88 88),Z2249,Z2249⟩,⟨Z3410,(R (R Z7479 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R Z7801 u40 40),(R u65 Z128 65)⟩,⟨Z928,(R (R Z4988 u60 60) u124 124),Z928,Z928⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u39 Z315 39),(R Z3988 u84 84),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1127,Z5121,Z1127,Z1127⟩,⟨(R u100 Z1854 100),Z5990,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2737,(R (R Z7200 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z498,(R Z4596 u102 102),Z498,Z498⟩,⟨(R u93 Z1293 93),(R Z5278 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2165,Z6282,Z2165,Z2165⟩,⟨(R u126 Z3195 126),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z593,(R Z4817 u102 102),Z593,Z593⟩,⟨Z1410,(R Z5439 u120 120),Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z6550,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3463,Z7536,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R Z7641 u88 88),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5496 u60 60) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2338 45),Z6646,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u100 Z185 100),Z3738,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z990,(R (R Z5048 u60 60) u124 124),Z990,Z990⟩,⟨(R Z1631 u16 16),(R (R Z5690 u60 60) u124 124),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2555 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z356,(R (R Z4180 u60 60) u124 124),Z356,Z356⟩,⟨Z1170,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1170,Z1170⟩,⟨(R (R Z1920 u102 102) u103 103),Z6074,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7302 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z524,(R Z4735 u84 84),Z524,Z524⟩,⟨Z1347,(R (R Z5331 u84 84) u102 102),Z1347,Z1347⟩,⟨Z2191,(R Z6354 u88 88),Z2191,Z2191⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7446 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R Z7684 u88 88),(R u1 Z45 1)⟩,⟨Z724,Z4932,Z724,Z724⟩,⟨(R u93 Z1487 93),Z5537,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R Z6749 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R (R Z2460 u16 16) u40 40) u47 47)⟩⟩,⟨⟨Z255,Z3797,Z255,Z255⟩,⟨Z1006,(R Z5076 u84 84),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7083 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,(R Z4288 u84 84),Z406,Z406⟩,⟨Z1202,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1202,Z1202⟩,⟨(R u100 Z2074 100),(R Z6138 u40 40),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u49 Z2895 49),(R Z7362 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,(R (R Z4765 u60 60) u124 124),Z550,Z550⟩,⟨Z1370,(R (R Z5364 u84 84) u102 102),Z1370,Z1370⟩,⟨Z2230,Z6426,Z2230,Z2230⟩,⟨Z3359,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,Z7748,(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4963 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),Z5587,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),(R Z6806 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z290,Z3856,Z290,Z290⟩,⟨Z1096,(R Z5098 u120 120),Z1096,Z1096⟩,⟨(R u100 Z1799 100),(R Z5853 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2652 u36 36) u60 60),Z7169,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z475,(R Z4435 u102 102),Z475,Z475⟩,⟨Z1218,(R (R Z5244 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2144,Z6210,Z2144,Z2144⟩,⟨(R u126 Z2990 126),(R (R Z7406 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z569,(R (R Z4795 u84 84) u120 120),Z569,Z569⟩,⟨Z1394,Z5419,Z1394,Z1394⟩,⟨(R (R Z2268 u36 36) u60 60),Z6494,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3430,(R (R Z7486 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3708,(R Z7808 u40 40),Z141⟩,⟨(R Z933 u84 84),(R (R Z4999 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5639 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R (R Z6932 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z321,Z4052,Z321,Z321⟩,⟨Z1139,Z5127,Z1139,Z1139⟩,⟨(R u100 Z1858 100),Z6006,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2757,(R Z7229 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z502,(R (R (R Z4612 u60 60) u102 102) u124 124),Z502,Z502⟩,⟨Z1316,(R (R Z5295 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2172,(R (R Z6306 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u126 Z3201 126),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z601,Z4826,Z601,Z601⟩,⟨Z1414,Z5448,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6566,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3488,(R (R Z7570 u40 40) u88 88),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7598,(R u1 Z9 1)⟩,⟨(R Z612 u80 80),Z4838,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1421,Z5458,Z1421,Z1421⟩,⟨(R u109 Z2321 109),Z6590,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z163 u36 36),Z3719,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z959,(R Z5008 u120 120),Z959,Z959⟩,⟨(R u93 Z1582 93),Z5656,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z334,(R Z4088 u102 102),Z334,Z334⟩,⟨(R Z1145 u88 88),(R (R Z5135 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u100 Z1863 100),Z6030,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2791,(R Z7240 u40 40),Z2791,Z2791⟩⟩,⟨⟨Z507,(R (R Z4664 u60 60) u124 124),Z507,Z507⟩,⟨Z1329,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1329,Z1329⟩,⟨Z2178,(R (R (R Z6317 u16 16) u40 40) u80 80),Z2178,Z2178⟩,⟨(R u63 Z3216 63),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R (R Z7660 u40 40) u88 88),(R u65 Z34 65)⟩,⟨(R Z692 u16 16),(R (R (R Z4898 u60 60) u120 120) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),Z5515,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),Z6674,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z218,Z3759,Z218,Z218⟩,⟨Z995,Z5061,Z995,Z995⟩,⟨(R Z1655 u80 80),(R (R Z5699 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4220 u102 102),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1187,(R Z5179 u120 120),Z1187,Z1187⟩,⟨(R Z1945 u40 40),Z6094,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2844,(R Z7320 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z536,(R Z4747 u120 120),Z536,Z536⟩,⟨Z1354,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1354,Z1354⟩,⟨Z2203,Z6378,Z2203,Z2203⟩,⟨Z3323,(R (R Z7452 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,Z7702,(R u65 Z66 65)⟩,⟨Z767,(R (R Z4943 u84 84) u102 102),Z767,Z767⟩,⟨(R u93 Z1494 93),(R (R Z5555 u102 102) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,(R (R Z6780 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z263,Z3813,Z263,Z263⟩,⟨Z1015,(R Z5083 u84 84),Z1015,Z1015⟩,⟨(R Z1734 u36 36),(R (R (R Z5747 u60 60) u120 120) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2613 113),(R (R Z7110 u40 40) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1207,(R Z5218 u120 120),Z1207,Z1207⟩,⟨(R u45 Z2095 45),Z6162,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2928 113),(R Z7375 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4773,Z557,Z557⟩,⟨Z1381,(R (R Z5385 u84 84) u102 102),Z1381,Z1381⟩,⟨Z2238,Z6446,Z2238,Z2238⟩,⟨Z3378,(R (R Z7469 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,Z7777,(R u65 Z115 65)⟩,⟨Z900,(R Z4975 u120 120),Z900,Z900⟩,⟨(R u93 Z1534 93),Z5601,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6841,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3880,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1111,Z5108,Z1111,Z1111⟩,⟨(R u100 Z1847 100),Z5962,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2708 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,(R (R Z4503 u60 60) u124 124),Z488,Z488⟩,⟨Z1225,(R Z5254 u120 120),Z1225,Z1225⟩,⟨Z2156,Z6242,Z2156,Z2156⟩,⟨(R u63 Z3018 63),(R (R Z7414 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z580,Z4802,Z580,Z580⟩,⟨Z1402,Z5426,Z1402,Z1402⟩,⟨Z2275,Z6533,Z2275,Z2275⟩,⟨Z3451,Z7500,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R Z7605 u40 40),(R u65 Z19 65)⟩,⟨(R Z616 u80 80),(R Z4850 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1430,(R Z5475 u102 102),Z1430,Z1430⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6610 u40 40),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z167 u36 36),Z3726,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z980,(R (R Z5025 u102 102) u120 120),Z980,Z980⟩,⟨(R Z1604 u127 127),(R (R Z5660 u60 60) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2532 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4126 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1151,Z5143,Z1151,Z1151⟩,⟨(R u100 Z1867 100),Z6046,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u39 Z2797 39),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z511,(R (R Z4697 u60 60) u124 124),Z511,Z511⟩,⟨Z1335,(R Z5320 u84 84),Z1335,Z1335⟩,⟨Z2183,(R (R Z6326 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7437 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,(R (R Z7664 u40 40) u88 88),(R u1 Z38 1)⟩,⟨Z696,(R Z4912 u102 102),Z696,Z696⟩,⟨(R u29 Z1474 29),Z5526,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),Z6710,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z999,Z5067,Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z386,(R Z4254 u84 84),Z386,Z386⟩,⟨Z1194,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1194,Z1194⟩,⟨(R u39 Z1989 39),(R (R Z6110 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2851,(R (R Z7335 u40 40) u88 88),Z2851,Z2851⟩⟩,⟨⟨Z542,Z4753,Z542,Z542⟩,⟨Z1358,(R Z5347 u84 84),Z1358,Z1358⟩,⟨(R Z2211 u47 47),Z6394,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3335,(R (R Z7456 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R Z7710 u40 40),(R u65 Z70 65)⟩,⟨(R Z774 u80 80),(R (R Z4948 u84 84) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5568 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2484 u80 80),(R (R (R Z6785 u16 16) u40 40) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z270,Z3826,Z270,Z270⟩,⟨(R u93 Z1070 93),Z5089,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1752 100),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2617 113),(R Z7137 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,(R Z4334 u102 102),Z455,Z455⟩,⟨Z1211,Z5229,Z1211,Z1211⟩,⟨(R u109 Z2121 109),Z6182,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2942 u125 125),(R (R Z7398 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z561,(R Z4784 u84 84),Z561,Z561⟩,⟨Z1385,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1385,Z1385⟩,⟨Z2242,(R (R Z6462 u40 40) u88 88),Z2242,Z2242⟩,⟨Z3394,(R (R Z7475 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,Z7784,(R u65 Z125 65)⟩,⟨Z908,Z4985,Z908,Z908⟩,⟨(R u29 Z1554 29),(R Z5618 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6863,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3884,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1118,Z5115,Z1118,Z1118⟩,⟨(R u100 Z1851 100),Z5978,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2726 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z495,(R (R Z4543 u60 60) u124 124),Z495,Z495⟩,⟨(R u93 Z1286 93),Z5263,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,(R Z6262 u40 40),Z2161,Z2161⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7419 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4809 u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1407,Z5432,Z1407,Z1407⟩,⟨(R u100 Z2283 100),Z6541,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3458,Z7522,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z7634 u88 88),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4869 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1445,(R Z5490 u120 120),Z1445,Z1445⟩,⟨(R u45 Z2333 45),Z6630,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z178,Z3733,Z178,Z178⟩,⟨(R Z985 u84 84),(R (R Z5039 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1628,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1628,Z1628⟩,⟨(R u113 Z2552 113),(R Z7009 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4164,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1160,(R Z5159 u102 102),Z1160,Z1160⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6062,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z518,(R (R (R Z4711 u60 60) u120 120) u124 124),Z518,Z518⟩,⟨Z1343,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1343,Z1343⟩,⟨Z2187,(R (R Z6342 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u63 Z3274 63),(R (R Z7443 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,(R Z7669 u88 88),(R u1 Z42 1)⟩,⟨(R Z720 u80 80),(R (R Z4918 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5533 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6734,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩⟩,⟨⟨Z247,Z3773,Z247,Z247⟩,⟨Z1003,(R Z5073 u84 84),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4268 u84 84),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1198 u88 88),(R (R Z5199 u84 84) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z6126,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R Z2864 u40 40),Z7346,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z546,Z4757,Z546,Z546⟩,⟨Z1364,(R Z5358 u84 84),Z1364,Z1364⟩,⟨Z2221,Z6414,Z2221,Z2221⟩,⟨Z3352,(R (R (R Z7461 u16 16) u40 40) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,Z7738,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4960,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5577 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z284,Z3847,Z284,Z284⟩,⟨(R u93 Z1083 93),Z5095,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1782 39),(R Z5843 u120 120),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z7150 u40 40),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z466,(R (R Z4360 u60 60) u124 124),Z466,Z466⟩,⟨Z1215,(R Z5238 u102 102),Z1215,Z1215⟩,⟨Z2136,Z6198,Z2136,Z2136⟩,⟨(R u126 Z2978 126),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z565,(R Z4788 u84 84),Z565,Z565⟩,⟨Z1391,(R (R Z5408 u84 84) u120 120),Z1391,Z1391⟩,⟨Z2255,(R Z6478 u88 88),Z2255,Z2255⟩,⟨Z3413,(R (R Z7481 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R Z7803 u40 40),(R u65 Z129 65)⟩,⟨(R Z930 u84 84),Z4991,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),Z5632,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R Z6905 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3991,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1128,Z5122,Z1128,Z1128⟩,⟨(R u100 Z1855 100),Z5994,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2746,(R (R Z7201 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z499,(R Z4603 u102 102),Z499,Z499⟩,⟨Z1304,(R Z5279 u102 102),Z1304,Z1304⟩,⟨Z2166,(R (R Z6294 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u126 Z3197 126),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z594,Z4819,Z594,Z594⟩,⟨Z1411,(R (R Z5440 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6554,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3464,Z7556,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R (R Z7644 u40 40) u88 88),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4886 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),(R Z5499 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2356 109),Z6650,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3739,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z991,(R (R (R Z5051 u60 60) u120 120) u124 124),Z991,Z991⟩,⟨(R Z1632 u16 16),Z5693,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2556 113),(R Z7056 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,(R Z4192 u84 84),Z359,Z359⟩,⟨Z1171,Z5172,Z1171,Z1171⟩,⟨Z1930,Z6078,Z1930,Z1930⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7303 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z528,Z4736,Z528,Z528⟩,⟨Z1348,(R Z5333 u84 84),Z1348,Z1348⟩,⟨Z2193,Z6358,Z2193,Z2193⟩,⟨Z3317,(R (R Z7448 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7688,(R u65 Z62 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4933 u120 120),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1489 93),(R Z5538 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2466,(R Z6756 u40 40),Z2466,Z2466⟩⟩,⟨⟨Z256,Z3799,Z256,Z256⟩,⟨Z1007,(R Z5077 u84 84),Z1007,Z1007⟩,⟨Z1712,(R Z5739 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R Z7095 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4296 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1203,Z5210,Z1203,Z1203⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6142,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u49 Z2907 49),Z7363,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z551,(R Z4768 u84 84),Z551,Z551⟩,⟨Z1374,(R Z5367 u84 84),Z1374,Z1374⟩,⟨Z2233,Z6430,Z2233,Z2233⟩,⟨Z3366,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,Z7764,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4968,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5589 u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2505 49),(R Z6810 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨Z1098,(R (R Z5099 u60 60) u124 124),Z1098,Z1098⟩,⟨(R u100 Z1800 100),(R (R Z5854 u60 60) u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2653 u36 36) u60 60),(R (R Z7173 u16 16) u80 80),(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨Z476,(R Z4436 u102 102),Z476,Z476⟩,⟨Z1219,Z5247,Z1219,Z1219⟩,⟨Z2145,Z6218,Z2145,Z2145⟩,⟨(R u126 Z2991 126),(R (R Z7409 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z573,(R (R (R Z4796 u60 60) u84 84) u124 124),Z573,Z573⟩,⟨Z1395,Z5420,Z1395,Z1395⟩,⟨Z2269,Z6498,Z2269,Z2269⟩,⟨Z3433,(R (R Z7488 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z146,Z3710,(R Z7813 u40 40),Z146⟩,⟨Z934,(R Z5003 u102 102),Z934,Z934⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5640 u60 60) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z328,(R Z4060 u84 84),Z328,Z328⟩,⟨Z1140,(R Z5129 u102 102),Z1140,Z1140⟩,⟨(R u100 Z1859 100),Z6010,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2769 126),(R (R Z7230 u40 40) u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z503,Z4651,Z503,Z503⟩,⟨Z1321,(R Z5299 u120 120),Z1321,Z1321⟩,⟨Z2174,(R (R Z6309 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z605,Z4827,Z605,Z605⟩,⟨Z1415,(R Z5450 u120 120),Z1415,Z1415⟩,⟨(R u109 Z2315 109),(R Z6570 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3489,(R Z7571 u88 88),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35413 ok35413)
