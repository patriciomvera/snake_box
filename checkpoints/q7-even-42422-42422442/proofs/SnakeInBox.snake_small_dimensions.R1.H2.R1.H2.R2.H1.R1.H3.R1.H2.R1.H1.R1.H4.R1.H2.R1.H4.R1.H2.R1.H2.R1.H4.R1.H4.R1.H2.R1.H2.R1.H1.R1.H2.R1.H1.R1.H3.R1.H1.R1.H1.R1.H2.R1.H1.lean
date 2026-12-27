import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963242962996) (lf 57349) (lf 57349)) (node (lf 59926672416811) (lf 1071965573368102982) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400518164) (lf 13153894448) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1135041812513980628)) (node (node (lf 110510650499207) (lf 138552156323916) (lf 110510650499207) (lf 110510650499207)) (node (lf 103916265447573) (lf 8560172030501967134728) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827027) (lf 134155988795496) (lf 1827027) (lf 1827027)) (lf 3227913)) (node (node (lf 79724123619464) (lf 85221680873486) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056381) (lf 17181032462) (lf 2056381) (lf 2056381)) (lf 16443547845) (lf 3514795)) (node (node (lf 48930482233353) (lf 1130494776941264932) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933166964805) (lf 134148203610144) (lf 48933166964805) (lf 48933166964805)) (lf 139104396091597) (lf 7822203192758487072784))) (node (node (node (lf 4630585349) (lf 131954281152576) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060967) (lf 16846340214) (lf 61026184060967) (lf 61026184060967)) (node (lf 16577667283) (lf 7969885253729721565240) (lf 16577667283) (lf 16577667283)) (lf 7986815033)) (node (node (lf 13624254603) (lf 7822338327135587500096) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 738667307118886924) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369933) (lf 1153055659521900632) (lf 8389369933) (lf 8389369933)) (lf 3326245)) (node (node (lf 10182981044251920580612) (lf 738675560972320788) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094074925) (lf 90169885884436) (lf 4094074925) (lf 4094074925)) (lf 15638257863) (lf 3457393)) (node (node (lf 7969822186296669536392) (lf 1130538757407031332) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 128107668906181) (lf 1044943972181000224) (lf 128107668906181) (lf 128107668906181)) (lf 909419) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 5239505895649074839560) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568621060246) (lf 9076897063737167347768) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 141304224719085)) (node (node (lf 774698310208405636) (lf 882790748243132424) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135801968320663) (lf 129751768203276) (lf 135801968320663) (lf 135801968320663)) (lf 123709958095064) (lf 3424567)) (node (node (lf 1237015) (lf 1130493676490096662) (lf 1237015) (lf 1237015)) (node (lf 141300197744825) (lf 9003056024455457079316) (lf 141300197744825) (lf 141300197744825)) (lf 131957033582820) (lf 3441023)) (node (node (lf 53330676293657) (lf 1269808) (lf 53330676293657) (lf 53330676293657)) (node (lf 59928551661581) (lf 11006246948) (lf 59928551661581) (lf 59928551661581)) (lf 1657386792662171752) (lf 9298023787849274884120))) (node (node (node (lf 13355786375) (lf 109963377180726) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 882780298318970888) (lf 12282405043) (lf 12282405043)) (node (lf 15101272265) (lf 129755660517446) (lf 15101272265) (lf 15101272265)) (lf 141304157569216)) (node (node (lf 95667176464518) (lf 85221546655756) (lf 95667176464518) (lf 95667176464518)) (node (lf 106115288719541) (lf 972855590743572494) (lf 106115288719541) (lf 106115288719541)) (lf 7852597349) (lf 3260743)) (node (node (lf 13745439023113) (lf 16844718112) (lf 13745439023113) (lf 13745439023113)) (node (lf 112713432342661) (lf 127553416003606) (lf 112713432342661) (lf 112713432342661)) (lf 68726792478765) (lf 116557896908816)) (node (node (lf 127005875364007) (lf 140749837656120) (lf 127005875364007) (lf 127005875364007)) (node (lf 183623408467982) (lf 8707836070477622345764) (lf 183623408467982) (lf 183623408467982)) (lf 16577880243) (lf 105564659515436)))) (node (node (node (node (lf 1161938600137375748) (lf 131953475846196) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926403915789) (lf 140750777180230) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771141) (lf 15838576688) (lf 134704738771141) (lf 134704738771141)) (lf 1135041811574325428)) (node (node (lf 110511187370117) (lf 131956428636256) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702859460757) (lf 8560181037701221892104) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 134156257230956) (lf 1728715) (lf 1728715)) (lf 3195157)) (node (node (lf 1204243) (lf 85221681004558) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 9003056021156922195982) (lf 2056383) (lf 2056383)) (lf 7449944167) (lf 3260771)) (node (node (lf 101715094462613) (lf 1130511269615927332) (lf 101715094462613) (lf 101715094462613)) (node (lf 48933166964745) (lf 972878680487821344) (lf 48933166964745) (lf 48933166964745)) (lf 139104127590573) (lf 9298113855443775946768))) (node (node (node (lf 2483200005) (lf 116561923440716) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 1071975468972752984) (lf 96218744414351) (lf 96218744414351)) (node (lf 14967054487) (lf 127555697705016) (lf 14967054487) (lf 14967054487)) (lf 7852466233)) (node (node (lf 7453250302387237781643) (lf 9298239993616737894484) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512781245968695318) (lf 1098955282677235724) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14832804045) (lf 1153056760107286632) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 117108257235091) (lf 828747553519894548) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 7969822183543728963604) (lf 12953559213) (lf 12953559213)) (lf 16040911015) (lf 3424633)) (node (node (lf 1269899) (lf 891803996086911014) (lf 1269899) (lf 1269899)) (node (lf 1044953874296258756) (lf 15570108448) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507192058031) (lf 116558433779736))) (node (node (node (lf 1543577607) (lf 138550008840236) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446959) (lf 5534689829625983565832) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 9002902928456405270596) (lf 1777753) (lf 1777753)) (lf 141304224653501)) (node (node (lf 918828891648401540) (lf 1130522262853320712) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076626847213796245654) (lf 8707836057283482812428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 140752589652184) (lf 3350935)) (node (node (lf 3691175955) (lf 10403102742) (lf 3691175955) (lf 3691175955)) (node (lf 1153027620231151800) (lf 10066591766) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131957033566408) (lf 83572547584016)) (node (node (lf 99517413499013) (lf 882806692436803640) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 108862657576996) (lf 130305886871749) (lf 130305886871749)) (lf 141303419363561) (lf 1474612))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 1062924286098145288) (lf 16308953267) (lf 16308953267)) (node (lf 123709622493337) (lf 17181491270) (lf 123709622493337) (lf 123709622493337)) (lf 3195139)) (node (node (lf 18143082831885) (lf 828747552983023628) (lf 18143082831885) (lf 18143082831885)) (node (lf 105565532897460) (lf 8560117990604973473806) (lf 105565532897460) (lf 105565532897460)) (lf 7315693637) (lf 3490125)) (node (node (lf 31338296188951) (lf 108862053597216) (lf 31338296188951) (lf 31338296188951)) (node (lf 954875284611965060) (lf 90163174998048) (lf 954875284611965060) (lf 954875284611965060)) (lf 62129722466349) (lf 94567664025616)) (node (node (lf 126456052375686) (lf 16845930564) (lf 126456052375686) (lf 126456052375686)) (node (lf 1745107) (lf 108862791794726) (lf 1745107) (lf 1745107)) (lf 68727329415253) (lf 123156845821996)))) (node (node (node (node (lf 1138823) (lf 116560447045686) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 16846225512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007206549) (lf 1062968266563715120) (lf 134705007206549) (lf 134705007206549)) (lf 974903)) (node (node (lf 900799099506311300) (lf 7527082324569524437036) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9002857885867424759956) (lf 130851011411976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 17181818990) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 12013707411) (lf 16845488142) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 7969669061156398088212) (lf 1400987) (lf 1400987)) (lf 7986864231) (lf 3211625)) (node (node (lf 119309428007063) (lf 16845668388) (lf 119309428007063) (lf 119309428007063)) (node (lf 57729259970569) (lf 140749836845088) (lf 57729259970569) (lf 57729259970569)) (lf 8855504637150434525356) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 131955623329876) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 1130534364192292972) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577618119) (lf 17181376568) (lf 16577618119) (lf 16577618119)) (lf 2072827)) (node (node (lf 9887797121270128132100) (lf 698140414741495816) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802505339063) (lf 972854491231944716) (lf 135802505339063) (lf 135802505339063)) (lf 1843297) (lf 3178801)) (node (node (lf 117110136316053) (lf 10403086356) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091053) (lf 8560181044298291658772) (lf 16980091053) (lf 16980091053)) (lf 9076870068535266164902) (lf 3375485)) (node (node (lf 19193315342) (lf 972868789379727398) (lf 19193315342) (lf 19193315342)) (node (lf 1044953874296258696) (lf 16509747232) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 131957436268718) (lf 9297933715856727310360))) (node (node (node (lf 2617368583) (lf 116559910174766) (lf 2617368583) (lf 2617368583)) (node (lf 62125695672337) (lf 7969660047360073564168) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972287513) (lf 134153572876356) (lf 48933972287513) (lf 48933972287513)) (lf 25636552814)) (node (node (lf 3154239499) (lf 1098963530357309448) (lf 3154239499) (lf 3154239499)) (node (lf 3825655861) (lf 747675606019473422) (lf 3825655861) (lf 3825655861)) (lf 1925349) (lf 3522881)) (node (node (lf 100615582834823) (lf 1071941933532561430) (lf 100615582834823) (lf 100615582834823)) (node (lf 1613893) (lf 91269531746326) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 1179664)) (node (node (lf 125355869642884) (lf 16845832248) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793800333) (lf 118758262374436) (lf 121509793800333) (lf 121509793800333)) (lf 140753663541480) (lf 1671244))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 9127198728) (lf 31339638464533) (lf 31339638464533)) (node (lf 761939) (lf 127557845188696) (lf 761939) (lf 761939)) (lf 3350935)) (node (node (lf 26940249612303) (lf 972862741059141644) (lf 26940249612303) (lf 26940249612303)) (node (lf 105565532881048) (lf 7969876223440722624526) (lf 105565532881048) (lf 105565532881048)) (lf 6778560549) (lf 3342675)) (node (node (lf 48932092846103) (lf 138003205521440) (lf 48932092846103) (lf 48932092846103)) (node (lf 1630279) (lf 91262686642208) (lf 1630279) (lf 1630279)) (lf 139104396091627) (lf 109960827043856)) (node (node (lf 11745468587) (lf 1130537660042870852) (lf 11745468587) (lf 11745468587)) (node (lf 1728659) (lf 130853024677926) (lf 1728659) (lf 1728659)) (lf 7852433461) (lf 105564793733166)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 16846274670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406036) (lf 140753461166128) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913385)) (node (node (lf 1138699) (lf 8855446057362144362542) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 9003056017858387312648) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 9076843038133824847960) (lf 6510321741) (lf 6510321741)) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 1107970730014720014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 9932374036) (lf 1548349) (lf 1548349)) (lf 7986798631) (lf 3195245)) (node (node (lf 119309428007049) (lf 1130534359360454692) (lf 119309428007049) (lf 119309428007049)) (node (lf 110514274869385) (lf 1044942872669356064) (lf 110514274869385) (lf 110514274869385)) (lf 1957999) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 138554572243056) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 140753461534830) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14966907031) (lf 9076770962947600744504) (lf 14966907031) (lf 14966907031)) (lf 1711436585663037532)) (node (node (lf 95117487743109) (lf 1130494775062216712) (lf 95117487743109) (lf 95117487743109)) (node (lf 135801968418983) (lf 9002839847275296391180) (lf 135801968418983) (lf 135801968418983)) (lf 193520556769312) (lf 3326257)) (node (node (lf 954862087250813074) (lf 1071941933398343700) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1581121) (lf 129752305074196) (lf 1581121) (lf 1581121)) (lf 13282160193960349040712) (lf 3506557)) (node (node (lf 4362346513) (lf 1107976778201088038) (lf 4362346513) (lf 4362346513)) (node (lf 13758980235) (lf 140751984590880) (lf 13758980235) (lf 13758980235)) (lf 62129856946281) (lf 7084369463003828371480))) (node (node (node (lf 4765048839) (lf 105565196386356) (lf 4765048839) (lf 4765048839)) (node (lf 11216124835161333678096) (lf 82472499068936) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973286937) (lf 9002983993249698086980) (lf 5973286937) (lf 5973286937)) (lf 141304224686273)) (node (node (lf 96216999387271) (lf 140747891343368) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362543157) (lf 1098956382188863502) (lf 4362543157) (lf 4362543157)) (lf 1990891) (lf 3293509)) (node (node (lf 12282159239) (lf 90170355646496) (lf 12282159239) (lf 12282159239)) (node (lf 11953940561512800755716) (lf 107762206408726) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 9224444023324234301610) (lf 100065222246416)) (node (node (lf 1324114368627269638) (lf 1130534360702631992) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1062962225558880396) (lf 134151425392676) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577896691) (lf 2064508))) (node (node (node (lf 9740205143286557491204) (lf 112163608428616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716973740197) (lf 7969822176946659196936) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 135254426697816) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 26940249612297) (lf 1107970729880502284) (lf 26940249612297) (lf 26940249612297)) (node (lf 1564861) (lf 118756785979406) (lf 1564861) (lf 1564861)) (lf 15638241445) (lf 3318163)) (node (node (lf 31337759285257) (lf 138005219033120) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490512007) (lf 393248) (lf 13490512007) (lf 13490512007)) (lf 139104127639725) (lf 6715389541134645952528)) (node (node (lf 15772016811) (lf 13288824902) (lf 15772016811) (lf 15772016811)) (node (lf 48933972254741) (lf 12348489776) (lf 48933972254741) (lf 48933972254741)) (lf 139104664461525) (lf 131953073193006))))) (node (node (node (node (node (lf 90117) (lf 112162266251316) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 1130534361642156102) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 13288128560) (lf 119311307530437) (lf 119311307530437)) (lf 1135041812513980596)) (node (node (lf 110511187370119) (lf 123159530176596) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716973625493) (lf 9002893888271801679880) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 135255500439656) (lf 1827019) (lf 1827019)) (lf 3293449)) (node (node (lf 9731948684) (lf 137998239006734) (lf 9731948684) (lf 9731948684)) (node (lf 1564851) (lf 8560262105793049591822) (lf 1564851) (lf 1564851)) (lf 16443547813) (lf 3539297)) (node (node (lf 48932092911641) (lf 828752501791981604) (lf 48932092911641) (lf 48932092911641)) (node (lf 57729259987013) (lf 882806686598234144) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091565) (lf 9297942718657935556624))) (node (node (node (lf 1409392645) (lf 138551351017536) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 2097307) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564352151) (lf 8560181064089500958776) (lf 14564352151) (lf 14564352151)) (lf 7986683961)) (node (node (lf 11476787339) (lf 8855355995265201438784) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258007) (lf 76969035431948) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101305045) (lf 1153056759033544792) (lf 15101305045) (lf 15101305045)) (lf 3162407)) (node (node (lf 83418980840614172431630340) (lf 1130493676355878932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107765) (lf 91269397528596) (lf 8389107765) (lf 8389107765)) (lf 15638257831) (lf 3482023)) (node (node (lf 972878684850667656) (lf 140748495478820) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 119310502109321) (lf 1098987168514752544) (lf 119310502109321) (lf 119310502109321)) (lf 7449960495) (lf 100065759117336))) (node (node (node (lf 7231862348606289805445) (lf 109962706092076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189365777) (lf 76974940848136) (lf 26941189365777) (lf 26941189365777)) (node (lf 1108004269683425430) (lf 108864805060676) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 141304224719069)) (node (node (lf 918813498284261508) (lf 891797947497889800) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010591510958326464662) (lf 134149814779916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1153045214564942040) (lf 3178809)) (node (node (lf 1677910035) (lf 747682760361295894) (lf 1677910035) (lf 1677910035)) (node (lf 141300197728441) (lf 9076897043945958047764) (lf 141300197728441) (lf 141300197728441)) (lf 1080992019110461640) (lf 3473791)) (node (node (lf 1315106069726666756) (lf 2056240) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12249124504285601153092) (lf 972867685371478052) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1657386792662138928) (lf 9298113859841822457880))) (node (node (node (lf 10134610055) (lf 112162400469046) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 9127067656) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 130855172161606) (lf 15101272217) (lf 15101272217)) (lf 141304157438144)) (node (node (lf 95667109314694) (lf 738675560435449868) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107974297) (lf 1098956382188994574) (lf 101717107974297) (lf 101717107974297)) (lf 7047258181) (lf 3293511)) (node (node (lf 31337759301653) (lf 101165472088096) (lf 31337759301653) (lf 31337759301653)) (node (lf 125908377247941) (lf 130851950936086) (lf 125908377247941) (lf 125908377247941)) (lf 59930564993069) (lf 123154966773776)) (node (node (lf 127005338427527) (lf 891820488761327684) (lf 127005338427527) (lf 127005338427527)) (node (lf 183625824419854) (lf 11140464678) (lf 183625824419854) (lf 183625824419854)) (lf 16309182643) (lf 109962706092076)))) (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 14496784472) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 15972810800) (lf 119311307415701) (lf 119311307415701)) (lf 2023543)) (node (node (lf 110511187435657) (lf 138554572243056) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702322458773) (lf 118756383326216) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 135255768875116) (lf 2056403) (lf 2056403)) (lf 3162391)) (node (node (lf 1543675923) (lf 882790748645785614) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 9076842997451894620174) (lf 1466539) (lf 1466539)) (lf 7986815079) (lf 3309923)) (node (node (lf 119307280507029) (lf 891802896575283236) (lf 119307280507029) (lf 119307280507029)) (node (lf 57729259986953) (lf 1044936275599491104) (lf 57729259986953) (lf 57729259986953)) (lf 139104127393965) (lf 1245208))) (node (node (node (lf 4630683653) (lf 123158993305676) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 1130537661385048152) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577667271) (lf 129754720993336) (lf 16577667271) (lf 16577667271)) (lf 7047159865)) (node (node (lf 1155085) (lf 698134917183275016) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 90169349013516) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353237) (lf 9003083094431732973676) (lf 16980353237) (lf 16980353237)) (lf 3326247)) (node (node (lf 117110136283283) (lf 1130504671472320532) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980123837) (lf 9002839851673342902292) (lf 16980123837) (lf 16980123837)) (lf 16577781959) (lf 3449251)) (node (node (lf 2214780943) (lf 1130512369261789222) (lf 2214780943) (lf 2214780943)) (node (lf 972888033719779464) (lf 15838576672) (lf 972888033719779464) (lf 972888033719779464)) (lf 131957436268774) (lf 123155503644696))) (node (node (node (lf 2617319431) (lf 100067235512366) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688721) (lf 666607513789169672) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510288981) (lf 118760409858116) (lf 6510288981) (lf 6510288981)) (lf 9445872513900345000124)) (node (node (lf 1171471) (lf 1130533257969762312) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 9002983962463372509196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 843877) (lf 3375425)) (node (node (lf 10256632912558071889926) (lf 16845553686) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140750441922748) (lf 972859988789952534) (lf 140750441922748) (lf 140750441922748)) (lf 1925227) (lf 7084234350616960499728)) (node (node (lf 125906229502117) (lf 1130511270958104632) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 7969885242734605287460) (lf 112713566560397) (lf 112713566560397)) (lf 141303419347177) (lf 1490998))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 1098953083653980168) (lf 16308920467) (lf 16308920467)) (node (lf 119311307448473) (lf 8560262136579375169606) (lf 119311307448473) (lf 119311307448473)) (lf 3219847)) (node (node (lf 26939175854093) (lf 882790748511567884) (lf 26939175854093) (lf 26939175854093)) (node (lf 864792845495992472) (lf 9002839848374808018958) (lf 864792845495992472) (lf 864792845495992472)) (lf 7315693605) (lf 3457359)) (node (node (lf 48930482233367) (lf 138001997414432) (lf 48930482233367) (lf 48930482233367)) (node (lf 1026932878649892996) (lf 11006148640) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 59930162339885) (lf 95667175669776)) (node (node (lf 1035927981531652230) (lf 1130522266879852612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16309199059) (lf 118758396592166) (lf 16309199059) (lf 16309199059)) (lf 8389566565) (lf 131952938975276)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 15838961772) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704470204565) (lf 1108004263508508720) (lf 134704470204565) (lf 134704470204565)) (lf 16577880247)) (node (node (lf 900803497552822404) (lf 7822230229749414133804) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002839869819446395028) (lf 134149546344456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 17181868148) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159)) (node (node (lf 14161191059) (lf 972862741193359374) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 8707538824106122330132) (lf 2056363) (lf 2056363)) (lf 7449927751) (lf 3228009)) (node (node (lf 101715094446217) (lf 1130522264732368932) (lf 101715094446217) (lf 101715094446217)) (node (lf 57730333745161) (lf 891820483057057824) (lf 57730333745161) (lf 57730333745161)) (lf 9298240007368015970476) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 138552693194836) (lf 11074084997) (lf 11074084997)) (node (lf 131404458745999) (lf 1130537662727225452) (lf 131404458745999) (lf 131404458745999)) (node (lf 14161600663) (lf 8560262128882793775160) (lf 14161600663) (lf 14161600663)) (lf 2056435)) (node (node (lf 9887797121270329483268) (lf 1130485978969063432) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101717107859607) (lf 101164465455116) (lf 101717107859607) (lf 101717107859607)) (lf 193520556802136) (lf 3211569)) (node (node (lf 117110136283269) (lf 16845537300) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575607) (lf 9002902902068126203924) (lf 12953575607) (lf 12953575607)) (lf 1908841) (lf 3391869)) (node (node (lf 2214797329) (lf 1130533259983028262) (lf 2214797329) (lf 2214797329)) (node (lf 1044953874296242312) (lf 2097184) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 131957436235950) (lf 6715398552731947221016))) (node (node (node (lf 4764852231) (lf 123156980039726) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446929) (lf 8707529810309797806088) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973385241) (lf 135253084520516) (lf 5973385241) (lf 5973385241)) (lf 3129462)) (node (node (lf 122891) (lf 1130537656016338952) (lf 122891) (lf 122891)) (node (lf 4362543159) (lf 78068547059726) (lf 4362543159) (lf 4362543159)) (lf 1990885) (lf 3547567)) (node (node (lf 10268893319) (lf 1130534358420930582) (lf 10268893319) (lf 10268893319)) (node (lf 46734412161093) (lf 101165136543766) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059) (lf 94567664025616)) (node (node (lf 125356406513796) (lf 1130522266074546232) (lf 125356406513796) (lf 125356406513796)) (node (lf 130305886822541) (lf 127554355527716) (lf 130305886822541) (lf 130305886822541)) (lf 140753663525096) (lf 1736788))) (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864357) (lf 972852292208689160) (lf 64325255864357) (lf 64325255864357)) (node (lf 761931) (lf 129756868477016) (lf 761931) (lf 761931)) (lf 3416479)) (node (node (lf 18143082815497) (lf 1130533258238197772) (lf 18143082815497) (lf 18143082815497)) (node (lf 499763) (lf 8560172033800502018062) (lf 499763) (lf 499763)) (lf 15906709733) (lf 3391829)) (node (node (lf 18143619751945) (lf 127553751547936) (lf 18143619751945) (lf 18143619751945)) (node (lf 4899528711) (lf 11140382752) (lf 4899528711) (lf 4899528711)) (lf 132507057873101) (lf 123154966773776)) (node (node (lf 11611234443) (lf 1107993270875504708) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 134151559610406) (lf 1744981) (lf 1744981)) (lf 139104664576213) (lf 109962840309806)))) (node (node (node (node (lf 872488965) (lf 112163071557696) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 16375832692) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9002984002601856041108) (lf 7305793459875714990136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986913369)) (node (node (lf 1006739467) (lf 7084369478396991160372) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796951) (lf 9003074032256896827400) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389402717) (lf 1153049062452035672) (lf 8389402717) (lf 8389402717)) (lf 3195173)) (node (node (lf 1220629) (lf 698140415546802196) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 972858889278324756) (lf 4362575925) (lf 4362575925)) (lf 6912794663) (lf 3309933)) (node (node (lf 828746454143238280) (lf 1098968479434702884) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 128107668906183) (lf 1098986069003108384) (lf 128107668906183) (lf 128107668906183)) (lf 925807) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 95669054717996) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 1130538762775740532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577519767) (lf 9003056044246666379320) (lf 16577519767) (lf 16577519767)) (lf 1711436585663037500)) (node (node (lf 112709673787525) (lf 85221278351368) (lf 112709673787525) (lf 112709673787525)) (node (lf 135801968418967) (lf 8560172032700990390284) (lf 135801968418967) (lf 135801968418967)) (lf 141302345490649) (lf 3195187)) (node (node (lf 7822230218758660702340) (lf 1130537656821645332) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953509409) (lf 134150351650836) (lf 35737953509409) (lf 35737953509409)) (lf 132506789404873) (lf 3359103)) (node (node (lf 6509830161) (lf 140748629696550) (lf 6509830161) (lf 6509830161)) (node (lf 15772246155) (lf 1099005860212703264) (lf 15772246155) (lf 15772246155)) (lf 62129856946225) (lf 9297978751853001097240))) (node (node (node (lf 9597689991) (lf 116560312827956) (lf 9597689991) (lf 9597689991)) (node (lf 11216124835161333661712) (lf 7969669054559328321544) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101272277) (lf 8781695121958818873412) (lf 15101272277) (lf 15101272277)) (lf 141304224555201)) (node (node (lf 783705509597364358) (lf 698136016963354636) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825639449) (lf 90169483231246) (lf 3825639449) (lf 3825639449)) (lf 133056612319460) (lf 3342661)) (node (node (lf 819738705199775878) (lf 137999715434528) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11953940565910847266820) (lf 108861718052886) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1941613) (lf 105562780467216)) (node (node (lf 1324114369164140550) (lf 1098979474550980664) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1062970472097464460) (lf 135250937036836) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16443662547) (lf 95669054717996))) (node (node (node (lf 9740205143287027277830) (lf 116561655005256) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101716973740181) (lf 7305793433487435923464) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810635) (lf 17181638744) (lf 1810635) (lf 1810635)) (lf 3383707)) (node (node (lf 79724190736521) (lf 140747891376140) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548467) (lf 127552879132686) (lf 1548467) (lf 1548467)) (lf 16443613413) (lf 3375457)) (node (node (lf 48929945329673) (lf 17181138976) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503777927) (lf 118753161773088) (lf 15503777927) (lf 15503777927)) (lf 139104396091621) (lf 7527046280379342618640)) (node (node (lf 15771984011) (lf 16845946950) (lf 15771984011) (lf 15771984011)) (node (lf 64327403610133) (lf 972878680487821360) (lf 64327403610133) (lf 64327403610133)) (lf 139104664461493) (lf 138550143057966))))) (node (node (node (node (node (lf 155653) (lf 116560312827956) (lf 155653) (lf 155653)) (node (lf 59926672416805) (lf 1098987171132375110) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 14496235568) (lf 117112149942421) (lf 117112149942421)) (lf 1135041812513849524)) (node (node (lf 84122371432581) (lf 131955623329876) (lf 84122371432581) (lf 84122371432581)) (node (lf 134702591025317) (lf 108860778528776) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 17181769832) (lf 2056415) (lf 2056415)) (lf 3326217)) (node (node (lf 9731948680) (lf 738675560569667598) (lf 9731948680) (lf 9731948680)) (node (lf 1564843) (lf 9002983963562884136974) (lf 1564843) (lf 1564843)) (lf 15369543845) (lf 3162467)) (node (node (lf 48932092846089) (lf 1130504672546062372) (lf 48932092846089) (lf 48932092846089)) (node (lf 40136939708425) (lf 891813885987192864) (lf 40136939708425) (lf 40136939708425)) (lf 132507057627309) (lf 7822230214356251344912))) (node (node (node (lf 2483134469) (lf 112163608428616) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 2097403) (lf 61026049777679) (lf 61026049777679)) (node (lf 14967054535) (lf 9002902921859335503928) (lf 14967054535) (lf 14967054535)) (lf 7852597337)) (node (node (lf 13624270987) (lf 9298113881832055013440) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 9395503116) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 9076897090125446414440) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 10182981059645284720644) (lf 747682760227078164) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8389107757) (lf 9932505108) (lf 8389107757) (lf 8389107757)) (lf 16577847527) (lf 3252619)) (node (node (lf 972878684850651272) (lf 91269867372582) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 128106595131529) (lf 140750776483872) (lf 128106595131529) (lf 128106595131529)) (lf 909359) (lf 105563317338136))) (node (node (node (lf 1105927) (lf 112161729380396) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 78074452492296) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568620961942) (lf 7969885260326791331908) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 141304224719037)) (node (node (lf 918828891648401546) (lf 10402988040) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925158) (lf 17181016076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140752589668572) (lf 3359035)) (node (node (lf 1677910023) (lf 882790749182656534) (lf 1677910023) (lf 1677910023)) (node (lf 106115624304824) (lf 1153055654958497812) (lf 106115624304824) (lf 106115624304824)) (lf 128108541542600) (lf 3506559)) (node (node (lf 1315106070263537668) (lf 138003205521456) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12249052438445024641036) (lf 101166076067876) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 132507192107241) (lf 1409068))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 972852292208558088) (lf 16308936883) (lf 16308936883)) (node (lf 14564270233) (lf 134153707094086) (lf 14564270233) (lf 14564270233)) (lf 141303352131776)) (node (node (lf 1187857) (lf 1130493675819008012) (lf 1187857) (lf 1187857)) (node (lf 106115288719513) (lf 101164599672846) (lf 106115288719513) (lf 106115288719513)) (lf 7047258149) (lf 3342663)) (node (node (lf 48929945346069) (lf 138001057775648) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289221) (lf 134150485868566) (lf 117111747289221) (lf 117111747289221)) (lf 68727060930637) (lf 131951059927056)) (node (node (lf 100067236438150) (lf 1130512371275055172) (lf 100067236438150) (lf 100067236438150)) (node (lf 1504262753647902734) (lf 107763280150566) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 9224480056519836713138) (lf 112161729380396)))) (node (node (node (node (lf 1138821) (lf 105565330604086) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 16846094424) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771093) (lf 2097200) (lf 134704738771093) (lf 134704738771093)) (lf 974963)) (node (node (lf 684626317392527492) (lf 7379481350381815316524) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6936804533563976614036) (lf 127552476479496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 17181802604) (lf 1728667) (lf 1728667)) (lf 3211543)) (node (node (lf 3422740499) (lf 891797947900542990) (lf 3422740499) (lf 3422740499)) (node (lf 1466523) (lf 675621310113693716) (lf 1466523) (lf 1466523)) (lf 7047274567) (lf 3342691)) (node (node (lf 101715094462601) (lf 1130512369127571492) (lf 101715094462601) (lf 101715094462601)) (node (lf 57730333745221) (lf 1098979471933243424) (lf 57730333745221) (lf 57730333745221)) (lf 9298240007368016167116) (lf 94568200896536))) (node (node (node (lf 4630814725) (lf 131955086458956) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 1130538760896692312) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564253847) (lf 134152767569976) (lf 14564253847) (lf 14564253847)) (lf 1693418338862825528)) (node (node (lf 42334217707533) (lf 1130481580922486792) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669491) (lf 7969732107153134878732) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353229) (lf 1153056760912593012) (lf 16980353229) (lf 16980353229)) (lf 3457327)) (node (node (lf 99516071190661) (lf 882790749048438804) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685058221) (lf 107762072190996) (lf 12685058221) (lf 12685058221)) (lf 16577781927) (lf 3187075)) (node (node (lf 19193397270) (lf 11141341222) (lf 19193397270) (lf 19193397270)) (node (lf 1044945627757707400) (lf 15972810784) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1080995317913796782) (lf 138548666662936))) (node (node (node (lf 4764803079) (lf 105564793733166) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605713) (lf 6789068426640514777096) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332377) (lf 127556503011396) (lf 53332287332377) (lf 53332287332377)) (lf 9445872513899808129212)) (node (node (lf 139279) (lf 1071941932593037320) (lf 139279) (lf 139279)) (node (lf 9076653868811560468630) (lf 9003056020057410568204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1594336947366314084) (lf 3408193)) (node (node (lf 100615582834835) (lf 1130531059885998102) (lf 100615582834835) (lf 100615582834835)) (node (lf 140750441922744) (lf 1062931982679539734) (lf 140750441922744) (lf 140750441922744)) (lf 7449976939) (lf 7526956208386795044880)) (node (node (lf 98967590576260) (lf 891813891691561016) (lf 98967590576260) (lf 98967590576260)) (node (lf 130305886871693) (lf 8560181053094384680996) (lf 130305886871693) (lf 130305886871693)) (lf 132507124990184) (lf 1572928))) (node (node (node (lf 13356032135) (lf 109964048269376) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177462849682) (lf 90169080578056) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709622395033) (lf 9002983994349209714758) (lf 123709622395033) (lf 123709622395033)) (lf 3293443)) (node (node (lf 18143082831881) (lf 10403020812) (lf 18143082831881) (lf 18143082831881)) (node (lf 101717040857240) (lf 9076626824669780443150) (lf 101717040857240) (lf 101717040857240)) (lf 7852564549) (lf 3490127)) (node (node (lf 31337759301641) (lf 1269792) (lf 31337759301641) (lf 31337759301641)) (node (lf 1026937276696404100) (lf 1062939679260966944) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 68726792233005) (lf 100065222246416)) (node (node (lf 1400875) (lf 1071964473856475204) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 127554489745446) (lf 14295916691) (lf 14295916691)) (lf 8389566549) (lf 138550008840236)))) (node (node (node (node (lf 1204363) (lf 131953610063926) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 16846258284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 1108013059601662000) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781943)) (node (node (lf 900803498022609030) (lf 8855337969871575646252) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 9002857884217955877012) (lf 17180983304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 17181884534) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 12013723795) (lf 1130531059349127182) (lf 12013723795) (lf 12013723795)) (node (lf 2056347) (lf 9002686729286012026900) (lf 2056347) (lf 2056347)) (lf 7449927719) (lf 3309929)) (node (node (lf 119307280490633) (lf 1130533259848810532) (lf 119307280490633) (lf 119307280490633)) (node (lf 119310502125765) (lf 13153894432) (lf 119310502125765) (lf 119310502125765)) (lf 9298226494919463764140) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 131956428636256) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 1099009161364930670) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577618071) (lf 8707836081472738623544) (lf 16577618071) (lf 16577618071)) (lf 2056427)) (node (node (lf 95117487743115) (lf 85221278220296) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 7969822179145682452492) (lf 135802102669479) (lf 135802102669479)) (lf 1585320401323098144) (lf 3244337)) (node (node (lf 810731505810817156) (lf 972862741596012564) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575599) (lf 118757188632596) (lf 12953575599) (lf 12953575599)) (lf 7047258185) (lf 3416479)) (node (node (lf 4362346521) (lf 1071947981182058534) (lf 4362346521) (lf 4362346521)) (node (lf 630859) (lf 1044953867785797664) (lf 630859) (lf 630859)) (lf 131407344877742) (lf 6715425574329711493144))) (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (node (lf 11216124826914795126800) (lf 675614713043927048) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510288969) (lf 17181474884) (lf 6510288969) (lf 6510288969)) (lf 3129454)) (node (node (lf 385039) (lf 1107970729612066824) (lf 385039) (lf 385039)) (node (lf 3825655833) (lf 9529720846) (lf 3825655833) (lf 3825655833)) (lf 1925351) (lf 3178821)) (node (node (lf 12282175639) (lf 1098963531296833558) (lf 12282175639) (lf 12282175639)) (node (lf 55531042086981) (lf 7969822184643240591382) (lf 55531042086981) (lf 55531042086981)) (lf 16040943819) (lf 95667175669776)) (node (node (lf 1368103) (lf 1130533261190987832) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 129753378816036) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7986913395) (lf 1835104))) (node (node (node (lf 9739988966106397196292) (lf 131954281152576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325255864341) (lf 1098953083654111240) (lf 64325255864341) (lf 64325255864341)) (node (lf 190221686292554) (lf 130856380121176) (lf 190221686292554) (lf 190221686292554)) (lf 3449251)) (node (node (lf 26939175837705) (lf 1071941932861472780) (lf 26939175837705) (lf 26939175837705)) (node (lf 499755) (lf 7969885230639977381902) (lf 499755) (lf 499755)) (lf 16443580645) (lf 3424597)) (node (node (lf 31338296188949) (lf 138004279394336) (lf 31338296188949) (lf 31338296188949)) (node (lf 1468229558448218118) (lf 1071947978161569824) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 132507057873069) (lf 131951059927056)) (node (node (lf 15772000427) (lf 1130538759554515012) (lf 15772000427) (lf 15772000427)) (node (lf 48933972369477) (lf 17181229094) (lf 48933972369477) (lf 48933972369477)) (lf 139104664576181) (lf 112161863598126)))) (node (node (node (node (lf 1409359877) (lf 116561118134336) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 16846323828) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 107764488110136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986913337)) (node (node (lf 9597722763) (lf 7822284277342989189172) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 78074720927756) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 9003074076237361938520) (lf 6241820749) (lf 6241820749)) (lf 3227941)) (node (node (lf 46732801155093) (lf 85222083526676) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362575917) (lf 1062930883167911956) (lf 4362575917) (lf 4362575917)) (lf 16040927463) (lf 3285391)) (node (node (lf 972861642219094152) (lf 1130537657895387172) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 119310502125705) (lf 13288128544) (lf 119310502125705) (lf 119310502125705)) (lf 7584210991) (lf 131951596797976))) (node (node (node (lf 11074183301) (lf 98967589650476) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 140753864188020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568621060294) (lf 9076843020541638803512) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 1711436585662906428)) (node (node (lf 112711552868493) (lf 828747552714588168) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322663) (lf 108861046964236) (lf 135802505322663) (lf 135802505322663)) (lf 141302345474265) (lf 3277107)) (node (node (lf 954862087049461892) (lf 85222217744406) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187618913452064) (lf 17181081620) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 132506789388489) (lf 3383707)) (node (node (lf 6510092321) (lf 138001057775664) (lf 6510092321) (lf 6510092321)) (node (lf 128656552321162) (lf 140753863868448) (lf 128656552321162) (lf 128656552321162)) (lf 62129856913457) (lf 7527136356769936703512))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 8707538817509052563464) (lf 3691421747) (lf 3691421747)) (node (lf 14564368585) (lf 118760544075846) (lf 14564368585) (lf 14564368585)) (lf 141303419248833)) (node (node (lf 79174434898054) (lf 698139315498287116) (lf 79174434898054) (lf 79174434898054)) (node (lf 4362543129) (lf 91268994875406) (lf 4362543129) (lf 4362543129)) (lf 1876069) (lf 3162439)) (node (node (lf 1253401) (lf 137999849668640) (lf 1253401) (lf 1253401)) (node (lf 11953940565911115702276) (lf 7969885235038023893014) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 62129722712141) (lf 109960827043856)) (node (node (lf 10847144912193109417990) (lf 1130537659237564472) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062970472097415308) (lf 17181212708) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443662515) (lf 98967589650476))) (node (node (node (lf 9740205143287027277828) (lf 138551887888456) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 134702591025331) (lf 107761266884616) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056413) (lf 129757942218856) (lf 2056413) (lf 2056413)) (lf 3178761)) (node (node (lf 79724123619464) (lf 698139315632504846) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548459) (lf 130851414065166) (lf 1548459) (lf 1548459)) (lf 15906676933) (lf 3408225)) (node (node (lf 48932092846101) (lf 17181925408) (lf 48932092846101) (lf 48932092846101)) (node (lf 126457260597382) (lf 129749620228128) (lf 126457260597382) (lf 126457260597382)) (lf 132507057823949) (lf 8855211853688846254096)) (node (node (lf 1417261) (lf 1130522267014070342) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 1044936275599491120) (lf 64327135043605) (lf 64327135043605)) (lf 139104664330421) (lf 100067638165556))))) (node (node (node (node (node (lf 90119) (lf 123157382692916) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 1107994370387132486) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237781) (lf 15570108464) (lf 121510599237781) (lf 121510599237781)) (lf 1103514964915290292)) (node (node (lf 110510650499205) (lf 138552693194836) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702591025301) (lf 7969885227341442498568) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826971) (lf 130857722298476) (lf 1826971) (lf 1826971)) (lf 3244301)) (node (node (lf 9731932296) (lf 747682759824424974) (lf 9731932296) (lf 9731932296)) (node (lf 1564827) (lf 9076770939857856561166) (lf 1564827) (lf 1564827)) (lf 1892455) (lf 3195235)) (node (node (lf 84122774184073) (lf 882795697320525860) (lf 84122774184073) (lf 84122774184073)) (node (lf 57730333745223) (lf 12348489760) (lf 57730333745223) (lf 57730333745223)) (lf 139104127590605) (lf 9297969740255699828752))) (node (node (node (lf 4630618117) (lf 116561655005256) (lf 4630618117) (lf 4630618117)) (node (lf 11142328842871013457934) (lf 1130533263338471512) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16577716441) (lf 118759604551736) (lf 16577716441) (lf 16577716441)) (lf 7852597305)) (node (node (lf 13624500363) (lf 9298113886230101524552) (lf 13624500363) (lf 13624500363)) (node (lf 11437512781245968695334) (lf 1062926485121400844) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16980386013) (lf 1153055660595642472) (lf 16980386013) (lf 16980386013)) (lf 3260711)) (node (node (lf 99516071190675) (lf 85222083657748) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953559221) (lf 101165002326036) (lf 12953559221) (lf 12953559221)) (lf 16040911047) (lf 3375481)) (node (node (lf 1269907) (lf 1130504672680280102) (lf 1269907) (lf 1269907)) (node (lf 128107668906121) (lf 14496235552) (lf 128107668906121) (lf 128107668906121)) (lf 132507192090799) (lf 109961363914776))) (node (node (node (lf 1006706695) (lf 131952938975276) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622097) (lf 9002650693891923230728) (lf 35737416622097) (lf 35737416622097)) (node (lf 1108007568218308758) (lf 8560181070686570725444) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 141304224653533)) (node (node (lf 918828891447050372) (lf 16845438984) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 8560262104693537964044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140752589668568) (lf 3522875)) (node (node (lf 3691192343) (lf 891797948437413910) (lf 3691192343) (lf 3691192343)) (node (lf 1153027620231151800) (lf 828744798566613014) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131957033582792) (lf 3539327)) (node (node (lf 10773348927599370608644) (lf 138004682096688) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12249124504285601153036) (lf 107763145932836) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 141303419363565) (lf 1425454))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 1044909887320227848) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 135253218738246) (lf 123709622493385) (lf 123709622493385)) (lf 3162371)) (node (node (lf 9346855575561) (lf 85221546786828) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115288703129) (lf 7969822180245194080270) (lf 106115288703129) (lf 106115288703129)) (lf 7852630117) (lf 3391821)) (node (node (lf 18143619768329) (lf 107762541953056) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026937276964864197) (lf 17181098006) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 68727060930605) (lf 138548129792016)) (node (node (lf 126455515504774) (lf 13154607172) (lf 126455515504774) (lf 126455515504774)) (node (lf 1522279351851835410) (lf 8560172046994641551398) (lf 1522279351851835410) (lf 1522279351851835410)) (lf 2007157) (lf 116559775957036)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 15570526312) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 1044953867785797680) (lf 121510330671253) (lf 121510330671253)) (lf 7986896951)) (node (node (lf 7379382255801213173892) (lf 8855220876281263800364) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9002857885867424759972) (lf 129751499767816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 134156391448686) (lf 2056395) (lf 2056395)) (lf 3277079)) (node (node (lf 10134659219) (lf 10403037198) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 6789077440436839301140) (lf 2056371) (lf 2056371)) (lf 7047274535) (lf 3178857)) (node (node (lf 119307280507017) (lf 11007123492) (lf 119307280507017) (lf 119307280507017)) (node (lf 48933166948361) (lf 1107986671322202144) (lf 48933166948361) (lf 48933166948361)) (lf 9298240007368016167084) (lf 95667712540696))) (node (node (node (lf 9463472261) (lf 138552156323916) (lf 9463472261) (lf 9463472261)) (node (lf 105015105872015) (lf 1099005862830047336) (lf 105015105872015) (lf 105015105872015)) (node (lf 16577667223) (lf 135252279214136) (lf 16577667223) (lf 16577667223)) (lf 1693418338862694456)) (node (node (lf 9887797121270329483274) (lf 698139315229851656) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015777091751) (lf 9395634188) (lf 105015777091751) (lf 105015777091751)) (lf 1843423) (lf 3522863)) (node (node (lf 117108257235077) (lf 891797948303196180) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091061) (lf 108861583835156) (lf 16980091061) (lf 16980091061)) (lf 15503777959) (lf 3219847)) (node (node (lf 19193397262) (lf 16845684774) (lf 19193397262) (lf 19193397262)) (node (lf 8560262138234951729288) (lf 16375513120) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080995317913796782) (lf 7084324427007554584600))) (node (node (node (lf 1543626759) (lf 109962840309806) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446957) (lf 81372987424776) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385289) (lf 129755526299716) (lf 5973385289) (lf 5973385289)) (lf 9335178535360133824700)) (node (node (lf 3154255887) (lf 1130534357481406472) (lf 3154255887) (lf 3154255887)) (node (lf 1515577) (lf 9003074034455920082956) (lf 1515577) (lf 1515577)) (lf 1892581) (lf 3506497)) (node (node (lf 10268893331) (lf 1130533258909286422) (lf 10268893331) (lf 10268893331)) (node (lf 140750441906360) (lf 90170020102166) (lf 140750441906360) (lf 140750441906360)) (lf 16040960235) (lf 7822104113566684741648)) (node (node (lf 125356406571173) (lf 1130512370469748792) (lf 125356406571173) (lf 125356406571173)) (node (lf 130306960629957) (lf 9002902910864219226148) (lf 130306960629957) (lf 130306960629957)) (lf 140753663541484) (lf 1638472))) (node (node (node (lf 7305658333200028598407) (lf 112163071557696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 91268592222216) (lf 1482805) (lf 1482805)) (node (lf 1008925627771322520) (lf 9003056051943247773766) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326211)) (node (node (lf 26939175854089) (lf 16845471756) (lf 26939175854089) (lf 26939175854089)) (node (lf 105565532897432) (lf 7305793436785970806798) (lf 105565532897432) (lf 105565532897432)) (lf 7852564517) (lf 3539279)) (node (node (lf 48929945346057) (lf 2056224) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026937276964839556) (lf 1098968476816801824) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 110016382146554406048989228) (lf 105562780467216)) (node (node (lf 3154485291) (lf 1098986071620747332) (lf 3154485291) (lf 3154485291)) (node (lf 1990867) (lf 129753513033766) (lf 1990867) (lf 1990867)) (lf 8389566517) (lf 100067235512366)))) (node (node (node (node (lf 80273610948740) (lf 138550679928886) (lf 80273610948740) (lf 80273610948740)) (node (lf 1062952877763674252) (lf 15973179502) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117540287063797563540) (lf 1099008059235991600) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 135805928259766)) (node (node (lf 900803498022609028) (lf 7822320302841473335342) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 9002857885867424645268) (lf 8560262102494514708488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321749) (lf 9003056061838852423768) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 14161207443) (lf 1098963530759962638) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 828743699054985236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986798663) (lf 3342697)) (node (node (lf 119309428007061) (lf 1071946881670430756) (lf 119309428007061) (lf 119309428007061)) (node (lf 128106595147973) (lf 972885277557686304) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007367613317292) (lf 112160387203096))) (node (node (node (lf 10000375941) (lf 138553498501216) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 1108016360619688046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577716423) (lf 9002983986652628320312) (lf 16577716423) (lf 16577716423)) (lf 2072701)) (node (node (lf 112709673787531) (lf 738675560167014408) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669463) (lf 8560117989505461846028) (lf 135802102669463) (lf 135802102669463)) (lf 193520556802080) (lf 3309873)) (node (node (lf 954846693886673028) (lf 1044920335634071572) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292335) (lf 127553281785876) (lf 12819292335) (lf 12819292335)) (lf 7584161865) (lf 3441021)) (node (node (lf 6509830169) (lf 1098969578946330662) (lf 6509830169) (lf 6509830169)) (node (lf 15772262603) (lf 1098997064119549984) (lf 15772262603) (lf 15772262603)) (lf 1974385) (lf 7084360455804573614104))) (node (node (node (lf 4764917767) (lf 100067638165556) (lf 4764917767) (lf 4764917767)) (node (lf 91882494649641645491191824) (lf 6789077433839769534472) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510288921) (lf 8560262135479863541828) (lf 6510288921) (lf 6510288921)) (lf 141304224686305)) (node (node (lf 96216999387275) (lf 1130538755527983112) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737953542169) (lf 1071934784021987342) (lf 35737953542169) (lf 35737953542169)) (lf 1990887) (lf 3195205)) (node (node (lf 12282159251) (lf 140747891458070) (lf 12282159251) (lf 12282159251)) (node (lf 46734412128261) (lf 7305793441184017317910) (lf 46734412128261) (lf 46734412128261)) (lf 15772246187) (lf 98965710602256)) (node (node (lf 1324087980348203014) (lf 1071957876786708536) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 990904631520952460) (lf 130852890460196) (lf 990904631520952460) (lf 990904631520952460)) (lf 7986896979) (lf 1966192))) (node (node (node (lf 9740205138888510980100) (lf 138551351017536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 101164197019656) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 134154915053656) (lf 1827037) (lf 1827037)) (lf 3482023)) (node (node (lf 26940249612301) (lf 1098963530625744908) (lf 26940249612301) (lf 26940249612301)) (node (lf 172627352502314) (lf 8560181040999756775438) (lf 172627352502314) (lf 172627352502314)) (lf 15638241477) (lf 3391835)) (node (node (lf 48930482233365) (lf 134150821412896) (lf 48930482233365) (lf 48930482233365)) (node (lf 15503794375) (lf 1098969576328445984) (lf 15503794375) (lf 15503794375)) (lf 139104127639757) (lf 6420241635954756255760)) (node (node (lf 11745452171) (lf 140750642962500) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610181) (lf 9003074048749571244070) (lf 64327403610181) (lf 64327403610181)) (lf 134706483601589) (lf 116559910174766)))) (node (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (node (lf 26941189316623) (lf 16510050422) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352199) (lf 108863999754296) (lf 14564352199) (lf 14564352199)) (lf 7986815065)) (node (node (lf 11476770955) (lf 9298023803242437673012) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 8559928838321111941132) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 9076897081329353392216) (lf 8389369941) (lf 8389369941)) (lf 3309861)) (node (node (lf 10182836929063844724740) (lf 137998641659924) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389140541) (lf 1098959680723746836) (lf 8389140541) (lf 8389140541)) (lf 16577798375) (lf 3375473)) (node (node (lf 972878684850667668) (lf 1107975678689460260) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 128106595147913) (lf 972886377069330464) (lf 128106595147913) (lf 128106595147913)) (lf 7584210991) (lf 138548666662936))) (node (node (node (lf 13221666949) (lf 100067101294636) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 140753998405750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917878626533526) (lf 9003074058645175894072) (lf 999917878626533526) (lf 999917878626533526)) (lf 1711436585126035516)) (node (node (lf 112711552835717) (lf 1130504670667014152) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322647) (lf 118756651761676) (lf 135802505322647) (lf 135802505322647)) (lf 1153045214564942040) (lf 3359031)) (node (node (lf 954862087250813060) (lf 738675561106538518) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1441187618913386528) (lf 9002983966861419020308) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1080992019110461640) (lf 3408255)) (node (node (lf 35736342700049) (lf 138001997414448) (lf 35736342700049) (lf 35736342700049)) (node (lf 1679437) (lf 91270471270436) (lf 1679437) (lf 1679437)) (lf 62129722695729) (lf 7822284261949826400280))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (node (lf 11289920813158069854226) (lf 828737101985218568) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14564368537) (lf 127556637229126) (lf 14564368537) (lf 14564368537)) (lf 141304157569248)) (node (node (lf 95667176464522) (lf 698140415009931276) (lf 95667176464522) (lf 95667176464522)) (node (lf 11511056563710617616408) (lf 9529851918) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 7315726437) (lf 3211591)) (node (node (lf 18143619768341) (lf 10402267168) (lf 18143619768341) (lf 18143619768341)) (node (lf 117111747322053) (lf 8560181045397803286550) (lf 117111747322053) (lf 117111747322053)) (lf 68726792478797) (lf 112159850332176)) (node (node (lf 100617059360903) (lf 1130538758749208632) (lf 100617059360903) (lf 100617059360903)) (node (lf 7449665551) (lf 8560262117887677497380) (lf 7449665551) (lf 7449665551)) (lf 16577880275) (lf 100067101294636))) (node (node (node (lf 84122371432583) (lf 116561923440716) (lf 84122371432583) (lf 84122371432583)) (node (lf 103916265447589) (lf 7969876220142187741192) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810587) (lf 130857453863016) (lf 1810587) (lf 1810587)) (lf 3211529)) (node (node (lf 79724123619464) (lf 698140415144149006) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548443) (lf 134149948997646) (lf 1548443) (lf 1548443)) (lf 15906676901) (lf 3490145)) (node (node (lf 31338296188937) (lf 747687708499165220) (lf 31338296188937) (lf 31338296188937)) (node (lf 1646665) (lf 130849266073632) (lf 1646665) (lf 1646665)) (lf 132507057823917) (lf 7084333429808762830864)) (node (node (lf 26941055131661) (lf 1130533262130511942) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974708232082422267924) (lf 1107986671322202160) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 134705544077493) (lf 105565196386356))))))
set_option maxRecDepth 524288 in
private def p25390 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b243728374824709d40914df597fa2b6a222c3991af5110e2218481088937ce0368d349be30fa42204def87f20d6a6f6c057070637846e8814a9bd714042048d7c9bd3059c5b54de7854a375a6f2c62b0c4a2f141438bd89bc7007c00d8aaa9ba337443704de18a2e0dd26efc6f90d0537760c782cb80ba024a164c2c906060b2a20dc3e90835376e27a85449bb3003c005815a9baf143c02a81da9bab042c0b1829d03b6374e0a586a71ba31c743474dcf874e025214bc06706f90a4e14b82fb052537362518dcb895e130268ac06d1a2937266e38b1702f62e226e3c179030a2c6a6e2c039039918263048b1b1712058c5a546098c122c5c0b88b0c8c1305f40b28b468c0b043c09a45978c12134c30245938b2e13442c94dc3894e195c2624dc1894a0f72452c5ef0be222926dfc661098d101620284929613153c2d64b05813a0302575c5d90c052ba62ec85010c052b9e2da85cc9597129c3304ab9866e0b0a55bcb0515cd2ad65658ab515722ada573cae715d218945754b05961218ac3138b0496132c0c3148b089b7b060c0bb8b269b77112c3cc4acd8d921c5a565cacd1596189c5634acd8c5618a45664ab98c4a2ae2616cc2d190231c43148c289b7314342878be8985b30b463b8627184d30b63158625185936de2ec873a9b6b043c09d4da19b422a7407b8ade9b67027406d4db18c62198a6d7c5d90c0d36b66048c0b0b72301a6d5c3351a511b4e25184a506dd13260dd8daa898f132423b84c68d8f1d1c17b86d30d8d0aa6154872b8e821b0639586c09b5706cc3cd4da9899e16b26d3c617058210fa6d2c2b7087d368e0dc81b30f25368607880e9155d367e04e80c29b3b06a406143eb87d617925fec09d01b92fee5fd8bfc9b3707cc00b4c9f853e076a620c335068916be10e85ae98733104313862518713106620862b193d366613083169ab3063c6ac4c338c3a186c6194d9785fe0c441084d958a52136a6c9c167054a01d46c8c1db0f1316cc33e478780be079a3c2c7890f0e17b43c247898bde17c43c44d8f880635f26c6c0770d371a6c392c72f0cfd1ad639286b49b1714e40ec85b30e1d362639686b09b0b35e46c280769b0f1b746c2c72d0cf9360e009801501b9360650e8619144135fe0f8823492772774138893a8deb1cac37a4d7d874635ee01a836c8bbf136c31985df092535e636e83749aef0e8429f47338a3a1502339c7330ce61bf425a47298e6e18bc33ac6750e5135d639686dc8f1f06dc3c74d7380ba023a6b8c0f301f22aba6b7c17302ce05fc5874d6d846a16ba458cd6d1162057c4574d6d82e6059c48d4d6b864618ea6b4c51d0a7d359e55280eb15a935962fe864a9ac7043c09b40c9876a12641e240c5818a0034064464d8c9a12d26b0c4a906be0f5a6afc1470359357606a81ae8be717e42f984da9ab70c942b6863e8c9b0cfc1a7c6ff0e021b3a09fc4ad0c9904e609c800f027d0d360198503050a074a04bc34f05f20d3204ac097001602526acc05d0129305601f83688cd700243358668982712dc607c65517ff32ec37d4bfd981e2ff43118c1497f72ffc5fd862118252ffe315861f17fd355e27b83669aab0acc0f44d5389ca070a6a8c0f501e62de26a7c52303d1320e27a854098f309a418b4c2f89520f6a585c26105892c1e5838c271852187c6174b07960e31c43118c82960f18ac3108c7895db353c5858b070c562bb26a7cd4f160618845734d4f8c46187c5744d4d8082005a6a5c4fd079e0dba6a4c1f10421351e6a087109a8b1414020836a9a871be436c4d418e5e1a6a69fc52106f91a8608883168ce319c435040a9835202a269ec0a501b934ee293852f046d34b60f485230a5e0eba348cd2d0d2134e62cc823a8e4719dc34a46eb8e461baa69bc54f0b5534d6297837c9a6714b40f44d31822a056a697c10f02b534b639e86fa9a5704a409780169a5307c411d4d278952105a692cd13096d348e1f4841c8d0f1c943434d2186560d2a68fc4a7105d34762ec86009a37129c1978d198c62193268bc72f0dad345629781e88cef19dc3754d13998e1bf2688c6d90df21a7a687c32919e5343636b872f0e21342e0d480dc9a1317bc191863c9a0f153c2c74d058a4a16aa681c1f1046d340626786168a9315243128627171115265c586291769151e2a384cf0a9133fe5c68bb70c562eea67ec4d709b216aa67dc4cf09a216aa39dc5250c2d1c7e39d873d0e3d1c8633b872099f332ec3984cf786520d1267ac2e7196d08fe166830b047d33ce0f882169967166c6594cf18c3a186c5c44cef8772124a676c6310662162c3274ceb8c3618645da4ce980b60244673c00d01b91afe03180dc8cf719ec35f82a899cb336419e4ce386ca005a670c27919b5337e035837c99bb098466dc1f1065a0c5a66cccc70d99335e196821699ab04c40d24cc38a020db2368c6990b671cb435145b18b6213542d940e1819a330a06fc0df0022038233cc6790da11abe33c86ae8e471c8c3a14cd38caa089c3a186ad8e461ab2668c59d0ca9333e2cd8654999b0cd43304ccb821e005a664c3e90831331e39a8732998b1cf43484cc38b36330632a8cbf835e32f63a286978e021a5a65dc73d0e7532e623983e2996f0c9c1a24cb5865a084a382c4cd0e1e1cb43824cb38caa0cfc658c73b0e7a1b2a657c3b707a9) (q (ReplayFast.packedGroup 6 0x2f6c14f8e7910c1095e5e2851304ae2d3c73c83a5178e0e9c5e88aab1c022f02744c4f51d0f147c2a04e018c52188c5ee8bd917b613d42ec851f1c02150426d86d90b6e172c2a586f917aa1c6c10383c10add3a162918e8503d139e673c8771010a1e9a73dc61d17b13806013835906b60f041f98d8717a9095e5e28bc900ae095c5df851b1cf501ee28f807a90c32dac5e28bc10676218435c886c88230c2c11a42579792015c2898aab178a148c73a81e903ce2f1c14c8257074e2f447008b21074e2f4473a8bc70a462aac314862317b22f6c5ee84f50bb210442a085cb17822f541ee8207078221140f8821484af39d45e380270a46079c10e85470a8a16dc2798bd507820d6436c86f90d6e2f041038e3b04ad144e2898bc89d0b0b0403d4df58c522f645ee84f50a8217245eb83df1be939f630e8bda8a2700bc5e28513177e016428d8e7d169e2dac73c83a717a2188c3148bdb17ba2f6428f84f50a8216dc2e48bc117ae0cec1108e8383b209646c4cd890d4539e66ee8e7917a22f6c314851f1bb62f62740c73b17ad39fe17e82349cfb2efc28d8059178a39ee14e8e4c8d730ccc16182fb0689144e017852303d2144c5a782c117b639e41d386b89cf3377435cc62317a1144e29181e7043a015c5b58e79074e2f443148bd909ea15045e0833b0b6e096435c86c90dca0dd42898e329cf32dac3b880fb1cef06ac56d4e758a4639ce1d28e589c0300ac1fc810b06b6052c36a872d0d1510e670084389ce30a740ed4e618076398264fc40b081a327c5e34e6f850e0bc213dc28104f60c5a736ce1500f939ae2a6856e9cd30a1c09c4e6789ee0eaa732c2a51bc238fc70ace150dc5398e279803b072e39861e9836a9cbf0f441e584929ca713dc72944318862124a72ec51b053239366fb8e3e9c0b0ff45ec44e781f22daa21ccbd309ce10e26fcc56317a9327e2768bd889cf139c64f84cb179201346fc8e049c8334dc5eb4e2b8b8a2c22702c4e709ba38aa273cbd509d22f1c27385211c99139e2738bc89bf3147c7208e0489cf01345ea84e9178e139c5ec84dd1cba2f446fc8e03000137e62658df89cbb01c41d0840906da00ec083875c9cb714841cb8e5989ee151272bc413050e181a72ac17316d50016002814a9c4b0054063443997a610e47128c9f8a4213cc715407d8a32327a03dc62317b5000603d800100f9394e1cb853e9c930ad40f44e4580420d6a713c5c51a6d38965e98439179201347228bbf0a36392471f81d90532389c71b8e050a3e2f742e58e251ca5389e0268e2700ed39260268df69c8b13cc2918e2b8ac615026dacdfd0b19361e2ec86410c01158e2e58bdc88732f4c5ea8d871c8a2f442b18bbf009638ac5e284390cfe1cbc36b8e491a7e0e5c5e3802106b60d646fd83f91b5e0fcc1e08bd916422f6c5558287054a00dc5a781891b69394e5eb8e5184422f0221cc991131e01ec03b816f02f600640108de3169e2c845e3839709ee0db41b583e9081e0f2c21c84929c93012c33f86830e5e1be436b86a903b614645ed8d3f072e2f1c6d7c02106b637ec1fc8daf17b20a1c5904e2b9c8a2f44025818500f61a0c37c86a90096188c5ee8bdb1c560a7421d8b4e9c57076c0eb8515043a2f5c2e485b08ac72f547228bd10a4239245e28d55169e07a40f3804902de0a6415a821d00f62f6c33f86830cfa1cbc37c872d0e0e1b5c35b868b02960014290861b17b22f7427a8ddb0a820e5c5e085b70b922f1c12a8bd706b2158c2888e2a9c93392468a4e4f83f20c5a726c39706f91c9639286d69c9700846fd4daf80420d6c6fd83f317b213d46d74e49853239145e881850a42188c3148bdd17b62f6416082b9057a13d42ec8b4f09b6012403d867d0e5a1a2c0a585d91322263c0858b21082210c421b84930aae0c5c14486450c05104620886430c01391e28c82a503b53916290839b06f9390e0d58b6a9c5718342664d8797a62f246c38bd3009a38dc03b86830df21aa471582991c7e2efc2918e430a262f5c5ee85c919f61502721c04d17a6390671b8d849c6b00fc71a4e23899a17247114e3f8a36076a715c04d1c6e01dc34286c90dca37847158bda9c7b148c6aa4e3b86762daa04cc0090132034c0718ada9c572f7471583750a262f5c2e48cfc9c6f0064010801d1c6d38e603d807702c200640108e3796422f1c20584f71c6b0e841b64d9182da0a746c8807a9c5b05fc5b54d87979201345e88e2d178a38d45df85231aaa07a45a782b502de2f6c03d8d871bc138d65e88bc9009a380c713807a9c672f5c718c5c917b938be10f81d89c5b01340c286230c5201ec5ee8bdb17b21a1428f84f50d921b941ba851317ae17242a04e2b8e762f5c714c51306e9389e28d8df89c0b2f245e8804d17b6378436e872d0cfa3812712c51b0e7613642d68375043a1b8c70a81d89c4715345eb4e21806e358a70fc00b0a0210241b64e1d881604da70dcd170dbd386636486e49c2f1034143813a9c2b1be435445b9870614e42db85b917ae37dc709c1db1bce076414c8bdb043a3846292873b09b216b2707c4d90b69383621484230925382e6ba870e9c1301a45df806b1792146c0318adb0002087c703c1d91bef37dc3554e0580f6380e0c08b6a9c032dac07c8bc09bff08840ec4dfd89b218026fdc4ed07ee0d6a6fcc6851bef) (ReplayFast.packedGroup 6 0xac091425785722efc02c8bc517822d3c21c86a70e3a1a3c351872d0d620dcc536851b02420dfc5e984cb05923754590819500620494072825715b6087c3d9c3df112235a45eb4257853a04841bf8bd30e7a14fc5b5851d02d22f5c0a582210212095c3d944cb85722efc02c8bc517822d3c21c86a30e5a1ac4090837f17a6147c29f84cb15b6087c44880f116d522462db8e3b04b1132e5a78bc505720dcc536812106fe2f4c5df8bc100b210e4351872d0d62147c29f873d024a132a39ec5b701ca03ec5b58aab0676096412d8221040e3a2c5eb44cb85722efc02c8bc5169e146c6ea8b2086e72efc5e28bc100b204841bf8bd3070a2f1c2a384f70b6e151428e851f17ae2f6c110807d0d461cb435884cb06da38ec01d825901ea2aaa15cc1210d8a2f441b982b88d8b04845e98389070229b473a8bc685732f145e986c51b222f4c5e282b90d8b10bc5ed86c509ea39ea362cbd30a4604841bf85448ac7102c71a42f78e7a1b1417b44cb89962f1215ccbd30a462f14090837f05722f6c6ed8e7a8997102473d42b997822f4c2918bc502420dfc2658e750a8a079c0f48ddb178e13cc11482b917b22f542b18031005e2c841498aab042a381413a83c1040e224444984a907b9158e5e984f317aa2f645e08bc502420dfc4c78091012603ec06b81951556085400b8b210526081c08c8e0504ea0fb444944cb969e2f4c2918bc502420dfc53683851c6e05b45e384f71aee16dc27380750cfe1a0c33e872f0df21cb434486b70d16132c1b68e3500762aac6d7829903d608742b18e2304a936be5a78b2102162f14536816d0295132e1f9840b08122c845ec81238216048a090cbd3024237d473c806715b60184536806b169e01b45df8045178238e45e8816f01de390c00082a50cfe1a0c5ed872f0df21b5c3548e2f099614546d78bd7178e38c47294e39978203bc71c86830df21aa4717851908562f6a73cc06b00c201b4536804500ce2b6c5df8bc5169e05b414e8e431781394e2908e529c8703bc10f80010f12075a6fac1211bea016c56d805d1c862d3a726c51f1c1315142698616993f327c6be8bc69beb04845368df5177e2f2428d8e4d1782018c56d804501de38bc351872d0cfa382403b4e4d94da2d3c6f48df517922efc28d804506ea1b74396867d178229b470cc4e70001381627b84f51c0a2f1a6fac06900ca36467008b4e8e9b146c6c84439853a38fa090cbd3087229b46aa8120824b0654018808e82430494072843914da37d45e9843914da04943a680e502ba06340cc8e1901220e940904e19887229b45e981250e9a06340cc815d01ca00d4090c121178d1d36072874d1beb39e404648618bb2185a3a6cbc91d1e0e9c1d2874d030e2f145e88bc716423a145df851b00b20fe401583750dbe1cbc36b886106b51d365e28bc91d1e2d3c3a683a700ae37d45df851b1c9937d65b58bc517922f4429180e51bea38623a6c299053a1d32430c4dd10c13a3e0728b6b012200bc70cce19155539e60178aab16d6386607b8bc0824b10e45368bd3024a3556290839f06f91d760c380928e9b353c5df425781ae005a092cbc9087229b45e98257024a05743a68b4f1c7a2efc3ae83a7074a2f445e38e19011a00c46aa8b209c33146c02c815d010e2dac0bb8b21021e0dd436f872f0dae386455580271bf62f6414386049c33016407d8bc115b6087c70c815a8ebb1d345a7815d0eb935560bb8b6a8ebb38f45df80930a3601641ba86e30df21aa43a782991bb11d3e02c8e3e8e9b1d341d38bd102d62daa3a6c15d012600c4370cb210a2f057c5b5412597a610e453682571792145c1d383a517a22f1c0928121031a0234018802f16422aac1fc874f08360fa427a841708ee12a421e874d0a3e0f046fc854082432f4421c8a6d17922d3c02b875d0a360dd436f872f0d1204840468019006239e4590412180ae0dd436f872f0d12064c590810b00560482092cbd3087229b45e482570a2e0e945e383a717a2022c6aa86e1178238f45df851b00b22aac0138e8f05da09bc092828717b20dd470d8dfa824b146c02c8aab004e04945904e8f80b20adc70c8bdb044237845eb86df0e5e1b5c6fd8bd917ba3a3627a85c90e651b865e9843914da2f2412b8517074a2f1c6aa8aab004e021c04583a717a22d3c02b875d0a360dd436f86e10e5e1c7436b86890d1e37ec5ec8e8d16420a1c17682990296042409a4e8d804e39e6085812187f204823aecbd3177e148c3ae4d559792095c28b808b074a2f1c1d38bd101f62f045b58adb00a635545df851b043e06ac5a78e1905da09bc73c8d2f164139e6029802b024b0fe41ba86df0e5e1a240924e198a360a6415b81dd17b61aac70c8de09aab148c6aa875d83d20ad422145178eba145c5a7818d0f29388e1038bd48a2f145c5df851b00b2388c55587950332064c0428bd11642042c01183750dbe1cbc344812107e60fec1fc8bd9178e13d41b64e2381f6380673b8b6a8a2f151c2918d5503d215146ed8b4f056a13742798bd900ae2f6c5ea85d50a2e378436f872f0e0e388c5ee4257978a095c7008e789d1717145ea4e7982ba024c0188b2102ea2daa700c3a717a2060c5b54513885e2f6a12bcbc504ae137428983a7074a2f445e3886189d22f543118bdd17b6172c7434513978a1514291851f177e))) (q (ReplayFast.packedGroup 6 0x7a415e845f0c4e0d1467a8bd90656165a566c0050a1a095c732868b0c4e2f6c35286ab17b21cbc3648deb0dae1c5c5e384e3005616e41ad8bd507e60e545ee4a6d959a14e2379c61f17a1157639a86f289cf138c6f7440f89ce2f42202c40f0809152e11281d8887300142718359099a14e41df854b0b6e15745ea84fb08711a2e2878e708d07039c03b425784ae2f021cac4fb1b0d095e53683950d161a0c5a7800504ae2f246c9c43b17a51a0e00282571792364c5df8df5072605bc70c80050a1e1a0c37c86a91bae07646f3829904422f6c5eb86251b6e2f626f4cbd300092186002862510c22f62273c4e70009095e00283930a1a01341ba8e0304ad364e0028d15056a2f4e30f8bda8f6700740bd80788d1700141ca84e78c562f121cac4e717a229b4002839506fe0e445e387b3085610b45ed8b4f1bd237d45e98b21003a042c5b580050a1603e46c98075177e19f468a872d05321a2c0a54bd3800a102c01f836d0a0237e23d9c00509ce2f4436e8bc48e7b189c5ec439589ce2f445368005072a2c8400e873d178a37d4215842d17b62d3c0b0810b00f21a0c33e86f90e5a1aa43458de702962efc14c8d14872b139c5e88a6d17a62f142168b4f1bd210b45a78049000a10ac5ed850b032e1e9c30c839508ba2f645ee8bc7050e138c3d985970a7219042df8bd49bf318645ec4df5809601245df8b4f1b5f0acc68a4d918a1e38ba5e9c4e70e7b2f4400286dd88562f4a35bc4e30a1216f429c44e797a229b45e4804d000a0e2c2868d910d6e2efc2738bc506ea1b8c36e82570df21cb4354867d1c7e0a641768de9169e10bc5ed861917b20a1c590801d0e791d362ec85011cad139e35b8bbf14da2f240268005071614342738b4f085e2f6c736837489cf0134002838b09ce1d3235bcbc91b2229b40268005071614346d78bc506ea1b8c37c86b71bea2d3c03482b303d20bbc0f28529067208742738bd70b7a09626fac00517921434536838b009a0dd46f482569bab14b47244daf979229b40268005071614341ba8e2d04ad3646536804d000a0e2c286815d04ae0dd26c4c00519bf14341ba4bd38c422f6a566c0050b6e16fc2de8e4117a9224e2a88492912300fc6b147b380421c5437c86830e7b139c03b471b89f61b662a784398c82163221bc685159a14e2203cacd0d09095e002838b0dba1cb433e8e18824316fc29c407b821605940a5400597a601ec290812106fe00142658a6c83b7064c12b400597a601ec290812106fe00140ed42df8f1201d2002c00505be012c5e9807b02420dfc4c8898f054a2f6c21c8bd1071e05bc5e384f71ca616dc5e084070016019c1b6836b15b612a4077821f0db210c621b84308db30f2c1e48aab1bc62f5403a82070d06095437c86b68a331484091c37f06f900165e08bd300f61484090837f0db22f6c0918bd1000a076e66f8b4e800b0b7c025851903b61a9c38e868f0d461cb433e800482470b7c02586d917b614640ed807b085a2d3c6f48bd31c6e1a8c396867d05be012c09146d980f60b7c025843b169e10e45e8840700ce2b6c10f81d70d461a9c396871d0cfa1a3c16f804b000b01ec0b7840700ce2b6c077800500e90b7e5e9807b0a4204841bf82df177d1b1602a8dd48d8712a420c45638a42132e030837c887310ac03d440780f604841bf8d3f17a50b7e036837c80f70b7c5368bd302422f241bf854700f6016c56d83df1c650b7e03d8045179204845e98389070a2f445e38e37024a2c8416f85070a46147428f8bbf17ae2f6c5e0822100fa07645a786a300c61cb456d867d01de101a16fc2df1791101e72a80748247139c03a407b979204841bf8bd300f6048c5e8838907021b145368bc7177e00d473980590a36024c28e851f02ba06340c98bd717b62d3c590810b054a052c347871d0d4e39440ee412382420dfc5e98bc1080e06642a382b9012616dc5908035005e2f1c55581230a0e148c28e851f177e2f5c5ed822100b218440ee86a50e5e1c646fc820709d20f04735412382420dfc5e985470b6e151426e84f317aa081c1e081230db21be438d856f0a9a38ca203cbc102422f4c536804d070a38dc5e381251642101c28385230a3a2efc5eb822103b21a8c396867d16d603e40b9807480fb01340b0810b00f9101e53682df97a604841bf838505bd0dce6c4825480fb0a946e98e3e80f72f2403e8bc517a22f4c03d812106fe2f4c5e8838105bf39645e3407d80fa2f2215cc19504af00c4049412589ee158a091c4f7178e1374702802b06b901f65e9807d09ea2f640918bc5085e39f203ec2b906e629b4091818f177e2f145e0851b00b204841bf8bd300fa2b6c10f81d90d461cb435887b301ca03ac047802f155501f615c837314da048c0c7812106fe26444c7807d021e00c400b80a51c1a101c5ee84bd08dd01f615c837314da048c0c78bbf178a2f0402c812106fe2f4c590842f17b60a7c03e86a30e5a1ac4361812501ca1cf45b5853f067605d426b851d05be2f5c30e826f04422f745ec860304b219042dd8bd4824b339c047412385720dcc5368bbf178a2f0402c812106fe2f4c5a7829d08721a94351872f0e5a1b5c34486c304ae137427b84f509e62f1c5ec8bd502462c840928e0101f62dac55581690676009c1e082df0be20d72091c4f517b213dc5e381631c0a) (q (ReplayFast.packedGroup 6 0x339c046412387d210f2084c09904ae06342108bc4800b0264002842d17a1001604c8d930009026612b810900be2d3c04c8057179214bc1be8005081e2f1412b8b4f0132015c5e4839d0e79026620782570212017c03d80990a5e048a10ac21505fa086a207c56f04ae103c5e8810900be2d3c02b8517179115be12b840f17a2042402f807b0a2f14bc1ce837c881f095c084868b1bd104265a78bbf081e015403d80050a1e095c28b837f07322f1c2718109178210e46eb8bd70d56149c36485b882132d3c5df840f00aa01ec0848bd105320a945ed852b10c1145e02a807b02122f4412b806106fa00142958bd28213095c02a807b000a10ac0cc8bdb021218645ec85170e2e2c82084c25700aa01ec2158bdb054a06640028dd70d4e1c74347814b0212042c59080311c2e37e2207c005178a1cf45a78bbf178a001402a86dd00f5026604c840e89cf00ac2734535802a030204cc25700f600142d1842b17b6142c29a8bd701322efc21c8bc08a6b0e74289c06101a3149c1be4099873a018469a407b84ae00145e4809900f60e1c1c18bd1178e37ac289407b81322f2412b80050a6a2f1403d8bd10c3e18945ed8bd90d160adc2ec80d1177d01ee5e080990a6a2f143798b210b4600145e4850d04ae15bc5ed861917ba2f646f58bc7005601ec5df84391af22f5c39686d50e1e0d640908539077e2f542db871a84fb153c2c6407b813214d45e286f31642095c002861917b237ac5e3802b17ba168c02e807b02ba26444c7866905661b7c17782ed03ca07a43978341068609f426b84cf09aa1b5c18b835b06b207dc1f983bf0c020ef43218e0c8adf10bc04c453581321086002862b159a2f4204cc07b169e1b845e0825700622d3c03d815d179200144c8898f01320dfc1c383830a6a14dc5e88bc71bd6102c5ec8d7d06d211bc3138619099e134427e83bf095e12945e28bdb17aa1a2c2108bbf09262dac1e5856f155502665a78bc9000a1c1c5df8e6517b6183c26e84e109c602645ec8bc717a2104c2ec8de50c0d183e5e480051cca2f6c28683750dc61be438a860e8e0f095c03d815d000a1c1c5e2868b17b6186430f8bd917a21c5e2068e688e0f00145e4850d0c562f443348e0b0b460014313862102422f645ed8bdd17aa10341ca46b1811a00d41d446a389fa3982344c33719b9096635a82588cd3001466f8bc88b47095c00284e109c62f646f58bc680f72f2412b800500f62f441c3862b0c3e18945e28bdb17b21a2c2ec8bbf1cba034203dc07b1792095c0028991131e065404c868906fe0e0c29b8bc71bd6102c6be8c1517b211bc26784d109fa0efc33484a50c4e18642578bd5169e2f145ed842109262dac1e58aab0d162efc5e0856f800a143410380f70e0e1a94351872f0e5a1c64358856f04aa168c10e85b517ad1c1e0028dd705321c1a345c05f1ba91a2603d809917921a245df868b178a1bcc5a78e6517b61c5c396870f1782183e002850d087214e45eb85b70a4a384c3078a6d8d921aaa38bc0050a1a35e2379c257032a00c4002810f1c2e144a345c0050a1a18845ed842f169e37dc345468984ae01ec0ca80311792001402f8689169e1bcc5e28dd505722f6c1d18619178e2f64206828705da04ec14c81091bd91bce03d8099000a2f2428686270c422f645ed8bdd081a362437186f90e2a0e545ea812117811a260028d33159a2f12334c0311ac50af61dc83da823f0aac18b409984ae001426e84e3193d01ee0028bc916420af43798bbf01320e1c30f862517b62f642ec80d1000a0e1c2868299056e2d3c03d8dd106e90346002873b17ae2f0428682211c0d02663798bbf057a2f240028bd101320dfc1c18bc70a6e2f0400282571bd62f645ee861917b62c842178b4f0216047c14c80d0823f001428687070d4a1a8c397872d0d121ac43348b210216095c0cc871701ca096419c82eb04de29b45eb83df15b603ec5558023023d29b66f5873b09a617846be829508b60cbc331471784ae00d40cc808f00b63802383c1d90cd308741108bd70a4a383c39d40d19ba6375a04cc257057a2f440cc86f3177e2c845e480d1169e02645ec87a707462f1c1fe845d0f51026604c8bc08c1f001428685b98e2e29b204cce6517b6042c002850d04ae37ac2ec8bc709c600ac04c829908723a0204cc00509c639945ed850d1bae026435285b90e5e2f5436b84fb17ba0d6c1f98d8681a32f4400280d10a272f6430c851281a32c8412b8bd11b6e2f1c01580050a1a0dd436f86e30e5e1be438386d70d521c5471f82571b6e2f1c2178bdb0c1e034221cc2210b7a362a068c43917b90266002850d04ae1c44387872f0e5a19a4351800903ba034410e809900b62b6a6dbc03507463772379c2bd000a095c02f8dd517b61bcc12b82bd0332017c6ea8bdb164200145e48991131e18645ec8deb178e34cc5a7810b1bda0a640f282ed05de0c9c13e8335062e2dac1148e769a67001412b805f1baa2f6c30c8bd903322f244c8898f056607940f482ed05de14a4193827d066a2f5c18b822907be2b6a15ec2bd081d1cf63158bd0857b2f140028bc904ae0af41c18bc71bd61cf215ecbc5000a0af45a78acd8c42144a160c2c11a650af65e28b211792095c5668bbf00be1e2c5908bc5000a2b345df862117b611940028bc517822dac19d886d0a5a) (ReplayFast.packedGroup 6 0x15ee0fb823a878f12641e345718af615c426d4ef58bea17ec26d4cd39c7e2ffc25a40cf83de033c6694ef389ae133c3034cd3848616946694ef1837603340d7869109713bbe29d83770751120e244848308813bb60d78eeb8d2212d2774cc4d151a0e1462f423d8aa20ef211cc23d060a08e207fc0ab01fd3b9e03d82369db712bc23181551db61302772c4a51d3d229e2f785f1114d3b562538ed49dc7126c6844ee187e2046276fc03101213b76195865b06953b6e23c844083cb01940f24ed98cbe025a357c2270d5e0f8a76bc33519e93b5632d8d189da7128431f4ed1850e180a363c61104ba1b1c3294ecf856601a469741118bc20442766c65d1d853b2e65e81b09a73032c69c41cf89fe073a71ec4a31c793b2624b844b09653b1e0e7850309fe0b02762c2e7012d356e2508d5a878f0ed41e34ec3895e1312760c1df15713afe2bf857509b52dae1998b6a8c5f18443174e7d866239f275ec4a509813ade05c8eb69d7732ec6674eb9894e130275bc0b5002d3ad62538dca9d6702f42c58e8e9d63120c1ed4eaf89fa0db2756c731197638fa71dc49f0c5e38ec31e4cd999b218fa755c48907b50f0e1da83c29d5307541534ea788c6131a73ec4a71cf93a96280836a9d47077c06c82349cfb195c73e4ea18cae131a74fc4631b953a761088e9b89fe074a74cc3291c853a5e1f4843e8e571cac1534e95895e118c2614e9380fe038a748c3b507c53a3e37c83da9d1704c41484e8580ca005a26cc4d309b13a0602d80e29cfb160c68c4e7b85aa184471f85ed08a6392271cc05b1c7139e62c28e77817a085a73ac49f1a1139ce06a81b09ce30a1c2cb4e6d80d634ba735c72307c539961958e42997f32fc3294e61876a155a72ec5a50ca914fe26a853e9caf1cfc375ccc71a11155e32a86eb07c5029e05385570779395624f85ed0c79394e2d287f89ca333e431e4e498c5e19d43a0466f8cde1d12721c3350695390619a823a9c7f18443294e3d895e116c26146af8d5e1bba71dc6750e6d38e601980929c6f15b441c4e358a56132a719c3bd092538c610881f50b1938b620c84151c4700fc37044d989b2163265bc33305c232da70cc03d0399385e0d886531c2b050430582c69c27035442a434986660b941a44e0f89e234d2705c4f91a6700cc0e8469b82f234cc34d80009997018c6654e078a360762088c11104d9381604e81069b1b007c07a8d8d1bc9380e11880e29aa335440004e0180ce034238cc3fd0e311b2603286c89bdf00741c78dee9bff00e40e84dc78a0a371a6fcc6a906fe377c03b4d93807a364a6fbc1fd020a03126fac037027937b60f3868903d137a601e85030516074a6f3c03b06d137962728d349baf1414020836e9ba70ccc67a4dd18a1a0e2c00f843789ca10da6e7c4d909a2181a6e6c4e50a1216f45ed8d348d07006c02386829b8f01041b64437886e01da212c425083e124a60ac40b18291bde01f86f69b4f14546ff4d9389f2364614181d29b1301ac69f4d8789e20d621dbc3b7084135e613082c697af0dfc5eb4d7789ee0e842a24d7380ee1e240ec4d658a4615126aac18f1ae534361ac8d0d0a7134d60128203038534ce01582710389347e1d380331bb933fe28181d299ef098419b82c699db11dc2204ce7899e0df266ec32d19e532ce05e83d8993f04c46644c33829e04625eec05d031a024a5edcd410e2214e2240c48109812f66019821497af13c40e18d1106b52f5629184f903d2079c0e9868903a12f4e28281d297a30ca41a28305042d2f2628281d0978f00cc0e64bc59a8207125e0c061073e02425dfc0611aa90f7602587b287b30f6423d83dc83d708c429481ea8d9308c43644b6b85ca0d121a3c333068d2d3e130828c964314b40f343eb84d20faa56dc1f909b52b3608c80168c8b19142cb4aab88260dba4c8c4d50b191cce67d8732931f1474713486189e6150239ec4fd06dd1cd619a83488e5f128c20b472d894a0f5238ec02f02051c6e09581188e3313b41ad471785f20b32386c0350e1713dc1b5470980be024a383c51f0a891c0602f80908dff12941eb86f989061302335c36b06d2140420c410b849e32ca011c10b0046026c33546f78826330a379c98b131a124a11fc337047d150e27985c50a851bc637384e300561c4468b835a8ddb01446c846e98a1e0762373c4e30a711b8e70a874e8dc313f41b546dd8a8e1b5e32e80968d9314a40f3464d8a5a369a26fc1bd0c9910e628784388243137c09045498a9233fa35ec0471b211aee30c8c3282ff05fc6e346ab8c623592353c4f71aed139e1c684e68d1f1c0437f46858e021bb2337c7010dd1183e364860e8cdb1b2434246438df2190a23ac73508e919a639a86e68c971c74325425f8e5e097a004c72d0011133638684cc8ccf1c2c266464f8e12133223ac6f708e90f9e37883e684bf1aec12f464b8d7a097a004c6670011190e33680088c1f19bc00445e588b637322dcc1991b9d0fae31983ea827f18c409f45a3866a33da2b7c4a51a3d04660d381188ab318cc2f24517837a06b2210c6350ab1103e318864a858318c4327422f80d20b02084c0691c7902662568cec80f70c2c18282c4800b04240028bc900f601645df805315b6095c04c805d131e26442078bc50566079411782291a620c5c176832705dd103e21080988437)))) (q (q (ReplayFast.packedGroup 6 0x243a46dce3f197a357a45dcde50d671acc12a437384420dcc6d348ab91f6076445588e701e603a445d805b121122ae07c80f701e222ac02d88da91f707644af88e101d603d4480805b1169236678689669187172c2a04519918625ea273c311060e23620ecc1d9034e06a42738033002d139e47689c106220bfc108800504061f120ecc311060e06a428c89f911f6285c0ec823701c60f7c48741d983b2283c29188fb06220c1c0f384e7047523fe6ea8de1143d23ee78781d9131e283a47cc4f30b8a35a247ac94702c224ba28cc1d9141e3c3c28c85cb1445146628c852f10c23c3a475c2110b251b6649a81851251146646288ed11d6146436c42df80960b7c6d346d993821b644758f0f131e006c4d6804b00ee19f42d98da7142d23ae0ec8a0e91c70f7c48348d9846e3c0a46ac01b004223aa466c5230a81230e19d89e0918312dc75d86fa8a7f13cc29f8590917b007c00d88e28ee3230c1c188c083b307640d381a90ee2353445bc8c50722279a3b8c1d9138223140d381a907260e441c586d913ce282c4768de3000a27e46f2869f1bbe10b400b8949007e1b26788893083b323b429981a703521b246a681d9080f0eb43e741d9892211fc0d481a70d9235341eb8f0f09fe231400d89c10db2101c0ec87710a9e163450588bd0cfe345c46689e714461c643208a1a8ee327040ec88c50db21b240d481a71a9a282c50b89e70b7a2352364c9c1118a1b640ec87710d9200146f28dcd116e1a7c6ef88bd142d1dc60268d8d0009101e4e088c50b6e1b644768771080e1b242d780048d931244243847f091a1bcc6c68dcd0096011c50089a90d922432468c9e30b5e261a203c6d9034e06a46a689e7003627e4286804d080d1dc60ec8771141522de6c68dcd0096011c51489b11e0e244a3b8c9c1118a23b436c85b7116e00142998f0f1382231447688d10ba216dc36c81a70352353400b803d11aa27b4496850911b214e427089ef085a25140b0878b1e1e19040d481a71a9a270446286d9085627cc31089c9050a165c083846b0ee1236600d87151bbe236246ac01b11aa1c546ef88cd11b33c44216894891ab1adc373850b085628da468c5b70db222dc00d81a70352153c2e38527117a19fc6ef8d170e2a268c27f8d4d119a136c4fb86e70e32142c50d85d9143d23360d381a9002e00f449848bd80361a0c03b804b009210b44a18f0711fd22de1018de51b1a1a7402380490d6a095410e842d1e0623fa203c4070dcd1b6607a88ec8b5f01346e844e7820e342a0f5c059087107664e08f0f0622069c17f81a903b207ac45588c109fa353410888b71b9a23342a7862511a2236432085c70b1d07ae4e084491e1e0c440d382ff035218ac312861f09ce353410886d90b5e23dc4ed899b1b1a37340258047146a26dc48b82b503d51b6647c899f1b1a37340258047146e26e478389188b5f06a40d38d4d0b5e0e5447d89a31b1a373402589ba8b5f06a40d38d4d082616bc4f088fb134623d47858de48b5f104c2ec81a9034e353427e82ff061a1904301828d0b5e16dc2e386d9117a235447ac1a702ba05bc0bd891b056e056a46acd5111d922f62848ddf0e2a14e427280048db323d44cb89391bca05ec78545af834e06a4671859289cf11fc24689c913de27dc27389f283b3112478783510c56189430f81d908fe123445e88d111b22354273c4fb072a17643208ed1082d076678789c10c3e18943158449004216bc27386d51a2e16cc6ba87110d6e1b6437385b703b225444ab8963140925464a885270a5628da0ecc04b03b2092c03b46d993823c3c31585af09ce345c38886b70c3e18941a8844908fe1234283850d0a1e255420a8efd082e258c4a886d9146e28e44eb85d90c823b424b1c487091a281c4d485d90c99255678789631e3a254436cc5c7147e10ec4aa45af8042187c31284e30cfe377c68b871506b61adc1f989630b5e141c28786d90b8e28fc4dd8a3c8db3138c36c45af9bbe1c5435b802109c619fc68b835b07e6258c33e8d750dce255c2db85af1e39258e51b8a39072a28d22d7c5270a9e377c38a86b70cfa16cc33f8d1709c61b6402585af03b1255e026837492a306a44a889b9146e23e470186831231254621d8d3711ea3c6c4a8495592ae3c6c47d44e78042138c273835b1bf60fcc4aa88e91aa206044b149559b5e03d46a8807702ba255402589b71cd224924aac9551b5f237447b8287027205740c480790092237a4aac0f51aa201dc0ae816f009a36bc7678139050e25526d7c92f1b5e246a36cc0211c960d641ad83bf07e61b6469b8a348db313ec4dd8a370db228fa4ddc4fb0bb20e5451c89bb1e3f153c6ca4f1d940e28241ca8a049e3705bc6a84f19856a185a78bc1c904213c56279854490af0a7c42b4f0f9e1e2702789c27110793c3e7878a129e2301240b080749e1f0bfc188821711da081c3e24f0d92d20e0c4b94f0b8d3e377c6a84f0993f20e245054f078352380a359cd410d65260e1598dd8927f069c0ae817902c2260c49f82b302b5101e20380769e0b148c0f34f038352038a6b9c1a901c6342c10e80e51ae53c063c480769dff069c0d4801697b72f6c6a946ab89560cbc35545738ae615f426d4efd89fa13ec20a4efb8c6a15542494ef98b0212b41f4845d06be3bbc20a8caf0be53bde1f4845d082d) (q (ReplayFast.packedGroup 6 0x30221bc1d91156016c21b876a81370c44183851903b222ac4e08d970102017c02d809b046a1daa28cc37f09ce06a406183bf018207f44f384e3000a079e01681e680130004462800903b2020447d4009942600bc00484e781023bfa21bc9511381104e00088c48093000402483a71189101e27988cc84b300b427881c28093012428f800104b22314243848d00ba111a12cc1d9118a00bc77f40499e2a284a004c1a90182161406140019426069c0d4807100920004004837f080e104c29184e7086e1a8c00b88ab00ca0962273c37f0a85104e509804900120dfc47c8009080e3c245098009080e285c1888307046e0dfc0248071086e1a8c09281d911560114209810100c6245c3548ddf09ce006c00e88dc89cf1b244a4441381be243c1ef89f884b30404473400984b227e40008eff001201245098e63000224a44e08311060e011403382350826148471544138ce2279c48b80211e01002600089c104b20764455804513f224a40358067001109660008049034e096400d801d09ce235445e88dd024a364c47888e9082604f414585188827012427382590036007446e88d5024a23c445e8d9311d2104c28cc62911ed139e12c801f000a2404509425989ce09644e08519128a01945fe80e5009a01dc33e8d751c52285a28cc04d06220c1c11b851901be03943414519921e1a6c4d644e78092147435e4259942601244c788df1289079e1ac8d11038500064e0800b00920c4418384e70a461b640f38a130092101c273867f001606a468580e301ca087437385cb0b6e0064504804d000201dc28c82590d010006026800b03b200dc00c8109000219f46ba88fe800301dc000804d11e91b9e291886114251b6602484e70a461af67138a1289cf1af42038a130092263c00589a9136a139c47146bd880e284c024867f131e075400c800b09ce243c34dc04b03aa03bc341c0770cfa16cc48b467f8016076401d843793ce0e144fc44078092148450988c31445095e3ab811d0e91079e11d81e6809301c4509868300920dfc35188b7141d036e01c80168093283c3418071142606a402480190042007c12b404981b61a0c0248407086e24a401d89e6880f011403684068093036c024867f008a101e03389c1080e26b233fc049086f26b402589c10a1e35cc203c90f01de3c0435e404981b61a0c0368929006e0124072843701de101c68588fc886f03940368d0b121203b44af44078cfe0394494803900da138c50b86d90a1216f438887150de235046ef840700f2342c21b467f80da3c1c4e0867181de243a024c68301b624a401b893101b624a434180370072138c024806d00e2284c338867f1a2e350434d86d91e0e00146fb8d528db3285c35b89c08ce324a401b803909c601240368077000205cc21b8f07142e1adc4af4437808e243a024c00b0e221c5468b8d411bbe0d6c03b800100920574203891b130610b436c4407927e04740e240db8d0601c450984371382036c00c8021003e007433883d3080d19c60d480c7041e261c49084fd0d460dbc20583b084af258c063820f04ad036e0388a130352036c37380e50186030434d81fd041e1b6c33882568dcf25fc4fc469b877e1bca06dca130a9e002c373869b077e02ec06d8d170de71dd44b146e78072002c248848708fe12340fe80b901b635046a986f312fe03e44ac40db81b619fc36f807701f2337c4b440db8352013402580471352243411880da8d3700e401b803b018a0394373867f00ee0004026804b009205744f1892f131626a44a384e30d36260c4e646e794263504373892d11a2261c2db84e5038a164413b84fb13dd1b9e6a08d171426138c1ad83f312fe24bc4c58719038a2814137811d09f6000430385911bbe17642db8715140e142c37346718ce2354a21bc683086e270407289f9142e143450985bd120a258c6ce80c5003200ec01c81fd130e13945ed49058a1a013435b890b0e1d10de34181a712262704482897f140214242de84370d6e138c38887151a2e377c1ad807700020fcc022804902ba251c0ad82b3139a05e4710892e886f284c0d381a913c600ec00b8967008a10da4bfc04d0a1a3612485cd7506e9241650981a703520064010801f1216259c1ef8e851209259e248848708fe12340d486f312ce278a485c1a913da259c4cb49058352242c4b389049227244c4e0496787a6083c063491392261a0c50b804b142606a42de8da708720dcc35484e303fa377c03b8019018e258e1e989e692271a0c50989a5135226d42de85af120225fa46fc1d906220c1c032823711bd1a0e0ec86831226036447d49138d06237e03889128eeb138c1ac45ad8a9e171c2d6468380e2258a04dc769048a1dd2004c90f129223b44d686830036026c10f80088d07000434188de92c7040447d4951935a087c487490180722542461c4f31185238601f890091bf23840b388de92af05540cf4955830e02324a8c4ff041e07424a2c90f07be285a4a1c0fb03b124e6005802f03b11ece0a0843e8e4b1c943d94009801219f249ac31105fe06a406180c50072084a494c1a7035201b400b41d7892211fc0d480c5018200ec1ea414985061062004c5b303ae052400449198016038a48bc9c1142e369c4d64913820e037a483c0d5109d24060d38e1c91f722ac3a848e786220c1c11d876b01aa) (ReplayFast.packedGroup 6 0x2b547758aa49e43064c0c68acc9dd7039c531427f9dd606b213cc27f04f11e8e3d182d30f493c7622b84550f4d0866196803b007e086278dcaa501ea298a672c30b05fa0a524f1c06300ca278a3b4c1bb037a1d6a123c2470ed12dd64908316909b018408248418446087c5ba476f81de2a2a3b4c84d0ede2102123c2470ed12f0e26b84cf0c012ac635e831f19c924fe558820917851a4625b8691035d1dbe121876e8ed728dc49f47698ed21daa123c24d048e20ea3b4c2410ed125fe65d8cc503e20cdc4bf4dc58026002c09e41cf916e073c6e283d89e2b12ac2f9840e9e2333e431f42ab862e0aac11a43dd8d061e241ee4f0b8a06180a15dc2bb1e1535c66b88a4301ee29c2787cab301e629da10dc05b04353c36006800b01b93c2e08a8f098bc209b2783c1b9103d3c0e2cd8e609e030b9404b4e9182a6016c0d147238e463a426fbc3371bed3b462b38ed09dab0c7c31f45df8a56177a769c4a11a113b462f7863a9c5f032c7174ecf9a0e153c6d446a986621aa2760c331062d17762ee86028bc7178c1f8826c84d718cc13583169d67005400780c29d63331465d897e9d53197c74c4e8586363882734c4730aad398e22f84189c9f0c8c47148998b4a166c44c49598a662562725c02f018538ee194834a9c5718447154e2f8282182c2cc823e9c570b4412e8653197e1b1c3a080cb03da1b0475482349c53032c65f4e278a42136a29ac0370a6a37d2710c2d90679387601b8b049c2b077c11a4e0784ce0c5a701c1f119e637fe109803911a137ee01981d29bef331465d8983061625fa6f1c4f50a82135c3014ddf89f20852486c5231219375e0208bd29ba313d43014dcd801e004c0464db5842e084c6d9c03919fd36be50f86649b3b00e401b828c8dd30cd43744d97801604da496c32f125a0b026c6c23b046e01945fe4d87865e17f425582c09b0b00d41ec4ce199c200cc1464d7389ea180426b85409ad30c9c6204d6786ee0ec26a8c4f909ea0a4a6a7ce0b0525353602f8d4e9a73166406582389a4311741f48d1986be349a671c4fb0b1d33861468a3703a1337e31a8e4e99b70fa422e84a906be1052660c4f30a8213542c74c39979201a411a42a38ca60a8c0d649098c66242261bc03700720a4a5e4c23b046a2dfe29481e896e300340474adb94e22b7c0738aae955717646808600947f0fa420e841908ba1a8a51ec3f109250cfe18e833e947328dc6ff828c9307331465d8982946f0a342818290925b0a3c27f892c946b0c9472a4a29806204da50fc4ad0b020b0250dc06302b5285e6d9800b1609089e2ce8226942714ac30b4a09891611f420b4a078cca3462502c05b00be08d2500c1511d8127de318832d11ea084c23f8285058127ce1b78dd7007608424e0c32d039227024e4c51f1392185a4f7c61113db033465f49e787062a124f1c261058527865b88ad3044a2dfa4edc02f0119275e02e815a939b147c30b49c989a615024e0c02f042126ee0f882351a06032c4dcc599198126de02f8b20936b08ec11a85291363017c0f441cb8afe072a4d6c31f0c7926a66d8897c934b182c65f49a38c16194a4cfc2e312ad266e2c28214827f160409f499780b6018c0ce498b9be6110a4c3cd150885260e3298e15035925fe32a8d39035d25a61e08c1c92cf11dc75849638c6a07d418b49598b321732478c2a111e1243e18f890f067d254602d8090929306940cf805d0121251e0d3826319b5251623281a2928717b42298e3a927f180414848fd895223f249cc35f07b124be18582fd051d09961328558925b0a3c148803d03a124a6250882a9243098c00b48e789520d7c473841491ef04c447b491b846e243411d491780760eca489cadb062d243e3668cc70d79243603281e89217359c5bc490984ca0c5a10cc2190529241e18b81f509b523d619688f4920b00ec1b748ff83e20cb40008ce1042123f61af83d491f303340d748f786be11ac20d48f5842609e613c831691e319e419e48ed8cf20cfa474c1f50841239e24483d491c715947694219861608620e5c32d039607c410945a78b4e16a426d4771894e3aca28cc1b30a31139e273877087bb0e4c1ee48df80a238ba46ec02d1b0d16b629285ac91ab016470348d189f2074a02bc0571bc122f661c86190c42187c61b467f8a0219fa45bc04117911dd61958ed48e1b0e943864719893212da150ccc5197606b415086528e2b1bec25a46f3860a0be410946e98cb23482373c4b50db32ffc32946c9846e08ec04e8e848d7b0c7c72a46a98b1604fa1e7c3c9079e124a34dc4fb1e3d1a0e02586e88d0313fc10681d08cff00fc555467d805a13c41ad4671834e06a406d454389f636d228cc1b70ec5139e1c5839113c510e6005837c886f387c1be441380c6038a004c4e3071a10e2000c0010012231204dc05b12850026004809b090e1234030805d087d079e27881e68013104c0048061013724e477f4049817a1632011c1471279002600088c500920024509802303b21a8c3e789f90706279a011c9f900b6243c004804913820c1c02f831100b608d402e8045120e284c1c189e7135a252427e8d7d0d461bb420588ed0d4a008c49840498092283a004c0490012104c1d18939141e284c18883070136139c28c81d900be016c11a84368a3306a428c4437942606a421b8519841e))) (q (q (ReplayFast.packedGroup 6 0x1161bf8149008a3514283837b918e0e144f4404586f60524022837f099a28cc6e385230a3a111420588c7003b24cc4d78a19138625bc00e817301f20b7a266c48f08fa0f5c48083d4888b27ec463838914190dee508804502920796463838b13f505260a48dd70066234402281cd9f2a28420a4c1cd008a05247ca805d06fe18d431984850916284427c84db099e13320a4c1cd00be26bc02d89110a0e0dfc02281cd116e14145198d45088a02541a8830900b6017c02e830f12960f7c50c851d03ca0dec0a44507808a27ea222c1fd0626016c02f805d0602039473c8309062608d42d8837f088a12142458a11099b1c1c2234445938624444d785d514310dee167829d058603343b6414986020c3c0a48199032a272c6f58290829301141bf847d091627944ef8dc7069a05220f2c915129a06ac4ba41cd86fe00cc0498301061e073436284cd1bad07361bf803301220dec00a8093008a0c041878507057206640f28eb7147207320f2c03306fe024c022848f062602441bd850703320ae46ee8f9501ca18d43198301061211f4318830f01520f5c06b844503ca338451b81fd042e136c2c685b71422270c4d78f930a3a0dcc50c437b80660dfc187848b002e0dec362c37f0066024402283130602141c45b8d451cf2151c50689fb070e2842283c9e9141a0e044fd444586260c040e681d309fe085a1bdcddd05720462022c37f008a0dec4638fa100660184049844512e20664215881e888b0dfc1bd88c7006601840498a2b0c6a123c18a8301090a11f4187848b0a0a375c22285df0262133420c834d160d13366f584cc86f73e84022839306f628cc28386210c323e447858a1c8a0f121423e8635091e0c5428285df14410dee4f5837b085627d21bdc6210c32272c78589f0808b18d4319804509b60dec7d08391008a0dfc1c688c70c6618d426d8507152e00cc0498a0d1bba0ae40cc89af129624cc36289d08bab16f40288372899b0ae40cc8290808b3e841c6839106fe140c27f84cf09c60a5c673804500d601b403088b31172232446588d3115a143c7cf88cf0a9a08940ee842b11ad07762ea82a5099a29b40ee4fa38446223a7d0ca11145713e471349dd9456277431289d2952f18d43198a96942718cc50946ed93861bb46d38a1913f638044884f0b8c6618c41428f0a9f3f18d418983090a4e380411a85b49f3b16ec1b94e278c6a18cc7134a2b8c56189c5154f9b8c6618c43004f998c4e2872783c5050c6618c47834f918c6218647c889dd08122f0a79bcf371b8d3e5e1e083589e0f10243004a3b86020c243188a2d868a19824e6c633139925c64b88a0c93bf274c1c389ce881b1034300496192c2277c3138a3a92c318844b04971871a27a240fc9f50c42272a3b1c7691e0e1d8a3cdcf2d0f3606d440f4903945a240a4b5c96b070e25c27cac9fb070627a24feca210c422742481c90313a527964f28383070e27aa4f2c9fd071a27927c9c9af00b227ea7c8c6210c3e274a519c6350c66141426d41218242189c5194a2d8c56187c4ef49618c322772481c6211459237e4ae89610dda240a368c51b11be1b4412c4efd86563bf20e1c20503852ab61028aac9b17143c6c54f7b89363dea7c7c0cd0d213e36169833c9b670a146d9475d80ba00c43ae4f8b861a0c1c16143fb87f6216a0e3c02d038d3e262578e969f0f371476f4f85895210526cbc0131b2d3e0e05e8214909315a44244f81828e09fa77ec65b081d3326251845b1991224e77e858d0c6a224a7bfc24f067d3df61738ed89ef70c7c25a86e70dfa1c0c66386791ef326b430e833c9d1709841718e8a9eef0ca45b54cd9863e093c2b38cd9067d3dd619e8f73869e12e209fc32b0cb204fa710c4b9069e38827b8c0d50aad3dbe06a87548aef2ffc25c43b78aee0eda7b6c5870bf20b027b5c4b10cca1aa26d0c0651e09242e6d0890a9253126c4944f69862200042ad82ff042d09ae0d3826a9ecf303c25a4f5f9ebe031a7b2c1b70f153d8e66988169ec30c9431e4f5f802a04da7aecd5b0fc107260e48f249eb7004400580c69867049c6194c5789ee315a7acc4990fa13d5e280836e9e6f102414840eb95b603bc0758a428183004400580c0952f14bc26d490580760daa1e9c3d312092a1e117843c88433cdc56a41fb83f6108210cc21906d11dbe3b78af894ff311453f8a87152d3d5619782c08db31b6425b4f5386060be41474aa587822a92089c113026d3d4623583b0986f30dc6cf4f4f8616098448d4f4d8962132238dc3ed0e353d2e1c88c4a98af00ec1b64c45988a315c1c28c6a950f0e0c5434c4587160e446224f499b8e0f62619c3f11865209622a88248fe711543f94f4783761d42590c52f0ae507960f28b211af13d1622a87ce9e8708141018ac09bfb13ec6fe85949e8313d427c828e8e9313dc1b645198932125c414421980820862264c4c90a321d2279fc4970fa53c6e1978ef5058135c66b88f1b16f13cf625683d49e770e7408240bb8176005a38dc2630e353ce627f8d329867098c6194f3796f203bc5314f35893612644174907865a241a799c1bd0f9930ae24d8497106525a64b48c2a9e633174638838b15153cbe0de881a9e5b06f40db87929e5713f41b3490589fa2412794c30305f20a52793c26305293c9609680429e470c7418f87ec9dd7) (ReplayFast.packedGroup 6 0x8140a489b284b3122c23e8415004e26044af8221112d0776215830f061210b41668521004e0c4c18088c31bb6151448d821309ba270c12c8999130226544d08941133a088428a854d00aa077212cc30f06120b344d7825906e60a94510437392a61d3c4a74259909620fc11089aa803b28944c682590a8e16dc2e485cb003a16e40728aa5138628644d7805906e6081450a401d804e0c4c1808213061208dc463801d109e210c2d289ab138d00761bd8125003909665128259137f122c242843c9357009c4cc8205146126364d58027131a0c4c18083090a8e26fc2e485cb046e280c10989ff0e9f0884102883a84b3121424589cd056e10fc4fd89cd0532147c4d7874f0d4a35044618d7713862a944f4825914292a9601380049513121424581090baa111a206c0270c660c04318830f09ea10346e849e3866e07c41308689128e06a47b48d9d002e278c70a4041808222dc66e8bd29177080c45d4a37946e1fa205dc0b701752a065408b4714be058458b4a819ade29340af8a568f432a043d282d90f412a0616d82dd10b1177e2ef87c894e713fc78f46718ce2076251ccc73157e0f04625482b9e5e20aa51bc1bd0fc128ce0db878c94570bcc19e4a279cba32f46ae4a09863638824fac2e319ed27c6126833e93272eb44c98b9c85af0c6c16b4877998a32ec28b88770ca50b5e16b833c93d7207c6684841819621024efc33313bd279e19a8d0293c3112c6694841908227824f2c81f1c7d277e1708d7893b717b47b049d597fe3b224c9c3df15a919ce339863e9313115c25a49758412080c60449738452047a4afc027132626241fb899c92ab009c00282051385235e18988d6929b02f41eb440d881a0a321a3c327068d24ce271802d1a19245e7888654922b00044af85bf12e5237e5ca8aa51755235e013821291a7009c18983010425233e0bc8b1091970e2c53e48c9869e0cf245cc08b020922ce25986eb8dd61bf2456c6fb09711076254841c90ff197c1a5487d8cb21aaa1a3c2e1068d21ee5c28a5f07162e2a43cc08b034921de0a0860b0885207e5ff84b28edf12bc21e476d99f21af2390c4af087d1c4e19a8d7e86bb0efc1ae41c389d6070a12cc20504b11c3e10286d08e0b080c56446f1988a0e241c9838f188d1b6e1c0838715011b161c68a888cdb0e444f345c18e4217022f4c32706950abe0178916823f0abc08f4591899e13542c845df823a1f4a073c05f03b501d607380748adb34b419b8f048abf1dbc5708a7301da2dea296c5fd1d1514a61928567093618fa286c4fb0c822baa277c2071f3913b627782030d6634d2270cba7099b187c5d84467882e3a9420c43fd8946130218ac54f1b5216320f5c02d06b501162538efc804f011450680271466375c18a89d1050a2874312861b03d50c56311862b03d7288428f8a10808b01140f58a10808b01140138dd706020c3c1d081251e6d07ae02289d11f323c1c0134045804e28cc6eb8285008a14b46c08027146601142918a10808b009c519804506260c244e189af03d6284428e83a1143208dc0a441eb83d6009c5108dd7050a186450e41eb804e375c14280271466149428f852b008a270c4fd8a1d135e284450c84e103d5096e513862b13a904860cc809280f301744aa40778096362a013c02713f628ac5088077004e27ec5158a110c6a123c18a848508fa140c2ef8f0b13f901de50e80578c321894510842b1419013631a8313061216ac2d88529046900f607d89da804f27a401e84f900ee13a4013802b0236133402281211f360fcc504835b1e161b5436d89d11aea19b402688c700660e9c6ee87071296015c510404d809a01e2090c11b0c6a18cc23e86310916107450e870507fa15b4443856509b614ec442403d80ee009c08d84cd008a11f4318848b007a140c20e8a110a1a28741fe888710fe1594378403d9422143403b8027008a18cc31889c30b7e00f203bc027099a011431a86330c62285427f858d0b6e1b14508850d007b1bc41f983fd0c022872013c9331bd2122c23e825b082a0fcc01e84cd008a28742768027142213e46c988d110f6285423383c111de270c09088c7009a008472286db0cda01dc07280ef186e2442233c6350c6618c443c846709b6289429d865e804f24cc6f4848b08fa096c20a84cd13860fcc3b68a150a1a37a450e84ed007a01142df85390e221c3c3898d170b661ad47228027118e23bc0ca8121103e0a0c07280fb1c3224440fe80d504a9096e4998de9099a0dc40228631143a096c2af88ef10ee0eb42f448779bd22874318887b10ee285243dc4f90c6a18c4362858c8abf37a450e84ed099a01144808a151386157c27c8d930e0a18d43198a25147614ec26d47058c6217a643d85ed10f9157e1b8863114220eb428685bf10f621f443c85390bd2157c382425b9266096c4e14877878215b644085ed10fd096e12d8283032604e212dc4cd1bd228744e881210c522832090c76d1bd200f40228195024228441d387ce8243274450a8301061218c428681210b7e1c3c38985b30d6a207c072834512de0cec43b886f0ada096a40fc08d00b6017c02e891111be06ac4a54027804e3e5a3b6cde9143a18d431884ff0b1a11144e886c50c4e2842362c5cb144901e60bc80788bab18cc2968f188a0f18c432f4445807a36420a4c221109d)) (q (ReplayFast.packedGroup 6 0x64417744e98d96123e6628cbb0831121675686bc86271184263430f861e2a9c161c2c306262a82226c49b135910660d78d390ca9103622581e4844b126c25a4223844a088c5f143d7889a07921dbc49b1ec10dee2018e5e830305d4524417f82fe05dc0c08183149905fe0bf8a7902ea29420bfc17f02e62ca21aec35d06f6059c0b98b1086f70d74528815f14b50d760bb818102d6292218ac4a51d1d0c4e1028aa2861f0b0c5b6820316f90b0e104820716d10a9617c82c2853717f464f40eb95b603ac52280f515390a3e1478c350c3630fa147c61d0c46327211dc23b1e3e08d2146c6db14f509d6013831311ae08442e386c884e709844f18633004e235c34d828e8187004400580c284bf2e3c5c4861f1715096e0fc83b684b313d468e425583e234a411a8cf314e60842106c20b041a0c5a0f5c0890106005a0a5c09d006e332a03ac5fd147e361a023c54f0a4e136a00dc047003601d2086c10d0536097c346814a83cb125c25a4123895e048a0eec4a5098905460a681510175073601d83d306de06fe28082c0811f154405083bc80af0df426a83bc80131c946f74007944a001c047800900ae1f3c0df842b13f906fe187830103ca14cc0e68deb0c660c241a28db71b620b0c4b08617099e17946be40b1893619ca02bc08f1be6015c0f280571be6023c0038027144a002451d85b706020c241a28db110da118c3d382dd130a273c4b288bf037e16ba02bca25000e002404787cf1be60c2418083451b6214cc0e6803500be118c049401d806a0da2004c009011e001c00e8633090a122c3268902803b37cc004c08f00ae00740478007004e015c3188a2506020c24187890313ba02c40048a2c829333e432940b18dee0a3457440098b6e00243158a0c8013240c01389d3130a26f445f89a71396139403b850f009600240ee821d13b216b412d4057811e001c013830106120c3c3e781eb0eba0a3402b896b12b625744b2891f087609c4162885712f1015e003808f03d61d741848301068a052402b89d1067618ac4e24057804e0c3c180828d061211f4318848b10be216416280b100ad05261808027061e001c1468309068a09540a4885884ab0b4c4e841eb86120c041a2830f058625bc0f589d1135e0a744a541eb890a11f442f81bd0982219a0a4c14900ad079e71a843e83b712142458a13087d0526319847d0c62122c30185970a02105a058c59715d2105a047ca11000e289401386330c62023c6e88a3b0b9602c400289d104e62872058c02706260c0410981e71079023e01386350c660c04187828f1e82103471384db0a3e26fa02bc02700ae26144ce82751245015e49d827304ee24aa012c4f30049013602f82b8804b172c2c7401f94661fa200ec8c707262832003c9c3003a289431a8633090a0c2423e86310916013402b801f006a023c27e86a31d5e1b842c783bf0b8e001c02f80e70126066426084190c0633d46d8400791de009c50c8005142226bc6f2869d0d0e1a642d98203004a369c00380b0811f0074026801f00ae0c4c184814900be016c4d78235011e244410f81e7019a1dda047c06100be26bc242805d091610fc03f831300be0c2402d823500ba00d402b80270c6a0c041878e1f011e16d4267852506da0b34205829505d9052602681db003d023e18983090b9a08dc50881eb029203ec04741db806a123c23e830f09162f740ed8093012204640cc825501760f6a12ac47d091619aa0f5c5cd0292079c50c8fa3122105262df8a14811f052444782211431007e0268057003a007c0478a1103ca210a047c02703ce1a8c002820311dd007e512801d009a023c00f81e792aa285200fc371004e284400288c7003e079c6a94149804e07ac0a4899483d7081410188f283cf1a642d981e7135e2a5c28084e883cf012c376408f80ae009c31a86330c6213f4351858f0b2a16dc2e38b211422001446388ef143226bc07a82211175015e01383130602084435188d6809b00745088259144a009c31a8631000a27a401684f1009a286428485bd011e015c35b89330e220efc68b8d410b2a07ac0e284fb07e6229c50e4057804e00140268a19011e27a47ca89710722231c030819900ae37941bd4057804e0014278802d0c6a18cc318869f1a86015c50e84fb0c0216541f9835c811f16f4013800513d200b4189830103fa08446a9869d1a821ad438886b71f2a25c41c888c7005e01840cc82a5011e26bc072822104a901364f48027000a18d431885c7009a231c1c881e703fa164c7678ce3077e087450e88dd0daa16cc34183d683cf0e442e38027000a00b431a863103ce354c1df8699062a16342d9821d09f61a0c274ca1d07af1864274404d809a009c189848f060211f431883d711d50136285804d005e0c3c24580fb013a3c84047450b80b60132152c02f061e122c073805f0e022f7408c8eb684b327a450a82a504b2142c28784e9944217544d742a5803a284212cc47d091e0f5401383130602084c12c8f9512e20e44463806103320a941e0837b91de0dce0178092854b25544224259804e00140eec5bf09d200b41028bda8293081c472401d803a37cc544401d944a18d41898309003a05242908e010b9235b20a4c52103ba230c6ed89c31cb6158c1898309046e009c180821313d228640a48a0d071e231a0a4c84304b2) (ReplayFast.packedGroup 6 0x3da2543ca270ea929ee45e8c96943300d41b7408d943228740464a79952a2d9c0b08b3c86c30d841d649638c2618544b14a219442110a539ca310a81297e30c8c92926b0ccc31f40db83be036c33883168c8f191c2bc8e329157000445582698ab624d206dc26903c2036a51fcd2b034928f613c821092c70ab44b14a3b88ae36ea519c4f31bbd28c61bb851f088528b623c8477087d0fbe1f783ce89a7134c6804a258b7a2eb2510c3ef0c2d1bde37086f70581287601a8031082d286602e80611d2d28566f98e3505911bb60ab86ec81df2b645c080ef14d5284e6ff821689170c5c2458f090881284601a8f56941b07c41948e9d1a1d280e6e48a4b14be05f45324991899e26424ffc48d091527f66d689fd18fa16f464349fd8b7616fc63f46a1834e1a824fdce31042909b619a83291b561c4c1368cfd19f6337c6ca426d866a07c45e48dab002609b24f4c479136639b421e49e3842e13fc108448b8916178c18b496392c6136a4eec393071a29f24eccf850516349a4e9c44b10390a6e255829a93a3033456a49cf875200d41d845599dea15624e6c9cd0ea1269e295851f076108661b38501043117fe2ff89a680d70fa421e806b1be127367a385b91f1d272e2258832938f12b478d482788aa112c41349c59b6a0b023aecee31a261d724e1c49b104526fe24b881c937b00d437048a5834e28f243dc87b006a215a12bc2570ec1227e6f98bea91371ed41758b868aab15543dbc0a507791ed63da87b711351ed63db87b482b305640ab80168f6b0b7416c87b491371ee416d889a913b229444f85ed1139217e16a885e91e31bec4788702936711e467649af84c20b32465c3ef088d19b6774866d1196310a4d5c0570925269e1b18f84934737cc7008d028ab30fbc2ac49a1802a0fc4719499d82aa27d24c2c1531309266e2c18cf284cf099c2a6499986e2110a4cac84b0eb1263675f88d2930b053c00b49838be2260671f861105a239224bcc0d5127525d64ea8e5c92e3019c00b496b887e38d422042a98c220aa471f4939823e18fc2d382368277004c005813a8a1309840f085088fd30bc44c14723819a23e42cd87228e3f24e447e87e901821c7a4b2c267059925863328bb284db33f4136495f81862ff24aec46d1d790f161a983c492b733e473a49558c86199a021c361008518fe3198c788c7b18fc31e495389363e3a43fc33510fd1c5622b8714929f37dc37d494b88ae126c37549419976268a06dcebf01b524ee2d28e6092673ab472a492b876a357406a85a51cd5248e16e85ae923f126c48f444d8e0619e474242f584920bd2112c6cb0df61cc419e82250c52113248fcd251ab50a8e6628cbb05460bda488c31f120738fc6588f8c91e71bec38c48ef8a020d9a476c285196923ae1708d6884cb0fbc13248e78c3618f2375c6eb096915de2bb8cce91cb047447244c3894e196c26148e58be20ffa3a7c4af0e9d2376695801706ca105a46bc03b198523263658e84917f11843808acb098d18fe2f3863f0ab6239a45dc65d1c75229e65784da8aaf166c2ab489785ba2ac2436ccc50d2e1b2c3a2833d0c46194a433c4a50e01216606581048e3f0ee46954471863e3de2200c3271b310ffe1ff84710801036e0f882fb04ce084c06d8cf28b87170c38f86548f6f0b4c16a82d10f6d215e5c18b8b07062e12427c4a7058116ce7a185b28cfb01641c08de11c3619f2425c49b1cae38fa421c31f1ef6126c19e86230c52394432948418b4a304a41fc1b71f01083610681d080ab015472347e991fa122468c47a789361154459459f88d20ff217ac59f01aa0bd4326422783de089a3aec49b096d1d3e1f4845b08811c9668a8a868e2312b4160470188c2372a377c6410a851bb61338ee08d67066438441c38386081435946db806a01841cc80908dab069c75b8f688d7b375c1ec427382060cdc69481f1046a02f4139859904aa1f643e887c90942395c32a46b78f1606d43e64255866e07c411a81df0c620cc412a8eb70d6b069c7034255866218c419b81f11ed231e412a4273865a09ca19cc3391eb11abe594816114f10ce624b83390fa50d3e25c834f1efd16ce4ba8aae86730ce42d9420d804e083214dc45f053501d625580748d530e2436d469b804e2f5234cc04b1b4d01e601880788247116c091469186521cd2026c3a7009914b6197852c8d1b12b47b641c789e2071a341c4f515d5023e1e6808e8ce713e46fd42ab866e0aaa10ccf2b043119ae1818f4e8c9b06f4348461d837a3bb22eac3211da109e601382788b6706f41f685b30d9633142ea45b38c3a16cc04c85fd0bf118762c08d870bf33a143e445d587d217540de83ed092a06bc30e85f91eda0d8c197841508be0bc43d08b868c3b0fb4258864d0e8a1a3c30e86648c9b032c32a859901aa333c3e387d70472160477c8d650b9917561f686a90f8a1aac3e48321037a175416c833d0d9e1a3c1f6861d9df23d1425c45d587da1aa40de87d70b663aec36545b989321f442dc8f3f07da3be47a28ef08b7306ec07087d68b671f143eb8f7f0f990fb624d87d887c70fb420b42f588e60f8c35786ef05ea23b22d7c8c909690536133814d157116b6198858b1ced158e05e899a8a9b18c476044e989d20cf2285c8410a15143e23684c68a172b4456b822115a5142619b82cc8323))))) (q (q (q (ReplayFast.packedGroup 6 0x174a55fc1031d02041a55cca2b10711e7622b844b0f3a0a6c41849db892e20c2122c2450f8d253e6708cd4914f12c47be47c188ca21e22ffc26102aa253a2fbc4a906be0fa466d8eef0bfe17dc2b988a68f5f1f043df89db0f5d1a163478685197212ca558c5ed0fa518be16a862e951302f42c28f490ac529ce25685fd1b0e0fa41e78d22925b12b42c5892c949700bc5824a3f865e17f46d786aa9457126c11246bd817a161435e8562940f117c51f48dd895223724fbc08503262b324eec9c515151cf61d68f510e791c5e17d8716938b277436c49a996362c340b78a4a933b2a3479883871509263601f836a9313003448c4987810e020400b48898b5a0c14198834490e7149426d42558c62095434480d90da909264398249111125f62678cfb1235199e255866692f7022c083495f8cb23b124a7cce10335193e327837c8af7035c2bd42a585f60a924a2c8a501750f6e05d83da8cf70cd47154427884e2292179c2f30cf525062fe8cda927307e4682492d865e281a2c3c60b13390f6e1ec83db06ca0ee400b44118b0e271a166c4110599245e0458944821b32ec17b86530c1a04321abc94106ad23fe539854691cf3bcc641485380fe005a093c127025a005a124c24910a523962cd8916909b213408344c5894e196c262487d864a1e32250c4a1122d21367ad809d01c5210e75b8bd9020d127675d8730878b12741da83c48b3b16741da8f70855709a40f88335065224e449a895f1b1a0aac2d4898c8e8f3adc10a42d38c220b4c65f865301961d043a382390d8219e40ea8a2b054d1ef629182388f77098414a47b18cb639923c7cbb119d62edc30f8bba8e2b2de45d485bf1755199e19886668b130cc42c484f505811b666268c71071e2a32366c37d052e213235ac2f106aa0bba333cd871389099e0f8833704cd0a3653f86f10519193e2938df30471192e1d985210755190e25585fd1259183e01b8f5e8baf0b845a745959eba208a2b8c4d5123515ae0fb835488e3192c3274225863e3dec42182250d9a32ec66388e70ca507060e0833e81a7034c3e843c395121f2a19ec555067a0ef21ddc4b11d51034e7b280d307761c6437d8cbb199e1e721ddc9cd0f1e034c1e183bb093212c425b86d90df6051430887908777034c2b583c301a612643c784b70db21bec37e8703198e19e41dd897f0f7a11c43d843bb896e1c0c33c86fd198e1b641dd84710c221eea1e1c78f01a61ba41e1856b923e1e7a1e1c78d066a07c455c4357997633140d684190282261a1aac3371b31034e06989cc867b07e411b42a181ae036400b40db804e036a0a2c56b1bed034e1e180d3054205147968abf0df61c0c1aa8cc50cf2357c4068f7f0fbd05163c782a101a63cb40a287030cf2253c16787cd067a0c743e242a181a60f0c1ab84b11e5a19940a282ef05422e421abc78f01a63cb425889a9078619944bd83568787034c79683c30ae22e1c38c82a18df60a8416e880c8ae30f0c06982ee87871e3c06983c31e5a12644a7898887870f0c0698f2d08ae1e3c24c84b1096a1bec2b5c2f11976331419b8eb1035a194c20c81f90282182c11481e11dea09942b88f1b1b0e11e423b89b308de3cec223455d8c620cdc0f883311336095405c80b501b21ad400b4559929e12d21e1c78f01a63cb41e1833708ae12c43318499096a1bec6628cbb1d6210642ac81f90456173c2e8853d0b2915662588499096a1bec65d8cc50cc6106432a81af07cf37cc1ef8ba4878712c4331897b12fa0d5e34482f10f422e421aac6fb198a357c40a40d381a606dc24c88c10fad08ee4a389f70ab6162400088ff12123adc06c823a828b06dc55f40d3836e2ac424c89890f1e0cd425886fb198a32ec7588d5f035a1064329830b05fa07e40a0822b0c16034c40b86590e6a0bb443e8d15088611bc2e885cf0a7615642b840d38f1e0cd437d8eb11976331420c81f903ee0bf438a8df705c207840ef86fb198a06b40a181451976194c32a81af0dfa19a424c87d90cb23c5409c86ed002e00641aa851109321f74402860d01a616841ab8643078615ac33343558a2215741da80d30b4211d42eb86430c1e199c1f3835511c91c5619a81f11d62126438a4abf8932262255cceb111e52ac63c78ab1036e115c24c8cd3096a1bf46638d5b1dc61f7c65b87dc956306dc19a81f10b46115c55886fb0dfa19a46638ee312fe2ae418480ab078e156c4b688f49573236c3fe4ab1893212d2552c57b13c7040c082802f018d24e60f88d491ed2278c01389388f1f2a943c78796954b06dc552466f999e19bc1e3478f92f21e3c5524aaf88aa12ca328c81f0ca12a9e2b48e36954b2a9437bca270fe9088e37b822315be088456e4aa595421f1a501c0c512151bde6058bf1043e2bf227fc03f0ded0bd60dd8f8e848b06f417a420d89fe08320bfc17f1405089e122822691cb114c472440186661002085c31d02150b5e0e082d6947b06e447c499b8662266a01ec05b007922ae07288aa8613168c0f883351ed20ca451e4275861209d247ac8d311e900261c7800892ab02e4083492388ae248a1abc35706aa25523dec7bd0f82247c3d74aa396022fd410f8c0c867f115c16e8f748483090419f4aa18932210254bc5a5103e1952544c45713c90eee30887b883f70eec0fd40db83e2036a134c00104d2) (q (ReplayFast.packedGroup 6 0x68403a804f03ca0cfc11287ec83cb1aac6c3852d0b8e0b4c3ef413180ea013c56d8075009e3b5c098845f0536270c37884b51032348438c881a835b3dfc3eb41a180ea013c14d81ad0f8a068424d8cd90fad06860d086cf0d1e0fb425b41ad80ea013c76b829b13860fa422f81310fc2208c0d687390d1e01d476b89c3096d06b67b08d5b0a52179c36188a283433dfc41c40e7997638fc073410d8ab600041e7404f809e0d5402787e7092e01d437385870f39013e17b81ad063a0d94197863100ea013c224844b10da240c28b881102820b8c0a281a0809f1f4c17b81ad063a0d94137807502ba125c0f284df0c3a16bc13f86fb0dfa032c167804f0cd217d44788df7101e04340ff8201078d06b61b28075035a26fc1dd41a184f606820d6c32f05ce06b217bc3c305ed042e0858830878701d412788311efe1b2c65d8e3f0ca6161c40842f787860bdc40e43c3892e01d476b83bb80ea274c3738cd304fe182c406814113e9093e24b844b063a137c12787d686cb0d94615807507763b5c11287e087771fb41b2c36518561f6425a86fd198e2ac47b04365985601d44e58ed7044a274a1b0cdf310ed0d5622587e684f70984171827a867f126c3f642f79dae01d213dc14519c1098e2f6881084b717b440e423f849a1f1211dc403079d08a668a81e90a460ec20f1cd690cc506b632c8734828b09845008127035215aa099cd510a8902de465860080eb01d405b8027114e1e9411287ac80eb01d411389cd03e216b406940b780ea089c4e6832d03e202dc73c80d2816f01d44e68227077635a419a832d03e218c411d402781a601d4196822703e22b4c4e684b1044e01d406980b70cbe3a6419681f1017a3da4108802706aa1ad45c882dd08ae270c41f880c816f07c449680990b1623b46b440b19ece1b9c7768e2f04fd01d60698075016202dc22a8133089217dc3ca4133947602de2588075016e04cc05881e30cc6229c5dc8227028a117425a86fb198a3d9c37381ad035e1664305814101960f9c11f41e3896201d405b81330162078c45382e10ab2089a0f1c4b10266229c0a2ccd30f2104ce09f8a3e816f02c405b8145044e12d437e8cc702661ebc0a284b50df63c8c2d788f1059e37dc3c841458936125c3e14133816e02c445384b50df632ec66281ad0ca6050430589df13ca1e4205bc075044e04fc05880b70bea032c19c861c816f12c43df89bf03ca334c77886fb0f7205143a540b188ae04cc05b8f7b11b6089c40683370fc209bc05882268267236c09980b700ea089c25881e3045228fc791833e8453125c3f3831d067d078e46d8eed1ece248c06585991e460c7412d85810fbe08e40f089c682870cdc0ef89ae826702dc2588133147e208a099c0b700ea089c41189bf0b0209fc7b386e702821664305825b101a14244e3410183c226ba073c2f50ef102c624d84b50df632ec329860d0dfa331c41f83251ec202c42f5856101cd02de22b8cb704de089c19a80b7093612d437d8cbb0ca6195437e8cc7107e18343ef85a1064a0edc2f580e79976331475881ad0caa194c0f681430a2211c417b40b7996e01d409f88db102d01d606980751765010e054898702020364021801680eb12c411484b10cca089c6b481e300ea16e478e40a983ee035c1dc80b7015101d611384b10a0e078c1e1892b0cbe0cd46b48d871282156c00082630e3601d4099827b03ee005c06c810501ce12e424786fa80eb25042fe84a900ea348c1b288b719ca041c502809284c7361c2ad8001128237645ee82631a5e036408242638bfa0fa453984290d85078e51d81e2845332dc33241e38962141c332865f044e32dc25881e308de21920f1c411044e078c39988cd0472032c79f8eec83c70f0c1138cb7066a0c9c362857b03c60c2c131866b1c82261c1bb80d906c224820f1c22707861044362825b095a078c26d8ef504ca182c7148105136208e20f1c6c506ee078c04380811dfe0c5c11482390a62032c4d241e386ee041408383b1075a078c06c80bb0796109c29842298452264a0f1c1e3020a0d841148eff062d1b162cc86c5181e0792432c6c503ca1bc61ab86fa8823133c26884108d8b219446d87a88d5332bc2d545b999b60a1c69043c38962258465b87510b720f0a146ca7f051a1bc435486c492bf11e4755494f807a3612495ca3f0cc517ee510843e87870f0c3c545f5865e160450f85fb0bea169c12d82390b9a148c77a48cf83e20cb478b48a789361e7a444c8cf14b501be215806e844f1f1c4bc82268f3b1f7c4f087e68d5b24ac3e3422795ba1f1c58282e715ae06ec11386ad0ebe257c79a8dd3101e38fc3a286970d1e2abc73987cf0282245a356c13f05ce0c9c4e68cf50f820c0c1828e79129e209c6158a96844f0b9c2588227105a33443a2868f1db20a6c7648828844f229c4e682e70536089c44489750fcd089e14d8e5d0e861ab411388310f3a125c54b42279866089c0658b10963720a44f0880e96230414081807f01752c167b28ad693b32764574caaf0f9d27661f4835f08ba18f44ec856310f9253e22f8131129d214e04288528f8311943e0808b12f60414570c14b03452a860de8aa09033115440c4add9e662b5a56dc13108be267a56bca270f8d2b4e73c89cc951302f44bd8a8895a3041c566c10300b6024a564c5b50a3a) (ReplayFast.packedGroup 6 0xd744d4424f866e3b9a0ffcf650fa907be0de88f0839f11244e241bb8d7a073a0a4c0b9119d04c60d38266804f0574013410b8c62191a073c2b112c5033e23b89e88167069c4d040af860209d2001c0b3000602ba027c4b11056013c7b5801e809f06f4411401f809e033c00f827b01ce1fb41f384b70dfa331c6848426803f042c0678149009e007c098808b08d622e40838f5b06ca02741728d2b033a05040dd883c8263039c3e7804f003e1f743d387ec81cf07fc085832b009e033c13d813103de1964127877b144e1c643bb86fb01ce0b9439a424f84f63e3a0f7c27b1f1e1032098c1ff02160cac0a4804f019e09ec127846b0262042c02780cf04f62304513888f03de12da13dc4990fc9093e08581ff009e093c42088c1111a1ba444a424f83fe052422a845f174d07fe085804f019e1f941da801f0fba0cac4bc87db0dd22dac3f587df0aae06ac10041ef8df62dac1ab40cf809e007c3ee81ef0fda1d740a4804f03de1fb400f87dd07ce033c3d387e283df013c08581ff0ea607bc09f834e83ff07bc027810b029204fc3f580cf0fc611542bb41ef809e042c0a4813f0fd60cac1f380cf0fc61154027810b003e1f74667859b0e8a1a140d58b6b037708043ef41318dd208a2067c8b912f60274127404f83de033c0278f4706aa247c3af404f829204c41db80cf064a11ac24d863d0e721a3c3988cbb03de042c13d857d0c6e007c25b81bb0786013c32982e50666182c66d81550bba0b1a067c1ef0216007c0ff82f510160f8406742f5876e042c0f7801f079e0d2437482f50ded0d2632c832b0eae2a1c19083351c560d243ac43cf83761ba43af89790ea907fe0f783b70216007c09f83e1027e202c067c3210ece033c47c83351c56331440b86fb03fd07be1db8149026211ac085808b1172041c065809d049e08a406386e9025e00ec79a841b033a1f642f381411ec207bc398424f88d6093a1dbc3b70fae127429443b78fb20edc2148765079e033447c8cbf198a184437d881503ff05540ff4429876e3d1c0708750876f042c0a48131076e1f5c098808b0fa215a407fcf030cde032c07f43b7865610a20d6c5b3000904c63e78455026206b43ec849b116504c608581310292007c195865909562dac20785e70f9211541db41318262007c3e483210fae0fb43ec856711c904c60858149003e0cac2558ec70a8e117c3eb8f450f9e14dc2cd8ccf02622f7c3a182050b810a3e1478c8a8853022c235868d06be192c2a083b2829305243e24427803e1f72208ccf919a11036460877c87cf06ec3a943e183761d9a1e7c1bb0ec9081e1e7893f040e2ab21e7cbe10e0a30421e3ce19178e06921e1c1bb0ead05260a487d286cb022c57088788453022c42688b88293112c0a441e380ca08a20a4c1e302160d94172815506662dac17d82c70c160f0c3ec81491dc50f0e0f1810b06ca0ccc0aa82e516d60c6417d82c70c16007c40583bb900a052472a436583c60eec1b2884b0f950eee0f1801f10160c9440289330ff90d964198983102d07be66281b083c7042c00f832b03c61ba45b587c906420d940f786c70f950d963f789830fed078e3eb81e30fa6042c195849706ca17c41dbc9810f95078e085801f10122014195849703c60d943fe41e38c22078a1b2c2e5188227ac3e343618e7a17321aac1bb12a507fe06688f9096e3bc465f869508e61124305867703fd042e3e6810b1e66032c0d78cc50d96007c2fc42f589320bd2085c10b06aa1da44e8875a86ab042c3b4801f06aa1d4c3ee831b11f221b4778435582161da41aa810b0ea10d564f886cb198a28f21a7c0e10fd50cfe51387f08217042c3e6432f88aa2a5a112cf35044a20ba18ec44d096d0b6622a8800821706f456b88b90216007c799832f0fc6200418e82d8865f115450481ac85b3117c74282d90d960d8427442f789322302154c1a90551093e045835f1a420eac1bc8d2a8217042c3e64241903e0b4a085c241037a042c12781ad05ee20a4226871885ef06b4226840c849f06b412784971856232466282f7198a145c0a08cbb0b02195432984190b32182c43b84830b9a37cc1cb8f3c849f093c25b42f79aba1fda127c44d035b007c3e4410b837a06b41aa81bd049e042a0d6c1ad092e276c1a787e6835b12d438186790359090679982410f9a11245044241803e3ccc3ff844909721c0c33c86fb003e20143ee8497063a09042d788f10f8e0b3c6fb87fc835b06b43e242d3999e2082154c4a909260ee446e427b88d61c7a100c2d104ba0aa20ffc99907c1033e3b380cf0ff5078e2cd8650809f26543b3401f809e3d9400f81e31e6a0a6c28c41e3844e013c00f8ed7096206f44df8a3f138506863948f60803f007c11384b1009e28dc0de81a110460c943cd81b70e7e1d14663868f0b2a39541db8f2f103a179c47b8ae8836f38fc32985871019007e19381a1009e06dc25881e3044e1e7c7a6801f1c8632dc43e865f0f2224cc71f87990e7e1d14663868f1ab627643cb41e3834212c411382e703c6025a0d0c1a1009e12c43cd829b0342013c0de89d3037a12c43cd8add03ca0cbc31882e3028a17fa0f2c9e5101906860278f6505ce35a411341318b36170a027c227009e04c40d08a2b00ea14b43ec41a1826206840f28a2b063a240c40b41e580ea0a6c02741a18262))) (q (ReplayFast.packedGroup 6 0x156c19c8311034e0bfc19a80c104d23da410980bf007a36cc33886c900c60194033807711d60a0c000855b026a0b5c1a485d30cba008a1a4c34911621e2a1a4c9150fad0b5e243848d0a3a35dc21f41358002156c248847f07a901de7b480bf0002156c18882ff0426069c246821d1c06375c0e98135083a137403b824b8bbe1e2a03bc001124a249c49b88af0b7e139c03b40c19a16030447d402389920b5c011824a8673009c231848708fe13020ebc1d90ce20c4417f80010ab6084c0eb432f8e02009a190ca9102ce2d8a18ec4f709fa174a18dcbc31bb50bde0c689f685eb02f41ec8dc71f050b661d28d7a82030cdc30a8100803f007c44c4249803e092216bc01f0f550b4e00f888285a3007c3b942b185e21e842ef86b7162d0aa623681a2854f2cb459b8383165d0a8e0da8820853704e4376427f813a03ec725426d836a208a12ec00d0016052407140c98e8a1a5c3a1867701aa169473980c907c90956279827c84a318cc31a84da815b1f1405687d08497007c4094245803e20da0e7c01f106902c605881ce8483039406f890a844f12944a641f9803e201a0f9c35f11fa190420a41ef913a06e43c241ed94d62eec5db83dd16ed073e53a8ae301da03ba0e0c1c114f622f461d8623194907062f386bb117a32643148c3c823f27740e78f4b0db1034e06988870bde216a069c5ed0be22172058c0f901e2291a055c95b0ca501d6301857f1b69009e3ea801f939a009c00f8f64804f009c0f98074804f009c3e440438ab6010a013c02708ae089a013c027139a02ac05888db1296205a058c01f15ae1e44453879f096a3d9c77683230df607bc2cc80cb05461e4c0f68e408157273405580270162034c09f88db0aee2052069c9cd003e009c44d40b181562b5c069801f0f221e341908a090cf61e4a021c0bd1a1d009e4e6801f004e010c4a587d88087229c375879e804f009c4e680ab00860cac3468ad7115a18c419b8cc519763ac4329841906160c440fc860b03c2244c2f983ea8087089c12087cc804f009c56b89cd01560cac00f8139095a034c7638f3f0dda02ac00f8ad709621b9c13f80b10c1605040ef80bb008611bc4c54027939a007c09c82270c620b6c0e08ad7103a26fc08a80270162247458b82fb0616047a120cf7305ad089e0f9878a804f2b5c19b802702ba0f5c3f486fa81b707c419b863f0b4e07c419b863f1a06078406d8ebf0425070618d81c0844b34fc2e641f3803e27320dec0cd037907961768096837b03543c141b78496094441d4115823a207207fc58b1965034e05e858b066233ca055c01f01a5013e05e897a803f013c00f80ab0116041c05e87d0809f06dc07f801f009e02ac3e688b901b21b54045810701720a840f880bd06523ddc7218335037a171c46983170d420454232819c837b0cd40f889e71236345429d8360836f02ac45c80cb12761f1a07fc0ab1172032c24c864c81571f3c00f804f01fe07cc0558825036e206c7bb86e9101e3cd44f241b783e206f4112855d044e0aa2055c01f009e03fc0f980ab0482209c24c804f003e06dc374855d03c9090600f81f1009e089c0dbc499003e11544f281b71eee3b5c40b87a70ff906de24c8aaf0df632ec12081b70ffd02ae0f98499003e07c402782451336157411380ab104e12cc37e8669078a2794408424588aa126425986fb003e06f44bf8f7b1ec509063d387d8844f160c33341f383e61fd44128a970b4a035473441f38f9e007c24c81f3044e126419742278fe21fcc7bb89e50fdd07ce55087c681ff161454480bd01fe30bc081810707723a4a0ddc4cf09a22b9a07ec9b501f903fe2c28563037602f466e404f803e013c7bb81f3102a03fc41c84b10cbe025c42582e7101107ce0f980ff003e013c7bb822704821fbc40b84111dc50906113884b01fe1f62113c0ff009e12c432f809704030b9c3e441f38962007c027832910fe03fe00f804f1eee07cc07f88150c2238fc5d887410e8a1b0434b81af048a032c12e82d1054e075438987f91c22142a07fc0ff03e62b5a07fc1f3003e013c7bb81f10b460cd407f85ad059e3ac44dd86fb03aa1c6440786111c7e097439541f38fae089c00f804f04823ddc0f9859d04021fba0f9c01f009e07cc3e8422784821f1c00f804f03e61674113880283e702f404c858b1f0607cc1428bd08483013c07f801f03e216b47bb825504821f4212ac1f1066a3a6476b8f770956199c2ad86410002153413685e301ae03646958e628483080440889d5199d080610081ab1e0503fe00f81f10b5a3b5c7bb87fd100612644f282d90896022c40286670ab603fa0f9c0bd0132162c7c185ad17a207cc1a68cff123203f2027c2411042013c12a833f003e07c42d682f7103509564e188c08483013c120833906390906120804f15720916404801f048a20b43568499003e095440a829b0892334a14dc35711e5091619680bd0b1633cc11342418482013c1f688c08483013c120804f05ed090600f82411006091400f825505360aa628c8b1a84830cc405e858b19e60912064c3710f65013e0de804f1e5e208424c801f05a6090439f83b51e061674334847501961fc40f881030156032433783f50ab6159440e8667104509ee15488dc809f0efc027849b037a090400f80bd12f620620a2c2e3028909d625483da84cf) (q (ReplayFast.packedGroup 6 0x38a0cdc19b0f161ed4540411989120ef408c828b1b9d07360a0810703620cc405e81cc861f02e46a4898885f7005408542f7804e196c263411f823e0ecc3e742dd8f9e151c08f416382c605c40b68a5085a70e9c2a342d185ba21d2163c78b0a8e1adc5d48bab058e2c642f2811c858f16fc5bc42c5885a0a6a15dc4fd1af90896068822483bf19740ef42b587de15ca020c04104290ace1dc87a283f30ec40fc42ad863a0db214dc3ad0cda1f3a146c28d0f9d09f61a987ce84eb02944b8426b88b21f3a127c3e9112509161278ca7048a32b2127c24f0c321894651424f9952186c64d42458c3e32820f4c2670f15045e5b08b5907062d6a034c2b300d2045c0f4422d878610f208bc1170212359c29781f9879e1f3a08bc2b3022e1c940fbc4af004d045e1598069031a045c0ad41e1820a1d8c21082d0835b0ca4701898f09e609120a4c3270bad03f632e850e81cf039c40440859a7e10fa03fc463033901ee42b887b1985013e083804900fe013c0218335010a07e403d408580fe0cd418582fd03ee0d1442983f105ed01ee23184af010a03f406b83c3130a10fa024c5e503fe012409c878b066a3b74023865d03c1013e2f283351dba07fc02485970cba041c021897b010e040c176813905420d1417d82fd08c20f0c08c84af0e4a08dc3998cfd0e760702024c107008e07fc32e83351dba3b5c024810301b21e2c2c9807b08c2151c0498035009d01ee67d8d330f8a164c0d640499dae0c9c02383351dba07fc32e81070bca010c081807b01ae03640248087095e0f0c260847d16ea08b40a4843f1a5e10f42698aab1a6633920a4c399177e1e2c2c9804f93fa20b40e788de80930f0c0498dd9095e25aa023c5a303e207fc32e83351dba010c4be804705da052418486350092234a023c24f066a010c0f881ff0cba25f419485e51dae11b44bd808b009e02e408289f30542074c0f183ab04d6084c0238236849f07c40218335000e052476b8275049e26d213ac1ff000e052476b8335008607c432e897d0b460ca42f281050046268c18b85e304ea09f40ce82bb0edd09f635084451bea084213ac0d703e212ec25e8107092602f42aa85710779052619a804303e207fc32e897d0b46179476e82ed128e05241848137054202f436489b518721e2c13e806511e9093e04280fb1419091646689e684630c3c3e241ff9d4e077a0fccd3b06f907862c985df00ee2ce20efc04303430cd40f241518be220ca054c16714a5010e013804301521b5c3eb40ab910a02ac44540e78bde17c44544043804e010c19a82b502a20ca445d8d030e2633ec01180e682a31f1405487d703c205442f782cf004e010c305865d098e11240d084951d9a009a054c0a902a30cd40ef802681530cd4013804303c217bc0fc80a9056a16dc25282ad03fe008c11889e7059e182c65b84af0bca3af422487c50e520542118c3350a4a33ec67e8ec304a20d0c48941ff846a24e411c40a9866a009c1a282fd04560bec25280a903c232dc74f85e50536005c05d81070206032c4a7855b1ad61cc46628cbb1c2d07e62db8043066a07e419481f10b4608ac15a86d5046e33ec07341f98086182c0f0865306461cfc66388e30baa21120f0ccb70f91010e0138043066a077e76e87d88363129c013407b8352008c4f14043996e009c03d865d0fae0504667873f198e05443e287c90bde393c73a8d6b008620a20a8c5d5146a20120a0c5e5004d01ee013807b05ca32dc3e486370f1617bc71e81390b2e02fe2ef8b3a80f732dc19b807b049e077c04b8c4105f60c6417e832b058e39040a080cb02a202fc0fc81b10bde1a4c6638d091cea18ec49482d30ab6055c13a40bf8cba02fc40481b10d26331c73a85e510610546122865d107202fe7658cce80f7025c03d822b066e32dc62082fb06560b1416381e1046207fc013865d094a0414081802f02a2024c67e8cfb0e6602fc30183a3038107fe620832906560c642cc80270cba0f9c03bc07703fe212444041ff8ace07fa1f3c3e7105a128444543e78caa1cfc66387d911c61f42115c3371d4501ee115807a859b0cdc16643e18a2a152a1eec4f10389045608a87fe837f0d9c79581be87b71e145a243d7983a307c1c28a76876f0edc17743d58a6e384a1e7c99d1e620e4c1c48c5e878b166c41643c388f212021dcc2dd10bd0ede19687ba86cb0a5413082ee86c3102c448435f8bca1c041b6435d885a377433640999bd60262158c139056105865a68a6902c22c721abc1b51035099e1ae826706ae05840bd8b4a86af29940b28a5486ab3abc1b48cc30e210d3e23d86f885ab26cc74f41cf869e06d44108347102a051c0e784af0bca131416a434f836a2084013865b196e205441c85e51cf620c216ac8311072114c16a411d901204744184349895e118c2614339898e2b2c26042f38a6e1f3a0f2c5e903c90b5e01d810685ab0b5430885ed0c5e250c179872683ff15943f24185828a2d3a0c0cb611852058c59b4179950205e40c08a5482f305e46b78b0c826b04d4444818502fa292209aca5716aa05ec58740c1832639ba05fcd370d5101de3f58aa71059008e19c81a705fe0cd401182a101b2026c0ec8345006e00ec3c580651262286c17085df08fe123420b845b03fe25b2032c8b1123a22d40b0893c80470bfc19a83450002) (ReplayFast.packedGroup 6 0x105407a401381ea03c407c802704ea004c00581e903da04f417386d7012e196c0f5854715da2aac55b41eb802600440f58a4483db03d407880f903da018452241ed84ea009c0a98f8883d3009c13a805b00c6019c0d182e71f1237120dbcbc3038104462f28aaa81eb03d40138275036e2ec40f68349028204440ed8d7303d10446013834901ca0b9c0c6859701a604420f6c027036e2ec407a827501ca1b5c32e82e7031a037c207855f1cfa38f42cb861b01dd06de07a802701ca06dc36b865d05ce063406f840f1cfa134c71e8aeb01a603ba0dbc0f5004e09d426989c90692179468e81b70a920b9c1a080d3177906de0db832901ca33d41a280d3031a044606f80ee81eb009c13a833519ea3b7408886d7068a0bf417f830101ea128c25783e9092607b426989c915d615220f6c3e9095e048c03584411a2a0a9c61c41e999e22e343118bb683b72ec412f86230c422ed20dfccfb06d906b66c1813c81eb009c19a8edd19ea165c088834505fa168c13a80e501a606b429a8aa901ea02b453588671f0d06b65c683c716de067c0d28c39061e2c7c0f48aa88223009c19a8edd19ea087413a818d04860ca40f888bb035a12bc4ff81410b2e04440ce872501a607b458f4111865207c419a89ff031237142208bc90222076c01181be8487009c2f28243031a009c19a8edd19ea165c20b827501ca29ac07780f5132e2ff45544243831a009c19a8edd19ea039420c82430b2e29ac07780f51c3a2aa2121c189031a009c19a8edd19ea09d4094812f095e1d3c26981db15d625dc12180ee8833009c19a85e5082f009c76e8cf501a5105607880f9148910465d483831729103e0728d71142e10821f0cf0d1dd509d62318026837306e440d424389460fa474b8275092506de0db88550486211a1c7c7cd04a7094c3eb43258dc60dd2116c4af045906e60dc875e816702cc33f811e84030c943e241998bb221ca0c6c027071e0e4407e8193031a0664100840f06920f8416a860b0155103e1008391004e0e3c17287cb0c22194c39f834910ce331c3ec8e4f0fa10806100838e881b179c66480d288170bcc3b243f587da2e845da832317310fbe5ca8381174d0fb61f6833d07022e4a1f6cb9f06562e5a1c7c38f07210fae23c89b31c6a1c821c7c38f004e06340cc83eb0e0226cc30589ec87d7022c3a8438f871e0ee21f3c75b095e1c046e189b30ece182c3b6865287c3128c77b83d7895e0e641e1843e87ab0d841e7c761037220721dcc3890ea10ede01383b387861c821d8c3b10372096e12d882287631d842f68766875b3194628832318ed0e86251846687270cac6284391804e06340cc81e6871f06640c6808b071b009c0f3c4af0786079c16a438b9dca009a1c4c1b90f990e1e17987d686ff0dfc29c435b86fe0d6a1acc37f06b10dd61bf8374870b0e3c3e7438387221f3a1c0c38d0f9d0d8622787ce86bf0e2c3e7435d87121f3a19ec3870f9d0cc61c287ce86570e0c3e7432387021f3a18bc3930f9d01ae22f806a85ab118c16a418585c6061208ac1150f2507361d081cc84bb0974786430f81f6292a028c05107c1062e0c5836084ab171412a42fb9b86009a175c1b11e350b76750802685b313dc16c42c78f62009a160c1b11ea90aae02182aa8217162c08542a7814a0cf2128c251120d09ee0af817516a508ce4c48319026d08ae22887ce83d3080c789414f97522bec0768a8c80d70fa40358df1029e09ea0e6c78b08d2355a0dfc1f106520cd418b407380e61f3a0cdc5cd13fa1d920bcc6d306bd058e07c8420826b0a6c70085d0822f21d4391886e81af368c0da875a817306940bf878a8167035c0b18178813306740f4407b875a009c2f281b1004e0cac01381b11b9602643c58027016639f40d8833108c206fc09a807b0b6207c408b80b900660c3c0814117832a1f3c049835d026e01841158117054e0bbc159815f170d06560078013012504d60138e7d0a8d01ee03d86b701fd04c615986890f4103fe5d48a2516f101ee0138e7d016602640a08131075a065409a80ff036218c42308ec30c82284441688df04fe02e43e7878b0a8e024c1688ad500c2365c03d8ba911b20b1c177868907a906560d8832b004d04d61d6878b004e39f425784c5054504c675a802681ff009c0d88dcb03620cc4160855b0002103c0a080990166009c25d80ff0062065409b811305f503fe0138461004e0cc40d8814101660b040228e7d1d3e1e2c07f8131159a00cc67289c081ff0b4408e82f1164d026605980270ee2026407f4131841e0edc1494119814a040a06cc3a50a8d035e09a86af02ca05bc52640b3816606c40e6811f0b12009c73e80d70a42150206bc1cd0166009c73e83ab05b902ce08280270362255474f83b10646036406b8027008e073400b813101660bac3da819b08c210b41eb87ce81670c8c06c80d7002e07dc36a833103e2073407f81b10c622dd4490823301660c8c1d180d703e2073407f80271cfa0cc426884d50af2213c10988e90232150416243b183ee0e8c19180d90daa035c0f881cd01fe009c0d883310c620eb409c825d1242005c665811309260ef42a8884f0232084a1d6c02703623a7a1d1c45b004d0c8e19180b5020d0d4e2a3829a8647038c03383228657196c7614323839a0a6c0138e7d08c2151a18cc0150026)))) (q (q (ReplayFast.packedGroup 6 0x1cb40134047808e009a024c049004d013e027802683ff07fc01344a59d86009a1a4c349004d128e37f802682f305e401343138626009a1e1c3c3004d0d3e1a7802686730ce401344a19d2a009a24ec59f004d089e113802689371314013449992ba009a24bc8bb004d124645f8026891f3af40134315862a009a091c123004d07760ee802687fb0ff401344899992009a022c045004d121e3ba8026890738f401344819b7e009a23dc6dd004d11e636b802688ef1b4c01344758ade009a239c4bb004d1186230802688e3128c013446d88da009a237c657004d11ae32e802688d3196c0134467898e009a232c4c1004d118e25f802688bf12f4013445d894a009a042c02708b63af4045859f0982129c013824d098e18a431183ad18ce0214555445b831a307c0138ebd01160c8c013818d0116167c1268c1c88af2e9c01384571d7a022c013859f049a11665ce83231729115e5df80271d7a022c2cf824d048111562c8807b13210aa60138159055111462908df3052e08e2227c5b70a8d08ee11d8eae880f101c11c444d804e041c1d383a50dfd112e3b7802681eb03d43a84445804e00dc2f28d62875f2d645ad832b16c10a361d7828c885300b45eb435b9a220d6a213c02d09e20d6a20ec327052910662a98236882f264443044159592173a208c08b130a103e70288b887e3002c38543bb8e920b5e01a82d6807b00f410842d594c605a453b42c989fa2862154c3f10e4109260aa81e108ca195c12480fd0592245c2e6839507721522124c155059218547c581e108ca09242da84d11a3a30b2124c4af07d2128c77d85b4803f007c12483bb0cc207840aa82a905aa26dc35c43bb85ca1982124c65f003f078423284c71e0209242d8801e863f27b43c2423f863e17bc1dd41e183c23a9c01341e184ea02160aa808503c2068c11f82439d3e009a0f3cc2305b2306a0f0c02702aa079a042c155010a063450a408582aa37cc12182c905ca1c5c4d982d5033a021408f852103c1021604286630cca287c27f42438c2a0df40aa824303c30a5c0d182e503c1090e0aa8e9f0bca06741218dc48803282c50783171189021601384af0b3e009c23184af010a3ae42cb4085804e021474f43ef879e0d8410342ab85561a4206bc0d70f150fae08383d3023d0f46178831c857b129415e43c787a225121dec04b1bf21a621d9cc4f18fa0cac63042db85b61ffa104c20915850e3e4978400841308243e24365871e31421aec365172907b60f68c54840f081c3e243318662312c53e835d18850cc61d98385066231721d9ca8506462a2a00fc01f18310e3e549838518ed03c6039842101e229c21c4c4cf0d990d96531833117390586267816100220df21b1c36505e10c7660e8a77070630a218ccc6515260cc462840f987062a4a028c6411c59006e07c838518b62f9c57980510f12006a0a8c15110150c3e2578d150e4a1c82180c4eb09e2313a08ac1150272227459542fd823e224405c42bf86be298a153c969156505862688363077902a60b080a902e6057c52e40a981522c4a13cc41114c505fe63d8c55070a2a52042c02704861e2c04281b502fd03de53380f714c9097e17c8b0a810b0214121825f196e368c3ad425f804e05fe121878b176612f41358ba6810b009c65b84a504861e2c2518085097a09340bf835718aa09f4128c1b5103905fe0138085097a2eca09bc10101c5021601384a3094a09340428243196e1ada042c241004e090c3c584a308ee11e4128825f02fe04dc0878d970109097e11f82538a421b3209bc251004e090c3c584a302fe04dc01b810684a3090c01384a30362098423f847708f20fac5df8157087a08fc51482bf0c2a184c12c8d5104a2353a126cde7003a041a121c02708c6055417183eb034509061f78ba8847f11dc23c8da5087903be18c8d9a816302c4077422d973a2e541958ba883db2a541988c6883d3161432e80bd12ce07720e5c33503e20ca46d58d8d00463c34679821104f23a6a088cabb06462b1a06dc2f91cfd010619681cb01b5004e0668013134a009c257804104ea04441e1818d087a2efc583404182c603940318bfd0081058e16a8026822f0c74482411182221084078c0f11489044603881628027004c1c4404180260e24013801302220e3c12080f50b0a01046e04111804e004c0888117049a1f2c3e28e7d12221f6208bc01313de2032088c38904a6045a055c0ab101103e61c28317157503de1c08a6081eb08fc3e6407980f22bc457a832b160501e603c8aef07022bda03cc323067a2bca009c02704ea039407a80f901e203dc0098079022207a452281eb831a00bc4a441e99482063436b86dd070e2a7a088c07901ea03dc0788a9d01ea03e40788079148a009c0c68275005e039403c80fd02222f044e4822c80f3009c0098275132e03d407b80e501be3c345fe833519ea3b74506807901fa219c0f44079802609d44cb80e517fa33a46b8401381ca004c03c8bfd03d63b7c6b841eb81ca009c009807917fa03d407b8d71031a00c406f8d831a7a07ac6b48d61027907ae0c680970cb603f45fe80df0b4607a62c98077158101e607a80f101f2291403c80f501e209d40c681e88223009c04b865b01ea03c413a8aed02222ada0f4cae515f218ac57d4079804e09d407281e9006201e45e083b283d3) (q (ReplayFast.packedGroup 6 0xe41b0414d88b22e9a0a2ccd51785048e00f837104ea07dc22e849900f20fa450e84af0246001c04f4127837a3c0a088c0fd010a022400f837104ea07dc1e1843f02aa02460fb846507860ea423b84d30879021600f837104ea07dc1e1843f087a05544e44079803e07dc13a808501220e44093818706e2151c67481eb07ea01e4013811101d303a43a8412784ea0e3204fc1f7130a10d425d409187160072041c49f0c71012e0dc83cf04fa165c1ea81ef18b1007e0fb827503860504025801f0122091c13a85330752138c0fb846503620d3c0c984a7028206340428b07185a10ec2cb8d1d033e09bc0938503000a00b40e2869f1a860d6404f80828123007c0e18275031a30743158c4a810728e431582a6804f0ee423c8386803f070c00f8c4d04ea012c1e181f7010a020c0198bbf0122009c21e4083977e09d40fb846503620f0c0e18141031a10f421f8259030e312414980d2803f09d40fb84650362070c1e18141031a02140418089003e0e7c21e843f0c1609640c38155004e0a4c4e48479028a0c7c5d14145879e07bc59983f918d9009e46884f9002603f4743401f803e09d40c683a9004e067c21d8b06804f06346f483ac803f09d40fb8465036211fc23e8141031a009c0a68957003e0ce40a28597185905161c78289028905360c9802704ea0ea40fb846503620d3c25383c302820634187814d087631f46148bed16c20a7443488630aca21aa0a6c27507860c3c0fb8465031a26cc0c381aa804f09d40448141031a009c583827503ee11940d88aab0759009e13a8467031a07dc23281b108fa05544ab8027029a26dc61681e7030a165a0a6c2a5049206140a6813c810709d402581c3078607dc0a0818d010a078476f830f033e020c21d8bbf035730a45f68265166d020e1e181f7087a3934103404b8386063413a805d1d22018404181e10356012c1fa822900f106ae29983ed00f209c41c081ab16ad09c60d58b5c84cb1f2c3e9829f07f23262123c7d304fa123c3e84207988e31ac59883f90fa5079e14486448387050401a81c30a0a05e20e1c1f704ea021436d82d903862f345e5848f142218945e741c383ee09d404286db06a206340e18c2103ce123c50886251849070e16c81f704ea021436d8035048e2e8410381c312a2261457b822983562d7a103c24704520b640fb8275010a1b6c0c6848f07ae28440c3829318de081c59842478c5608a60fb8275010a1b6c16c8c6b091e28443138c6c840f09c41fd41c9842a081a025c4430a3e07dc2fd40398072012c62641c3801a0044048404b8646317a01cc361067a0e04621401384ea07dc19c800984ea119c12181b103ee116c2478291073e0e5c1bc8c330282064c2e4819d024e005c4cf80b9003234540e4803900261d1c114821d01ca16dc0ae8009000a070c6438a8f05be2fba004c00514e230046028b2517c60c040258008802703743a88013019a2b7a0e4c1071e4a07246b880dd050a1d7c11c88df048e0ec47b78ae2833b09d423385c908b614f40fb848f05220e7c2908193081e07ec26d828b01d6067421d8265050a11ea145c2910a42116c29e819304ea119c2e481fb09b60e7c20781f7091e06940d1843b04ca0a2c23dc09f08f5116e148852108b61512118c2150461116e148827503ee116c0c680611aa2021476f445b8a8e09d427a84f706ca0b740a0845a8523050414882d909860b5c01d847a852307dc13a83c3087a1304269814103ee09d41e1843d048606c412c851f098a130430b85e10a8a0eac0c6829305220cb469944c5898209d40fb812d078610fc21e81870a3e130c1d58e08898713dc0bc44c184ea05541db44bf9df607ea1d0c4710742100400689aa897b1d6c3b3890f0ec112ee22e81a919dd12e613a86410b2609a40cbc1f7032d12ce37785430362118a171c23d0925093e2cb889d06c906de5188d66832f11c4127419384ea119c12181b108ba0b8c1218141036e065c13a8467023e064c0c38163072a0eb613a8c2c836f090c22e81b104ea119c17181b704ea119c0a084b3031a255c121845d03ee02140d883950dde11ac0ed8bfb079e004c3ad8767090a1d620dbc4b3031a09d40cf824308ba050416481b108ce0b8c25b83a9036e0d8431483ac896f10ec0e044b38486050425983d31a960b5c23d44b583ee0ce2259c27508ce090c22e81b1023e0b8e2e589911185065e01f8d4a81d70b8c0cb83c3031207dc21f8379024e0a0c09682810326058c4d3848f0c2e134c0bc811f1186103c075409f818a027c65a40eb848611fc07586f3018a11ee6b8875081d724243a880a3013e03aa22dcab10fb1013e0278988836f06dc613445783ee02120dbcc1d0646307a045ccc303810216045808508ae11940d8849d031a1b3429581b688af2efc042425b88aa1b32042c08508ae123c0c6808b093a119412681b106c2309c23d824d180a0d8419d825a86c3312c62e832b18e1096e18d825b0759021622b848f031a022c22d8085067a0c8c24e824d189a300423d833b06c221c2013cedb004d09261248026857b0af4013430f861e009a258cd1b004d01fe03f802687af0f5c01344af9f12009a1f3c3e7004d03f607e8026895b1c8401343a18742009a255c72f004d1036206802683d307a401341cd839a009a254c867004d077e0ef8026894f) (ReplayFast.packedGroup 6 0x3645098455016e11ac03a853b0746045c069831881b3028c18284970a8e11840db40a3817a028c1828497014b151c2a084611ccd028e051807b0652284c2ad84f30002163426d80b708f224d4176846d0a89028e19481f5142615d4430402380960ca40238335004607c46c680a3131e380a051c1f1066a35a44c788f480970ca4025804703e23c34108830911a1012e19480df13122afc5198107002202940518217009601cc05b8479074e0482039c4550a81012e0f480d9044d00ee025818f1b6e10b41d1803b0316023c13a81c31b8e01cc0a4824a80e70ee4531404b838601cc025408f811e2cda06ec0dd1e1a0da206ecf0d17fa037475782bc811f0604597403b831e36dc2168119084609d40fb80070076070c0c78db70746371c0e4836919863abc1b684bb011e062c149819b08f2064435f8eeb004e053a0c8c1c3031e0e8c6e3849b0356062c149408f832211ac67d808e839309d46ec41ab8b2e1e142058c8083370acc0d58b871e1e095a047cd71033500ee0e1818f0746023c01d8de711ae0f2c00383a31b8e09d4706830d05fe23841aa829505da10344bb8027145d070e0c78db70746041c0cfc03b0846379c2168105000e018c77f8e5f08e600ec156819e831f0b140c782cb005e00340ca81c313ae07240218abe8393063c21686b70459070e6ac82c4837f29645b0838316b106f61af8b6080e701cc3a84133820a040c0308372809b0134291813283730b5c1b6405f88c2017c0de89fd020a380414d8461037a27f42db82d7037d017e0dc805f08c206f41d9851313f906f62db84610a8d017e02f81b985b227f4230803506da16dc67d405f88c206e42cb844f00be16fc0698c8080071a1c001405f93fa144c02f41b988c2121c13a85b70a8e0bc43d08bf90b7e30a20d5c2f10f422c9a02fc05f180d067e2a3811883030d7c527411998d22a541af8c84816f11ac2334083816e020c0fb8141091e007207bc6611b0e0bc205bc083020e0464047c47108ba379a041c0b7011e020c08f408f8072047c07b808f180a2be463880fb1c02119c2518c75002e16f451c882c81ef02dc07b8181011e216401c84cb03aa032c6028c71043e149c11c8c750b7a21520c3c175174d060606581050107115c04140f7819603dc0c0818717ca0e041918bed177e2fa20c3cbe5070a29ba0c0c10508ae1c7438440f7913e00e405bc547011f03dc23385cb011e1e2c13580b704a60cc2047c46708d60b7422b83310282023c22d81e106ca093c0a885ef04c6121440240f781ee04660fb846481ef119c08f803900c2117400b8224816f0f0c0ae8bbf016e072471c8102816f057401782cb0959023e16e814104b213d40fb86010bb63624220408384d61e2a03cc26d0bda0942028c0f7030e0e0c18b8b96809f1e841e8400f801e210a00bc0070ab6014422f8017009e000408c8e0c809f005c028842d00f2005c0288d55009e1b841a94079802e014422f80070ab60004006823d1c19013e00b805108be156c00385cb0002013c1d18e0d1e560a6c08c8d55001a08f2027c017085a014200bc01703261e2a00bc079002e11bc2e5846b00a211cc22f808f0746067c0d58823010622842f6804f09f60e5405b4083811e005c235846f00a2117c2e580790356208c0cf822d074611242ad82510bda020c13e87370dea0ffc08d81808357067c0da822c833f156c0008007023210920c0c3af02be05360a68b3682170884276408f80f2005c2e385cb00a2117c0858181000e156c000822d011e10920c2c77f0f06225c3c0408f9be6023c285823912161d520c0c00700a2117c00b85cb0ab6000403c810b045a019c69e84248217005c235810a81f32a6407c8a828217057406b407980a20e8c795405f98060cac600404f99020e4c632401780a2005c025c2750f15005e2a3815d00a211cc00b810b08be001c04a829b182a3cac370806508060034171401782160144239845f000e01e4025829b023222941d182751452014413a878b0746117c239800702322294025810b00f208b414d8455002e040c02784691a6e164c6d58eb700be088c3e3404f84a20d5c13e8b2d02be2d6200bc05104ea1e2c1d186ef08be11cc0038119114a012c0858079045a0a6c02d80fb030a005c027803303020d8c1788649065a164a0c2c04b0216014403c829b00b609d400680928233023c08c823c8217096c003805108be0e8c13a8f2b0f16042c00880610a8e09e411e84251b2e22c2085c05107463cac13a841f08e634fc1be89910b2211a406b896d04f22dc4085405180a2061423584691322151c0cf84cb023d067e0c2846b0a8e06aa0c2c19f0a8e064c0c28051012a047a0d5c0510071067e0c280510b96067c01c8371003e02520c2c0510356172c0cf84570f1605041208251030a0d5a0d5c05108aa012c366803880a3351427e86a3137a06ac0cf805108d20d0c4fd859280a326f40cf8f2b08e212041e18050833f172c0cf41ab9c4626f405c4187830e03da0cfc11f02823caa0c3cbb5070a2e620c0c18104f60536597832b165901e616b86e08097172c2a3400980720cc40fb814d08ca12740d8807908d60024025416182c20fc469f4161830e001c1f481f708e21004249816106d6263400583a0830f355c1b3801d06d2133c21c81f8830b09f41158c4a8073))) (q (q (ReplayFast.packedGroup 6 0x8604880210a66046403e8a95070631542158c950c3210dc649407d804214cc08c8091000e14ac54a838318aa288c64a8a5f099e135c2048ef30c020d9c0d884b107921092010ca950122001c5b38a23190a00840928b3d14f207340458c690126325403f852300fa2fd203fc08b0d4e07dc24182b500fe111a049c4f70e0d008604882750f1602440f6842b192a120c6f98bf51a7e3154010827516ce05b453c8055186204ec3528d9304de35041ee8004812305fc0488c7b190a0c5c54a409183ee120c231845d1aad022e69f800b09061d22026c2cf006600c413a809703860acc3d0804d04be2d3a00fc54f003d000e001869c810b16dc5488a9314de042c521407f98ae257a03acccd1a0501ae15d81bb1af900d601a8195010600dc35982a10746387c06d8a291b8e0d8a028c3a3010500f60f88d0304720be401e404583ee123a01fc29700ce04da01cc1a703b202ec0eb40378032024a013c3ab0661007e27d8198803309d400c80090969006e13a801f09420dc451640198012006c2a381410036002404284a9069209d401380e50f82103c082819305ce0b940f187331392239c0b18075130a006406980771956305c5fb83bd1535009e00d8009010a009c173803f09520114473834901a600e40118d9f00ee00da01fc0090036009c17388e7010a0d24786803981a602c43a8403780fe2b3a013c00904ea006c04281a309520694048843b03260d2439980a50ea20a3c03b85a30046033401b8afc8037006c0a480270036007c1b88275022200e2013c0090246044400e401b80361d4413a81f9004e0e2c041840f12f6041416b8379018e011c071401b8716006c173834903ee039401f849d1ae2165c0618bfd016100fe2f3838b1156006c17282e7004e0d2401f83430682034c0a8827503ee122409484050312029c245403f8906034a01bc3c51ca61594093402784ea047a00dc01b0292022a00dc01b04ea068c0d283490b2e043c09e803f096e0a3200dc0e904ea068c0a981a5021e05140a8834903ee0574254801b025e01aa00dc597027a00fc01b8f0d051a01446f980d101a6009c64b801b1531022e13a81a5034604b40a8811f014212a404f808a81d3120c13a81a302a6281c050828d087607040a881f708e206a42198145001212e425f84930f6e2bb40668750814309d40d18155034a05140a8834903ee002433f803f038215244c2843502c206a42388197080a12fc3db80a1156e03a455a4161807e134c1b7415188fa090a0a7c59b1ca50526238824280d7027c03541458f82020a08ac11f02c207e207ec48705a6115c64182c105e103ce7ad8dd91c4a056a009c013000903b6004878a817f034c05f40eb85b60452056c4f106b6071a044c21519ba2342009c209191100260fb8275091e004c004814106ce23bc6ab81e104ea134c12281c108d6022410c82e88113004c0f0800902820d9c2698009002605044778d5704ea3cac6f38d45048a11ac04183ef0f1d00260098275011200241988d890026078472681628013004c0448275010607dc5df8467091e0022044c275023e03ac01c407f815a1d42009c46d028212a403f8089034a068c048843b0026047c01f8f570381004e236808900fe06940d1810f02820b7407e80130f82165c6fa83b9029102460fc83ab007e130a044c46d078612a40a082dd032607dc07e8089003e115c1b884ad087a055411789850c162aac2698091033a28640e980ed077208c2076c27f018a07f41dc831f17362b645c08b6f0da22dda075c371003d01fe23682dd028206340a2807f1ce2119c07583c303ee10fc1bc81630c1612a407e814f02a2062c0c78a9301e603b45618bfd15fd062e07e846d05ba0504233814502c6182c0c6807f01d605440c5810682a3227411f8150831f11b40a080fd07ce0f3a0c5c46d08ce06340a2807f01d60f0c0fb843f06e2058c12184a902820b740c980fd1bea3acc08280cb0c160b3c24a86530e7e1d043a18cc70cea19dc0c089ad08ea0ed41f289590c590606411881b1da61ffa0a7c1491bea3acc71481048293041c0a48eeb1e1a06b20a4c785175d05162548141031a11b40aa8145023e07e421d80fd02920abc7ab841107721e3a0a4c18d020e12a40a0846d02aa051408f81f9087603f41dc878f1eae0f843a8414581fa004c17440d9838a351c1bf408f811e057c06c8a5882572e7415f8ba8822f0c740b682d481b306f45ad40bd800e109205ac47102560f8a052cde319060b9c0a2404590c22644779804480eb008c0238105020601d427c8901014a119c1d382d30a8a135420a40a5977e11ac7438547074e028e1e1844a80eb008c0828103017a02d4017807b065201d40c680a508d6151c05182d3130e084c18580d9088a04145df83b681b30b4c1e1870d095603646b9841c81b30b4c0c68bbf05520bb2052c18d08ce120c1a583a702420c6c6cb83331e520bb2051c4f308d601ca03ac32908f20d1437984f300e5008e03a802309e621842a2804b88c202da011c0750046037c025809d01f6038c03380a5016e11ac20a84d108c2151203ac02301be012c04e841301f6038c0338075099e147405180d90a8e118447f40d988d6173a051c0bd00f60ca41078455016e11e4235834b0a760e8c17383030636365c20e4075817a01ec19480a309ae) (ReplayFast.packedGroup 6 0x2fac02d805700a6001202bcd9300ad016e5a8816b16e5014e00383a517ca007c5f580870042014c28f80a280af2dcc0bb8b2280a700b45f180070032320c4308bf317de0fdc10280ad04de09dc3028b22807700840038033000602046a685231e0a218402180fd0cc100ce00b801f00522a2c0198a5902d6298a01ac51b064900ce00f802100520074003806914de146c02c837500b229c43728a6d0065008600b801f0052007401d81f908ce014454585cb0b922a3c54883df148a0084531817702d6293c0a58a5880432a4405b801905de00d44638a7100560394521805304ce0a0c1438281000a0084042405394e203940348a6f00b213ba028ca8b14ee060c531403b803e02dc00b8019078601445d3803b170e0bbc2568b8707860adc225403b800e021c00c817d02e22c6401d8b4880a3007c027c0b7007d013615b84ac807705046b140378952001a01ac0190f420bc453b403391aa369c10e85b1152100ae00381a9034e261c4624029803e01c40fc802709ee0b5c0bc402192e6368200fc461000d007600e8a85003204145ce81070f16059c0b98b5b02962cba00ec00708c2007462f8c5d003e187c633401f803a317c00383a918ba0204601802b18ca00cc13780351baa1d341a68db9165e001401480210b7a16fc631801f18c100d63158c1e806700ac63285d9000e00741d485010006006430186070a1a0bdc23780f70f42307a015c01d18be189462e401d800e0e9401a803318ba001c1d28c43006e2cbc1fc802b006a021c0408003180627e400c8f051a9a148c34d8043118600146308205003900de003803518ba020401b868b1e0a353463380430182186c6324037806a001c1d28032806b307c001803b1d1a00dc01a8c628077307c62e862918c900de27a800700063a341d28c5d007600dc28f8e890d0617642e580b509b607ec4c34037806e317201dc259006f188c63340358006300c00c82f708de19043c58c610b760b42019cc4318ba00d4597803307e60fdc6328e7105ee0302019c033000a001c1d480031886300c21481fd0406081455e8c6101f6263c27985cb00e6101c1e683c30446330422e81f310a100d60198005000e0ea40018c4318ba300c08d83f90852080c1028abd18c203ec4c784f30b9601cc20383c30446349c4284033800e0ea46218c5d003219cc6c9828508362cbc1fc87a902ee2e72018c3c3000e041404082391baa01a40fb84408027006435b850b0f8d003e00c826d0f3d001e0038547006a00c400780fb0006006423585c90d6e264a007c083000e151c018800308d6172c00c83a303ee0bec18d810315a2016c019800f0f1608c403c8012806300c401a81ed0106001c2a383a303ee0bec01a803106ba0c6c18c801908d601e43c5403584a6001a00bc0190f15001e00c878b002e000c0188019000e08b409980611c0200dc07f800d006a11ac3eb4035806208b41be80190266020c01d83a301c60ac408082b305de2e1a017c2b3170d001e04180170006117c003803b074600c40fb8019006a00bc1d740358106000c22f800700760e8c01881f7003200d4017c13300c2107c07d809b006e0ae41be8493001a135c26784d500ae0f6401f849b009a181c017404d88d6126c12e858e807f006435b403582be020c00c8195074600c4514814c802f020c01d8031003206fc13c80170f16059c5468083007600d40fb849b006209e40df80190f16057c08b81670536041470083a3028e29c41908a4f0b7a205473882e101ce03e201ac031010600ec0df80190f16045c14d8107020a0274027803f05dd005e018829b020a38040838083026a173422f855b002e00041e680bc8063020c01883a3049900c600c878b010601440fb800705ae123411d804d006217344fe87d68063014416b80190106100c0fb81130062363c28284d1099e37ac0ee8cfb0b6a0bec2358035052602fa028c083000e00c40fb82d7009a0064028805300d62b441e58e5f078e0c1c1888a0480a7013400381f700a60b5c01880831bd6043402881b900c600643c584d1099e019402f82eb0e2a01e41798c8080cb013400381f700a60b5c018810d00a2371c0dc806300321e2c17a82a312da2eac72f82c30f89018e26884cf03ee126c2d589fd00c6111c30584d3196e02aa031cddd010500e623586b6806300643c5810703ee001c029804d02560b5c041801900620dec72f819f0226023a018c10500322384018803880a7020c1d183890371013602883ba8063018c032402f81a62d940af8b3a8043139406c401d815a09bc178401b8dbe0dd2001c46708c2000c00e8c548007006c2168c69181a0394001832b077e321468f80050906008456283c1191a12940d88255192200bc61882d302120c6c2db8bf50216324a017c01b17660064241842f0f1601340ba8d631679008600c801b09061e2c02e802f176604846b18c3102ea2cf2001cc69181a006c02e80e50656321468f8005004230c4090802f158a080c0018e0e8043006c634832b190a347c00284f1181a00640728021158a03ec0178bb316021c2419d805315462fd40fb851b0da21c3c0ee8e8303fa32342db853e804330340728203000634d200dc01b003200845b38bb30f16057c0b48b3d0062120c0418019167a30c46cb8120803b07dc24181dd0039006e01080950036)) (q (ReplayFast.packedGroup 6 0xc00280e1000100160d9800180021d42001c7d7000a002423580070342000a003c00508d60d1c00580070012092a005c00508d60d1c003800b027e165c004813901a62cea005c001001e002c002846b000e002400883470272095c006859707b50046001800508d60cd400481e4801f00040018005066a11ac06280c303e21a4415581cb16fe2ff411a400d80061ba4002400b8002002400c890a800f00142358482800b001c18980010016001c00480d7001a001423084a9028203b417e80b30a91001600080091b9a003406b800b000e07dc230800501da28a4304805d0042003a006c00709520504000800d0012035c2378013097a000407a400d8002002417882ef000609a40088689001a005405740138002002406280130033086c6b840138002280a008c00300120bbc02082f0801f0004005800700121ac40fc400b8002002c2e5800f0026019c003853d0006002406b8f0d17fa02240e8801080270004003800f073e0e5c1cd80030012035c233834f0b92172c253823908421d7c036856d11be34a4062400f800e118400740118b9608c2007c0010012035c003853d08ce17244c9821b1e1a05e4013400b88ce1184003c001000e002404a800b008a0452005c001000e119c1e18009012a000c2e48451004e396428f844a800f000400480950006001c06b800f06ba04ac7868e590b521ef2003c0010012035c216842b1be60e8c04a8003002600440058067000e0b340174013800234fc32780dd04f1003e000800901ae04ac261835c800f000c00482ef05e205640378142800b000423883e90119000e000800301be00243c58461012a03c43a840038002037c004846708d611bc02781f707fa1e2c56a800101aa03340c2400180321e2c0038005009600040a08251000e0014001859903ee1184254832f05ba0f0c1ab847d08fe003c0da83b50caa39ec39f80c9101a331c3f881811caa1a2410040058006001c00c8005003616c42548048800b006c00180070b62010c67e873b008e006400f83c303ee12a407984408007000c0828107013a004c07180670009004e009801b807e0002009c003008e004c0828107013a001c23084a9055e031a009c047008605040ff8003020a006c011801908d61e2c23480070006041c00984a900ee183c05440138032004a00dc043121a0412009c03701e5000e0038013000e00141ce8001003212a4197814106ee1e2c00e80250036000c4fe81ce800732dc1938007000606c423f81f7010e020400c84d90966185c4d980cf02b634c43b58f270682083200dc01b004b0064001803900010076003832f036200643c581410006000400e846b0b2e0bc40da80ea803b00640038005073a000435b8019028204e4003832f036212a43c5800101a6165c012811d003a2cfc21d816b162900964fe8593008e053c647401d823a2d0459f861f1685004e1cf8004800300742ad8007065e0c4c24a81b1004a11ac0098103019600040d78693198e0cfc76a87d8804310ec0ed4001803a001c0a08461062600942e583eb010e11ac197847d0032156c00080211e721a0410581310d6a2e1a010c007003a11840a08313004a172c1f580870026040c15080cb09520b2477780810b8e11ac19781b100321e2c2ad80010562008401e8dfd00520bbc0ab89a5005500a67a9892f046d00860d8847d028200846f68dfd0a91004e012800708c2007425481410626172c1f582c91dde171c07d8013047200c44d8833704e62a92009c01d000e11840a08313004a172c1f580fb09520b2477785c708d61e1c0094025800e11840a0801d003200940168105005208cc04c402d803a001c23083c3005a1184279839f1d0e112a016c007004a00742548455161203fc3eb4025800e118400e832f036212a42c980470969008e279801903fe077c1638023066a341c20c802480570cdc4b24029820a041c04e84130296001c23384a9065e050405c81b107a601a408f85cb04aa01d42c9401d803a041c082801f174e298c00b816f02f62d240a58b18803b007c1a78007003201c400e8103000a00ac4b78ba7073e2ea43c58029170e00b45a48165163213842188141036239c43128bae805b001c002839f175210ec2664029803205c40be8b49088a2c62010c0690d1626ca00ec0fb000e007446f83990009007607d801d0e2a007c18a80cb105a26e42e6401d800e0e7c07d80870102007c1188673005a33740778cd6800b001400f83b6800b00a4002801d0042005c00f8035007600cc6138dbd170d00ee0878007010e00644eb86051ac632dc130866100f6190a01ac029000a005c00f8050806700cc0c38b34806705f40c18b18805b382c45b8026803b000c54a4005803e0014051401b8922001a002c01f000a001c4e783a9078605e402684d2800b008400f801d006600d40028007074a0bdc3998c7507be2be407d844d082e28e41e24005800e00cc1d2801f006a312c00e803b00b2146c001802100320bc4137866100f6382c002801b09e200b45e24035804200d400284f91d0e014a01ac03b0066008401a8053056e2722029c01f014500d600e8059000e146c1ba86e514da0e9400b803508a619f402a8b58806b007400b845300b2001c28d83750dbe345c1d28035084e314a01ac059000e272414c8034807700ec0198017003e) (ReplayFast.packedGroup 0 0x2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25390 : (runProg 6 (evenMask 217) (s25390,get4 s25390 0) p25390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4125 u14 14) u20 20) u78 78) u84 84)
  have u81 := (R (R (R (R Z4126 u14 14) u20 20) u78 78) u84 84)
  have u33 := (R (R (R (R Z4127 u14 14) u20 20) u78 78) u84 84)
  have u97 := (R (R (R (R Z4128 u14 14) u20 20) u78 78) u84 84)
  have u15 := (R (R (R (R (R Z5057 u14 14) u20 20) u78 78) u79 79) u84 84)
  have u39 := (R (R (R (R (R Z5080 u14 14) u20 20) u78 78) u84 84) u103 103)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s25390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5117 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1099,Z6586,Z1099,Z1099⟩,⟨Z2162,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2162,Z2162⟩,(R Z2993 u124 124)⟩,⟨⟨Z174,(R (R Z5388 u20 20) u84 84),Z174,Z174⟩,⟨Z1345,Z6842,Z1345,Z1345⟩,⟨(R u109 Z2318 109),(R (R Z7805 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3353⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z6110 u80 80),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1488 93),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2556 113),Z3763⟩,⟨⟨Z583,Z6352,Z583,Z583⟩,⟨Z1820,(R (R Z7431 u80 80) u88 88),Z1820,Z1820⟩,Z2774,Z4819⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5144 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1155,(R (R Z6624 u40 40) u104 104),Z1155,Z1155⟩,⟨(R u107 Z2218 107),Z7698,(R u107 Z2218 107),(R u107 Z2218 107)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z227 65),Z5718,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,(R Z6932 u80 80),Z1370,Z1370⟩,⟨(R u45 Z2337 45),(R Z7831 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3496⟩,⟨⟨(R Z481 u14 14),Z6178,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u29 Z1505 29),(R (R Z7207 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2604 113),Z3829⟩,⟨⟨Z615,Z6396,Z615,Z615⟩,⟨Z1858,(R Z7455 u80 80),Z1858,Z1858⟩,(R u63 (R u39 Z2801 39) 63),(R (R Z4939 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5316 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,Z6713,Z1203,Z1203⟩,⟨(R u107 Z2238 107),Z7730,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3195⟩,⟨⟨(R Z294 u78 78),Z5990,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1406,(R (R Z7011 u40 40) u104 104),Z1406,Z1406⟩,(R (R Z2483 u80 80) u104 104),Z3575⟩,⟨⟨Z512,Z6240,Z512,Z512⟩,⟨Z1639,Z7280,Z1639,Z1639⟩,(R (R Z2676 u84 84) u124 124),Z3883⟩,⟨⟨Z796,(R (R (R Z6462 u40 40) u88 88) u104 104),Z796,Z796⟩,⟨Z1943,(R (R (R Z7504 u40 40) u88 88) u104 104),Z1943,Z1943⟩,(R (R Z2861 u40 40) u64 64),Z5010⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5353 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R Z6783 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2273 107),(R (R Z7771 u40 40) u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z6042 u80 80),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1440,(R Z7111 u88 88),Z1440,Z1440⟩,(R u49 Z2524 49),Z3647⟩,⟨⟨Z567,(R (R Z6304 u80 80) u88 88),Z567,Z567⟩,⟨Z1751,(R (R Z7371 u40 40) u104 104),Z1751,Z1751⟩,Z2743,(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z980,(R Z6530 u64 64),Z980,Z980⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z7547,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,(R u113 Z2934 113),(R (R Z5091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5123 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1114,(R Z6598 u64 64),Z1114,Z1114⟩,⟨Z2176,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2176,Z2176⟩,(R Z2998 u124 124)⟩,⟨⟨Z182,(R (R Z5408 u20 20) u84 84),Z182,Z182⟩,⟨Z1352,Z6850,Z1352,Z1352⟩,⟨(R u109 Z2322 109),(R (R Z7809 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3413⟩,⟨⟨Z406,(R Z6122 u88 88),Z406,Z406⟩,⟨(R u93 Z1492 93),Z7160,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2576 49),Z3771⟩,⟨⟨Z594,Z6364,Z594,Z594⟩,⟨Z1827,(R Z7437 u80 80),Z1827,Z1827⟩,Z2778,Z4887⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5158 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,Z6638,Z1186,Z1186⟩,⟨(R u107 Z2222 107),(R (R Z7706 u40 40) u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u60 Z3068 60)⟩,⟨⟨Z244,Z5848,Z244,Z244⟩,⟨(R Z1383 u31 31),(R Z6943 u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2360 109),(R Z7842 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3505⟩,⟨⟨Z489,Z6190,Z489,Z489⟩,⟨(R u93 Z1528 93),Z7241,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2614 113),Z3860⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6414,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1865 u104 104),(R (R (R Z7462 u40 40) u80 80) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2820,(R (R Z4945 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5325 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1210,Z6748,Z1210,Z1210⟩,⟨Z2242,Z7738,Z2242,Z2242⟩,Z3199⟩,⟨⟨(R Z299 u78 78),Z6004,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1410,Z7017,Z1410,Z1410⟩,(R (R Z2487 u80 80) u104 104),Z3613⟩,⟨⟨(R u15 Z524 15),(R (R Z6262 u40 40) u104 104),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1655 u80 80),(R (R (R Z7299 u40 40) u80 80) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2680 u84 84) u124 124),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z926,Z6494,Z926,Z926⟩,⟨Z1956,(R (R Z7531 u40 40) u104 104),Z1956,Z1956⟩,Z2871,(R (R (R (R Z5075 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5359 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R Z6788 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2281,(R (R (R Z7775 u40 40) u64 64) u104 104),Z2281,Z2281⟩,Z3319⟩,⟨⟨Z355,Z6058,Z355,Z355⟩,⟨(R (R Z1461 u84 84) u124 124),Z7122,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u49 Z2528 49),Z3677⟩,⟨⟨Z571,(R Z6314 u80 80),Z571,Z571⟩,⟨(R Z1760 u97 97),(R (R Z7399 u80 80) u88 88),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2750,(R (R Z4784 u20 20) u84 84)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z6540 u40 40) u104 104),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u109 (R u107 Z2110 107) 109),(R (R Z7597 u40 40) u104 104),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,Z2952,(R (R Z5097 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5131 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),(R (R Z6608 u40 40) u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2181,(R Z7668 u88 88),Z2181,Z2181⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R Z190 u84 84),Z5434,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1356,(R (R Z6859 u40 40) u104 104),Z1356,Z1356⟩,⟨(R u109 Z2326 109),(R (R (R Z7814 u40 40) u64 64) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨(R u65 Z440 65),(R (R Z6140 u40 40) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),Z7181,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2586 49),Z3794⟩,⟨⟨Z601,(R (R Z6372 u40 40) u104 104),Z601,Z601⟩,⟨Z1834,(R (R Z7443 u64 64) u80 80),Z1834,Z1834⟩,Z2783,(R (R Z4909 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5174 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z6676,Z1193,Z1193⟩,⟨(R u107 Z2229 107),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z272 u14 14),Z5966,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1393,(R Z6975 u88 88),Z1393,Z1393⟩,Z2435,Z3545⟩,⟨⟨Z501,(R (R Z6202 u40 40) u104 104),Z501,Z501⟩,⟨(R u93 Z1535 93),Z7259,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2626,Z3873⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z6422,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R Z1869 u104 104),(R (R (R Z7466 u40 40) u80 80) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z2837 u103 103) u127 127),Z4964⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5333 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1217,Z6757,Z1217,Z1217⟩,⟨Z2257,(R (R Z7745 u40 40) u104 104),Z2257,Z2257⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u15 Z314 15),Z6018,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u60 Z1417 60),(R Z7069 u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2507 113),Z3619⟩,⟨⟨Z546,Z6278,Z546,Z546⟩,⟨Z1712,(R (R Z7324 u40 40) u104 104),Z1712,Z1712⟩,(R u113 Z2713 113),(R (R (R (R Z4752 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z6504 u40 40) u104 104),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1968,(R (R Z7539 u40 40) u104 104),Z1968,Z1968⟩,(R (R Z2891 u88 88) u104 104),(R (R (R (R Z5079 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5366 u20 20) u84 84),Z141,Z141⟩,⟨Z1321,(R (R (R Z6821 u40 40) u88 88) u104 104),Z1321,Z1321⟩,⟨(R u45 Z2298 45),(R (R Z7797 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3328⟩,⟨⟨Z361,Z6074,Z361,Z361⟩,⟨(R (R Z1465 u84 84) u124 124),Z7130,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u49 Z2532 49),Z3706⟩,⟨⟨Z575,(R Z6324 u80 80),Z575,Z575⟩,⟨Z1765,(R (R Z7411 u80 80) u88 88),Z1765,Z1765⟩,Z2762,(R (R Z4789 u20 20) u84 84)⟩,⟨⟨(R u93 Z1070 93),Z6560,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R (R Z7608 u40 40) u104 104),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,(R u60 Z2962 60),(R (R Z5104 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5138 u14 14) u78 78),Z35,Z35⟩,⟨Z1146,(R (R Z6616 u40 40) u104 104),Z1146,Z1146⟩,⟨Z2185,(R (R Z7684 u64 64) u88 88),Z2185,Z2185⟩,(R u60 Z3054 60)⟩,⟨⟨Z194,Z5577,Z194,Z194⟩,⟨Z1360,Z6871,Z1360,Z1360⟩,⟨(R u45 Z2331 45),Z7821,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3488⟩,⟨⟨Z455,Z6162,Z455,Z455⟩,⟨Z1500,(R (R (R Z7194 u40 40) u80 80) u104 104),Z1500,Z1500⟩,(R u49 Z2590 49),Z3811⟩,⟨⟨Z611,Z6388,Z611,Z611⟩,⟨Z1848,(R Z7447 u80 80),Z1848,Z1848⟩,Z2787,(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5188 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),(R Z6698 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u107 Z2233 107),Z7716,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z285,Z5980,Z285,Z285⟩,⟨Z1401,Z6989,Z1401,Z1401⟩,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3551⟩,⟨⟨(R Z508 u78 78),Z6218,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1606,(R (R Z7267 u40 40) u104 104),Z1606,Z1606⟩,(R Z2651 u20 20),Z3878⟩,⟨⟨(R u15 Z785 15),Z6442,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u109 Z1906 109),(R (R Z7473 u64 64) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2841,Z4991⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5341 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1226 u20 20),(R (R Z6771 u40 40) u104 104),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u60 Z2262 60),Z7751,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3305⟩,⟨⟨Z332,(R Z6026 u64 64),Z332,Z332⟩,⟨(R u60 Z1426 60),(R Z7079 u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2515 113),Z3639⟩,⟨⟨(R u107 Z558 107),(R Z6294 u80 80),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1735 u33 33),(R (R Z7354 u40 40) u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2731,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6520,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1973 u104 104),(R (R Z7543 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2921 113),(R (R (R (R Z5086 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5373 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1335,Z6832,Z1335,Z1335⟩,⟨(R u109 Z2314 109),(R (R Z7801 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339⟩,⟨⟨Z370,Z6094,Z370,Z370⟩,⟨(R u93 Z1484 93),(R (R Z7145 u40 40) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2552 113),Z3756⟩,⟨⟨Z579,(R Z6344 u80 80),Z579,Z579⟩,⟨(R u107 Z1800 107),(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),(R u107 Z1800 107),(R u107 Z1800 107)⟩,Z2769,Z4801⟩,⟨⟨(R u93 Z1083 93),(R (R Z6570 u40 40) u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2151,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2151,Z2151⟩,Z2989,(R (R Z5111 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5118 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,Z6588,Z1107,Z1107⟩,⟨Z2164,(R (R (R Z7652 u40 40) u88 88) u104 104),Z2164,Z2164⟩,(R Z2994 u124 124)⟩,⟨⟨Z176,(R (R Z5398 u20 20) u84 84),Z176,Z176⟩,⟨Z1347,Z6845,Z1347,Z1347⟩,⟨(R u109 Z2319 109),(R (R Z7806 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z6112 u80 80),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1489 93),Z7152,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2557 113),Z3764⟩,⟨⟨Z584,Z6358,Z584,Z584⟩,⟨Z1821,(R Z7434 u80 80),Z1821,Z1821⟩,Z2775,Z4824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5146 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,(R (R (R Z6626 u40 40) u64 64) u104 104),Z1158,Z1158⟩,⟨(R u107 Z2219 107),Z7699,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z232 65),Z5721,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1376,(R (R Z6934 u80 80) u88 88),Z1376,Z1376⟩,⟨(R u109 Z2356 109),(R Z7832 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3498⟩,⟨⟨Z483,Z6180,Z483,Z483⟩,⟨(R u29 Z1507 29),(R (R Z7219 u40 40) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2605 113),Z3830⟩,⟨⟨(R Z616 u80 80),(R Z6398 u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1859,(R Z7458 u80 80),Z1859,Z1859⟩,(R u39 Z2803 39),(R (R Z4940 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z5317 u20 20) u84 84),Z87,Z87⟩,⟨Z1204,(R (R Z6723 u40 40) u104 104),Z1204,Z1204⟩,⟨(R u107 Z2239 107),(R (R Z7733 u40 40) u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3196⟩,⟨⟨(R Z295 u78 78),Z5994,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1407,(R (R Z7013 u40 40) u104 104),Z1407,Z1407⟩,(R Z2484 u80 80),Z3581⟩,⟨⟨(R u15 Z513 15),Z6242,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1645,Z7290,Z1645,Z1645⟩,(R Z2677 u84 84),Z3884⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R (R Z6464 u40 40) u88 88) u104 104),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1945 u40 40),(R Z7505 u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z2865 u40 40) u64 64),Z5040⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5354 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z6785 u40 40) u80 80) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2275 107),(R (R Z7772 u40 40) u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6046,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1442,(R Z7115 u88 88),Z1442,Z1442⟩,(R u49 Z2525 49),Z3649⟩,⟨⟨Z568,(R Z6306 u80 80),Z568,Z568⟩,⟨Z1755,(R (R Z7373 u40 40) u104 104),Z1755,Z1755⟩,Z2744,(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z981,Z6534,Z981,Z981⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R Z7570 u40 40) u88 88) u104 104),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,(R u113 Z2939 113),(R (R Z5092 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5125 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,(R (R Z6602 u40 40) u104 104),Z1128,Z1128⟩,⟨Z2177,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2177,Z2177⟩,Z2999⟩,⟨⟨Z185,(R (R Z5413 u20 20) u84 84),Z185,Z185⟩,⟨Z1353,(R (R Z6856 u40 40) u104 104),Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R (R Z7810 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3422⟩,⟨⟨(R u1 Z408 1),Z6130,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z7161,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2577 49),Z3773⟩,⟨⟨Z595,Z6366,Z595,Z595⟩,⟨Z1828,(R Z7438 u80 80),Z1828,Z1828⟩,Z2780,(R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5160 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1187,Z6644,Z1187,Z1187⟩,⟨(R u107 Z2223 107),(R (R Z7707 u40 40) u104 104),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u60 Z3072 60)⟩,⟨⟨Z247,Z5954,Z247,Z247⟩,⟨Z1388,(R (R Z6951 u40 40) u104 104),Z1388,Z1388⟩,⟨(R u109 Z2361 109),Z7843,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3506⟩,⟨⟨Z495,Z6192,Z495,Z495⟩,⟨(R u93 Z1530 93),Z7245,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2615 113),Z3861⟩,⟨⟨(R u15 Z729 15),Z6416,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1866 u104 104),(R (R (R Z7463 u40 40) u80 80) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z2834 u103 103) u127 127),(R (R Z4947 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5328 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1211,(R Z6749 u80 80),Z1211,Z1211⟩,⟨(R u60 Z2254 60),(R (R Z7741 u40 40) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3207⟩,⟨⟨Z300,Z6012,Z300,Z300⟩,⟨Z1411,Z7019,Z1411,Z1411⟩,(R u49 Z2490 49),Z3614⟩,⟨⟨(R Z536 u43 43),(R (R Z6264 u40 40) u104 104),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7300 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2681,Z4740⟩,⟨⟨Z927,Z6496,Z927,Z927⟩,⟨Z1957,Z7532,Z1957,Z1957⟩,Z2877,(R (R (R (R Z5076 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5361 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R Z6790 u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2283,Z7776,Z2283,Z2283⟩,Z3320⟩,⟨⟨Z356,Z6062,Z356,Z356⟩,⟨(R Z1462 u124 124),Z7125,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2529 49),Z3684⟩,⟨⟨Z572,(R Z6316 u80 80),Z572,Z572⟩,⟨(R Z1761 u97 97),(R (R (R Z7403 u40 40) u80 80) u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2753,(R (R Z4785 u20 20) u84 84)⟩,⟨⟨(R Z988 u81 81),Z6544,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u109 Z2115 109),(R (R Z7605 u40 40) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z2957 60),(R (R Z5098 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5133 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),(R (R Z6610 u40 40) u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2182,(R Z7671 u88 88),Z2182,Z2182⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z191 u84 84),Z5436,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1357,(R (R Z6860 u40 40) u104 104),Z1357,Z1357⟩,⟨(R u109 Z2328 109),(R (R (R Z7816 u40 40) u64 64) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462⟩,⟨⟨(R u65 Z441 65),Z6142,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z7183,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2587 49),Z3795⟩,⟨⟨Z605,Z6376,Z605,Z605⟩,⟨Z1838,(R Z7444 u80 80),Z1838,Z1838⟩,Z2784,(R (R Z4910 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5176 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,Z6680,Z1194,Z1194⟩,⟨(R u107 Z2230 107),Z7712,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z273 u14 14),Z5968,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1394,(R (R Z6984 u40 40) u104 104),Z1394,Z1394⟩,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3546⟩,⟨⟨Z505,(R (R Z6204 u40 40) u104 104),Z505,Z505⟩,⟨(R u93 Z1580 93),Z7262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2628,Z3874⟩,⟨⟨(R u15 Z782 15),Z6432,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R Z1870 u104 104),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z2838 u103 103) u127 127),Z4967⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5335 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1221,Z6759,Z1221,Z1221⟩,⟨(R u60 Z2258 60),(R (R Z7746 u40 40) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z6020,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u60 Z1420 60),(R (R Z7070 u80 80) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2508 113),Z3620⟩,⟨⟨(R u107 Z547 107),Z6280,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1723,(R (R Z7345 u40 40) u104 104),Z1723,Z1723⟩,(R u113 Z2714 113),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6508,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1969,(R (R Z7540 u40 40) u104 104),Z1969,Z1969⟩,(R (R Z2892 u88 88) u104 104),(R (R (R (R Z5081 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨Z159,(R (R Z5368 u20 20) u84 84),Z159,Z159⟩,⟨Z1322,(R Z6822 u88 88),Z1322,Z1322⟩,⟨(R u45 Z2299 45),(R (R Z7798 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3331⟩,⟨⟨Z364,Z6084,Z364,Z364⟩,⟨(R u29 Z1469 29),Z7131,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2549 113),Z3708⟩,⟨⟨Z576,(R Z6326 u80 80),Z576,Z576⟩,⟨(R u39 Z1772 39),(R (R (R Z7415 u40 40) u80 80) u104 104),(R u39 Z1772 39),(R u39 Z1772 39)⟩,Z2763,(R (R Z4794 u20 20) u84 84)⟩,⟨⟨(R u93 Z1076 93),Z6562,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,(R (R Z7609 u40 40) u104 104),Z2136,Z2136⟩,Z2978,(R (R Z5105 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5139 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1147 u88 88),(R (R Z6618 u40 40) u104 104),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2186,Z7688,Z2186,Z2186⟩,(R u60 Z3055 60)⟩,⟨⟨(R u1 Z195 1),Z5587,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1363,Z6875,Z1363,Z1363⟩,⟨(R u45 Z2332 45),(R Z7822 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3489⟩,⟨⟨Z459,Z6170,Z459,Z459⟩,⟨(R u29 Z1501 29),(R Z7195 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2591 49),Z3816⟩,⟨⟨(R Z612 u80 80),Z6390,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1852,(R Z7450 u80 80),Z1852,Z1852⟩,(R u63 (R u39 Z2795 39) 63),(R (R Z4916 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5313 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),Z6704,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u107 Z2235 107),Z7720,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z286,(R Z5982 u88 88),Z286,Z286⟩,⟨Z1402,Z6995,Z1402,Z1402⟩,Z2467,Z3555⟩,⟨⟨Z509,Z6224,Z509,Z509⟩,⟨Z1623,(R (R Z7269 u40 40) u104 104),Z1623,Z1623⟩,Z2660,Z3880⟩,⟨⟨(R u15 Z786 15),(R Z6446 u64 64),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u109 Z1917 109),(R Z7476 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2844,Z5000⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5345 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1227 u20 20),Z6772,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u107 Z2269 107),Z7755,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3306⟩,⟨⟨(R Z347 u79 79),Z6030,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u60 Z1429 60),(R (R Z7087 u40 40) u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3641⟩,⟨⟨(R Z559 u79 79),(R Z6296 u80 80),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1736 u33 33),(R (R Z7362 u40 40) u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2734,(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6522,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1974 u104 104),(R (R Z7544 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2927 113),(R (R Z5088 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5375 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1336,Z6839,Z1336,Z1336⟩,⟨(R u109 Z2315 109),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3341⟩,⟨⟨Z380,(R Z6098 u64 64),Z380,Z380⟩,⟨(R u93 Z1485 93),(R (R Z7146 u40 40) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2553 113),Z3758⟩,⟨⟨Z580,(R (R Z6346 u64 64) u80 80),Z580,Z580⟩,⟨(R u107 Z1811 107),(R (R Z7427 u80 80) u88 88),(R u107 Z1811 107),(R u107 Z1811 107)⟩,Z2771,Z4804⟩,⟨⟨(R u93 Z1088 93),(R (R Z6572 u40 40) u104 104),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2152,(R Z7636 u88 88),Z2152,Z2152⟩,Z2990,(R (R Z5113 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5120 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z6590,Z1108,Z1108⟩,⟨Z2171,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2171,Z2171⟩,(R Z2995 u124 124)⟩,⟨⟨Z178,(R (R Z5399 u20 20) u84 84),Z178,Z178⟩,⟨Z1348,(R (R Z6848 u40 40) u104 104),Z1348,Z1348⟩,⟨(R u109 Z2320 109),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z6114,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1490 93),Z7155,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2558 113),Z3765⟩,⟨⟨Z585,Z6360,Z585,Z585⟩,⟨Z1822,(R Z7435 u80 80),Z1822,Z1822⟩,Z2776,Z4831⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5148 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R (R (R Z6628 u40 40) u64 64) u104 104),Z1167,Z1167⟩,⟨(R u107 Z2220 107),Z7702,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u65 Z233 65),Z5736,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,(R (R (R Z6938 u40 40) u80 80) u104 104),Z1380,Z1380⟩,⟨(R u109 Z2357 109),Z7840,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3500⟩,⟨⟨(R Z485 u14 14),Z6182,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u29 Z1509 29),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2612 113),Z3854⟩,⟨⟨(R Z617 u80 80),(R Z6402 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1860,(R (R Z7460 u64 64) u80 80),Z1860,Z1860⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z4941 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5318 u20 20) u84 84),Z88,Z88⟩,⟨Z1205,(R (R Z6740 u40 40) u104 104),Z1205,Z1205⟩,⟨(R u107 Z2240 107),Z7734,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3197⟩,⟨⟨(R Z297 u78 78),(R (R Z5998 u40 40) u104 104),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1408,(R (R (R Z7015 u40 40) u64 64) u104 104),Z1408,Z1408⟩,(R (R Z2485 u80 80) u104 104),Z3589⟩,⟨⟨(R u15 Z517 15),Z6254,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7291 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R (R Z2678 u84 84) u124 124),Z3885⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6468 u88 88),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1946 u40 40),(R (R Z7514 u40 40) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2867,(R (R (R (R Z5073 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5356 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R Z6786 u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2277 107),(R (R Z7773 u40 40) u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z353,Z6048,Z353,Z353⟩,⟨Z1445,(R (R Z7120 u40 40) u104 104),Z1445,Z1445⟩,(R u49 Z2526 49),Z3651⟩,⟨⟨Z569,(R Z6308 u80 80),Z569,Z569⟩,⟨Z1756,(R (R Z7374 u40 40) u104 104),Z1756,Z1756⟩,Z2748,(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6536,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z7589 u40 40) u104 104),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,Z2942,(R (R Z5093 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5127 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,(R (R Z6604 u40 40) u104 104),Z1139,Z1139⟩,⟨Z2178,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z2178,Z2178⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R Z188 u84 84),Z5421,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1354,(R (R Z6857 u40 40) u104 104),Z1354,Z1354⟩,⟨(R u109 Z2324 109),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3424⟩,⟨⟨(R u1 Z420 1),Z6134,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1494 93),(R Z7173 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2578 49),Z3774⟩,⟨⟨Z599,Z6368,Z599,Z599⟩,⟨Z1832,(R Z7441 u80 80),Z1832,Z1832⟩,Z2781,(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5161 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1190,Z6648,Z1190,Z1190⟩,⟨(R u107 Z2224 107),(R (R Z7709 u40 40) u104 104),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z263,Z5960,Z263,Z263⟩,⟨Z1390,Z6952,Z1390,Z1390⟩,⟨(R u109 Z2363 109),(R Z7852 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3540⟩,⟨⟨Z499,Z6194,Z499,Z499⟩,⟨(R u93 Z1531 93),(R (R Z7249 u40 40) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2616 113),Z3866⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),(R (R Z6418 u40 40) u104 104),(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨(R Z1867 u104 104),(R (R (R Z7464 u40 40) u80 80) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2835 u127 127),(R (R Z4950 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5329 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1215,Z6753,Z1215,Z1215⟩,⟨Z2255,(R (R Z7742 u40 40) u104 104),Z2255,Z2255⟩,Z3208⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z6014,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1412,Z7024,Z1412,Z1412⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3615⟩,⟨⟨Z541,Z6272,Z541,Z541⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7302 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2682 49),Z4742⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6498,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1960,Z7533,Z1960,Z1960⟩,(R (R Z2889 u88 88) u104 104),(R (R (R (R Z5077 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5363 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1304 u81 81),(R (R Z6798 u40 40) u104 104),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2286,Z7779,Z2286,Z2286⟩,Z3325⟩,⟨⟨Z358,(R (R Z6070 u40 40) u104 104),Z358,Z358⟩,⟨(R (R Z1463 u84 84) u124 124),Z7126,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u49 Z2530 49),Z3686⟩,⟨⟨Z573,(R (R (R Z6318 u40 40) u80 80) u104 104),Z573,Z573⟩,⟨(R Z1762 u97 97),(R Z7406 u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2754,(R (R Z4787 u20 20) u84 84)⟩,⟨⟨Z1042,Z6554,Z1042,Z1042⟩,⟨(R u109 Z2116 109),(R (R Z7606 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z2958 60),(R (R Z5100 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5134 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),(R (R Z6612 u40 40) u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2183,(R Z7676 u88 88),Z2183,Z2183⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z192 u84 84),Z5469,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1358,(R (R (R Z6862 u40 40) u64 64) u104 104),Z1358,Z1358⟩,⟨Z2329,(R (R (R Z7817 u40 40) u64 64) u104 104),Z2329,Z2329⟩,Z3464⟩,⟨⟨(R u65 Z446 65),Z6148,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1498 93),Z7185,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2588 49),Z3799⟩,⟨⟨Z606,Z6384,Z606,Z606⟩,⟨Z1846,(R (R (R Z7445 u40 40) u80 80) u104 104),Z1846,Z1846⟩,Z2785,(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5183 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),Z6690,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u107 Z2231 107),Z7713,(R u107 Z2231 107),(R u107 Z2231 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z276,(R Z5970 u80 80),Z276,Z276⟩,⟨Z1395,Z6985,Z1395,Z1395⟩,(R (R Z2458 u47 47) u64 64),Z3547⟩,⟨⟨(R Z506 u78 78),Z6206,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1581 93),(R (R Z7265 u40 40) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u60 Z2642 60),Z3875⟩,⟨⟨(R u15 Z783 15),Z6434,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7468 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2839 u103 103) u127 127),Z4979⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5336 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1224 u20 20),(R Z6764 u80 80),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u60 Z2259 60),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z6022,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u60 Z1423 60),(R (R (R Z7074 u40 40) u80 80) u104 104),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2511 113),Z3632⟩,⟨⟨(R u107 Z548 107),Z6282,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1729,Z7346,Z1729,Z1729⟩,(R u113 Z2719 113),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z936,Z6516,Z936,Z936⟩,⟨(R Z1971 u104 104),(R (R Z7541 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u49 Z2895 49),(R (R (R (R Z5083 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5369 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1323,(R Z6826 u88 88),Z1323,Z1323⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z7799 u40 40) u104 104),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,Z3333⟩,⟨⟨Z365,Z6086,Z365,Z365⟩,⟨(R u29 Z1470 29),Z7138,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨Z577,(R Z6328 u80 80),Z577,Z577⟩,⟨(R (R Z1789 u33 33) u43 43),(R Z7419 u80 80),(R (R Z1789 u33 33) u43 43),(R (R Z1789 u33 33) u43 43)⟩,Z2764,(R (R Z4795 u20 20) u84 84)⟩,⟨⟨(R u93 Z1077 93),Z6564,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2138,(R (R (R Z7611 u40 40) u64 64) u104 104),Z2138,Z2138⟩,Z2979,(R (R Z5106 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5141 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,(R (R Z6620 u40 40) u104 104),Z1148,Z1148⟩,⟨Z2187,(R (R Z7689 u40 40) u104 104),Z2187,Z2187⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z221 65),Z5601,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,(R (R Z6893 u40 40) u104 104),Z1368,Z1368⟩,⟨(R u45 Z2334 45),Z7824,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3491⟩,⟨⟨Z475,(R Z6174 u80 80),Z475,Z475⟩,⟨(R u29 Z1502 29),(R Z7197 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2602 113),Z3823⟩,⟨⟨(R Z613 u80 80),Z6392,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1853,(R (R (R Z7453 u40 40) u80 80) u104 104),Z1853,Z1853⟩,(R u63 Z2796 63),(R (R Z4917 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5314 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R Z6706 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u107 Z2236 107),Z7721,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z289,Z5986,Z289,Z289⟩,⟨Z1404,(R (R Z7001 u40 40) u104 104),Z1404,Z1404⟩,Z2473,Z3559⟩,⟨⟨(R Z510 u78 78),(R Z6234 u80 80),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1629 u31 31) u64 64),(R (R (R Z7271 u40 40) u64 64) u104 104),(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,Z2666,Z3881⟩,⟨⟨(R u15 Z787 15),(R Z6452 u88 88),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7487 u64 64) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2847,Z5003⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5350 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),Z6774,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2270 107),(R (R Z7769 u40 40) u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3310⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z6034,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u60 Z1432 60),(R (R Z7099 u40 40) u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2522,Z3642⟩,⟨⟨Z565,(R Z6300 u80 80),Z565,Z565⟩,⟨(R Z1737 u33 33),Z7363,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2737,(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R Z962 u17 17),Z6524,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1976 u104 104),(R (R (R Z7545 u40 40) u64 64) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2928 113),(R (R Z5089 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5380 u20 20) u84 84),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1337,(R (R Z6840 u40 40) u104 104),Z1337,Z1337⟩,⟨(R u109 Z2316 109),(R (R Z7803 u40 40) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6102,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1486 93),(R (R Z7148 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2554 113),Z3759⟩,⟨⟨Z581,(R (R Z6348 u64 64) u80 80),Z581,Z581⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7429 u80 80) u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2772,Z4809⟩,⟨⟨Z1095,Z6576,Z1095,Z1095⟩,⟨Z2156,(R Z7637 u88 88),Z2156,Z2156⟩,Z2991,(R (R Z5115 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5122 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,Z6594,Z1111,Z1111⟩,⟨Z2175,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2175,Z2175⟩,(R Z2996 u124 124)⟩,⟨⟨Z180,(R (R Z5401 u20 20) u84 84),Z180,Z180⟩,⟨Z1349,Z6849,Z1349,Z1349⟩,⟨(R u109 Z2321 109),(R (R Z7808 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z6118,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1491 93),Z7156,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2575,Z3767⟩,⟨⟨Z593,Z6362,Z593,Z593⟩,⟨Z1826,(R (R (R Z7436 u40 40) u80 80) u104 104),Z1826,Z1826⟩,Z2777,Z4836⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5150 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1172 u31 31),Z6636,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u107 Z2221 107),(R (R Z7705 u40 40) u104 104),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z239 65),Z5772,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1382 u31 31),(R Z6941 u80 80),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2358 109),(R Z7841 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3503⟩,⟨⟨Z488,(R Z6186 u88 88),Z488,Z488⟩,⟨(R u93 Z1527 93),(R (R Z7240 u40 40) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2613 113),Z3858⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6408,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1864,(R (R (R Z7461 u40 40) u80 80) u104 104),Z1864,Z1864⟩,Z2817,(R (R Z4942 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5323 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1209,Z6745,Z1209,Z1209⟩,⟨(R u107 Z2241 107),Z7735,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3198⟩,⟨⟨(R Z298 u78 78),(R (R Z6000 u40 40) u104 104),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1409,Z7016,Z1409,Z1409⟩,(R (R Z2486 u80 80) u104 104),Z3596⟩,⟨⟨(R u15 Z518 15),Z6258,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1654 u88 88),(R Z7296 u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2679 u84 84) u124 124),Z3886⟩,⟨⟨(R Z908 u17 17),(R Z6480 u88 88),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1948 u40 40),(R (R Z7523 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2868,(R (R (R (R Z5074 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5358 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R Z6787 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2279,(R (R Z7774 u40 40) u104 104),Z2279,Z2279⟩,Z3317⟩,⟨⟨Z354,(R Z6054 u88 88),Z354,Z354⟩,⟨Z1451,Z7121,Z1451,Z1451⟩,(R u49 Z2527 49),Z3672⟩,⟨⟨Z570,(R Z6310 u80 80),Z570,Z570⟩,⟨(R Z1759 u97 97),(R (R (R Z7376 u40 40) u64 64) u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2749,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z6538 u40 40) u104 104),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z2107 u33 33) u43 43),Z7591,(R (R Z2107 u33 33) u43 43),(R (R Z2107 u33 33) u43 43)⟩,Z2946,(R (R Z5095 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5129 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z6606 u40 40) u104 104),Z1140,Z1140⟩,⟨Z2180,(R Z7667 u88 88),Z2180,Z2180⟩,(R u60 Z3003 60)⟩,⟨⟨Z189,Z5427,Z189,Z189⟩,⟨Z1355,(R (R Z6858 u40 40) u104 104),Z1355,Z1355⟩,⟨(R u109 Z2325 109),(R (R Z7812 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3427⟩,⟨⟨(R u65 Z434 65),(R (R Z6138 u40 40) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z7177,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2579 49),Z3793⟩,⟨⟨Z600,(R (R Z6370 u40 40) u104 104),Z600,Z600⟩,⟨Z1833,(R Z7442 u80 80),Z1833,Z1833⟩,Z2782,(R (R Z4907 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5163 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1191,Z6662,Z1191,Z1191⟩,⟨(R u107 Z2225 107),(R (R Z7710 u40 40) u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z271 u14 14),Z5962,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1391,(R (R (R Z6974 u40 40) u88 88) u104 104),Z1391,Z1391⟩,(R u109 (R u107 Z2409 107) 109),Z3543⟩,⟨⟨Z500,Z6198,Z500,Z500⟩,⟨(R u93 Z1533 93),(R (R Z7257 u40 40) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2617 113),Z3868⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),(R (R Z6420 u40 40) u104 104),(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨Z1868,(R (R (R Z7465 u40 40) u80 80) u104 104),Z1868,Z1868⟩,(R Z2836 u103 103),Z4955⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5330 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1216,(R (R Z6756 u40 40) u104 104),Z1216,Z1216⟩,⟨(R u60 Z2256 60),(R (R Z7743 u40 40) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3209⟩,⟨⟨(R u39 Z310 39),Z6016,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1413,Z7028,Z1413,Z1413⟩,(R u113 Z2506 113),Z3618⟩,⟨⟨(R u107 Z542 107),Z6276,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7312 u40 40) u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2708 113),Z4744⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6500,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1967,Z7536,Z1967,Z1967⟩,(R (R Z2890 u88 88) u104 104),(R (R (R (R Z5078 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨Z139,(R (R Z5364 u20 20) u84 84),Z139,Z139⟩,⟨Z1307,(R (R Z6810 u40 40) u104 104),Z1307,Z1307⟩,⟨(R Z2294 u124 124),Z7784,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3327⟩,⟨⟨Z359,(R (R Z6072 u40 40) u104 104),Z359,Z359⟩,⟨(R (R Z1464 u84 84) u124 124),Z7128,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u49 Z2531 49),Z3688⟩,⟨⟨Z574,(R (R (R Z6320 u40 40) u80 80) u104 104),Z574,Z574⟩,⟨(R Z1763 u97 97),(R Z7408 u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2757,(R (R Z4788 u20 20) u84 84)⟩,⟨⟨(R u29 Z1044 29),Z6558,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R (R Z7607 u40 40) u104 104),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,(R u60 Z2959 60),(R (R Z5103 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5136 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1145 u88 88),(R (R Z6614 u40 40) u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2184,(R Z7679 u88 88),Z2184,Z2184⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z193 u84 84),Z5544,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1359,Z6863,Z1359,Z1359⟩,⟨(R u45 Z2330 45),Z7820,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨(R u65 Z447 65),Z6158,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),(R Z7191 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2589 49),Z3800⟩,⟨⟨Z607,Z6386,Z607,Z607⟩,⟨Z1847,(R Z7446 u80 80),Z1847,Z1847⟩,Z2786,(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5185 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),Z6694,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u107 Z2232 107),Z7715,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3158⟩,⟨⟨Z277,Z5974,Z277,Z277⟩,⟨Z1396,Z6986,Z1396,Z1396⟩,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3550⟩,⟨⟨(R Z507 u78 78),Z6210,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1590 93),(R (R Z7266 u40 40) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u60 Z2645 60),Z3876⟩,⟨⟨(R u15 Z784 15),Z6438,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u109 Z1905 109),(R Z7471 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2840,Z4980⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5340 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1225,Z6768,Z1225,Z1225⟩,⟨(R u60 Z2261 60),Z7748,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3304⟩,⟨⟨Z329,Z6024,Z329,Z329⟩,⟨Z1425,(R Z7078 u80 80),Z1425,Z1425⟩,(R u113 Z2512 113),Z3633⟩,⟨⟨(R u107 Z554 107),(R Z6290 u64 64),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1730,Z7353,Z1730,Z1730⟩,(R u113 Z2726 113),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6518,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1972 u104 104),(R (R Z7542 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u49 Z2907 49),(R (R (R (R Z5084 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5371 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1327,(R (R Z6831 u40 40) u104 104),Z1327,Z1327⟩,⟨(R u109 Z2313 109),(R (R Z7800 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3335⟩,⟨⟨Z367,Z6090,Z367,Z367⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z7139,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,(R u113 Z2551 113),Z3735⟩,⟨⟨Z578,(R Z6338 u80 80),Z578,Z578⟩,⟨(R u107 Z1799 107),(R Z7420 u80 80),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2768,Z4799⟩,⟨⟨(R u93 Z1082 93),(R Z6566 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2150,Z7624,Z2150,Z2150⟩,Z2982,(R (R Z5108 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5143 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1154,(R (R Z6622 u40 40) u104 104),Z1154,Z1154⟩,⟨(R u107 Z2217 107),(R (R Z7697 u40 40) u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z226 65),Z5606,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,Z6895,Z1369,Z1369⟩,⟨(R u45 Z2335 45),Z7830,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3495⟩,⟨⟨(R Z480 u14 14),(R Z6176 u80 80),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u29 Z1504 29),(R Z7199 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2603 113),Z3826⟩,⟨⟨(R Z614 u80 80),Z6394,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1854,(R Z7454 u80 80),Z1854,Z1854⟩,(R u39 Z2797 39),(R (R Z4919 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5315 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R Z6710 u64 64),Z1200,Z1200⟩,⟨(R u107 Z2237 107),Z7724,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z292,Z5988,Z292,Z292⟩,⟨Z1405,(R (R Z7009 u40 40) u104 104),Z1405,Z1405⟩,(R Z2482 u104 104),Z3572⟩,⟨⟨(R Z511 u78 78),Z6238,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1630 u31 31) u64 64),Z7275,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R Z2675 u124 124),Z3882⟩,⟨⟨Z794,(R Z6460 u88 88),Z794,Z794⟩,⟨Z1924,(R (R Z7493 u40 40) u104 104),Z1924,Z1924⟩,Z2853,Z5005⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5352 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1278 u17 17),(R Z6782 u80 80),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u107 Z2272 107),(R (R Z7770 u40 40) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z6038,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R Z1434 u20 20),(R (R (R Z7110 u40 40) u88 88) u104 104),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u49 Z2523 49),Z3644⟩,⟨⟨Z566,(R (R Z6302 u80 80) u88 88),Z566,Z566⟩,⟨Z1749,Z7364,Z1749,Z1749⟩,Z2742,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z979,Z6528,Z979,Z979⟩,⟨(R u39 Z1996 39),Z7546,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2933 113),(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨Z172,(R (R Z5383 u20 20) u84 84),Z172,Z172⟩,⟨Z1344,Z6841,Z1344,Z1344⟩,⟨(R u109 Z2317 109),(R (R Z7804 u40 40) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6106,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1487 93),(R (R Z7149 u40 40) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2555 113),Z3762⟩,⟨⟨Z582,Z6350,Z582,Z582⟩,⟨Z1818,(R (R Z7430 u80 80) u88 88),Z1818,Z1818⟩,Z2773,Z4815⟩,⟨⟨Z1098,Z6584,Z1098,Z1098⟩,⟨Z2160,(R Z7641 u88 88),Z2160,Z2160⟩,Z2992,(R (R Z5116 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25390 ok25390)
