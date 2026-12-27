import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s23901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527172381168909221904) (lf 57349) (lf 57349)) (node (lf 8117414155484147122316) (lf 738672810515529750) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512007) (lf 127555697705016) (lf 13490512007) (lf 13490512007)) (lf 860233)) (node (node (lf 684626317392527492) (lf 7084369465202851627036) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328842320922066958) (lf 1130531063107223622) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 990904631520952460) (lf 8560181053094384680996) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577880275)) (node (node (lf 96217938911367) (lf 112161729380396) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 9002758780282980319240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729175) (lf 140751984590928) (lf 729175) (lf 729175)) (lf 3457297)) (node (node (lf 100615985504407) (lf 123158993305676) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056383) (lf 1153051256375050252) (lf 2056383) (lf 2056383)) (lf 1843297) (lf 3539291))) (node (node (node (lf 4630585349) (lf 7379400274593406222360) (lf 4630585349) (lf 4630585349)) (node (lf 125356406571173) (lf 16846225512) (lf 125356406571173) (lf 125356406571173)) (node (lf 48933166964745) (lf 134153707094086) (lf 48933166964745) (lf 48933166964745)) (lf 62129722466349)) (node (node (lf 24740957888523) (lf 131951865233436) (lf 24740957888523) (lf 24740957888523)) (node (lf 12953444497) (lf 1130538760896692312) (lf 12953444497) (lf 12953444497)) (node (lf 44535388905489) (lf 882806687403638840) (lf 44535388905489) (lf 44535388905489)) (lf 135805928259766)) (node (node (lf 9731956873) (lf 131953073193006) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 8560181037701221892104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709622395033) (lf 3408159)) (node (node (lf 7896026205551489900678) (lf 747682759421771784) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559197) (lf 134150351650836) (lf 12953559197) (lf 12953559197)) (lf 1594336947366314084) (lf 3285391))) (node (node (node (lf 13221798021) (lf 8264961083723387158552) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 1130504672680280102) (lf 7046750217) (lf 7046750217)) (node (lf 119310502125705) (lf 135255500439656) (lf 119310502125705) (lf 119310502125705)) (lf 62129856929839)) (node (node (lf 95118293082253) (lf 100066161770526) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 78074452492296) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 8707908139066776682552) (lf 16309182611) (lf 16309182611)) (lf 1007731)) (node (node (lf 1946361877) (lf 7527136373262611120182) (lf 1946361877) (lf 1946361877)) (node (lf 3825639449) (lf 6051207673089068548108) (lf 3825639449) (lf 3825639449)) (lf 2056413) (lf 3359031)) (node (node (lf 10330573028832560971784) (lf 140754333794312) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819226783) (lf 10066984982) (lf 12819226783) (lf 12819226783)) (lf 16443580645) (lf 7895891089861657165840))) (node (node (node (lf 11208351879) (lf 7084261378811794538524) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 1130537659237564472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663115) (lf 9002758795676143108132) (lf 1663115) (lf 1663115)) (lf 1657386792662171728)) (node (node (lf 25840603750411) (lf 131951999451166) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 134149546344456) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1153040265016705092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326211)) (node (node (lf 810733705035423876) (lf 109964048269376) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105565532881048) (lf 7969732107153134878732) (lf 105565532881048) (lf 105565532881048)) (lf 761933) (lf 3211591)) (node (node (lf 237595) (lf 1130494775464869902) (lf 237595) (lf 237595)) (node (lf 5167980613) (lf 127554355527716) (lf 5167980613) (lf 5167980613)) (lf 16040927463) (lf 94567664025616)))) (node (node (node (node (lf 1161938600137375748) (lf 109960827043856) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10551960982613777399830) (lf 11141341222) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14430036103) (lf 17181376568) (lf 14430036103) (lf 14430036103)) (lf 1080992019110461640)) (node (node (lf 900803498022609030) (lf 100066027552796) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745452175) (lf 138003205521488) (lf 11745452175) (lf 11745452175)) (node (lf 16040681671) (lf 8560262117887677497380) (lf 16040681671) (lf 16040681671)) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 1409068) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505339063) (lf 7969822176946659196936) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401625) (lf 140753326932048) (lf 5973401625) (lf 5973401625)) (lf 3162391)) (node (node (lf 118209782161559) (lf 1671244) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 135249460641806) (lf 2056363) (lf 2056363)) (lf 1585320401457348688) (lf 3440993))) (node (node (node (lf 2483200005) (lf 7895981166252251250712) (lf 2483200005) (lf 2483200005)) (node (lf 3691372583) (lf 16375832692) (lf 3691372583) (lf 3691372583)) (node (lf 44535120437257) (lf 15570108496) (lf 44535120437257) (lf 44535120437257)) (lf 132507057873069)) (node (node (lf 24740957888517) (lf 7527046288075924013086) (lf 24740957888517) (lf 24740957888517)) (node (lf 16174817453) (lf 140753058881640) (lf 16174817453) (lf 16174817453)) (node (lf 62128917192777) (lf 1153029269094957112) (lf 62128917192777) (lf 62128917192777)) (lf 7986913369)) (node (node (lf 1543675923) (lf 8265006135112823734324) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 1044909887320621064) (lf 35737953558581) (lf 35737953558581)) (lf 119311374549144) (lf 3178789)) (node (node (lf 31337759301653) (lf 137997836746760) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 7969732111551181389844) (lf 1564735) (lf 1564735)) (lf 1925351) (lf 3506547))) (node (node (node (lf 2617319431) (lf 7896107267041817853976) (lf 2617319431) (lf 2617319431)) (node (lf 7046897673) (lf 1130533259983028262) (lf 7046897673) (lf 7046897673)) (node (lf 128106595131529) (lf 17181802604) (lf 128106595131529) (lf 128106595131529)) (lf 16175194347)) (node (node (lf 112710479093893) (lf 105563719991326) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 82472499068936) (lf 1482805) (lf 1482805)) (node (lf 7852466197) (lf 1153051259327840312) (lf 7852466197) (lf 7852466197)) (lf 17248944352)) (node (node (lf 83417800140907063963435012) (lf 7527172402059630149686) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532537) (lf 108861046964236) (lf 532537) (lf 532537)) (lf 2056415) (lf 3375425)) (node (node (lf 119307280507017) (lf 10403020812) (lf 119307280507017) (lf 119307280507017)) (node (lf 1441187619047702584) (lf 134150485868566) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676933) (lf 6641530507245635469328))) (node (node (node (lf 13356032135) (lf 86871887822876) (lf 13356032135) (lf 13356032135)) (node (lf 12684992677) (lf 972885282054144068) (lf 12684992677) (lf 12684992677)) (node (lf 51132727140421) (lf 7969822192339821985828) (lf 51132727140421) (lf 51132727140421)) (lf 141303419363565)) (node (node (lf 9961448981879765196806) (lf 7084360466799689891884) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702859460757) (lf 6789140484234552836104) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 1044943972181082182) (lf 135804250415303) (lf 135804250415303)) (lf 3547567)) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (node (lf 1007677) (lf 9002749775282748817420) (lf 1007677) (lf 1007677)) (lf 15101304989) (lf 3293515)) (node (node (lf 1269907) (lf 140754333843470) (lf 1269907) (lf 1269907)) (node (lf 125358017413317) (lf 135250937036836) (lf 125358017413317) (lf 125358017413317)) (lf 16577847527) (lf 7527082309176361648144)))) (node (node (node (node (lf 1138823) (lf 112159850332176) (lf 1138823) (lf 1138823)) (node (lf 999903581552459926) (lf 13154607172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 127556503011396) (lf 44535120453701) (lf 44535120453701)) (lf 7449976939)) (node (node (lf 9597722763) (lf 105563585773596) (lf 9597722763) (lf 9597722763)) (node (lf 16040452239) (lf 138005219033168) (lf 16040452239) (lf 16040452239)) (node (lf 130856783528134) (lf 8560118003799113007142) (lf 130856783528134) (lf 130856783528134)) (lf 134706416615604)) (node (node (lf 44531361898505) (lf 8265006131814288850990) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617327796375) (lf 1153022668803866632) (lf 100617327796375) (lf 100617327796375)) (node (lf 729161) (lf 1153049062452035672) (lf 729161) (lf 729161)) (lf 3424537)) (node (node (lf 100615985488007) (lf 1753174) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 675621313334919188) (lf 4362575925) (lf 4362575925)) (lf 141302345474265) (lf 3539297))) (node (node (node (lf 10000343173) (lf 95667712540696) (lf 10000343173) (lf 10000343173)) (node (lf 126455515504774) (lf 2097403) (lf 126455515504774) (lf 126455515504774)) (node (lf 57730333810761) (lf 2097232) (lf 57730333810761) (lf 57730333810761)) (lf 132507057627309)) (node (node (lf 86321394720907) (lf 8855220868584682405918) (lf 86321394720907) (lf 86321394720907)) (node (lf 131954281660588) (lf 1108016360619688046) (lf 131954281660588) (lf 131954281660588)) (node (lf 12396644407632368042000) (lf 1062950674377605176) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986683961)) (node (node (lf 12013723795) (lf 112162266251316) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 1153040260990173192) (lf 4362543159) (lf 4362543159)) (lf 778323) (lf 3326247)) (node (node (lf 48932092846103) (lf 1130531058946473992) (lf 48932092846103) (lf 48932092846103)) (node (lf 4228309039) (lf 140747421122580) (lf 4228309039) (lf 4228309039)) (lf 7315726437) (lf 3506553))) (node (node (node (lf 4764852231) (lf 112160387203096) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 140754334040102) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 17181868148) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040911023)) (node (node (lf 7526974222789667537028) (lf 109961766567966) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740197) (lf 91268592222216) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 8707755023276515573828) (lf 1761367) (lf 1761367)) (lf 141303352131776)) (node (node (lf 86321931657349) (lf 112162400469046) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107974297) (lf 129751768203276) (lf 101717107974297) (lf 101717107974297)) (lf 1728667) (lf 3506497)) (node (node (lf 119309428007061) (lf 1130504670935449612) (lf 119309428007061) (lf 119309428007061)) (node (lf 175926223011896) (lf 140747555340310) (lf 175926223011896) (lf 175926223011896)) (lf 15369543845) (lf 6346391609265000529936))) (node (node (node (lf 4899151881) (lf 94568469331996) (lf 4899151881) (lf 4899151881)) (node (lf 15906218125) (lf 1130533261996294212) (lf 15906218125) (lf 15906218125)) (node (lf 59928551661581) (lf 9076626836764408348708) (lf 59928551661581) (lf 59928551661581)) (lf 17248952559)) (node (node (lf 87420906365063) (lf 7084369473998944649260) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759956) (lf 8707601867903835865096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 9002983994349209714758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 84023517546408279848181778) (lf 8855355999663247949896) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 94905178124558540946620442) (lf 828739302619283468) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510338079) (lf 3244369)) (node (node (lf 10478164998020038606868) (lf 1044920335634071572) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125358017388676) (lf 127554489745446) (lf 125358017388676) (lf 125358017388676)) (lf 16577781927) (lf 7084369458605781860368)))) (node (node (node (node (lf 1089541) (lf 131951059927056) (lf 1089541) (lf 1089541)) (node (lf 10773348927599370608644) (lf 1269840) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 48933703852103) (lf 17181474884) (lf 48933703852103) (lf 48933703852103)) (lf 9224444023324234301610)) (node (node (lf 13624270987) (lf 112160655638556) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 1130533263338471512) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 1153022670817132582) (lf 130856783495310) (lf 130856783495310)) (lf 7986896951)) (node (node (lf 1225023080250851336) (lf 109962840309806) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802505322647) (lf 8707745983091911983112) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288921) (lf 9076897090125446414440) (lf 6510288921) (lf 6510288921)) (lf 3473693)) (node (node (lf 6715326495144419672198) (lf 1130480481410842632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 108861583835156) (lf 4094074909) (lf 4094074909)) (lf 140752589668572) (lf 3244397))) (node (node (node (lf 11074117765) (lf 7379508360984463310872) (lf 11074117765) (lf 11074117765)) (node (lf 2617548809) (lf 1130512369127571492) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125765) (lf 135254426697816) (lf 119310502125765) (lf 119310502125765)) (lf 1080994218401956012)) (node (node (lf 112710479093899) (lf 7084369466302363254814) (lf 112710479093899) (lf 112710479093899)) (node (lf 131954281644176) (lf 76974940848136) (lf 131954281644176) (lf 131954281644176)) (node (lf 712787) (lf 8560262128882793775160) (lf 712787) (lf 712787)) (lf 7047159865)) (node (node (lf 15944596496403) (lf 131953475846196) (lf 15944596496403) (lf 15944596496403)) (node (lf 466999) (lf 78074720927756) (lf 466999) (lf 466999)) (lf 104576584825608356753915930) (lf 3457325)) (node (node (lf 48932092846089) (lf 1130537656016338952) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575599) (lf 91269531746326) (lf 12953575599) (lf 12953575599)) (lf 7852564549) (lf 3416479))) (node (node (node (lf 10134560903) (lf 131951596797976) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981860438154) (lf 1044936279022436408) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1486246156249423882) (lf 7305658340891777351716) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 62129856946257)) (node (node (lf 7527046286980976582788) (lf 112160789856286) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103916265447589) (lf 9127460872) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1098986069003206724) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 702645114753925252) (lf 131953610063926) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105565532897460) (lf 6125057699778824273932) (lf 105565532897460) (lf 105565532897460)) (lf 1810525) (lf 3195205)) (node (node (lf 972878684850667668) (lf 1130533258238197772) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17248559293) (lf 107763145932836) (lf 17248559293) (lf 17248559293)) (lf 7449927751) (lf 86871082516496))) (node (node (node (lf 84122371432581) (lf 7379508363183486566428) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049810471) (lf 140754334285892) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 8560172045895129923620) (lf 130306960629957) (lf 130306960629957)) (lf 1153054011731837160)) (node (node (lf 11745239183) (lf 8855301941074556616748) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 7231871349203642138632) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1044953867785797712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 87421443301523) (lf 131954818023496) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 7969876222341210996748) (lf 1548443) (lf 1548443)) (lf 15101321375) (lf 3359063)) (node (node (lf 846763051944411276) (lf 10403102742) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1468229558448218118) (lf 107764488110136) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 860263) (lf 7896071233846752313360))))) (node (node (node (node (node (lf 90117) (lf 7896107262643771342864) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 1044920335768289302) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 129754720993336) (lf 127008023060679) (lf 127008023060679)) (lf 132506789404873)) (node (node (lf 7379382255801213173892) (lf 7527091322972686172188) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328850567594852366) (lf 1130533262130511942) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062962225558880396) (lf 9002902910864219226148) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577880243)) (node (node (lf 10671480967) (lf 112161729380396) (lf 10671480967) (lf 10671480967)) (node (lf 101717107957927) (lf 1153012773199069192) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 1099005860212703312) (lf 5973401625) (lf 5973401625)) (lf 3522833)) (node (node (lf 118208171548823) (lf 123158993305676) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466539) (lf 90169483231246) (lf 1466539) (lf 1466539)) (lf 12986944728738600517712) (lf 3318163))) (node (node (node (lf 1409392645) (lf 85772107743256) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 15838961772) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 135253218738246) (lf 57729259986953) (lf 57729259986953)) (lf 13429734148749317144652)) (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174817455) (lf 1130533264412213352) (lf 16174817455) (lf 16174817455)) (node (lf 62128917192781) (lf 8560172056890246201400) (lf 62128917192781) (lf 62128917192781)) (lf 135805928128694)) (node (node (lf 9731940489) (lf 1425454) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 8707754990291166740488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123159866687688) (lf 3440927)) (node (node (lf 7896026205551422750854) (lf 828747552714588168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 135249863294996) (lf 12685058221) (lf 12685058221)) (lf 1892581) (lf 3375473))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (node (lf 3825508361) (lf 1130522264866586662) (lf 3825508361) (lf 3825508361)) (node (lf 128106595147913) (lf 17181769832) (lf 128106595147913) (lf 128106595147913)) (lf 62129856897071)) (node (node (lf 112710479126669) (lf 7527136360068471586846) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308936883) (lf 6789041405042750504968) (lf 16308936883) (lf 16308936883)) (node (lf 133055269986450) (lf 9003056044246666379320) (lf 133055269986450) (lf 133055269986450)) (lf 2056435)) (node (node (lf 3556974613) (lf 8265006136212335362102) (lf 3556974613) (lf 3556974613)) (node (lf 466997) (lf 90169349013516) (lf 466997) (lf 466997)) (lf 1810587) (lf 3424567)) (node (node (lf 84122774184073) (lf 1130481581190922252) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144030826654) (lf 118757322850326) (lf 864796144030826654) (lf 864796144030826654)) (lf 15638241477) (lf 8855121781696298680336))) (node (node (node (lf 13355835527) (lf 7526983236581629083676) (lf 13355835527) (lf 13355835527)) (node (lf 11611234469) (lf 140754334187576) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 1153012775078117412) (lf 1679437) (lf 1679437)) (lf 1657386792662138960)) (node (node (lf 25840603750407) (lf 1294366) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025301) (lf 135249057988616) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1153049061109858372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3449251)) (node (node (lf 1237015) (lf 112163071557696) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 8560027917512914272268) (lf 516157) (lf 516157)) (lf 761885) (lf 3227975)) (node (node (lf 253979) (lf 1130504671069667342) (lf 253979) (lf 253979)) (node (lf 11953940561512800755716) (lf 129753378816036) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16577798375) (lf 8855220860888101011472)))) (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399822) (lf 16845684774) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503777927) (lf 108864805060676) (lf 15503777927) (lf 15503777927)) (lf 128108541542600)) (node (node (lf 900803498022609028) (lf 7379562406379015110684) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819226791) (lf 127553751547984) (lf 12819226791) (lf 12819226791)) (node (lf 13624729743) (lf 1153049058962374692) (lf 13624729743) (lf 13624729743)) (lf 958579)) (node (node (lf 1187857) (lf 98967723868206) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8560117987306438590472) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 1108019656671526992) (lf 6510288969) (lf 6510288969)) (lf 3277079)) (node (node (lf 100615985488019) (lf 123159664394326) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 17181032462) (lf 2056347) (lf 2056347)) (lf 1585320401457315920) (lf 3473761))) (node (node (node (lf 4630683653) (lf 94568200896536) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 16510050422) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745221) (lf 15838576720) (lf 57730333745221) (lf 57730333745221)) (lf 130307900154029)) (node (node (lf 42334217805837) (lf 94568603549726) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174653585) (lf 140754334580840) (lf 16174653585) (lf 16174653585)) (node (lf 53331750363153) (lf 891813886658396216) (lf 53331750363153) (lf 53331750363153)) (lf 7986913337)) (node (node (lf 10134659219) (lf 105565196386356) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 140746615816200) (lf 3825655861) (lf 3825655861)) (lf 1008925627905540248) (lf 3195173)) (node (node (lf 48929945346069) (lf 972862740790706184) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592311) (lf 8560027921910960783380) (lf 4362592311) (lf 4362592311)) (lf 1990887) (lf 3252619))) (node (node (node (lf 4764803079) (lf 109961363914776) (lf 4764803079) (lf 4764803079)) (node (lf 1333122668064702472) (lf 1071947981182058534) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 128107668906121) (lf 135255903092846) (lf 128107668906121) (lf 128107668906121)) (lf 16175194343)) (node (node (lf 112711552835717) (lf 7527172388865490616350) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 6789077433839769534472) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852302357) (lf 9076897063737167347768) (lf 7852302357) (lf 7852302357)) (lf 17248944320)) (node (node (lf 86321931657363) (lf 109963377180726) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543129) (lf 9395896332) (lf 4362543129) (lf 4362543129)) (lf 1826971) (lf 3408193)) (node (node (lf 119309428007063) (lf 9396248588) (lf 119309428007063) (lf 119309428007063)) (node (lf 1441187619047702584) (lf 135249997512726) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676901) (lf 7084252365015470014480))) (node (node (node (lf 1122313) (lf 7084324429206577840156) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 1130522266879852612) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 8560118002699601379364) (lf 59928820162629) (lf 59928820162629)) (lf 16175194349)) (node (node (lf 87420906365067) (lf 7527082324569524437036) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 7231862342004387381256) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 140750776565830) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (node (lf 516147) (lf 9076536751577721241612) (lf 516147) (lf 516147)) (lf 14832738461) (lf 3391821)) (node (node (lf 1269899) (lf 10403086356) (lf 1269899) (lf 1269899)) (node (lf 112163609419908) (lf 17181212708) (lf 112163609419908) (lf 112163609419908)) (lf 16040911047) (lf 8855247882485865283600)))) (node (node (node (node (lf 1204359) (lf 8265105194513416765456) (lf 1204359) (lf 1204359)) (node (lf 999903581552459918) (lf 16845930564) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166964805) (lf 129755526299716) (lf 48933166964805) (lf 48933166964805)) (lf 16040960235)) (node (node (lf 11476770955) (lf 105563585773596) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 17181139024) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059348295822) (lf 8707691956389057855526) (lf 122059348295822) (lf 122059348295822)) (lf 16443654324)) (node (node (lf 44531361882121) (lf 105564793733166) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 882780299124572168) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 9003074076237361938520) (lf 5973286937) (lf 5973286937)) (lf 3375389)) (node (node (lf 118208171532423) (lf 131956428636256) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 90169885884436) (lf 4362575917) (lf 4362575917)) (lf 1153045214564942040) (lf 3309923))) (node (node (node (lf 11074084997) (lf 95667712540696) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375686) (lf 747687708499165220) (lf 126456052375686) (lf 126456052375686)) (node (lf 48933703852041) (lf 127557845188696) (lf 48933703852041) (lf 48933703852041)) (lf 1080994218402152652)) (node (node (lf 95117487743115) (lf 95668115193886) (lf 95117487743115) (lf 95117487743115)) (node (lf 131953073684624) (lf 1130538762775740532) (lf 131953073684624) (lf 131953073684624)) (node (lf 12396716465226405969936) (lf 1098979471933440056) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7852597337)) (node (node (lf 14161207443) (lf 112162266251316) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 8707908112678497615880) (lf 35737953558553) (lf 35737953558553)) (lf 778315) (lf 3375401)) (node (node (lf 31337759285257) (lf 1130533257969762312) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 9002983966861419020308) (lf 4228309023) (lf 4228309023)) (lf 7047258181) (lf 3539321))) (node (node (node (lf 4764917767) (lf 8265105198911463276568) (lf 4764917767) (lf 4764917767)) (node (lf 11611234443) (lf 1130511270958104632) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258696) (lf 17181884534) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1080995317913796782)) (node (node (lf 7527046280383705464964) (lf 7896125284738862252062) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025331) (lf 101164197019656) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587207) (lf 1153030369411907652) (lf 48934106587207) (lf 48934106587207)) (lf 141303352131776)) (node (node (lf 99516339658901) (lf 112162400469046) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288719513) (lf 134149814779916) (lf 106115288719513) (lf 106115288719513)) (lf 2056395) (lf 3522881)) (node (node (lf 119309428007049) (lf 1130512367516958732) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575609) (lf 1153049058022850582) (lf 12953575609) (lf 12953575609)) (lf 7449944167) (lf 7084261372214724771856))) (node (node (node (lf 79791760533807327459983364) (lf 8264925057125391384604) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 1098986071620747332) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1153022670682914852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175177961)) (node (node (lf 9731956871) (lf 100067101294636) (lf 9731956871) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 9002749773083725561864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1153040265150922822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 84023517546404981246148614) (lf 112163608428616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 8560117989505461846028) (lf 1564861) (lf 1564861)) (lf 6376054815) (lf 3391829)) (node (node (lf 10478164998020038606860) (lf 1130537656821645332) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 129753513033766) (lf 1630279) (lf 1630279)) (lf 15503777959) (lf 100065222246416)))) (node (node (node (node (lf 872488965) (lf 1179664) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 2056272) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 13288210502) (lf 57729796874311) (lf 57729796874311)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 112160655638556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953444525) (lf 1071975468972752984) (lf 12953444525) (lf 12953444525)) (node (lf 1071978770662473870) (lf 9076770953051996094502) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986667575)) (node (node (lf 1225023080250834952) (lf 8265060175009817395246) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135801968320663) (lf 1153029265873731592) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 1153055660595642472) (lf 123709622509769) (lf 123709622509769)) (lf 3490077)) (node (node (lf 7895918115861830975622) (lf 1130481580922486792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 118757188632596) (lf 4094009373) (lf 4094009373)) (lf 140752589668568) (lf 3309933))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (node (lf 7046750245) (lf 1044925283906158628) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147973) (lf 17181638744) (lf 128106595147973) (lf 128106595147973)) (lf 1067481769849749676)) (node (node (lf 86321394720901) (lf 7527091324072197799966) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691421747) (lf 6789032397843495747592) (lf 3691421747) (lf 3691421747)) (node (lf 942163) (lf 9002983986652628320312) (lf 942163) (lf 942163)) (lf 1693418338862694456)) (node (node (lf 29139004465171) (lf 131953475846196) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655833) (lf 6789041407241773760524) (lf 3825655833) (lf 3825655833)) (lf 1827037) (lf 3359023)) (node (node (lf 10330573011789929414664) (lf 1107970729612066824) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575583) (lf 101165136543766) (lf 12953575583) (lf 12953575583)) (lf 7852564517) (lf 3383707))) (node (node (node (lf 11208302727) (lf 1245208) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 1130531062167699512) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 7969741127546529169444) (lf 1679563) (lf 1679563)) (lf 62129856913489)) (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 118756383326216) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 140750642348100) (lf 65426915254295) (lf 65426915254295)) (lf 3219847)) (node (node (lf 810733705035423890) (lf 131953610063926) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 864792845495992472) (lf 6789140486433576091660) (lf 864792845495992472) (lf 864792845495992472)) (lf 794717) (lf 3227973)) (node (node (lf 7969822186296669536392) (lf 1130538755796418572) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17248559289) (lf 108862657576996) (lf 17248559289) (lf 17248559289)) (lf 7986798663) (lf 6641602564839673528336))) (node (node (node (lf 110510650499205) (lf 7527082315773431414812) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049777679) (lf 138001997496390) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 8707745998485074772004) (lf 121509793800333) (lf 121509793800333)) (lf 111830139851395719213236274)) (node (node (lf 96217938911371) (lf 105564659515436) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 7969741112153366380552) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1062968266563715152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 100615582834835) (lf 1638472) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 972854491232206860) (lf 2056381) (lf 2056381)) (lf 1827031) (lf 3424599)) (node (node (lf 990878240020267148) (lf 16845553686) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504451858438) (lf 108863999754296) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7584161865) (lf 8855301925681393827856))))) (node (node (node (node (node (lf 155655) (lf 8265042144118633463824) (lf 155655) (lf 155655)) (node (lf 10551816850382935736334) (lf 11007123492) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 118210990497927) (lf 134152767569976) (lf 118210990497927) (lf 118210990497927)) (lf 1080992019110461640)) (node (node (lf 900799099506311300) (lf 8264961085922410414108) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 1130534361642156102) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464460) (lf 9076689887159191650340) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16309182643)) (node (node (lf 11745222791) (lf 117659287601196) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 7231952413996934955016) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 1108013059601662032) (lf 6510288983) (lf 6510288983)) (lf 3178773)) (node (node (lf 100615582834823) (lf 131955086458956) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 9530114062) (lf 1466523) (lf 1466523)) (lf 12986944728738600517712) (lf 3375457))) (node (node (node (lf 2483134469) (lf 86871619387416) (lf 2483134469) (lf 2483134469)) (node (lf 125356406513796) (lf 16846258284) (lf 125356406513796) (lf 125356406513796)) (node (lf 48933703852101) (lf 17181491270) (lf 48933703852101) (lf 48933703852101)) (lf 110016382146554406048989228)) (node (node (lf 42333143965709) (lf 1277980) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669969) (lf 1130537662458789992) (lf 16174669969) (lf 16174669969)) (node (lf 53331750395921) (lf 8707746009480191049784) (lf 53331750395921) (lf 53331750395921)) (lf 135805122822326)) (node (node (lf 79724123619464) (lf 7084369478396991160372) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 1153030365385375752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1008925627905540248) (lf 3473695)) (node (node (lf 1253401) (lf 1130511267736879112) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 17181081620) (lf 12685058205) (lf 12685058205)) (lf 1925349) (lf 3457393))) (node (node (node (lf 1006706695) (lf 7896071238244798824472) (lf 1006706695) (lf 1006706695)) (node (lf 7046897701) (lf 1044926383417786406) (lf 7046897701) (lf 7046897701)) (node (lf 128107668906181) (lf 134156257230956) (lf 128107668906181) (lf 128107668906181)) (lf 1648379043718709350)) (node (node (lf 112711552868493) (lf 8265006123018195828766) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 81372987424776) (lf 12282388627) (lf 12282388627)) (node (lf 7852466245) (lf 9076843020541638803512) (lf 7852466245) (lf 7852466245)) (lf 2056427)) (node (node (lf 29139004465157) (lf 105565330604086) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825639449) (lf 101164465455116) (lf 3825639449) (lf 3825639449)) (lf 1827027) (lf 3391803)) (node (node (lf 119307280507029) (lf 1130484879725854732) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581121) (lf 127553416003606) (lf 1581121) (lf 1581121)) (lf 15638241445) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 8855148809891132719132) (lf 11208417415) (lf 11208417415)) (node (lf 11611234445) (lf 1130512371275055172) (lf 11611234445) (lf 11611234445)) (node (lf 44535388921925) (lf 7231952429390097743908) (lf 44535388921925) (lf 44535388921925)) (lf 1657386792527921232)) (node (node (lf 9961376916589078724614) (lf 95669054717996) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915996881045) (lf 17180983304) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 9076897070334237114436) (lf 119311441748167) (lf 119311441748167)) (lf 3482023)) (node (node (lf 30238650343447) (lf 112163071557696) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 8707601870102859120652) (lf 499763) (lf 499763)) (lf 6241755165) (lf 3260743)) (node (node (lf 1286299) (lf 1044920335231418382) (lf 1286299) (lf 1286299)) (node (lf 125907840344261) (lf 130852890460196) (lf 125907840344261) (lf 125907840344261)) (lf 15638257863) (lf 95667175669776)))) (node (node (node (node (lf 1138821) (lf 8855355968876922372112) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 12349300792) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575462789254) (lf 13153992772) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 131957033582792)) (node (node (lf 1138699) (lf 7527136358968959959068) (lf 1138699) (lf 1138699)) (node (lf 11745419407) (lf 138004279394384) (lf 11745419407) (lf 11745419407)) (node (lf 14966907023) (lf 7231952430489609371686) (lf 14966907023) (lf 14966907023)) (lf 958517)) (node (node (lf 9346855575561) (lf 100067235512366) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 8707691939896383438856) (lf 135802102669479) (lf 135802102669479)) (node (lf 794713) (lf 9003056061838852423768) (lf 794713) (lf 794713)) (lf 3375385)) (node (node (lf 118208171532435) (lf 131955757547606) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 828740402130911246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1585320401323098192) (lf 3490145))) (node (node (node (lf 4630814725) (lf 94568200896536) (lf 4630814725) (lf 4630814725)) (node (lf 100067236438150) (lf 16846340214) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933166948361) (lf 16375513168) (lf 48933166948361) (lf 48933166948361)) (lf 132507057823949)) (node (node (lf 81000833945388945089052676) (lf 94568603549726) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817425) (lf 1130537662727225452) (lf 16174817425) (lf 16174817425)) (node (lf 62127843385361) (lf 972878680488017976) (lf 62127843385361) (lf 62127843385361)) (lf 7986815065)) (node (node (lf 12013707411) (lf 105565196386356) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 8560262102494514708488) (lf 31339772813337) (lf 31339772813337)) (lf 123159866572952) (lf 3309861)) (node (node (lf 31337759301641) (lf 1130522262853320712) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 828743700665794580) (lf 4362592303) (lf 4362592303)) (lf 1990891) (lf 3375481))) (node (node (node (lf 1543626759) (lf 7896125281440327368728) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 1130537658029604902) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258756) (lf 17181818990) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16175194287)) (node (node (lf 112711552966797) (lf 7896107270340352737310) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 675614716265152520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544200349672228290580) (lf 1153055657374416952) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 17248813248)) (node (node (lf 99516071190675) (lf 7896125297933001785398) (lf 99516071190675) (lf 99516071190675)) (node (lf 466969) (lf 118756651761676) (lf 466969) (lf 466969)) (lf 1728715) (lf 3440961)) (node (node (lf 101715094446217) (lf 16845471756) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028284) (lf 17181098006) (lf 175926223028284) (lf 175926223028284)) (lf 16443547845) (lf 85771570872336))) (node (node (node (lf 1677860873) (lf 8855211860285916020764) (lf 1677860873) (lf 1677860873)) (node (lf 15906218149) (lf 1044942876092203076) (lf 15906218149) (lf 15906218149)) (node (lf 44535388872717) (lf 8707691955289546227748) (lf 44535388872717) (lf 44535388872717)) (lf 141303419363561)) (node (node (lf 96216999387275) (lf 98967589650476) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 7969732104954111623176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 8560262136579375169606) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)) (node (node (lf 47832447049751) (lf 131954281152576) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 1153011673955860492) (lf 516139) (lf 516139)) (lf 1826911) (lf 3178833)) (node (node (lf 1286173) (lf 972862741596012564) (lf 1286173) (lf 1286173)) (node (lf 1026932878649892996) (lf 101166210285606) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040911015) (lf 98965710602256)))) (node (node (node (node (lf 1204363) (lf 117657408552976) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 13288824902) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 134153572876356) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819)) (node (node (lf 13624254603) (lf 109961632350236) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 1044953871208480856) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855441318030) (lf 9002839861568947552294) (lf 130855441318030) (lf 130855441318030)) (lf 134706416615604)) (node (node (lf 1224988445433233416) (lf 7527172397661583638574) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105015642742935) (lf 7969876220142187741192) (lf 105015642742935) (lf 105015642742935)) (node (lf 729113) (lf 9076897081329353392216) (lf 729113) (lf 729113)) (lf 3391773)) (node (node (lf 118209782210711) (lf 1835104) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 101165002326036) (lf 4362575901) (lf 4362575901)) (lf 123709958095064) (lf 3342691))) (node (node (node (lf 13221568645) (lf 6715425574329711493144) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 828752501791981604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 129756868477016) (lf 57729796874249) (lf 57729796874249)) (lf 1080994218402152620)) (node (node (lf 112709673787531) (lf 98966650126366) (lf 112709673787531) (lf 112709673787531)) (node (lf 1080969475363537040) (lf 140754334679156) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 12396716473473078722576) (lf 1107986671322398776) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 7852597305)) (node (node (lf 7748434236364146507923) (lf 117659824472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 1153049057083326472) (lf 4362543159) (lf 4362543159)) (lf 1007711) (lf 3424553)) (node (node (lf 48929945329673) (lf 1130534357481406472) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228243487) (lf 1153049057888632852) (lf 4228243487) (lf 4228243487)) (lf 7047258149) (lf 3187075))) (node (node (node (lf 4765048839) (lf 8855401009271242670104) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 138001057972280) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296242312) (lf 6789149506826970382372) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1974385)) (node (node (lf 7527046286980976582794) (lf 8855355976573503766558) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 107761266884616) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 972885277557784644) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 99516071190661) (lf 117659958689846) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 135249326424076) (lf 106115288703129) (lf 106115288703129)) (lf 1663131) (lf 3547567)) (node (node (lf 828746454143238280) (lf 1044920335097200652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17248559295) (lf 91270471270436) (lf 17248559295) (lf 17248559295)) (lf 7047274567) (lf 7526983229984559317008))) (node (node (node (lf 84122371432583) (lf 95667980976156) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709974640019669132) (lf 1130537660042870852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 7305793448880598712356) (lf 130305886871749) (lf 130305886871749)) (lf 17248952557)) (node (node (lf 96217938927759) (lf 100067101294636) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 1153011673687425032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 1153049061244076102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293453)) (node (node (lf 84023517546408279848181766) (lf 8265105225299742343240) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548467) (lf 8707691942095406694412) (lf 1548467) (lf 1548467)) (lf 15101321431) (lf 3424597)) (node (node (lf 85837127663780156267462668) (lf 1107970730417373204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1468229559387750471) (lf 135251071254566) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1908841) (lf 100065222246416)))) (node (node (node (node (lf 1409359877) (lf 5829873772398985314328) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 14496784472) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 118760544075846) (lf 44535120453641) (lf 44535120453641)) (lf 62129722712109)) (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (node (lf 11745468561) (lf 1098997066737025112) (lf 11745468561) (lf 11745468561)) (node (lf 53331750395977) (lf 1153040263003439142) (lf 53331750395977) (lf 53331750395977)) (lf 135805189939383)) (node (node (lf 79724190736521) (lf 117659421818926) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 891787498379329544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 1153056760107286632) (lf 123709622509721) (lf 123709622509721)) (lf 3522845)) (node (node (lf 7896026205551489900690) (lf 10402988040) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559221) (lf 127553281785876) (lf 12953559221) (lf 12953559221)) (lf 140752589652184) (lf 3162479))) (node (node (node (lf 11074183301) (lf 7084369463003828371480) (lf 11074183301) (lf 11074183301)) (node (lf 3825524745) (lf 1071946881670430756) (lf 3825524745) (lf 3825524745)) (node (lf 110514274869385) (lf 129757942218856) (lf 110514274869385) (lf 110514274869385)) (lf 1080994217999302828)) (node (node (lf 95117487743109) (lf 8264961087021922041886) (lf 95117487743109) (lf 95117487743109)) (node (lf 7717969971) (lf 7305541231908302716936) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 9076770962947600744504) (lf 16309215443) (lf 16309215443)) (lf 1693418338057388088)) (node (node (lf 1946329107) (lf 1474612) (lf 1946329107) (lf 1946329107)) (node (lf 35737953542169) (lf 6051198665889813790732) (lf 35737953542169) (lf 35737953542169)) (lf 1810643) (lf 3424565)) (node (node (lf 10330573028832560988180) (lf 1130538755527983112) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819292335) (lf 107762206408726) (lf 12819292335) (lf 12819292335)) (lf 6778560549) (lf 5756068777307456864272))) (node (node (node (lf 13355786375) (lf 6346391615862070296604) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 1130533261190987832) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 8560036937906308562980) (lf 13758980235) (lf 13758980235)) (lf 62129722695761)) (node (node (lf 17043571204107) (lf 117658348077086) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702859493557) (lf 127552476479496) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 8560262135479863541828) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 810731505810817156) (lf 1490998) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040857240) (lf 7231862344203410636812) (lf 101717040857240) (lf 101717040857240)) (lf 6510321741) (lf 3293509)) (node (node (lf 972878684850667656) (lf 10403037198) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620231151800) (lf 11006509092) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798631) (lf 7084324422609508073488))) (node (node (node (lf 110511187370117) (lf 98966515908636) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142112669538808283150) (lf 1130522267014070342) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 8781532974780047196196) (lf 130305886822541) (lf 130305886822541)) (lf 16577896691)) (node (node (lf 10671480971) (lf 105564659515436) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 8560036922513145774088) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1098997064119550032) (lf 1777753) (lf 1777753)) (lf 3408145)) (node (node (lf 118207768879251) (lf 117661435084876) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1062926485121794060) (lf 1564851) (lf 1564851)) (lf 14967038111) (lf 3359067)) (node (node (lf 990895282651873428) (lf 738672804676984854) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14430052551) (lf 12348686392) (lf 14430052551) (lf 14430052551)) (lf 925801) (lf 105562780467216))))) (node (node (node (node (node (lf 155659) (lf 8855337954478412857360) (lf 155659) (lf 155659)) (node (lf 10551960965571011592206) (lf 16845668388) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503909063) (lf 135252279214136) (lf 15503909063) (lf 15503909063)) (lf 131957033582820)) (node (node (lf 900803497552822404) (lf 100066027552796) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452199) (lf 140750777180230) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097415308) (lf 1153030367264423972) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9224480056519836713138)) (node (node (lf 11745353871) (lf 117659287601196) (lf 11745353871) (lf 11745353871)) (node (lf 105015777091751) (lf 828737103596027912) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 140753058463824) (lf 53332287348761) (lf 53332287348761)) (lf 3195157)) (node (node (lf 118207768879239) (lf 131955086458956) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 127552879132686) (lf 2056371) (lf 2056371)) (lf 1585320401457348696) (lf 3408225))) (node (node (node (lf 4630618117) (lf 86871619387416) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 16846274670) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 14496235600) (lf 57729796874309) (lf 57729796874309)) (lf 132507057873101)) (node (node (lf 42334217707533) (lf 7084324430306089467934) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953428113) (lf 1108013062084804712) (lf 12953428113) (lf 12953428113)) (node (lf 62127843418129) (lf 9002893914660080746552) (lf 62127843418129) (lf 62127843418129)) (lf 7986913385)) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 972852292208951304) (lf 1515577) (lf 1515577)) (lf 123159866687640) (lf 3522847)) (node (node (lf 13745439023113) (lf 1130512367248523272) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 7231862348601457147924) (lf 12684992669) (lf 12684992669)) (lf 1990885) (lf 3482023))) (node (node (node (lf 1543577607) (lf 105563317338136) (lf 1543577607) (lf 1543577607)) (node (lf 7046733833) (lf 1130531060959739942) (lf 7046733833) (lf 7046733833)) (node (lf 119310502109321) (lf 135255768875116) (lf 119310502109321) (lf 119310502109321)) (lf 13503521126143666995246)) (node (node (lf 95118293049477) (lf 105563719991326) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089971177462849682) (lf 666607517010395144) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5973254165) (lf 1153049060304551992) (lf 5973254165) (lf 5973254165)) (lf 141303419248833)) (node (node (lf 3557007381) (lf 105565330604086) (lf 3557007381) (lf 3557007381)) (node (lf 4362543129) (lf 107761535320076) (lf 4362543129) (lf 4362543129)) (lf 1827019) (lf 3350935)) (node (node (lf 101715094462601) (lf 9395462156) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702584) (lf 129752439291926) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443613413) (lf 5829873768000938803216))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (node (lf 15906218155) (lf 138001863278660) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162635) (lf 7305739405685070168100) (lf 59928820162635) (lf 59928820162635)) (lf 132507192107241)) (node (node (lf 9961448974183116652550) (lf 95669054717996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702859460773) (lf 6125057697579801018376) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610110881991) (lf 972886377069412422) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (node (lf 499755) (lf 8781388846397831544844) (lf 499755) (lf 499755)) (lf 15101305037) (lf 3342663)) (node (node (lf 1302683) (lf 1130531059349127182) (lf 1302683) (lf 1302683)) (node (lf 112713432342661) (lf 134151425392676) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 95667175669776)))) (node (node (node (node (lf 1204357) (lf 112159850332176) (lf 1204357) (lf 1204357)) (node (lf 999886538786652302) (lf 16845832248) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 118760409858116) (lf 1646665) (lf 1646665)) (lf 131957033566408)) (node (node (lf 1006739467) (lf 8855301932278463594524) (lf 1006739467) (lf 1006739467)) (node (lf 16040452263) (lf 138005084799056) (lf 16040452263) (lf 16040452263)) (node (lf 16040648847) (lf 7969822193439333613606) (lf 16040648847) (lf 16040648847)) (lf 16443654372)) (node (node (lf 44531361898509) (lf 7527136368864564609070) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669463) (lf 9002839845076273135624) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288921) (lf 9076843038133824847960) (lf 6510288921) (lf 6510288921)) (lf 3408153)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 82473304375316) (lf 1548349) (lf 1548349)) (lf 141302345490649) (lf 3514795))) (node (node (node (lf 9463472261) (lf 8264925054926368129048) (lf 9463472261) (lf 9463472261)) (node (lf 126456052433063) (lf 2097307) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259970569) (lf 16509747280) (lf 57729259970569) (lf 57729259970569)) (lf 132507057823917)) (node (node (lf 81000834017446539126980612) (lf 7527055295275178770462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564794618000) (lf 1099009161364930670) (lf 105564794618000) (lf 105564794618000)) (node (lf 62128917192721) (lf 1044936275599687736) (lf 62128917192721) (lf 62128917192721)) (lf 7986815033)) (node (node (lf 14161191059) (lf 109963242962996) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 8707836055084459556872) (lf 3825655861) (lf 3825655861)) (lf 778333) (lf 3211559)) (node (node (lf 48929945346057) (lf 1044920334828765192) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592287) (lf 9002839851673342902292) (lf 4362592287) (lf 4362592287)) (lf 133056612319460) (lf 3449251))) (node (node (node (lf 2617368583) (lf 112160387203096) (lf 2617368583) (lf 2617368583)) (node (lf 3154468875) (lf 1130538757541249062) (lf 3154468875) (lf 3154468875)) (node (lf 972888033719779464) (lf 135256305746036) (lf 972888033719779464) (lf 972888033719779464)) (lf 16040943791)) (node (node (lf 6346382602072256233604) (lf 109961766567966) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593222676) (lf 90169080578056) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262711205908) (lf 1153056756886061112) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 141303352131776)) (node (node (lf 99516339626131) (lf 8265060179407863906358) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 127552744914956) (lf 106115288719541) (lf 106115288719541)) (lf 2056403) (lf 3473729)) (node (node (lf 119307280490633) (lf 1130494775330652172) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028280) (lf 828744800177422358) (lf 175926223028280) (lf 175926223028280)) (lf 16443547813) (lf 85771570872336))) (node (node (node (lf 4899086345) (lf 94568469331996) (lf 4899086345) (lf 4899086345)) (node (lf 12684992653) (lf 1130531062973005892) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162573) (lf 9002839860469435924516) (lf 59928820162573) (lf 59928820162573)) (lf 16175194345)) (node (node (lf 9731956875) (lf 98967589650476) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759972) (lf 8560027915313891016712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 8707836089169320017990) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 84023517438318590189256710) (lf 1572928) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417835) (lf 7231952416195958210572) (lf 417835) (lf 417835)) (lf 6510338135) (lf 3211601)) (node (node (lf 10478164980977407000588) (lf 1130522263658627092) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125357748953220) (lf 11140726822) (lf 125357748953220) (lf 125357748953220)) (lf 16577781959) (lf 98965710602256)))) (node (node (node (node (lf 80273610948740) (lf 131951059927056) (lf 80273610948740) (lf 80273610948740)) (node (lf 3557138469) (lf 16845946950) (lf 3557138469) (lf 3557138469)) (node (lf 40136939708425) (lf 135253084520516) (lf 40136939708425) (lf 40136939708425)) (lf 15772246187)) (node (node (lf 11476787339) (lf 8855355975473992138780) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 1130531064315183192) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528078) (lf 9076626837863919976486) (lf 130856783528078) (lf 130856783528078)) (lf 16443539636)) (node (node (lf 1225023080250851340) (lf 7896107279136445759534) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802505322663) (lf 8560172030501967134728) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 1153056759033544792) (lf 6510288969) (lf 6510288969)) (lf 3440925)) (node (node (lf 118209782145159) (lf 1966192) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 107762072190996) (lf 4094074925) (lf 4094074925)) (lf 1153045214564942040) (lf 3195245))) (node (node (node (lf 10000375941) (lf 7084360455804573614104) (lf 10000375941) (lf 10000375941)) (node (lf 3825524773) (lf 891802896575283236) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745161) (lf 134154915053656) (lf 57730333745161) (lf 57730333745161)) (lf 8855504637150434525356)) (node (node (lf 95118293049483) (lf 98966650126366) (lf 95118293049483) (lf 95118293049483)) (node (lf 131954281660560) (lf 140754334695542) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 140749837041720) (lf 1728595) (lf 1728595)) (lf 7852466233)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 1153055654153191432) (lf 3825655833) (lf 3825655833)) (lf 778267) (lf 3457321)) (node (node (lf 48932092846101) (lf 1098963530357309448) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575607) (lf 90170020102166) (lf 12953575607) (lf 12953575607)) (lf 7315693637) (lf 3219847))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 1130522266074546232) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 7231871364596804927524) (lf 1663051) (lf 1663051)) (lf 62129856946281)) (node (node (lf 7527046286980775231620) (lf 112160789856286) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 108860778528776) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 1044942872669454404) (lf 65426915254343) (lf 65426915254343)) (lf 3187075)) (node (node (lf 99516339626117) (lf 123157516910646) (lf 99516339626117) (lf 99516339626117)) (node (lf 864792845495992472) (lf 17181016076) (lf 864792845495992472) (lf 864792845495992472)) (lf 9224371956932425629850) (lf 3178821)) (node (node (lf 972861642219094152) (lf 1130531059214909452) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197728441) (lf 101166076067876) (lf 141300197728441) (lf 141300197728441)) (lf 7047274535) (lf 86871082516496))) (node (node (node (lf 110511187370119) (lf 7084360458003596869660) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 1130538759554515012) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 7969876235535350530084) (lf 112713566560397) (lf 112713566560397)) (lf 17248952553)) (node (node (lf 10671497359) (lf 7527136367765052981292) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424645268) (lf 6789149491433807593480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 9076897071433748742214) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 8855401035659521736776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548459) (lf 1153022669072302092) (lf 1548459) (lf 1548459)) (lf 1843423) (lf 3539285)) (node (node (lf 103914386137229) (lf 140754333892628) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468220762355195910) (lf 17181229094) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 7584161895) (lf 7527136352371890192400)))) (node (node (node (node (lf 2483101701) (lf 7084252369413516525592) (lf 2483101701) (lf 2483101701)) (node (lf 98967590576260) (lf 15570526312) (lf 98967590576260) (lf 98967590576260)) (node (lf 57730333745223) (lf 127556637229126) (lf 57730333745223) (lf 57730333745223)) (lf 62129722662957)) (node (node (lf 15944059559947) (lf 117658213859356) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174669997) (lf 1130537661385048152) (lf 16174669997) (lf 16174669997)) (node (lf 62127843418185) (lf 1153049059096592422) (lf 62127843418185) (lf 62127843418185)) (lf 135805928259798)) (node (node (lf 9731956877) (lf 131953073193006) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 7969885227341442498568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441666201) (lf 1153056760912593012) (lf 119311441666201) (lf 119311441666201)) (lf 3359007)) (node (node (lf 7896026202252887867526) (lf 738675560167014408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 129752305074196) (lf 12953559213) (lf 12953559213)) (lf 843877) (lf 3211631))) (node (node (node (lf 13221666949) (lf 7379517368183718068248) (lf 13221666949) (lf 13221666949)) (node (lf 7046897703) (lf 828753601303609382) (lf 7046897703) (lf 7046897703)) (node (lf 128107668906183) (lf 134155988795496) (lf 128107668906183) (lf 128107668906183)) (lf 1957999)) (node (node (lf 112709673787525) (lf 100066161770526) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 8559919828922833928200) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1153040264211398712) (lf 14430134419) (lf 14430134419)) (lf 1693417238545760312)) (node (node (lf 29139004497941) (lf 7379562420672666271798) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 82472767504396) (lf 4362543157) (lf 4362543157)) (lf 1810635) (lf 3522869)) (node (node (lf 10330573028832560988168) (lf 140747891343368) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819292319) (lf 108861718052886) (lf 12819292319) (lf 12819292319)) (lf 15906709733) (lf 6641512492847125954576))) (node (node (node (lf 10134610055) (lf 6641539521041959993372) (lf 10134610055) (lf 10134610055)) (node (lf 11068316684945203691532) (lf 1071957876786708536) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1925323) (lf 8707610890496253411364) (lf 1925323) (lf 1925323)) (lf 1657386792662171752)) (node (node (lf 25840603766799) (lf 131951999451166) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 129751499767816) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 8707836088069808390212) (lf 65426780905495) (lf 65426780905495)) (lf 3260675)) (node (node (lf 810733704834072708) (lf 109964048269376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897432) (lf 7305649320498383061004) (lf 105565532897432) (lf 105565532897432)) (lf 6510321693) (lf 3162439)) (node (node (lf 972878684850651272) (lf 738675560569667598) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1613893) (lf 118758262374436) (lf 1613893) (lf 1613893)) (lf 6912794663) (lf 94567664025616))) (node (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567594852390) (lf 1044943975603830854) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464516) (lf 7969885242734605287460) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16443662547)) (node (node (lf 11745222795) (lf 8855355984270085161004) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 8707610875103090622472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 1108004263508508752) (lf 6510288983) (lf 6510288983)) (lf 3440913)) (node (node (lf 87421443301511) (lf 117661435084876) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 8707836057283482812428) (lf 1564843) (lf 1564843)) (lf 1826975) (lf 3391835)) (node (node (lf 990895282651873420) (lf 738675561106538518) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15503794375) (lf 118759604551736) (lf 15503794375) (lf 15503794375)) (lf 7584161865) (lf 105562780467216))))))
set_option maxRecDepth 524288 in
private def p23901 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a72bc0690be6356c11883031ada0b743494e5586160d7a729c5d507f1394607f801687f713641fd4e4f839614a2726c30b1ab538862f88e209c9704a40d581729c8307347204da180ce3682246c48d0aad13be03384ef0819392600380e69c8f19bc30447978f6e1e5a24cc66f092b12542a384989c8b080c0cd46f78f6a1bda721c1cf1c8300c40434e158b8638523d0c5e50f4138fe2d486069c7b09bc092430585f20c141a7822b04ee0aba71dc67d0d3d38e67188e2c8ddf1bbc039459f8b3e0fe2377c6ef0e8e1d9c1fb4e378386021a71ac031010138ce1fc8e3181ce1bec3b14e2f8bc6181a712c54d0a8e13c23acc7590f6e015471247098f6a1c2216dc2db06c1388e22d8496861318443124305860a0c241374211842237126f8c12902e536862f2843f1be111ee1468d7488ef11ec23b85568f43170c711470b8e161e846d04e2d8bb20fe2708c04b1c2138ae3398606862f0c4c18b838c9c53179421d8e278b86182a712c7611995384e70980729c4710ec3024e21861a08ca70fcdff0c653876337860c9c371c543904e15807e385270cc5e71c2f19dc3034d798bce35e270ac44507dd384e37787470ece332a708c5db09ae0fea707c28f1ae938360e980889c170be41af426f84de09941c64e099aba1d82703c00b00260b8c0ae46d78dae1d5a702c5e90f4a380e2d686529c0318d46ffc5ad0d1d36863b283f689f310f46d044f789ee151427c4dfd8a5a0ff42934dfb8b9a368a0b7c3fb02de37a43b24df9839201640434df78bde0c9602e840c86470c8c1be83249beb00bc08e86a49be7170430546fb8f561bea6f8c4eb081937be007800b033137b6005819a9bd716ac1468061046137a63d0870a85ef112c04442f385ee0dd41794de78af60ff42784d5b80d2356a6f2c5770b31378e1c8839311d9378601780810022034a0d0c1a1172a06d45ff41a1836606e45cd419d8342004c0ce4ddf9bbe37845f0824318013786123824917ad377e56e8ad3048a2b3a6eec039043d376e1d785711b1137661a68349106d1a5e22d8492836306c45cd8bff03522f0a0d8c697172a06c45c74697836e06ac5dd46938d2e169c349463d802a02e469946398c7a169431c47398f4e1ce204cc499092202640844dd7849a0a0a6eac6130ca5374e04880ce84270de41b985790425374607e80169b9f0c24182838c9b9b0ef418e4dcb8256066a6e4c5a31a0716943294cfd8a92124a656ccad1a0633e435b8cae995b372467e86b51959372635c86b31965371e095815c9b8b024408446a58122034a351c6a30b561a926a1c1e71a86155a6e1c5671b1936fe29d8dbe9b8315dc2ca8dbf8a7e12422cec56707e108462bf82108b37167429d859a8e871ebc3a14dbd8b9a0fc26b2c3c11ac907fe0f281fe9b7715e42ca4db98122034268ac253002d1d7e4db86a913551b5e36b875f07f1332e2ef83f8997b332c35a86b31979332e66586b91a2936de02a83fa9b6b0afc1c64db385ea0d826bec1c91af932e635586a9197136c601f81589b5f17b42d74dad8aee124a6d5c5ed00b608c26c5c0571b1536a634687ec9b4f36643b64da58ebe1ed437547758f5e1dd26d1c4471b4300d41f74d9f8b5e1b0c34085569b3b171c33486350d961a3c2d5829b0ca5366e2f0860687930eb41e44d998f6a1d7a6cbc5430aaa12026cac0590105364e5158a1d0d5a287a6c8c5b3084e0f8a6c7c5c70d1d36362bb85949b17094404b810881b304ac0ac40d581aa003406c4d2f877e34ba6c4cd850b0d361e2c48d85879a360e3c6878f0ea136060f382108dc7138c0b0c6e30e45056e0ad800f02c135fe019808b8b9e0b8411240898116002c0444d7d80b2022236dc03f07d51b6600486db0db11c463d787109af7170c1f44d79861608ca6bbc5e7046535d62f382308527025c14981089a0b0afc18f4cff807e057265accff195a32bc3568cb499ff33fc67c86b11a0933fe35c86af19fd35ce2e4847907d11c1e3db87068f3b1ed43ce4d718ba201041f6475d8f061d72395c7b70e5535be096838c813707ac04d4d6d85160a1c1c64d698ace1c9e22d84808dd31c9c2c486e90f211c7e6b4871e9ad717c4119471b8ad21c6a6b4c7bb0f09359e2478c1a9acb15fc0f381070425355e0f28d569ac717cc11a46f38f561bca6aac1e51aa91e663d587989ac319f43474d5f8ace120239fc6e90e7d35763db87589ab717cc1194d598f321eac3ad47798f761de23bdc7150f0d1b8e371877a9aaf15ac6aac3a103fd348e2b58d228e7b1cf43d787169aa7060c0ee4d518c2618d26a7c5a30d41183e30786b30d6a2ffa307cc010d6e30ca306c60d0b46183a6a6cc05186e1ae461f47a58bd21a82372c6e50f49352e06481fe9a931aa43538c329a630eac6984d478dca1c0408b4d458e961c563dc87149a8704cc1084d418a0212e42674d3f8972138a69ec0cb043609d269dc2bf1a6d34e61ca88949a6f09441d1838c9a6b0e940a981fc9a6707fc0fd83a502b934c615d83009a5f079c0c082109a5b17341f747538dd21d4a39dc7bb0e7534ae09580169a53079c1094d278e9234963dd871e9a470794066871b874e07fa373c3ad07a30e540f083cd01461d440f986e70e3507f60f281fc879f0f441b183ce8b1b07842af839503e1162e2c6852f0b15348619983ab079d) (q (ReplayFast.packedGroup 6 0x2faa48bc08f0a56009c48b87568f771eec04049178dee1b5407281271c8921262238c74900b320c0bb84948f6f17bc71d46f99b320152335c56708fd001e003805b0f6a3672295c0271d3905de33e8e6a800f001c7568974800f2e0c5ea8bdd100a1edc48b86f90112042c5f2812317b614ac02680550ec61d9437d8de90cd603940748007011e08a40bb8529168119ae48b8bdd00aa1d8c3b88be102ce2d0c24a85fd096625dc237866b17c514ae42484d917c22f545ef80550ec614ac3b885fd0b0212d25f2c805176d1be63db880500ba3a940448087021600bc0188bb7009a2f545a18be51d82023c13d86f901cd1b7636e80e69d3f00d474ac5c307d9245e3db8529122d3a3e2a3859898e3178c305491797ba3a3c02e87af1d3d1ede3db8e9518e2245c4bace1d0929245e017891702463a8a48bc1d31d7923361d081fc90070eec10647b797063a543db8c71100a048c5ee84950f563a4c40188cd01be3afc48b89750c9a12bc4bb4ea1877e0832466cebf11993a5602e8df70f5e3a840e98e9517ad3b1604a80d09d730b0409a4ea180ba1ebc6fb8ea08f6f2f743db8ec48c0b19b43024ea380b602123dbc7b71d4631c401783eb0d2e15dc2914e99858a04d23dbcea318e200bc5ee8e990f6d3a8e638802f1d453ade2b581fa98e33adc63881d31d923ae40e78bd9092a17846f98b9309962f9a75ccb4317ba3adc63881d31d8a3b245ec846d17ba3aac24a8e730e4e3ae44004ec980ba1ebc3da8ebc9d8f1b740724ec59d8a2f6c2088bd89d8b01743d78bd9084e2f8236ec6fb0db934ce2a3859498e331c475b8ec50b822f7c5ec84c517cd1b5e0138e9d0baa1b5a63cc05b1a9931c669981cd17ba3aac6388eb718f2201424a88031d732f5c03a8d4d1d722f52699ceb71a653a5e3b8875a98e33adc6fb8d33039a31c2699cbdf1d2e2e4a63ccd3300ba1ebc63c8c77084e3222762cead0f052d065a084d916c13b0e2bc820e9d83013c5c98b43176e04a4011808f0db1200e4018ebf97b62f7c26c8bb69d6f3ac475b4ebd97aa3aee5eb8eb9847e2f8275bc0351ce60fbc1f58eb58b9239b2759cbe10d722f5a758c0351d4701747514eaf8cee1832756c05d0f5d3a6e2f084949d33170c1f747838f061252749c57f041d34ee23683e28b3f167c1f148059d3634ec02c8e930f5e3a64017880517b934ee02c8e930f5e3a6401a800f17ba34cc0e4819b033e0efc69d8d289d273a4c74dc0591d321eee00787ba9d273a4c5ee8e99001e00d40178e9b100b072403c88051d572e0c0878b42900b200c3d5880509fe2f7a749ce99001e01643dd84ef038e0724638ce9318e13a6e02c8c791d361ed43dd8ea9838e0724698cc691a6232225adcc6508da2d6a74dce9b1902109c63a4c798862109463c4ea78aee14aa752c5eb08193a8e20685a307dd3a6674c8059010e071c5eb4ea197c22f7c3568be89d3f2f842188bde98e331a463886ad18d53a762368d909d37106c2088c789d3301640438df903863a4c3d784950bc23a64304866d17d53a665c98bdf0b863a5e2638bd89d2b2f843578be89d272f7c35c8be09d2315142a684929d1f2f7c20c8bda9d1b19c41584e898162005a743c12b1b96067c73fc3bf1cb315e46944e478ad207ea3dbc7b718fe106c6444e2b8cda18326d5cd8d0aee3a0a6cec4951a9b0a3c6a5c5ed046134ce6998c7f082231da699c425083231d2698c23f18b532e62bb86968f77066c0cf83bf0f7315fc69447b78862106464047b58be610323d7c5e508191eae6c685771b5505be029816e8f53079469947a78bd239623cac6131b39183e3078d4c8f270184744478f805e3a1a3c6c0571cfd1e0e2f08e468f0316fc715477f8d4e32e20f8c1e103e108160f182048417078c105477d8ad6352a0f9c1e103e507d60f081f483df07840f74755865234c2104c1e30411081e0f182068e3b1d5438e47038eaa1c0a3a3c78f0f191b863a386e088b31e0c22c46f58f061bd239bc7a70e6d1c063d387008e6b1ebc39a46df8f721b7a1b8c7b906e11dae3dc876a8e8b1eec3a247418f761d023b8c7ab0ee11bc63db86f08dab1ed436a467b8f5219ea2d0c7950b411da63c985a08a731e0429c47458efa14e236fc77f0a7111663b4845886e31d141b840098dbe002236ec6dd00111b5636a80088dc31b840044e018b8e3802716c0511c59381e0e88e069b7715a46dd4e1183a60bda665c4211c21015602a8cca85270184149471b83ca1c6a09ac1e902691a1e361868683f307940fc41fb83ca07ea100c1e5040118663628618841f079c107421583ce0852106c1e704190c6e032831a89df17bc2774d7980ca35e223dc06108f5358e0348d629d1705e400b4e8982420212743c123010103ae07580169d0b016c14682309d0714fc24b4e818b9a13e273fc121010139f60908e0c9cf711042748df69ce714ec6d5c53f092534ee2bc852a852f0ef469d429580b636ac2f68295052e39ca16dc3d705b539e602d8e208e631d1c3984e7787b60d8273ac08f01c939ce1198e7186060e32737c67504e939b622d84849cd717a434f4d6b806a111c6fc431b863635aa734c6d90ec1399e2a684fa861b0c34732c5f1045d398e22d84909cc308cc11883031ad918f62b5863c9cbf1e1c3b9c7b90ee539766a283c69cb704bc2ab4e599c06) (ReplayFast.packedGroup 6 0x1b2c2cd4ecb8b920fba3aac7410d361d52764c5690e3607f401b80b70296005a3a1c7430e453b062f6822e9d7f15a40fe4ebb874e3aea3bbc71d0eed3af63a987b29d7715a47054eb38bfa1992756c15305e13aae11482fe9d5315d428e85969d3b14746c64e978a3a10240c384f69d0f15a43638de49cf315e46974e75827e07c26f7cdef1bf139a62b488cc9c8b05a41804e2d872e158405581f5828e07d270cc5e7045d382e06081fe8e1f1c5438745ad8b8e1a442d686329c0f00f410f4da78ad235526cec56903fd36461db835307b9352e0e18dca9a771714698c033044534ae2218eac9913017c695423580c208d224cc0610931321e2e28ba8990b00dc744815e990700e41114c81887e18325ecc03d17b131fe2be8d2898fb002c11247958ba201043ca42eb807a173c175822498f700ec1f54c778ba201041f84539897214e263ac74b0795319e09784c298b3174402083ee97cf139c272855697cb01043db4be3807e34b25edc43b07dd1236245848c97b317145dbc2df04492e9e2de83e296db16f469d4b6b857e0c8237cc6f90dd52da62e184450c152d9e0348e6096cb17945b0c43f0c152d7603287b696b72d6473085a3044a088c16882631ada0e34183822c96b309a416c821e968717cc1184b4184c60e3259ec0451c5a36940394a3980b6021a51bc44b006637e2500c5cf044927f615f83bd064125de29d84f492eb171422185e50c15245e0628482909305f409a481380b2071c04348058066016c3db47f98b8a088a3ddc5c309f11ee62a285948c0b178430247b78bce17143cac2330462089414b82228edf1744112476d8ba2088a3b3cc7909291d8e01a83ea8e8b09ac111473580b2071c04047339cd20fea398c57b1c451bee02d80808b3f15fc6c044d5806a112404244d382a60e942b581fc890f16043684483890614fc24342998be603e41184235853217b411a44b5825603ac6e544998532352a1fdc05307f5000e0018b8282ef009c2368176860b161c36f878682ef12cc3b7876d1aba36642cf416f857e0bb2003c5f10461000e001800717ba05bc0bb8e7917d20c142258bdf0d522f9c5f585c11c310c16028840f1cf22fa42ed83f90ec2357402d8be1060a2f7c22381d317b214ac3c78b4282ef05bc1f98003000e2f5c24c844b17be1adc358817689332f5c5f086af0d6a2fa425a8be688cb152c2aa849287af382471642958b5218ca0b7c003000e1194402849907be17d40b78a371472113426981d31cf232143538c83190e125414a82dd07ae0d82269cc670d5e1ad46428c83096b17c471d446981260962232c46508d22f6a24cc4991902112c63f44998882110c644416f82de001a182c30517c111a6003844317c1119600185f5060b3acc3568e7917d105be2208bde824f0eec3dc40e98bc216fc333860681cf15ac466400397062f54003800308962f7c0b78007081e2f74074800308920c14091850d021601543b387310ec61dc437d85df009e2eac25a84630caa049c073846d08d62d942df8d9b0c0e2d9c2d4827b0c6e08ac1538e0a81cf013c5ae808f08de039c63d827b0b7e366c63e412797b22d6c236846b024d0c160b7800701d2000c221844b0f760c142328ebf09322f7428a88550f5612bc42944658f76001c2248443089617d4207806b08ca2f620b7c0070006112c5ef800700fe069420780e900aa1d842ef804f00061124221844b0bea01ac3ca81c7039a2f642328b93176e3afc094802b0db203740b74465864e119428289750e6911965ee8bab08d2119412587330f6e136426a84d313fa28043a247b78f56204a3cac0070006110c182c499060a2f5c35b8176860b1ac43548c6f092a17046cd412796ca1ac42df8e2f16d503a6003800308862f6a001c7b7000603a40938bd517be2f840038447081e2f7402a87611aba2f64295830502462d0a182c007081e2f7402a87611aba01443b38731088e2f6429585df047e2f5c3ca80310102381c5028a0716862f9c3538be917d60f6c182479597ba35747608b9300563644231846b174d1b5e2358d90824f2f545ef81d31d7503a600380e908822f6a074c7b717bd039674b84b280071edc003840f17ba0164754878f1d56212402887f90006317436b8b588007001c1f983df089a01445ee80590f1e3aac20785df00aa1d843b187671aba1bec3988b41024e245c07280e9000609ec6c88b6708d62d942938e87167a132c5b6879516d11fe63fc8c5b088e315a3fcc05100b21e3c20785df00aa1d843b187670df61cc45a087f9088e2d740938e748ff31fe46984849909231642208c5a909320147548059009e21242208977190121260278c89122e2d82402c80508822122402cc7f087a31da3dbcbe3100a001c27e83df089a2f8435986ad17d21edc5f34be387e62f8435686b302ef05dc24a480597b2001c21e8c810d5a1acc4028c84975701546d384b0975319bc6cd4ba797c62d8e1388de08f7701643dd430586be0c141b041279aba013c101819b033a372c09382f90456038436c8b6316ba00ac59e4b638a56008c5d34b5f87b619c415b4977922e2d7a3fcc059038e1e3c5b0808f01ca080c0cd8dcb024e25dc5d447358ff2092c39a874d079d2d0602c878f16c6023c07282030336372c0938bab12ef008c370417797d205dc5f3497587b6))) (q (ReplayFast.packedGroup 6 0x28161a583ce93ff065475049f58ace164a371c6e304110cc619883ce93e315cc0b3820893db03dc09249e58a0e162a4efc57f13bb03dc69449d589fe34fa4ddc181077e0c724dbc4a7022d26ae2e282748ebf1d7c24b49a1807e3b2a3dfc56b03fd1ef6374820a8f0302940f9475f9b8a018c248447988ea11e42ab4709807e0fc2354c5c71c3d152e2a587bf02821f222a5c14702861ef21bcc5b307c509ce01c82728033288c1bc86a90a961e042f280190c7e155424846f7940a08e450446a98ce616fc717401981d2182400c85bf13ca292c51e8a9b156208f41368a5f1e661aa4557462b80821fa200cc673003216fc30385518b561a3a00cc01913ca19cc2df8e2f0ebe26ea1bcca2313ca00644d083790b9609b479985511eb226bc4d586b3136d154651183790b9609b44d08f3313ca1fa4020803d001638842a88a6913da2a722a8c62b0aa227d2315c5510d5a27c22a8c4c714da1acc5394379945200644cf89dd0aa2002c03089df0c56042c086837913a918ae4f289a10032267c50689ff13ba2a542a8806914fe13642108a3b003e06bc02386ee8aa327944d08019133e28344ff89dd1476007c54a81af008e152c2a88e21154e13d431586f70dd601cc20784210f6a29fa37bc4db035e011c6cc86f70e12332c53f8b431ab609dc14682f913be39240b9462b8032267c4ee810b0c56277c0888a8a941b07a42a5855103ce019418d830b1c9a13c40d149dd848e28124d0c019134228344ee8a34941b268c50689ae934300643f489a1001628ca4d0ca11135e268411f89a293cb00642aa854b148a27942df8a3e948b15542a187e904da00e4020848114890de60f281eb06f128f65258239147918de2df8636948b3d5431c46378ce638fc31b4a3f96ca3d22519cd4d0a9615547ab8496933f28cc4cf89ae940703e401b812493cb28fc4ce49df93ca091c4ef49ff9406091c4ff4a2980322672508ca11145128fe5028247143d28d652c82471469277612489dc946728cc5228239147528ce1208247146528a652c8241147d267e4d0823b133d28762e483e89423092411e8a44941b0914124899e93bb26bc1218a3a939306240ec472d8ce6179c7a7462b83d6079c14681088c53070c040437984e2033a139c5cb04e6088a00cc37900322824304c5e70f01006600c8a0d046e18221bcc019141a287c1228608803300640e983790c5238846c981d30a96071c2a88e2109ea15546958f488c5300640e381d30a96154431586290b7e110c7a38d2a8c573d2c314437980ae016c02e83790c533bc4304c5ad14090de62a5855501d2126a00cc5ad003207a40f389f900b2066c0cc830f06162814778867306f116b601987e886f318342a585510886112c27840199ec2006401a8033005e00c41bc85a50b52277412d86290c5627245028a110b7a286423685ad04321cb43ae8ba70a56103c3048a1e8b5b27ac16482cb0b5a28a250ac121092d27764ee8f6086f33d841bc89dd9eaa155401a8543005e120431c46378ce616fc31b43799ec2002c0188033006a0de46cb89dd053608c40448a05143a112c77849dd8112103c005802f006200d47aa82b704ee272450e84410896285450f8f5d1432014c2ea89dd021e38ca50ec9eb1422131c50e4d979eaa168c7b0802f006a365c31943799ec200bc01a85550a860a9c15584811ec200c40198379070a18cc2e38db29ec33cfc02e878d08c93bc6504823b143d1fa61368ef08fb71f6c05587e89ebf105c1fc4605887618127aec5550a9607ac0f38109052212427adc0db09253d5e14680611a9a3d5a7acca090482287a7abc5550a962d0c2484f558cea28ba7a9c11313913d4669383ca968701a45a14f4f8b7e18227a6c6f1015d3d2e2aa854b1e9303a424846d9827a1b627a3cc7109e93d162f3860693db132c26289ec9c67023c7194f4383d2079401e81589b5f184c6d74f4183d2079c275819a9e7f07a40f580169e7b16a431d4f3b8ae23c526f8c1a71be13ce627483209e6f0ebc1e54f3582ce081a3cac5f300d21e52799c2e104413cc605581f28c4f189c31685ae8c2b1b1430a85569e5f157c73a4f2d831a064c00b411b80da046a795c3bf0afa06546c046958b56168c34a4f298afa060c1074f278afa060c6c04f25877e06441064f238abe3c4a790c55f1e263c7e3bd85869e3b157c789877b0b113c6e2c581170e071c0c3c84f198806113278bc0c904013c56105871f8e3e161a733c57b1cce126a789c39b014607ca788c57111913c3e25c8503099d3c3603184fa9de70e947794f0b80c61032784c5691a693c1e06181fa9e0b1b1c2cd4f03897e04d2780c3b905653bfe20486969dfb00c40424efb81562e0277cc39d06aa0f7277bc06104590c7e27787b5063d1cfe39f86be859f0e5c10b8343059d3bd6230809a9de7054c0fc4ef18b96088a701c5ab1c053bbe2b48d8c9ddb1a042614eeb80ca08b2774c5cb044109f6114827c9dcf15a46f24ee587420f72771c5e90ca5160e2ad850d0b053b860618d569dbf14342674edd88b611fa76dc64d01f2125a3d9c5750b311cfe39f87b29da311847684ed98c5e18a42d747ad8f5a1af23d8c7470f61382e1d380c103f2052c0a88e0b0a7e01d400b8d151daf048404d4ed58ace1652769c0bd0166005a768c0ef01353b3e15f82f09d9b) (q (ReplayFast.packedGroup 6 0x155a817c48f08990c061d9830083eb0e642b181f49c3f08a419c8e1f1d5528a62b58151145140b60c3805703b9167e1dd859e86570cac7b34f019e020f72815c0db16d928a606481fa832b0654514502980761a927e9c1031fa6005a6cfc5ef1b3d409e3498c5086e309341cb83709aa3354430990208d77172c31942cd87320b34665452f8a5e07c22fbc6430bee198a342c69b0a021aea163c685097e0b1a741c3291fed05d629d8e8282e31c54665400582ea00140b8502587fa114a7b9c3951ee50b360a382cca04700bc06850218b46194a80fc2c50641407622d828f092d406e33e86a0a03317942d750178cfa1a543504fe99fd21c5a1b6c33f07950a162e2822485030a141b6828099970e642b1814703e11dbe1d98cca8e871c540f8473d80821dba180c16d0ae60c043a18208859b1cf41665015801e004c0405013807228027e6cfcd1801404601c803705d9403e06a8b56971b2dc4583810d17193e368048f8d01a5403600581588c9f0364327500b85e200f417750098022002c0695007805e3a8a301c60307fe1142802c64f00660bb2801c6cd181140061dc8fff87ba3ff615186c89ff719347114b03847e2c0a7fcc57d07fa041c34b4ff787560f1a7c3c5c50b820bca77ac3fd0af63e1a328c2571de9193e1768fe7044518d632786510b5d06462d48634831706440c580169c931b0c7244ff5806e00e41794ad195ba2b4411d8ace9d5b14fc2308eac9fe7044c618498b8d36262a78bc56b074a3c5a7f8c67d1a9e1a3a722c69b1c893fbe25f85569fdb0e4c1e64feb8e463fa638881bc9d6b0e940f2856b09a61df431e8eb5174d320e7f38c8305d93f9e17685cf05e13df62bf8f7c9fcb019c0cf4d4b857e352a371c5730a061b8a7f1c2ef0b963b7a54aca9506fa3be27b2c03102b109867b282609fc30d3403681c09fbf015c0404fdd8076374a7edc3cd1a8a3f3a7ecc46b00593f5e1dd8d289fab2d0c24a4afd8afe388a57bc57f1a5d138e34d84b90a0205b42714ae795ee2b9c1228afc9f673ecc00383209587044c5614f9d9f3a2b4c5f6824118011c3e38781c09f9f158c7e74db99b8a002c6dc4fd382fe3a4a7e8c563072a3f3e0a081f09f9b08ec5f64fcb82823c3a7e4c3bb07b93f1e19c834d10813f162f686529f37178c7cd86a09f87151c7e0c0b701353ec67d887229f7f1b345fb4fbd82063a4a7ddc3ff0929186676c86190b5d3ee622d8fa69f6f08a45fb46e389721b8a7dac541174d3ece15f831c9f631c440df4faf8afe360402f8d289f5b0e8c0ab80c703f13eae0408fa9006207e2108c1e7042208327d4c02f0101066602c81989f4f0ff42bd8490810700bc0414fa380ae3e8c0404fa580ae02147d1c00d02113e8626185569f3f3e7c121823d17a93e7e5688237159d3e767ce823f047a2b727cecbf104922b427cdc5a70c0d3e6616a838c9f2f0b041c64f918d920f727c5c2291f1526ee15f818183023e444dd4f9599322c0c1218c629eef15fc6c08f771a513e4e1228bd49f230c842f8823100c208327c7c059033d3e36007819e8467016c1194f8b86722fb269fc5031a7d3e167608f849f13019473340cd819a3cca7c3ce9109e53e166b18ef709293e0e1d5833307953e063668a309eff1d241e74f7d86fa0b040818d289ef71b446044f798af61ed265ec3a3197a0bb27bbc17902053dd61fe844e9ee73d3c3c04f71872a1e027b7c1cb1b013db61fe8494880b101427b4e8b8afe19347454f6b86920f3a745c1071c4539460c18a289ba311c46504d478ab234d2392c17f1d150dbe02b808485ff351c39241038206374213cc36f04f20bfa105c3b5041504060828e5081f7040407d4f1782ae3c5a7b4c0df076a364a7b3c22917d93d9639c87189ec735841774f619b8a002c352462f874618bc10e82749ebf01941184f598d1e0bc27abcd590c493d560a78157002d3d3e6a283cc9e9706045144f499a4e0f327a3c3af06963d444f84f418b9e1a3a79acd2704153cce2b58e6c9e630e0c1bb82ee81f703ec00b4ef1829a005a343c2c30d0d3b7e17782f1007a088a30cc45f0c313b2616080169d6b053c00b4ead83fa3a7c0ff48bd875e0eac45e4ea180721fe274fc03701a539d60ff81fd006e1a92726cd45079d3926161838c9c7f05b41024e3985860bd23ceccbd05e919163ce864496830e8c1688b409c6700540cf46818d0216ba710c05b0459387e1b7827e9b670b441c64d9785a209d26c9c5730415352e1df838c8e8b00e43a24ccb82da15cc1044cbd870609d265dc6490c9616ba5d3c3a503f92db62bd849696cf0ff427b4177882205da558c55b1dbd2abe2f98b66954f014471c463d801a18f2511c45b144527562b789d48c0b170c3024a9d80963d7a54dc5731e692a561d28eac95170e6473a429980d20a62360c02516d919ee360867a947b0e6c51e4a7f8aee388a4fac57713e929ce2b38e6c805b00b45d34a6d80ce3d02534c0591a95297e1dd8e5894b332f435386af0d5a32ea3bec1e50ef928a62bf8a288e131734384476d80821db2525c4491d3d1ed603487b4948b0eec7934a3f8aba128c2c44a3d8aca3cc251dc565079635147984a358abe0e6428c85870ef63cba519c5631e251e062b2878094530f04083821494473ad42404a11874e3b22506c0c11de528262b7855f0b0d) (ReplayFast.packedGroup 6 0x103c1c3854f002e13a4535c40f006602142058a550eda0aac3068a6b14ee29ec20f8a8c94ef10c420c8a8094d729f454b841b1511295652a8a6b14fa10445444a6b884a104c53d4a5594ca299c20c8a6a89d337e472181348817103c20584e914aa29dc019805d010e406486381d31cf62ada80cc4e9218a29526fdcdfb21b929de7a090c514dd29d62a985410c56324c24244e989d23d0420590cb14dd13a6205840f086e31643618a6b14a613a453b4a538d5e1a9c529903914e9189630886570c49295620590cb1349102e36286c314aa16bc2058a552032109c215842f081e26a41c483870a9e00cc59c8223151237e47218135002e3b4c76850dd9c86074c1784a55a032109c21783df081e173c4d490c7151e00cc02e808703a61ad452a501994423d062e290189e73356c79c87b48f2f1e5c3114a4f8d863d02526c6c30be317c434f4a43a1ba290c81c8a4d21be1a9c52750df8d8613a286ec6c50aa60e2c2a485410d5a293c6cf85cf0d662932274c5ef09d21a7a86dca750d6629aa81cc6c305c240e286cc42914f5406636286c32031435e01c826b21ab047c35250d3825607140cf50d18d8a154c1c585490a8229dc6cf8a64a19f1b0c34750cd88e20f8a865c40f18b143262628a96a18f431c53584271511431e215843114cd43162e884f8a1872a443578a54956f29dc3578a5294c7298c3578ab6a183165436650bf902e188440743f9874207e2000c41108d616dc1fc800107c542f632c861104ba1892746c3db1d192f56568824704822f527fbcd831fed3fa60a08fe91f9d42ee2b38de4a0270ebc2b88d869f2b15e41dd8d808b7700a42dd82189c6f0b848094db780b200c471b4af59f2a08f411b8af4992709ac3b64c6d84d63a822efc5df1b6d2f5e5eb8bed04722b4a632cc6f18ca13146344c5f9e9e1632587cb05098a2c3a403cc5f100e12744064c5f895612944b84affa08a3bf2578cc5f15e22c3411b8afe98bf31b4121823d18bd31b663682391925200625484af10014036009900c9cbf14642c545858ab615bc7878e5f0b09365e1d183831b2d42e633086e50f1542de10b8bdca16b0e441b650b38ade14142c35097a12e1252271c57309c52a561aa8a948c7b079431e50a9872a42a271fc3b31c7d401e0919006a16317047a24f2f87323cba328c0ff0ca11cce0298732896b017c25a431f80ce0c7a7dac1e505be3ed444050a5872a429284cc4eb213142be1d683ab12192c5658a8427165920a628c882897c70bbc5f182eca15b125c23080d6a1570e6c0f950a9873623ea853c0110016035a852ce5d03e521260a68848a14715c42b788dca09b037c82650a18ae21f6284fc3af13e142760328dca8417037c105509b8a92154c24b4f318af613ca2a2c7091e61126e2a2849aa133019c20650738022002c0674deb8ce237aa835d00903fd212e28c8517109537ae8398deb0cee41a48358494a12f2db4206431b863613c23cec79d07d518662d782550c3142562d1840ca1270e6c0f84ead9d5a124a848c37d06e60bba847cec11e4a08c2846cd6313fe1ed2845c58b2113360c1e75087802a003c069508588e22d2a841c5490aa61242840c42f19a9352e0f38d4aa0db316413584829bd741b46f550759eaa07f26ffcdff20e941fe1ca81f290c33c84430507d8b9618ea7facff50d49212625f88489bff12ac25289729bd719dc83985810d9a0e741518f9d1bd637fa83dc4c11eb141e66b883e90db617341794dff80c208c477b85a3057e1a3c76f45c78b8e37fc31d45518aa23b7a83bc5c10b8a0bba83ac80b093a2042839c58107b61b327d0cfa107d541c601f82f2a0df224c4b280a50ffd1e76020879ca0db0aa48344a3b873628ea835c2a316863e72834c5810d993e861d28157007607e2160c2c1070e0b0c7d0506798ba3cda832c16318a92176052885ca0c702fc00b4f3d8b9634c2424c2c110911c7e2d18f3c840f15c438f8206a0c3157c2ae88989f9b3f345eb4ef1801a002c0844dd19ba232c26d9c0371de1351638a8a3c99cf339c67c8423164d324638482ee98072f5c12e8c0298d700c417a48b9869222e262ec395072621ba5c2c3ad1a892b065608b851696043456c4b85821e044455c4b3980ba00cc0424ac1970a2ce40898ac098ab15c438f820895df029c051886291e30ebc79a488185b236ca3f8c8f10fe23c844404ae98ade161a573caef18aa2ba411d824715cd31565778249047e2b9a574cae904823152577caef18ba08dc1218ae698bb324411c8b0a95df31ac62e823d15dd417e0aa814d020541762e6868e8f3b0e8c01d803f0f39416e6148bfd0d6a30b27bfcd251efd416620685ab0985415e160814d026941560c1851f09e521ae052886aa0a715744b150518b56168c34740cd8c6203323dfc0c30f7d413e2b883af0f7941361da8f3a91730ce445c4eab87623aaa825c53d026920a628288289e2b15c41d78f148937153424d504985e219f47ac4fe787261f7a7accfe71eb138ce0088e32a08f03dc79450458026002c0af4d45947a35147f65043877e277a820c24d04fd40fe6218c4d1a07366c2f08d02859b1a3416649dd8afe0eec4ee503d9bba381c0fc503b862635b27d8c1671f6140e62e78690926f1a3449b5037818e40d60a881f8a06700cc0405031802a004c08446818d02)))) (q (q (ReplayFast.packedGroup 6 0x289e1cd8fce944b0d3c5b549a5934a2faa50dc5190b0d285e2c38a13868e42224f9cb1b13e62c92362c0f50d89283e236846b16a127de1d78fec8d4f27dc3538d1d0d56331a353c6a70d6a333a4fbcccd1a3e1abc68d49f3882a2cd24f7c3ad079927a660690851855279e85c858a93c714342c549e1a13e349c79b48078abe0e548094801900e128c400470f9f9e050438749db9b060f2a4eccd450f0d275e2938c3a93a70d3c1ee49d18ac61a346a049cf8d1a2e82267cccb0eee133a4e6c6c9189127162058b9a93871a6c64b42018ad6030c10046bf9d7a1afa4d9c39d136527062b58f06937b105c56e430185760cbc34d8300937315f482a49b580fe077a4d9c2bf069e0bc24d8c2bf069e0edc18e49ad947a269e3bd858a934b2b9411c8bf693373e7c5eb499989622f0a4b8c57509e51e661dd8c7e8ee314ec0fe47599fee162a362c3c11a511aee2bb85568c7711bc60946338a1a161a311c1890f4916de1838e708a57016c72044db811e043455344c9806a34b2259c5b7156912c62588bbf09b6308a258c4d909ae2f2a205c40b172e13145d0440b8992131c60a438b88221d647ec43898c2640843194309888a316200ac01514ea31da00ac9e1002a2d0c0348998802b0e244f08f410612270400a838b14de291c01085b708d60f8c3ad8771081608f452d84b10966160432a8aab07b61b3a205c9e11e820c244e08a550222044c4f390d713ad0e2e4f08309048209245218a40871327847a08a5508160c2403589e11e820e2422a89e106122954124863b14ba40e44ec438993c23d041848a550aa618ec551824114922d0c2f980691a9a0a3484b4309871225c47a089a71a76096c53285c51382295400a86c50aa6152431d87451506274c2db846b156a1d6c3cc83090caa19647698a8486131b143618309150a17842d7438992e2285c52a83890a560e2c31d89b2871725c44e8862314aa1b0c527838b0d661ab45568ab30d76270c2f78ed887171b142a9838b0a92150454c8a9f0b961a9c6cf8aa08c4700cc4e08a55002a0e041c384411cf6188c4cd8df91ab611b44fd894914160bf4516499b944a09cc4e6452b87122954205c63b15450e261c4840b1442284c02e852b168626666a6875d851a426a311c05d088239ec0438df903a60c822e7c1d3010d14ae5138a0b047e1b0c36285eb0b5e173c02e80330a56110404381d3141d14ae29584c709962a7a295c52b0d66298453b89f28a57295c53b89ee88170e2436286c3136226d42f585af0b9e26e435386b3137a437c4d643899382184432c8389136226942d8846b0816266429584e98eb61e64311440b8c7e295486b909a87130e2431f840b0b46173c3ae844109d2436a3aec05d0aa62ce4206812116d913a620585cf071218fc30d85490a82110427486790eba29841ed90c08ebb2a7c26589ef14ee2a02274c9c108d6295432c898488170e24019822304d625c44e780330446096c2a485410d8a154c1c58d9f0b6201744e0846b0c4a1e6c3ae852b0dae276c01586ad081627142208e42871300cc4e086590c22005453785b708d60e24111874504b6266c4eb438980ba00cc1c483870a9e173c4f1844109d22ce400b81231da1278e55290c914dd18a602c862893c325c450b49d9955a1a9c86f8c4693a329c42e589cf94a643424e0c97114f63d0454689c112e229ec7a08a8d0d8a154c1c585490a82173c6cf90392185270e362907c93832a3c35386b31522437c544499b9eae2ad24b8ca1b152e321c54b8a1312e211ac236899b14aa0fcc2a985490c7619c455b8aa313b229241358745047e37742e78a5d05be27da4cdca5507e6154c2a486bb14a227624b8ca97142629544cd89710d762a8c2db801514ce291c67e90d713d2275a4b8c99b152e29541f980150d8a1b0c1bd8387138225c42268451006633f41488dfb00ae048432980810b46073c7ac822493832a5c4cd8a6714aa1aec1f985530a9219745248241047e26cc52e8dfb0925266e4e08a9714aa0fcc2a98549156e298c735899b21ae273c120823f133237ec4e8499b87120e044f089c3048208fc135899b13c637740918fb501a939ae1f985530a923d6a531c3f30aa615244eb8a51807209ac86a84929383195454b8a1307e600542a98549203219c455b89c11546291c2db89e98eb22ad24e0c5490aa60fcc54b8ab714263b5c29587571b3200543618a510bbe13444e08e6b14c527061f989e91bf6270280cca550c753b5e028810f02ed1aee36286ba9da717843298291092533f61f9855319f918ee36285cb04da18ea6fdc03300ae04843c6808503a611325dbc0511ca52ade24c849294ef0dec2a082df039a29dc0ad812303fd2ad601390cc952f0fcc8414a618d661ae45304a818d6a295a53ecd9914f3175454e4a7780660b7c0e68a6ba02a0572533c6c5051e3f124e0c9c1048229424fbcab514f2132c4fb49a9807a2eda205c6a7219e2a7a00ac40f002a29ac6b8840b1352107420b8a66935326a420889a4881700542078a6b1ae2102c4d390d914c929ae2078c5914ab154c2a0848104e611fa00ac01500ae15242058553092500562078033010e0dec1c3801514d637ec39e4015881e00cc0428a77002a021c205837b070e295472181d314fa3b4c641821e94fb00cc20785530712021476b8a778066) (q (ReplayFast.packedGroup 6 0x10601484c9180e01045f4824704762b8c2958bf4808317444d44029861231040208c070052132612284c88053010460380290612310422385b0899331645f4404180520c246208ba3145628b42648bf50e662b8c39a801d17d201042e88b590f2a2d6c3a28223184601840328b5504c6108c5c48bcb144204340d38b3c8e6b00a42648bf50e662b8c184824718811cce01a844703a628e2264c309188213242eac23b17d113262e88029061231041208da315c5022e1238ae2805300a457183091882022c067c249180d022e1848c41187200a4571824717d201040458a00805330e41848c41174600d46ac8be90b6a36945b48c230baa1ae46038c530e6a0f6c3b087650e0e1cac6f484c900522f2c0e38e5504762fd2014c0290252014c0d584d91c961ccc17c808d06be0d6403f82c90432052412d80a103da033c5aa44c998720c2462086b30992313a39ac3091882175401a83fb17961cd409085bb985e16ec5c44b6998720c245b48c409b4b0c246208431185d35661848c4118723af46bf8a0096d33a04500c6b3189d0c261848a011ab23a6c5b44b3d967a312a6acc5c316c928061848a0115c61e0e3dd85c308921e0a500cc3906122e8c00e81b514022e240358c2f151e10cc5f28c230f4219dc6294be5808a01cc3758d9900aa2cf45fa8e0f189528065d18c39036a00741848b89008a01ac5008bcb00ce01946118bf508422a3c7094a01974630e40da801d061201ac0b181d718721be45f487c104722fd23e0cb89008a01ac0348c2309622a3c21086ee8df301ac61c8b8918da2d540868ed909ee12c409287c086132e8c184805f00ae018c0308bcb15c6308c5fa81a7003a28045f486f918723a242108f071b4a177a37cc4451d5e314a184cd5917d21be41848c388df328ac6ac8be91db2308c5f28bf517463b4c571801d036a108437c8f0798da2d540248073022630ba76cc43b18b13b4e2248c589ab3280423d8bf49403280426ac05702421352500c23915c51e5e21e80848ba7104461745b184922b8a000c46b0c22196c2e985b30b6200043cb87608c8b0bac62745b18c2219143ab42e798f2312c603824517d200cc2d68c471da6111c60b8c2f08d61ad462782eb14020b9c16b8ba3200a00ac12d86d71ab216c2769c6b91871395e61c8a2b145a1ae43598c07189e35fc5f4823b17ea395c2fa844c9d7b1ae46034e8980be018c2584a91841e083429d8a909ce3003c005819e9cd73cbc3bd8b7a9cbb0e546c449d1867e276a240c56b09011e5600a87949343158c4d047b7802a1eda312c14713a116c62d886248bdb12642f64be5802a2f925aec01516b918a6018862894930edc5244bb78896282a2ddc41b176d0b2e16585ba900b00544024e1f8762387a36cc02b0db139167198f8c8f3b28743ce4619874a41d22f6c5ed211d0e1665d861885830e141604dfb84da41b26f6c28d2039367e19d8e44968300545a04279876209e25adc01516b5220600a888093b7276c2c34d87858a05ec6e64d838a42166a403c395075e15c440383cd021e3cd26a2c571167212bc3744c5f872a317a53ac39114e9350e1cc87809a83146c5b34a9f87fa2a7a63ac51b1b190bfe06f82fe86d70f6c5fb42cd859a1c541b58c749a5b03dc6d54d278a36166a552c39515492ab62848aac9a3f14547f44d1d8a1e2a3235ecebd0d7933f636390ba97ab072c60a4ad197aa2b445f8823917c12f3e24f83e119ad2eb62ce8d8c955b15cc0b38aac96f32de41e748f191e20f3a5c8c0a7014a21c2566c05f00ce39ca563d0bf0fbd06a60d48acd179e06cc5c841a983522b1c0d68bac835306a40d38b0681a3004400580d099f715ec1fe869699ab3d441044bd78022002c5eb4ccd8aca02948524bff980e2ffc3568c00990f0ebc7a4820a98ff0f0472c4c2b82ce141c62a4c1581ee3a4a609c4a50aba404a559c3c1156508160b1820497af15e439280f1041d17062e08d608e07143454641198e0604625d0c5070b0d297e1d085691b3a297c0fe4b7f8ade2a325bdc50714112de66c1858694bf3e5454c8a5e967315c410547239e1e1c8c4f84ab787fa3cc255ac6cb0b312ace2bc8e5919123602556c3af15573fac1044aa7872a3f6a552ce5d1f9d133e2b18147099d1b8e0b386e28e471dd43914aa386163882550c07d00ee005a54fce911bcd2a66048803719112a5e6948a9186e607fa309c76d1e7a120a2d7c6130bd616ba547cc2f171204445714a8d8ab6161a240c3e701921202542c5670b3128862f6828f0b6e08ba49cc4291fb11ede01e87b69263001c190822c91db24c447686211271282e02d8e42940f072c1af475d94421d7400a8a0b0476281a510ca8514412a260918e0c86e30dc43a5475d94621d743388a668ebb420c3ae8b42950b3abc5184a838b461a7a540c12f1a860dcc0fe4a7b875e0e542af8a779e9e07ca4d0c14103dd121624289a10e4d29d62578d8694e3023c5534a6f816a418a532c0bb1d11298e5dd8ad3034e2e52530c00f1bd9297652e8a6116f611ac5bc4a6188de11c466a4a5d99f62dfc2368cde94b70d444fe4a5789be307252ac4af2115294e1a590891cbd0f2e1c8833d079529462be86c4949f1b2c6f245498a8215242cc4a25876e2892524c34f1a09291e5fa8c4b04f62e22521d03b1b99290638a87871cbd) (ReplayFast.packedGroup 6 0x6b425940ad96b2087c11182d10b4616946b6822f04b216da046c5cb04da1fa4110800d00160b641688e611ada16a412c85b7045900b60168ae3003e305c0148c41004202346ae8379185e11b45aa86d7188e00a4620824704e62fa2046c02d15c600a4620801f182e1d843cf82490482091c2fe85f9180e2fd45f4808d145628b45a18aaf04ee0a3c13482d918963ba43238611188d023654e8c22808b196c617402d808a308c0168bf50052310400f8c17015e2fa41228c0718f2401c6258b55011a30e473e80ac811b00b45fa8029188202bc5f48245180e14ac04640af808a308c0168bf5006600a4620801f182e31e4803879318962d54056cb89185e196c76b4045805a2fd43da8f7900b6007c60b9007168619440568c39008a00c46db8017025e13d2056d0071686194414582771ab617cc7428b890f6a016c0148c41141613ac5d18bcb025201340568c071e720b1400b8033048a2fa2056d00716aa023c00f8c17004e383408586dc805b00a4620802d17d200cc11f8c071afe313c0568c2300ba021c0e98308815b007c60b802d17d200a462085ad188e02b45aa84b30eae3664019823f180e204c5e585d707f630e473e85ba815b00b45f48029188208fc6038d7f189e2a2418440498b5a2fa2016c02904763102014c01f182e00a45fa804915c602b40578be9019e2e8c07281cd005a3904044805d024630bc6118b5500aa3824360402d80522fd40578be900922b8c0678ba301ca0734056801f182e110c6178c2300aa1d841c58d5d188e00b4360846316aa048c5b140e5815e2fa401480e517e9033e0148bf5015e2fa406780e5846e301a067c01f182e039401480ad00922b8c00f8c17089638445448e7d0c1a30bc33782a50ce6283c5238483122902be0248ae3003e305c0bb8ba3019e35fc05741ad87ae312a067c04915c6033c61c8a371796112c69d80ad00522fd4603832305f618341548349127d05de0248ae3019e30e451b8bcb089634ec056802917ea2f640e78c070646022417d883f068e0a9c49f40cf82ee2e8c5ec80ce82ef007c2638c16819f301c17585d0815b007c60b80ad1872109461740ad881e007c60b80ad003e305c0248ae300ba17947218df3174602be2658c4e815b174c611408d803e011460b404980920234603802917ea007c60b823917d22f64022404980522fd42648c390b8a2d94611808d180e2f645d185c500522fd4024801f182e31b45aa8c2f02262ea462581770caa19643038c47099616ac6c78c4e811b00a43594045898e2e8a014c0291746007c60b808d15c630bc21481ad019e301c1218be9015e00ac23d8c6d17122d54022808f08da01cc37686f10db202b20d6c47b151d033e0468ae31af22f2c023801f182e10a40578029174600ac03986ed1aba132c62781ad16aa38dc0678be8835b007c60b86c117d20b8434940af811a2b8c0148ba30366069c6038d791795023600f8c1700522e8c0158a2b100a016c5f48d7504ee02345aa847b1712023c617846d021e31e462581ad015e0974623872d081e110c5388c22835b11b42de86f50de61e6c3ad90bd0d82311c207872c811b00bc0d6801f182e016c0148ba3098e30e422585cf010e00a45d185e703b202342258df3189d06b600f8c1700b600a45d1878f039203962638c38811b007c2658c168053179c5158a2d005213440468ae3176e016c11980311a5630e46ba83bd096204ac0e1862914d20c4400b84b51a52095c2a3838d013607dc06c408d985e007c60b8a2b00d60084214808d1796011c0728be917b21edc1758c0700c2313c0d68a8f0b7201cc3768d5d07c611ac2368c4704e62d52072c01f182e30bc214806b0bce28ac5168243180e11ec5c48a8f037208bc18383030c12311c0728c4b18a63a3471e8b5e811b179c6bc8f5f011a301a014c01f182e00a45ec8be9185e0b546ba8b430086016c6118ae3082e0fdc3b08d5d019f24e406742d5803e305c01482d515c62edc0e68c39098a313c85882e305460d8216ac02917b22fa41c18c2f0373044400f8c1708520a3c62580cf01cb11ac7ec865901c900a62f38c0700522b8c23d8b89185e2a3c046801f182e10a4022802116863d7c6118bcb035a1bba046ca2b145a090c5f4803d0ff20a1414582d51a6d00a602d80311aea09dc0148db7025618a42078443002e042c0768c23011a2e240288e3107ed00a602d8d750bce08cc1de8a2b100a2fa45e589fd064200a42078443185e308c02981b8870711ec5c441b9803e305c1fb87611aba3f64067c609188d00a6018805b0bce08cc162801707063a8c6428ed0803f00a4620801f15c6010626a87828053007c57180cf005201043b38bf4808306e42ea402983722fa400f8ae3008200a401f8057047604845fa8081039a0b9a0dcc0290c8a010400f8ae3088e0c22067c01f15c61eec21e80411881007e01480cf1882007c5f48bd9180e28ac01f81b917962d74359c23d17e906e601480cf1882385461c801f17d22f6460381b900d628ac0b181dd047a2fd43db80610df1174635b8c4e803f00a40678c410b8600fc00f8bdb1845007e00f8029019e310470a8c3900d6108411c824317ea301c23d8d7917122f2c54781af0f822f92067c0cf048e31dc5f440cf808200a41f2824717d226a406744c984722fa2184c6b31871))) (q (q (ReplayFast.packedGroup 6 0x10c12d840f02b62e941fe8c2509da1d84165902689db13441fa83f70bb6014c27642cb8e56132c1658c1918ee2faa41fc5810da21cd2285c5810a5a010c0ad85810d9e30ec5d2850b046520e61ad83031ef520ce41987d6906b170c1f848338f221d4c3fe83af216a1fb2410cda918091ef62b887bc8607201c181882089db00042768bcc90430d2c19f8834900f0c0c41e834512491e3e346892a84a31d2c298877304a11d6629e89768e6b143461d40438086206a382c7350701046608c858a8ddb00547cc46d5894a261a24dc333067a249a18dc31b13e50cee29f809a82fb126c79840dd87223a0a05bc18702f9010e0f28581067615c47c086ed008602dc2ad850d1e2a161c06f87910ea62814419829710860cd452a829f10b102de2ad875880870cec3768d2303da16040d2875b0ab61e3c1648d3502a6212477986cd0a7a14ec05b8ba5002e010c0c38bcd0252201c27e851f1e2a3e8406e8c190056052436a8704900f061c279805d03ad1e3e19d86ed0eb30ebc2b8850d0b0e1e443a990b512791bb66918965094a13562c082d18d9a30c2063c3a70a7a12fc16881fd018e057219dcd2309aa0cec46488270f1e236219dc6ed09aa0cec7958d230b020d6c3ac834b20051d66428884310761294286832907221d6219dc4d51a4625942528f2b100e211c4a3833b05920d6c5fe4813867a143c4ed48078dda24b2402c57d078234a46c0818d01f5135626a88e290070ce4755417d82fa005a376c5cf1f5a3ef408181931e5a345437644d58eb63c9c1be8f29030603f47e984d51e051f06009800b02b91efe0188a6a8f77143428a88528f6f3f7476e42cd867e0b34519479f869639347e8479b802610323cac50d13ad1e4e1ca8a768f1f129452941738e8e1c0a004c1731bd20022128c68d02862ac2008c3c104a20e9c3ad80110b6603ec3928fc31a5100460bc814b00211e0e1cc81f28ee314346c4452b8a1a14aa3adc3a7206d1d5e2b88b391a4a1e1438146458afe28a42b582e71d26191454b473f9c363c8a39ac2491605039606f83b501c91ba62b886e916711cce3648c308e5b054c0ec46f987ca3b7237ac135002d151e2b48546815f02bc4f446f398f61b6c723425d874a0972378ccff1ad1033606689068ddf0eb448e46ed88c23f0236ec98b00011b66724869e8daf3ebc75a46c18a1e3622359c80714f5196e8248a248caf3bdc116806510050b3e2fe82cf06861cfa323ca25213a292212ec5691b3a07f401b83bf04ba024472c42219f5a34d477981530a7a02dc392822106fa04d47e9464581721c9231dc9d9147d184653290348c1317341f445f98afe03dc71145d7875e429204ac095002d08362b581e508b615ec67d84810aae03bc07984bf002d062e0c5820c8bab2b9c155876c8ba702e406480168ba3054c4248ef314ca061c03a81d685cf03f417345cf897e06340a78eb88b9705ec0c28a648b7b2a44075c0f101d516ee1dd8f768b670f0407d820c8b63017475245a98d9642ea2a3c3a70e3602dc0fe80c7156514ae3468c3689eb1a8c00044e987d60fa4005909489ab052c7e944cf893e144461344c98a363b32263c333154912d62b483a70e362a640fe44b38d1a133a238c53d156d0fee3bb8fce87c715e42b4859887af15a42ca438b80fe04921c1c39d1b690e066638b35047a327a18dc31b19c6105c67a431b885e108c66942ff85fe082a18ac77b1a8509f61d8827c86130fcc65c43078e8e3472181c33506760cbc41b42fb97f2300420a8bfa8367018c3d740af815e06ca175c14b14c909762bc818b1b01046e37287370e0217f4036811b069a3acc125c25d04950b9e2bf845b0ad6040c173838106f6360464481fc85cf0794540855685c739c440942d984ae026a16ac2d5161208e463442d5846e08f457642d1874e07fa134c5771cc508ce1198143028e2082119c879028220e2117c11d1f51088629d8d80843f110473941f78ad23a720dcc3a50f7d06ce5078b46835b2ddc65b846f199105de061856b0afe03dc54b40e58a1a3cea067c0c31e6502be4f48a0f0c7502b657a8c9918e608e4588408d97d6022e621823b17ed01a611b8c9e80b70d0c6ec404d998e326411d8c72809319dc56840458a42363201ccd5b063500b610d8ec880530c54188838c803f013404786dc8003007c60b8029188200042138c2e80231dc46c04001805a00a46208001188e0044625803915c60114024403980722fd40148c41145628b41248247180e02345f440498002311c01c8bf5005a00a4620801f182e016c0248be9048a301c72b844103a6308c617878f16aa1b0476b8757171236641468e531546014c5e54049800216b46234039805200e46204011805231040088bf50073090411d804915c500460148c41145628b4034808d18f2022c5f44001805a007c60b8029188200045fa8241047608fc5718be9180e395c0198d7f03a611043c68c4f184630bc5c4865d1dae2d541358ddd09960b7c5d14001805a007c60b8029188200445f4824715c6395c63c84411896308c0008c2e802300b4034801f182e00a462085b3145600446a68c4b0cae18445ad803916aa12cc23884e880d300a46208c0705ce16c2008c0291882007c60b8a2b145a0044005806100b601a45c48ae3184609246038b59015a09ac1318b551442) (ReplayFast.packedGroup 6 0x140818a4504321e7414983531dee0b5e6218ae504822fda149c57b0ff60e02081c219000a1e74149847b02063bc4163ca2f15ca2fdc11e89a51812098c14283d31101040e0028293043211ec3ce839f07763cac08183dd06ba086c4d24293843200143ce839f058e28bc14942c7843200143ce839f07763cac08183dd1dee0d7410d8ad0852728c45728c43048209245fb8c091dee0a4c2db4219800a0aa408c879d092a0ff424341198432123c002839f0232291477882c70fc6015c6c58dc505ae2ea407489aa85af147c154844d1b920fc211fc35306aa0f4c0e3823e858f00141548219091e0464163818d8a3e1b5208cc219000a0aa424780db1a06372416b806b01121e3401a844d09fa063408c42d78f3a0b5c22883f100761caa16bc00505520b1e3ce8486847f0b1c317402d813600b413a4219800a0aa46e48ba905ae086413580d11a9a0c4210cc005055237245d48219076e0f4c116879d1812310c11f8bf6843300141548dc90f3a0e7c10c83dd145e2e2c5ab8b41044a04340198ae4843300141548dc91752380c10c839f04ea36bc18842d7800a0aa46e48ba905ae0edc116880904d60c4216bc00503ca0aa46e48ba91c0608643ce839f05ae09ac188822d14ce16dc18b83830d221a9a188c79d01190b5e0f282a91b922ea41cf838904ea00541c6872905ae08b45a18313062213da394c9a907f10b5e0f28015071a380c6e48729057e0b5c3d286a68e530894019838087130aa41c4421984aa00141548fc5100100ae12d84d116ae2fac2438025081e0ff410c8c250e5236640154809800a0aa43ce8d55098a121a400c263000a0aa43ce8dc91752023227bc22d1cce2dac6a68dc918f9100e20185e309ed1b56229844f0b86366a34ec3fd08ca1a7436a454598ee15123fdcb430932018404c47eb8b4e353a3f1cfa5148a02223cec00505521d962c086c88e0b31e47ea470384a6026a34ec57b098a125474884fb0d3a185236ac57b092a3a4470284fa898b0ff473942d58af612542498e2508be3b8a0c6c4af0da9040e2bd8d81031a040a11bc2d50e0a1c0c3b2823715f21314580476595e613145754705848608f46308c5b098a315a16acc650e0a0b5411c8b0e8e0b325464784c51919112622480571b8a120a122cfcd048a08fc7c9424597c208dc5f84069806a36f2026c04d00d208fc1228c6287030e043828b1104823262034c06919151cae5728ff316ad06de6148bfd047e2fba0d0c1a1158a2b4c0db8ada852b168c14a44cb938a30dc2658c0e859715ec39886971b92380c02e84f90b5e0b2c042470b83d235ba116cd631dee3b041168e651f111c0e16a8afa8d0313ac73946158c2a194a2a7d0311de20572163c54f058e0e32324c5531f4e1d72317c51f156d176621b842b16250016002896e8b1b18fc815454b889a00d42294531874634f2089c20702010016002881a80870fa42e6879c800b044c14f85810b1a3e0408980430d660e5400286d1145e0a5c2a5851787562302089c58d00861acc1ca81130bb10c6629887028227010c2af874b0e2a41fc3a887470b1a001435985810a2e3dc404e89e3021e044c1d186cd145e2b945c5857b11ae362c778836f0c62120c3178fb907fa39b42238cbb0a7a39242788ab706320f0a28bc58d00861acc1ca85170bb327bc45945178ea21d1c359851711bd16362ec829f0b19176e1ef84828b1b010c2c68f2b072a42bc1e6458d9e56010c3a587150b1a04dc2af907f013a17642be80050746176c3188e6d0906192462c8cbd04ea0d7c6cb837f03060bd47b78ff10eb1192667d83e701fa040c7be8f2d1e05176e021874b0e2a3dc44c445d99aca010c1ca8f2b215e152e6c289970a2f12bc4f1450b8a2e25ca276cfb9052233ea23fc4af094a225a021c04311490fde28689da85f33f3c41d42cb8196120a002c2cb000a0be467d80db0b02156c34986cd18a21e3c2868f1511c5001600282cb0c62116c2bd858103ce0be41fe8fb90c92192c36683030306147c4dc84f70a7a153c34083e508fd0be640d85810d9a0be21adc68d18a10c0e795835b06063022165c69320d231446d490690d26010c628825b05f2103c1fe8c250a1a30ec28f84ed02b61d841658ba487eb056c2a58ba480ab12943744051872a2292015c3f700aa0fd40288bf70bb22e2c11a8c4c800b00ac002851f107d0016002855b0a1a142c41987d70ae2161a285c0050a1a010c0158e511012142c3a587870b1612a43f587e30ff60eb485a450b8e2a1f3466587ec891312245f34487900230c2002c02b000a147c24344bf897e142c20a89bc8a17307c2178ad6897f302c608842315a9001600284871f7233ec14882b6890f121c17cc97b095630c2103c1e91fdd014e01a803f03ad001601581a5008613448308207081e0ff4243850b05f2062455b84bf187630945e68053000a0fdc3b28de91c962e940af803700fa2d5c572811320de04348274005800a014c385450b890e30ec1ac8c090d621adc629901718a1081e4008487186100ae021858102b600ac2a586d1174900ae28583fd081e010c0ad858109a220fc27e86d110722e9461282f91e5613b43b087651aba37a40158ae5009637c42ed8cfb01b630c42ad8207095e237a015c40f088e112c60c8c43186200ac25283788bb71604285883f0da2)) (q (ReplayFast.packedGroup 6 0x141c61585870f121e4438887530f863eb40fc8137029e16f40b1834703791f0e69088c08e5b1e9424d872c8f4b0eac857829d0fe91cb62ae89910ade141c4ed839112791cae1cf84730e562054396876b94263472396d043214519a6239839f0cd212944c88a1313c919a61cf84730cd215743608815113e241c5c28a3d123a1c543c38e5f09460a944c746698cd21cae2ae86c18ade141c50b4669902a227c33483ad154d19a614e891c8c2b1f7451e87ca8a9f371c80f815c88e711cc1cf89910a0e206c25285810a4e309a239c66912de27741cf855d054e11cc150854f0aba1854471454f8946428c4838621147e153c3c54473931e0a844708473124114962928c3a8cd30e7c2c082ad0a321b344eb46618d36230230ac473124516360b48167118111ce1da8c2a873f032c4c4418d901a3c4c47f40cb831a359406542d190e223d41d584c681970b44065882685a315c4065855d05a20e7c23980050c2a16243c88753108e27dc4164473873e0b442b880cb031a211c42c8a3f0f221d4c4fb829d10590e7e16885710196157433480050c2a16243c3878b10b21f14416876b0e021b9423942d181961f0c3958005108e1f1441683931825032e16880cb0e5a1e92065c0cb05a21b041cf4473814e188423981170cc2115c2c6439f894a00142c086c90c7234244848621132d032e36082d101961e2c372800510321f843108eb285a31b0416887c30fb2129452988c885a31b04002855d0f860b4425285710ffe1f841d7839e85a316043e182d081571f1c05587d08f870a8c0c647a593c61e6625188e08d83238c0c687990ae20ebc14e855d0d811e66334896e8d831b04399c39312111cb62b8855d14351cae152818c861b0c3444946a786c23024348c3411bb119a6150818c8a9f1b9475945338ae228d449e42b58c422282130ca3d0156098211ac39b0e1d06364c48235031a129440d42358e5606342518996831b063411a82b50a66029c418891f0c42247c2ae85191cbe3c6c3c389e701b61dac31f847308ae2db2299c2350e5a1f9215ac2350e5a001447242358aba0ad4396818d10361ba411a80a70a9e19a42be8fd701b6045c37e87010ed61e2c2c4853308e6188428746698a3220922a7c0a70aba1ba478d80db0f32238a11ac00512110636491850d184e0ad42bd872d000a160427e854f0cd20e847eb8e750a5a3cac29f8c311f4e19b411a818c8cd3162c3c38715000a157434889091e2622922a7c6a7056a0e842bd872d000a16042968dfd18623ab473a8f611b7e0fe4334854f015e111c6f546a789fa162c3c387150e5a00142ae87330dd21a9a3cec0a710b91cce3968691800a1a42396c72b0b021cca395c2ad05691ca631088aa8a1f143c42c46ed89a20a9c24e46a7915a28f4434469d81b63f5a348c7cf0fc214344d6462397221f3c05587e08c2b128c25287c2856b0ad44c44611872624022f4c8d50952232a2dac4af14a516be007861085c7071c171402b9c0600aa2c2c2e50dd9145e1aa872c89f713fc5bf4383876e0e0a27bc3af0a2d13562b48044893b00144c84487887a3ac2117c057045d11961d78cd48893141c2c243c992e612a44c3435d875a0ebc45741039eda040c2f48a9e856b0d7415a885b09aa25bc2ae84a50696206c47183c907260aac48443f7875a0ebc459435d89aa128c24e897912de135425182b507ee216c2ae851906ba23821fbc3ad075e22c215ac85b09aa12944b7881b0b021b3415a80f713fe42bc55388a487eb0eb43f343d386920f261d7857107ed0e7e1c986c087130e5444c435d98aa3cec0b180db0d390cee094801e862302ac3ee430d947a23f2185c3931f050be654582f886070eb47f642b5856a0c0a165c6210cc10b1e1c983c8856b15f42e782b5017602c40758f2d041d0ad62be85cf056a16f479680eb047d0ad61d2815703f10a4e00282b4847f34a41bf833b152d00ae6e485ae800b001414d8005055200aa0dbc0710e1d022e52c8d0c8057022c3b2802b036e147c39a41b78c1a310c2fe8818831b0f6c0db411989e206247cd40c7876e274a045c765005600141cf808b045a0edc1ee8119069e031c1fa408b8eca16042868c3b0a5a1d94618802b10321d940658fb91a06310c045865d17d609b46244119845a15ec5a1830d061613ea081c3fd08ca0ff42bd8f6d098a3a4430a40cb9032128c408402b800a0a6c015408d9f720ff40c6404d96562f440d38bb08057040c0158fb919f612641fe800505521e741cf808d148a147c0c68d8b00ee3d746e2823f0196380c026826d1cda14f431786231bcd032e0748448811b040c0158fb919f612643ce81191fbe032c1f38033090603a40464119820600ac7dc8cfb09321e74395826b1349040e00281030fc600ac15482ca82070014081879d0231086682886a682330aa41cf81190432364411642198c1a0e0208cc60d06a6310c572822d04820daa081c79d0b0214b439a402b800a04642bd821902061f8c02b83fd0056291404c402b800a086408187e307fa015c08c879d073e02048198ef100620eec79583dd06ba00ac2258fa71c4a178c149402b800a0864081805701023bc41dd879d073e40cc1ee8f2b06ba0b2411782a900550a4e350901b1c7100ae6218beb0b6a00aa081c103000a0a4c10c847b148a3bc43ce82c68527) (ReplayFast.packedGroup 6 0x14ec7eb8df51bd500b6016802b12de216c18583bb0dae229204fc715144e2422027c69b12b900b6015802d13ba25ba016c02b005a0c2c1cf87c510a2211c42b84a50ade3c7441682a906161f14428839f10ae15bc2af84a50b121e2c38080a50afe216434e89b6805b00b4027857f08c614344c8881b132e216c2578a090f121c443c387730e2a1e1439d856f0abe078425c814113423f3c22484cd013e0d9c1b18369060a05fc14180db021a08520bfc5b90c86190422c868b0ed103c625789a71e45013e00281ed1036265c42d8977095e2902016c02d009e26442af885b121214145bd86310f0e1c543b984b902822684266809d0bb5013e4c8856f1036216c2838f20805b001428681ed1036216c4bb81410e2e1c447f0402b805600b4485402b805a064c01580f10abe09fa015c02d032600ac027817e805700b4015817f861620ea0bcc0f70afe277c60a837302f205fc53285af047e3f4a078cc1502f205fc0788a6510fd09fe1ca83ad01e2027453b40f193be0dfc60a89ed1da22302027c17710fd00ae01583950abe00b441d89350e5a1dec17c402b8afa00b40c9810b078a080c2c080f70d2e33ec7958e23211a18fc02788ef018a0aac367802b1b92120c27c83570f420e02016c92303260f142c0802d01e2060413f86d10716222419a9047113e1a8c282869b1a2e2f54667438b878a160413f86d1005a06041d6855f208e1b9c4c78955066a429404e85fd188603dc1c5860c89c715bc28285ce84ff00b40c080f104fe138c4449047113e1a6c28286a3066a08a445844e3a08e1a8c00084e3170a0aac28cc9070d3623d2271c97f0d36254a0c0c3bf057e0d440c0427f811e00b612a827f1a4600b441184e304fe0f142c086cd0a32160407b857f00561a5c71189171b9213e47148dfd0bda2cc46888241193900b613f83ad005909fe1e285810d9a09fc33444e385560f142c086cd04fe0e7c18584e31046149c28690430f2a1a8c1af866f1a2e32fc3578d1084ff06e445283ad021603dc13f897889c7213c5c2882a84ab0c2c42d402d818a0e8c1e280f70afe116c71186970bd60aac01584e31b92380c32984830a82095462f8d4b0a6204dc1f78401005a0d7c7ac408fa08e03dc2bf8c1502f205fc04740f19a6a3bcc05d80b101e104e646581551196060c03c81d6811f1a5c5378e2307163a92027c55f075a09341818c5f0e921d2c39d81390e2a375c83f808f0046013a4bccc5f028220b213fc55f075a080c1268b850606317c3a4874b0e761c5483f8023014204e4027863f15fa0c2c428404f84fe013c14141398272216a0c9c923032624f2414c50513210b460178dd28327206c0c982d1078a088415742d185a212742b783ad0a0a16f62e788a485a30eb462e83cd0e961c544bb419385a20f142c086cd032616f2168c8a505a21274373c56f072a157c1d685051b110b461ca855f075a0f3437387510e8e0b444c8882914110b4679582d1105925de45289091e46206a4abcc5d0ab636222e7c55f1cb9085610a81ba83270e7c2e78f17073e3ad40c98fbc927f0e8481e46f580f2073437a493982f6407a498c4f90249217642e8124840315ac10040c38ad6030a490c5d9124101865a1823100c21252495c00f0016068a2ecc92b0bb21fea495c425086210cc58b4927986a2b7c0da8b9e835f2e6c5c781af158924965948ce7083e2c72490cb15164d247e01f83ec923b019c0cd4915825636c2486cb4315cd23fe498831c91cb03646c044d798ee02ba027c04f1d8d06f626b84df037923560ec81d500fe148a465cf29109203aa078c7250a7a14ec6c0820f06fa03c40758db30269230603c8724916708a419c88b1982a3e1464b81cb193522be80281d484c30e6c1304879869e0afc83b86071e8a178c524418b877e062a100c0c304011b762bd8206805703dc2bf802a89c703dc2bf8e6d0057388c0158696890b1a8c36e8956801304f4004420d86962ab2061c0c308b60834242416189c6058471f485d81e6005a3c9c5650f251dde64481dc8c4b047c0ba41f583ea1ddc312485380ea005a3d6c69b09c614043bc87ac840b036c10281d6829b05340aa801684a7094c768483f8a3e3bd241cc4b90a0212ca41bc6250eee38b2419c3fd1b7e31d2418cc1501ee2b340ba8ea51ce5207e1f185690af2277c60a80f720860dcc54b81fd017602c40958f2d1fca19c424a480d8a361132404c1b3092d0dc61d28ba7029e29940ff42bb875a0ca415d8371058d200628d8f748ff7335c67c842d165114462888cf88fcf207c0a388368fcb11542f2844e8fc732a45bb846d196d1f763498c448fa3340c62147c786be3d9a0b4c16902ce22ea3d2d0872012066a185c30b13111c4e3d287128f870d340368234842b058c0b48215077e25723d2c7791a7d1e5607b8c1502ea12547198ba700ce3d52396c56f17410f2e1d683ca8e570d3c0b74669873e16f62c0879488e70d7c5dd430b88e60d2c239839f06162644252908913c90cce1fb83ca861719a4239855d073e1cac2de89910ade141c2c387850f2234943a9909f06663594456830b11810cce2b785070b0e1e443a990af0e660ccc396473391ea0c0c486472d8ade141c39989da8b7b157439687a50b7a26443fa856f0a0e0ccc2c389db0f0a0d943a08d9e8b7b0e9c06089910ade))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c6268c2509b62d5a11fcc0915ca28bc04f81d5047e0b941218bea84231e443a98211129508fe15f8a4314b50846198896083e718543fb416b80022f0426f8c1a813f216c04f81f302d625ba04fc09f11c5082e43487d91e2622b20b5c16b05920a8c01141ef8766210a0b5c16b04a9038e51782490482091c6048bf717d60a2c07140ed8abe3c7c0f740b584ae03b422e80b50135036606c8ece831b266c225824482d716040b585270a1a1d9461d416b8592008c2c084ed0a5a212c3648c3a822715ec22d811282071d0c3c340f398ee41c2072c41d19d9038e143888081c300cc63540cd80ca35da065c39b0abe07c2063d0ab0fbd02de2a58fde813f0b246b2802280ab3d540fc402380aa027c0048923005602dc06582ad104e031c01140cb869e0edc1ce85811f21031e6928f690f8902de02a800909a200ac0ce882709a21604293850d178605b442140a1873a031a02ac009124600ac02a88e2813f002404f850d0ab615bc1498586813f211c00489230056027c2ad86c0813f231c02ac3b513e23494011c78509f500264c880cd0012008c15689230aba00ac4718055103502362ae89e3094a42843194023924608fc06680090dda118c0658355011a02dc1ce85810d9236441168022811b118c31c855d00aa160456389cc8047008c7c5895880470ed42b8855d094628fc3de87870f161c543728023147a3e2c479402388c618e443782b5059609ec5f94009819a0024156892301e608fa004c0cd013e08fc49180e5011a26141538355016e0234830889b00460022046c3b50ab60844153839d0b021b243068d91045a14340c6402386aa13f4285802300fe02840814009834a0ed42b88f3b0b0e315406d80e101c61e1c3c5874702c6240c41f87150dca25cc1e48009215617ec2fb816b011a02a433186650dc21904140418d86aa212479d80db04fe29bc0928613048902de42481531de602c405d8a65016e01d40ea40e5813e08fc0668923005609f40729061000a20442b8820b0dd23514390847f0e2a0632072c0cd047e027c015892304fa06942ad828301ca2062141cd450f9e14346a28005076a15c479d858718aa036c07080e30f0e1e2c3a387e119f61c54372839b101642ac0f88009095217ec054813d011a17dc33286e10c3a0a0630f85a084fb00142c08d3509a614fc7798f6116da380c6e486c90d1e2a5204fc23f03fe0334286839f1dc215c42ad85870f0e229442d82a7013d09e63138e6c83ff248c079c757103503c603c8852819f237c3eb88ab01e2219a066c991047e033c49180cd003609f407981ff0a1a15c42ae85870f221d4c1818279072a21c213cc55d1bb503ce1cf8279073e2124079855d00aa3f9c1e9427d847e033c49180cd04fa41841c483d284fb0e7c13c839f02a60ed42b888490c22156c643880f0ba23bcc27e8a6513b601d40c3832703a9033e0668923047e006c067905312ca07fc28685710b0e1e1c38a830c84f3283424e40cfa0a60e7c1da88490a1a413479d87fd01b634d477980cf14c903ce69a8ef314ca03cc067c4091ce50336067823f0036248c13c80cd076a15c444e850d0b9d03362b8858109a61eec2ad85870f221d4c18180cc84f3259c067c23f0036248c015896f019e07fc28683b50ae2255a12cc091002d08fe01588e28403162c3ec84ab11a107fe155849c819f134c28681ff0402033c36186490c5a32ea0ffc45b0af615ac1d281e50b023e040ff85570ebe1b3425e864b187632ec31386f90a5908061d28200811b1a2c25d8699057a19ea00dc923047e00ac12c801b011a14344b38571076a173c44f408d9246006c015823f04b2023428683b50ae216f2046c96d0a1a0232127c0ef092502362c086d312460ed4449855f18aa3cec0b180db011a0e7c41f857112be17ec2c086d312c618ec1f088fb00861834671408d99f6257c2548c30803700ac46e802b124608fc12c88c711c214341d685810da6006c1cf8867072a0f343a887470b16128c2f4851f1875006e1d685810da6006c4338395079a1d443a3858b0952233c03f808c8037118c1d6810b0b0209e461d87490ea21cec3a3858b095215ec22d8dfd0a5a3e9c34b8c250c7e036c08f81210502375c1418b5715ca177c127801b1e9a1d8212cc27d0ae20ac412c81b9141a0c2c4268855108a28fc149c7910ea63daa13fc57b1dfd09f646d82b104b3283412c4279879e0d2c412425983720e7a11fc2931321088615f83a502a63bcc2e588ae842301fc1aa802319f6147c050c15501de1dda011c51f136900261cd90ab014207c4011800883e715c43b541e18726156c6ed402b8056248a0c0c6c91b2105fe05280a311d500ae015893c821b371c3e08210805b169412c402b805600b408689dd0302411c35189670a0a251c82389670d3622ca086c02d005604340f081f302fd085634d87f482ff0eec522899106aa26ec32b87f50d4605fa0f9c3bb1df229144c885810d920eec1aa8a45055226ec35180010ade1414790851883c30abc086849d0abe42cc3c287870e2a07840c0894683c31a6c3a0873b03da387c40181e10c7e0d9406d81f315fa41ba0f0c7410e760ce470f827904f9064e2868f20821b25bc5228991021a0d5452283bb1376195c351888902ff0ce411489c2821b0eec77c85811a6a134c77982210d92) (q (ReplayFast.packedGroup 6 0x2fc3e7422b803a1fba110c55b0196023c00e822b047e088428688d1209a0a8c48c42218d261604497868d044108fe115801d09561a4c49e868d185908ae105881a84431b2462840cf8ab6051c08180ce843f24ac0ea41038ae2040c2c3420b81960ab41054211a08a0752105c01d0b021b2449e869306b50806180895c83e7263434683010686085c4ad835318dd078605f88a483a315bc28289d0819725bc48481830ae2032c4fb4183811e238a09ec4a50279000e5c1800302222b3a0b9c17b002d05260af81e91cb504f618a8588822f188c40840a98d1a342a047c08f015229144b740a982e604f44c88d6500562bdc40d856f1312257425280a90f62160a047c173027a023c00e8de30292264479481831e4e036c1b983a91cea14f440d83cd0e9e1c040e881171212029c4c441d18c5e37fa0a4cd6509fe15bc2ad8af7215e05220b9c645011d052600e8de31b1104f60bc808e817f332c38a87870a1a0c6425940a98d1a02fa047c08f0152052400e813d0e321c5439c878709f605cc1cc8d651322291448987ff11fa0934051821704bd05ce4968a4512690526054808f1aca00ac66587150e96051c1ca814913de0b34473414987ea317a09ecccb0fde28cc47740a995ee02a409e8a45112504f62bf80a9113e224c27d83bb0f0a36043bc8163018e2752054c57f1a5e359401580a90a6a14dc4388889057621d2054cd65005602a41c880cd879a032e0b9875081530eb443a408f9aca00ac0548ccb07321c543a58787011e032c27d802b019a1bbc1b640cd9e5600ac06e8732815327746b29047208602a444f40cb93ba032c8238966819700744b288fd106e24b2063c69b111102a60548c1502c621c4444889310ea0ca416387550e9102fe197868480f702fc03d812481533594015401d8592007401588e305920074004855b0a0a033406582c9003a248c1da80a9001215bc04f858718aa1e440b68753027a031c4a2830311e504f6437830312dd0336164801d001213442ad8829059200744918009019615bc2c3904d0f221ff43a983030fbd032e164801d0012141406582c9013e156c00e8923076a02a400484d10b0231540b1816d019a054c4438581073a364415686c881970b242ad801d0012032c268882881970b2404f8355003a248c1da80a9001213442c08f3b209a315406d87cd02c6054c69a85170196087c29140a98592007401588e305920074004850512120b2400e8923076a02a42af800909a2027c2c08a0918aa1e1c3c881630e2a1d4c8498303026e25bc066c35511a902a6164801d001215bc01580a90a1a033479087d6819b0b2400e802b115502a62af82c9003a00242688923013e0ed405482bf06a2033409e8829141231543c3879102c61c543a99093060604dc3fe839d0cb504f639f8f68819b157c286904d0fbd02a61da855f09a202a44148c5502da1fca054c55f0a0a4132046c01502dd0076046809f003a34d429d853f1db6027c046801d018e03341e280a91aca04f445c83ce827b027c0a989c10ea21d1c09e85d109fa147c2c587990bd104f62ad850d15d2236a066c0a91aca007415088c68197077c0ea84fd20c902a628680a8818f0d4411040a9921202a40f0896e811b2424066850d0ab615c42c387910ea6023406387cd054227dc44840c78a1a156c046881b054225bc1cd8dda81530a8400e408d8a1a03344848571010b3c84452401d8a1a023400e814901521ff404f81531a6a134c1fc82a3201218e46fa802f158e021410f8c34815305242ad808d003a09dc04f87fd073a0d540e885710f9a161c3c38715018e1f7c06580a9027a04dc80282bf0fe60ecc62a801f1e7507466b287d7029302340e8896f013e0e942c0814883a30234066857103a20ee404f8355073a16047ff41d191223c8447d414986aa4002046c50d011a052404f8d4706920902046c09f0292054c1d283c5003a35940e883cf0ea21d1c546856f1322027c42483cf0ea21d1c0468f17020233ec10041d1864e22e415f9004829314340668571075e255a066cd6511c5011e3ce8aef11510076286801d013e03341a88355064e16040238571029234d42ac858704821b345728c3b0a3e084403787fc8293011c2b8801d013e03341a88355064e16042ad85870f0e1e4438a875320ce1fc41d986cd04863cec572851f01b6084415c806f0c9a1cc40f94047813e03341aa83271aca011c26988c7011b0f3c3a88747011a2362023c09f019a0d546b28327008e3c446b2855b079e1d2c38a820a808f156c2c387910ea60f3c124401d8592027c066835513220d446b282770b021b343518ae5000214140d28c3b140e07445e68ba50252011c26f801d184a356c5fb82fd0bba08ac39787070292157c11f4249914e21843e942438766160436682411e761ffc59881111a0109062b88b78847f15bc11f85870f0a1e4469287530ede3dac4a2423f8ab6161c3c887531ed6231a066c0cd0b021cd47fe86cc81c7358476f40cd8b02038c066839d07723e42066c0cd077a038c2c082b9073a3e42071c2a301c6033211ed0770c15033604f85810d9a2b94604823f03aa08f41248bf7019a310a11fc09f02aa09241218c430ff22faa071c2a30b021b346048ae51f02027c13b823f0312148c207823d01c6090c5fb8c4317d60a341478da11d42) (ReplayFast.packedGroup 6 0x5f41ed902c817f00444c8801d0a3a284405385690aea165c36384d51d2e18343ae871b03ca0edc1a9826f04d60c4c12240a7814e02d62b480a980223a744c840a7800a1a4c49b86cd18a100460088f0900390046008893c804700743658ee68023029c008801d1cd204dc151829b132e008c48440a792de007419f869310361a342808c05186e074c2908ae100df01bc4bd409f800a1212008c011003a3c2449e408f86e639d2008c0110c8a004440d801d1cf21344351895d13121a6c16484d512f6128434980a8811b00144b540119246004440d8391067e238c1d68f511ed102162b98c8680f719fc2614011800a00442b5896f0742348c4668137103624244ca88e31246037c03d86c71b2205844ae407b932e008e280868d059d0076002899480230014008896f1d0e2652008c01d1036238c48489231312265c2b980a70021007640d801d00460804471402385920d4c0118da709aa1a4c4bd898918f61a341a183e1194d008e00282c91302264c2538693126e0d0c659401d800a0e9c164896912da258c6ce84d5094e257c63d878f0d260f8466c4011894e0bfa004c3731b0100160118d65010a001404f8009003a008c14d881b11c61acc4b74005927a14340088005004602142af807b1e5e1c543c385870ada1b14471407b800a00440048023104e07e452888568023023400285710012042c01182770022157c1cc81030b0e04fc0a2813b0f0e07bc38a8f3b18aa007c3c1401180460a742b880090022208c4448871065a05941cb84650542224a002c0050046206c042822b132201ec66585710e2a1e1c2c584ab11c63fe44bd408d810a008c115899100f615c40ca88e2810b0044452407b8abe161c0b88786800b004483080cb0046001404280bf0ade161c3c88753011a03b406e808f053e01ea047c0110456222203dc0110196001405f823f20c215bc2c387870e2a03b4047807b1e96008a047c3af0d6629d4451408d8022032c00280850536008a03dc27d11b1004603d80cf002101ee0118011019601ec745808f11c501ee05a808f004601ec52888e280f7004428680b5011e02341c8833d078a156c4c888e30ade01ec4ed83ab12b902d604680111036069405a85b50a1d02d619e8a55132d023e04680110ae20cf41c8827f1e6d00ae0f2864d005501ee008850709a2032c0d280230b0202d407a818b0d9e01ec292408d811a25bc1518022811b023404784af132d023e4cb80111cbe1e2c0658d2302362422046c2551035004642d808d0046021400888e2811b156c06083af017e02344ae816d09fe3152046c0c1004602141d381e5011e24f40a9829706a20232047c3af011e02fa060c02312de0a6c042402b8af61cc4082802a817f0214004849c8047008c491402b9cc615ac22d8649040e101c2ab85d3097a09e2011c0c1019a042c05f80cb034a008c01582c903c20eec2b583a11aae23343be810c818302fc011802b12de030412883ca819b008c07e80cd13ba008c11f802a81fb02fc011802b019a229479787150e960f2c4b740cd817e032c0118177103503064b783ad0ab60a0a05fc0fd0182208c01180bf00550306011802b010a00240608391075a12742b780cc8183008c4b78af7004600ac32b895d048608a41b54005a0c20304002882310a21f14124813c81db15bc060889320de051c27f80ec81fb03f4011864510b503f60608005132215bc2ad8023005603f41c883ad0ee103f62bf896f07763f5c6c080fd10b61c943ad80848047238c14081ff0012008c29981f285030a0445242838722204a140c1ff0012008c12a81f3127a15c4199827f860e1d4212ac25512dd07fe0ff88e284fb350c43440c381862702064c0c905cd09ee097815c800b0e7c002808484bf352400042559dc20302129c86b11ed09262b78856818f031c44f4083a0e6020a121c32b12b9090602c819a83f7377470381fa845712e428284b2844305043f342178d36251a0bdc17b1d3107e60f981f9019f033c49e41f983e639ac06081f904173b8445241f9859207cc2c086cd00121a9a0f9c00910b5074633885f88183002412a408f8722074200dc9130762251a004c085053a0214153801b0416023c004893c811f0304101855f21661e443a981f912dd006e0f980850416023c110801b042e0fdc4644221811e22da10bc20b010a023c06084e31191082e05f80c083f303041ca83f7079907ce15580848183229404280c1074e07e40a5875b1c1602cc42e4193873a21e20c1c5631f95060627e85d8819f069404f40238592008a004c2c9001102ce059825281970694185408f853a00aa032c0651ae90216484801d04421a4c0c080cf0196023c4c8808509fe156c471904d0546248a042c0cb010a082c4c8801d011e0e8434987d70fda36a418087f3042e0d0c1a9903d18dd0216105822b132215bc27f8084819f00743498221019e060628f852b1279033e0c1801d0d26032c06783a1127a060481e81f2830300740678181127a032c1d0801d207a12bc85b4181803a1a4c06782210416032c3f6850d102e36a40c0851f032618e45638d1283270e842b581fd026e0b3a0c0c20b003a1fb40c180cb019e0e842c08991060206043f940cf819e15c412081e1003a064c43e40cf8416023c00e88b5072e219c28680ce8483082c115c22b047f))) (q (q (ReplayFast.packedGroup 6 0xa740f780ad000a3aec0598b430d220d840ad8a6315ce13ac530822482cb0a9c14e82ab009607bc0568005003a3aec03980b30b520d8442d83e90d22146c0ad83f114c2298a059c36102460484382813f197202cc01a844707d904fe2208e7b00ba0c8c04384eb14c102ce42d869106c2042c5fc8bed17f60bec5a280b317f900860ad84bf04662e5c5ce8ac51732008453c8761048e35745c983791bf604fa0a2cbc7028a2b7a0b0c409080214a20a9ca6d045505160d38b9e82372f140d38b9c80e707c408d8005057e0e8c00e82ab053a379485d85490a860514138826704da0a5403985b71baa05d45f58bf703c208e45724145803a42ec155829d028a261c6248c310cb2197481f4145803a42ec6f281ef189230c4235846f18322d5c0218439023e39ca08dc11b05560a9c3658c088237012c1a6885a816711b40c54005800a012c1538204811b048473985b102e9001615382ab009607bc00280b3053a3e14046885b069a046c1af8529031a04fe135826d09ad046e28d860d06be0914135826d035902360f7808d01fa0a9c025835f053a3e14122808d03de0a9c025800501660a747c2835f024603f408d84470b5a02ba08dc2450b5a35c405740fd88963aba046c2a700960d7c14e8f85133607bc002829d1f0a0a9c025835f011a02cc135826d015d03166528cb108da2dd2046c08d18ee2b9a002c0c5000a0a747c2804b054e061c0b082291f7d031615382ab0b5102f65f39058800b0a747c280c503de012c15380bd000902362228eae800b001419b829d1f0a348c056804b054e02343e38144811b05c4263808c800b0a747c28d23018a02b40f7804b054e02f4002817102ee2a940c040bda17635a4539835f04da266c12284471d5d02ce0f784fd00960a9c42d80b3017a03f40be89411d76146c4418949072a06da07ec0bd053a08b4153804b10b602cc07e87c702a503f60f780ad017a0a7411682a70096216c05982ab1d76146c1af860d01fa230c431835d154903f642d80b302ca2eec6f78f9c817b0a9c025885b016602b40ce80bd027a3aec08d894d110603f445d411b809602b4153885b027e067408d413f82d20594469411b90b602cc23940bd8096216c056829d054e243c4a088c302ca08a47c28bb881670d1c19b8940815b0a9c14e82ab03de02cc13a8ebb0236012c60a9043017a216c09f826b02463bac1af86cb015904fe07b84fd024a01ac44d8965072a0d2c387411b823609d205ec0f70afe031434b8e23024a01742208ea4816704fc025885b13be0ea48218c1501660aac153835f04ea3aec1a58293013a02f479686a30f26031c3658cce85270a9c15590430096216c09f834b06be305407b81ef024a35ac36587e284eb012c1539043040b0d7c15580051ef504fe8218c1501660a9c09f80bd1e5a1a8c149413f840a046c14e904301ee0aac15386cf027e049208dc2ab054e1b2c08d4205809603dc60a904303de0aac14e82a71ce204946fc8441092a381414941ef840a007209fce21027e3edc0bb41b585ea0afc1af41af8c1a03020d5c1af0356069c0da8bc283572b6c0d58ac8832b1b546df404b854e0aac025810d81be0072039c3a304ea1aa417a404b80960aac4cb404b803a0a9c4b7810d009636342ac81951d7607bc15583af052e0e541e687490e96349438a8072852f370c44c849f0bfe1834288410d809604340ca8dc3099e235a102c59b03e30aac15386ca832b3aec02581ef054e04346c68559119e25bc1d78d39079a1d243a58d250e2a2254039c3af20fe07c404e8137040a0492025c2ab054e1b2c14e81ef003a148485d82ab0c1a147475d81a50216033c021804b1686183416b404b8636310c6128c1915ca012c010807314fa1baa0b8c195027e0ed40b84293842e00020f7c01d0242048c70582ab054e1b2c2cd851d03a6073c0e4828f0e06033c1d181ee851f14fc747428b8a7e34ca143c7591d3907be03c807501e23b240f742858b461542141cf0910b50a060a1893a821b007482389dd0caa043210bc21712cd09fe5eb85790ad20bac0a880eb152d046e08d859a8273147409c427d875e3d246c941e783d2361c81d893880530a1c01440fb83ce0a247cb80fa80cb0a14032899a84f3159c3db8a7284bf41cc7528cb88323168c0c842558ace3b72128c6230146226a124c909132e18844c442438e52235a11fc86d056a225a115c9eb133a069c4fc4045808a0072103c387002a0bb2100c67715cd07fe52f801c83f341446f941f3838e1bd20f7d07b20ad078601881cd0f1900160028fc6832b001445e418b800a2eaa0c3c005105d0606002888482fb00144a74177800a250a0b8c005118905b6002892882c300144204153800a246a0a2c00510e504fe0028910827b00144c140cb84be032a048c091023a408a09dc5691a6a029a08dc575182a03dc3408598821b15e44188ab4820715cc0b385030dc61c8c3558aaa81fb0e544f040f589162f9a076c569174d037e2908ecc81bb12c452b8000819f264449e88391149023e00889911e52023c79340cd8d1a22d2045c0cd0116296466186b11a310336344877f14b2343c35b8cc4819730dc61f86ad00010306490818101821fec2148cdc818310d484040bf814e0a6c05380111322007428e85750ad228442cb81870d8e102474b80bf1c0a) (ReplayFast.packedGroup 6 0x4102130c01d07b60f541ec82ad0542001431f82050c72092412688a51b3a00b408f81231faa2bc2102c2050039093610a800512120934156824904c22622154c2ad003a0014154863f12123b9c85d8de5114a18e412489890c4a3bea154c287189a17f415082ad0fa100b6058801d1cd207941508005127e1d140168584850f0ab44cb42578bd6123c206824fa14e049210bc1751bc908561508922840b0ab46e1826919020074150800514fe0484134845b168604f457341f99aa239b2012c2ad004a206a0facb2908de2afa09ec76d0cd609cc6af400380062f72012c01d19fa00741548025027a2e4436382a9055a403a09ece870039009609e82a9055a3a1c78281f9040a216c28e8025132205fc0fa8932840b13f415487c3120107e6743889a839b0a4c038870e838f0ff440640eb8d962a1206ecb431c32388412840c7933638646ef40b38726278203cc57302ce34943bc8a9b09c2036c18440778a3a033a019c1d3003a00cc1ed859a808b00cc00e81d31e0900ce0198329039a074c19a8351006600740e3833103f23fc482882ed050e0c92019c033063201e400e81c703a60734193807f065a01cc0598aa101ba01dc12b833506a201142a0856706623fc416982dd00020a1c1c68217042a031c1d48ccd11ad03760e9801d00660c640e3843d049e264406e86a306a21a4c102407780fe00cc0e681c703a6007403980b3065a01dc03e80eb06a20cd6349833081d715dc2ca8541066203ac68a82ae8663102c265432d83d607a45504205819a30dc1028bc8865300740e98dc30ec50bb61768c1f18660b3c608431986520c64306801d03a6370c3b1833106590cce19982fd060a309a199cc0f057a3032198c3290d950cbe14e8c28865b30ec60c830518850ca64b7801d038e074c0e683291b1a14f42cd80b3103603c4077831a85db0cb4176830518150cb660e82d1181d0ca618c8079003a074c19485751daa042c1d78203064e36342ac832b1f4a042c14f88a502fe4292195c31b0b350ca600e81d3064e26442b9859b11e2036c18dc6711b550c6603c801d03a60c9c03f896f10360ebc4528ccd1b86262218ac4711b190c4e2628d8c849f15d421e807309e504d62bb824e81d70d641e182d305ba0e32059d0571d320d6203cc01d027607342b481fd06ea391c0e980b100e602ca019c1cd03a6071c00e8313039a074c0e3801d00f215e46c083c106fe0dcc019802f052e0abc737859a80f315e46c0837d1d8601e4075807302690c4e2bc8d8106fa36348258fbc861b07bc638430b885a25ea183c42f12f50c16215897a860712844bd4301895a25ea17fc42912f50bf6213897a85f710cc4bd42f9884625ea17ac42112f50bb620f897a85d710744bd42e7883625ea172c41912f50b5e20b897a85a310544bd42cf882625ea166c41112f50b2e21b897a858f10d44bd42bd886225ea15dc60112f50ade2fd897a82ff188c0bf42878a3a0a1a0bec34902f906360c687e6856b11146bd4055874a0152158c1a50d2109fe0a5827e823b047416842ab821604ea00dd0af0035081e1bd8206854f15a472380310f510a8e2e1891e853b10944bd42978562001415b42938a2625ea121c05f1e19037606e8998835b090c46f4025803a0e741aa86c707ba0df408580250216007478480d50b362b040e79004804b1b1c6c1839d06aa0f741be802512f63f241518fa51e0a1474142823d1e1612fa025c59d009505fe0d68902815702ac0bf4111971a04445618b3a833701647c78e7f033509d60ef81a110b508860eb82208027003c009808684e3100c78c40f58be6179c12840c1818211544bd407b891a03d403d41af835e25ea136c49f12f5099e2378dd084bf0ffc7dd85e104a1096e2e48da2831b06940c64215842a2052094c34d06920ce441e41118222043c55d40258eda2f8a00fc129004a007a038c07112f502b622980ad12f5094e0628b6f08d62dc2128c451047312fc4bd423387c225ea116c7131f9d05e60bc881e845709e4736825f14fd08a615b85470571089628e8ecc82ff1f245c8887a815705fc3ed4047808e02ac3ea42218356216a0b6c347068205b207dc0fb0512352c738420589b230820f9cebb027507c61ce872a827f1b1c6c140e58d1a24ea059c07503e502b605680e5016604fc58f41ef8b4e2a0a0f0c6951c75076e00e86c7132d06de2b3845b0d7506b612d8251022d069e6df86771bc9028e5c88253014622320c6c221028621da0c5cdbf1bc9061e28e801c83031b6c1f5803503b505f62fe86bf1ed505de446888b0bfa2f3a0b8ccc1195e11bc5b94169954a22920b2cbd3166a069c5da413f81ca106c59640e5815a02cc2188419164102ce21a843301c902b64928ce7086e108467440738a7a1ee2032c3610d22298a025cc7507dd0086222860c800b012c42d802100e60a9c0258361000a02b40f782ab053a01940908705027e372424a406580ca01cc00e8ebb054e012c0ad86910042168c1b0829d14c63d7c7ce406580e6007475d82a70096056c34880210b460d840f782ab053a183422585c514c63d7c4cd402180e60a9c0258361003a001405681ef05560a74010860d0896181c7a2851b0bc60c8c5308064804301cc153804b003a3aec00280ad03de0a74059816502d211440104169854e012c039801d10b6)) (q (ReplayFast.packedGroup 6 0x13f41b2801b000a13dc46d88ab117e1a6c1a44045818a0074016828306b1003642d800d008a00741458d27005a037c3388fa6808b0074062885b005a3b3400e859b008a19dc06083e90fd6173406540398aea356c01c8970801b031442d818d001906b606084e901590036016801b003a00cc2cd800d07d6069e0608677035d0636062801d10b600b403f859b031a030433b80de831b063403f80050eda170c0568d5b15a10436016810c831b00b400d801d00fe166c0068bad0fca385c060400d801a002c49581d7029a0d6209ec6db0279054600d800506ca06b411f8c5d075e0f343a4874b1a4a1c542978208827b04f45918b2f059e2c6209ec13d19be0bd4668413d86160b5c67740dd84ea1b6c06040d79dde0072046c01d011a3632062c85b018a035c06e8121003a0cac06e8121003a04f40a4c5771ce612543388598827b007409181cf1c8e01d403f8005081a168c8288d3105e6033a06ec07f0c1a01d4002876305a21ed420682450b4634c206bc0d710b6031400e813d0a420374306801b03a2094206ec02d01ae0a5c42d813d01ba280c01680d7052e216c00e80c5027a148400281490aee03e4773814a8293216c062813d01ae00b414b801d0a421ed4002858f01f205240a5c12504ae42b20a4c13d003a164442d852101ae1834002814a81bb0074290802d03aa426407c85eb06d9035e00d885b003a031409e852103a20014152818d01ba09440a880d703aa42642d1822315cd035e42d80c5003a04f4290818d0036074412881a70b221d740a886710b1e0a9406e80050292049424b846101ae052e14181fb15cd052603180ef0916053400b814b0291054600d892b03aa05440aa80ce83a30fac36d821e834f00740028ee71bca095c33c81750e3e3c2a0c6c01d10b604f429080c50cee19bc0bc81b3042d05e600e866f034d04f6062801d10b6006c0ee82750256068c03381290b3604e633b80ac8253007407bc02d1d9903ce01680f2818b216c01680c501e7089400e40c5803a14742cd86710cee031413a80c110661b6a062c01d0a3a0a2c2ba8a14803700b400e80f71e56006c42d81391e520d640908214803700b40bc80f71aca3cac00d81a502522a940e8802d12ca00b41b4801d01ee3cac0d2812906be15e40e8817903da001409e818d041603cc06286750fc503ce3b680f2831b06340ad878f175d03ce07982f32122239209ec02d003a03dc79581a502520d7c0e880050d26171c09e820b018a41e438483288417007407b8f2b005a0d7c0bc81ed0af2001408f8ec3042634a41be90110c9d04f60e880f7000a171c0168f2b02520d7c0918069018903de821802d12de03dc09e802d1aca006c0bc801d041614841338d828417216c0948aa4827b0dac10584f481ef00b41b3801d0af203dc69483bf06fa084c761817903da001409e82e31b6e4014067413d82f207b40e88005003a03dc09290a7027a15e469483bf06fa084c761802d18f6030450390d31906033a09ec01d0af203dc69483bf06fa084c761817903da00b433b859b140e434c09e80ce86eb0d1c0e6420b8416263a0e8c01d0af22a140168d6503a20a5a1a4c2bb1fda0d2435e417986d200740bc88a484cf19c4696425385f22b62062c0c504ce094a1b6c6cb042d0dae32a8369805a0d9e6b28296847f08fc438862111310d96016896e86b70aa456c434186c21834585433f828221f219ec76315b107d60fa8b32835734441638d00830306046708d0105fe2cc20c0c18119b60bec58d4181853a0c2c59540a1803a159c0c0830f0142164404483430679028600e85670302216c0508d7b03550c1656e830515b508ce1b98d048143007405083c506c9028600e85670302216c11980a1067e16441a08d730db631ec3b189270526258c613846f16990d061498c0e867f08cc19f801c814300742b3834f20f20282119c01d07be08cc050c0a10b221b1c30681f8846700742b3823312c50c3e1a0801d005a159c0c0885b0b360d6c1b381ab87d21b6c3b190790b9a06ac18780ca86cf0d0400e802d06cb166c0fc835b8cee1b2a1a0c01d0b220d04618834305fa04846218e1d042d0d0e61882ff15c90d0600e8591067f159c19ecc19186235ec3b18c43058e2b9219ccc1918620b346124333815e26220c0c01d0ace14741a888490312060419981dd01e2166c0778dab1c5607e2199c01d0a3a062429e853b06a213cc0ee89c900ba3bf20fcc33303f10cde4d884ef14910b46168833718220b3460f433785fa0b9c60543358ad20072198cde7061e2ada037c06f15b90cbe1a882bf115e0dcc47f42d1983630341688c28865b0a7c2d988051c8904ce09981988653146c0d043198a360c4a080c101036e09a42608634861308cc56a4305860a2b5216ecad7059e2b52169d05101150ab60008bff0d621abc61940b5821602d2008c01113210aa6614830718190a1e56e8ad705ce2b62130c2bb15b909362bb86971d8a36b2113ce7b0409085628e8d5284171a6c4ad42058f6a0c8a0fccc11065e30ca09ecf590b5608f2071c1ef01c500b6016824d055200742b383db055a0a84002820503f2047c091845b14fe32e409e8d03121900b610582a9055a001431c8261003a0f6c1ea83d9050e277410a890911c6229412483b50bfa3674016865f02462bc43d182270e76) (ReplayFast.packedGroup 6 0x7fc061810b0092216c0b680c506ae01b4569822f1f520164107857d013d031642d81ff02da030c0858049018a033c0368ad2819f08bc7928fa8818b07fc1b040c3800a216c0ff869306c20ac44104049803a1c6c00285790ad22a5c0fd806303fe0ae4157828d00920f8a059c1ff056102361b080ea80c7018c02c86291f52391a031c5791d86360402b83731f55014e1808303130d011635b8c208037006c606402d85ba0c2c17a8c0a804f139c753401b95b20b5c60d401395aa0bac605400d99ee0b346724005808a2644002801d0aea004c1eb82a5001a006c016802712de0fdc0b4401f836a0d82009c129000b00341a680530026007c00e851b001a006c0168005016606e40468c5d06ea21941d780628167007428d875d0026030c029801f001a06940ad8281001a069401683611729014e0298013801a0d340028013016618e203fc35b00fe2b5417e8adc8167004c062801d0a3600340d2802d0cea02ca03fc2c700fd018e55288a08027004c03180cf003a146c00680710611033e0098063024602ba009c0c5003e007428d8575001a069400d802d000a261c152835f06c20c3c067806b0246004c2cc89630cee0d744818c5d078e1d3c15d8737169e092c61e40cf803a00340d280c5005a0d7c28d8361061e033c75787b2819f0074006851b00e20982031c01f003a146c6bd876318b20fac1f4800b0b46018c4c382a504622b42031c01d0a36287436d8c7b0ec635ec006806300e20cf2031c01d0a36003403182c705ce033c2758ab908de0512067cabd08de2c8a031c01d0a36003403181f4818b007c00e851b001a03146bd87630db60fac1f48a1d18f6002c2d180ef02e203c458381a905f2033a078c2c7157611bc58640ef930e0a9411885d4818b007c00e851b000a03bc4c380c502462ff45fc8b4505fa0b346008bfb120619cc4ba8c02818b007428d80c481d703c407582ff05fa2c2a077c01d0a3603bc06240f199422c1c1838cae818b2b4c0628bfc81df048c5fe8bf908da2d12075cb05058e328a067c4eb1955007e0168655003e0a5a062c2ff17f1018e614811b05d613ac60f4027869a003200fc00d069a195400e851b0c1a003403882b7003e06940168c430b22009c06286f300260d04128840900c5004e00681a5003a048c00982a6818b1954306800d00e20adc27e802d000a2b74614876304da05dc11a88f6804f195400e851b0c1a0adc00680710eba15d4013811f024626bc34b84890e61009e00e80f90d2e35a45118930803f195400e851b0c1a0adc006807104ee13f40d2800502160d1c01380c5079e2b743a681210246004c3098f650e222e1c5a78be1173a007c0df40c5801a069401681b913820d043e08e42804f00341a38655003a146c30682b700e209dc27e810b079e2b743a6812102461d8c3888b87169e30440e081bf004e0cea059c35f06c20c3c3d9408d91f2223c1a6839b039901fe60882ff0551018e2b48370808b0114006801b005a00140318893119223f42b981670736289c68f822d0e2e1aac3ba818280c70114006801b000a0d2c62e89e110d21e7c006404580c60034022836500eb0d2c0594063808a018c006802d000a01d4474807786963dfc84f4075801a01141a28075005a001447e407587222782031c045003a03b409b800d005a08344b740458036238a006c045001a014c4cb4045805a003400e8655008a018c2c780ea80c7007485d800c80a7116c00e8577217619d43388a73023e125a022c01d1b86003642d800d008a018c00e8053023e01d415280f680eb00742cd802d00fd014e03a80d7003a01dc09080c1019e01cc0c481dd00a60cc41f54077803a166c016807700ff0c6c14b4077854a03e4092807f01e6023203ac01d0b3619dc086860c80c7216c006804500c600742908077018a3abc12886f300e9031642d80450189037e06f82cd05d62c6a06fcb2505fe334a062c01d0a3a3b9c0674077803a148403a856900ee3abc6f24077803a01d42b4800503f6148428e87b500c62b4203ac0770039018e00e851d0a4200cc03a81c90ec6018c06282d11bee0812062cd75061a0c8a031c12300c60b1432880f080c70074290851d0242072401980c50ece3732022c00d003a216c00282bf06a2011403f807500c614740e481cf0ec60cbc15280c501371834168406380ea048c090801d000a01cc145806301e205340bd406386a20afc04d82d906fe0ddc80281c31f65011642d800d06a20074141804503ba09d40b1818500c6353406f82991b55037e00e859b02aa04dc00280ad0c6e19dc0a8813d106a037a031c351003a07740c28275029a0a2c09a835103ba09d40aa818900c6037c63b83f10e1242440f78d0481bf00742cd84550cee0432022c85b001a0d4415f801d05060014290851d20f2037c15280ef02960944022840d0bde05ca0a5c52106a20afc0a585e302e708cc142414b86a20afc11e860b06e63e1c0e2831c81df00143da80f504a208c423d824e81bf41e415f802d0c1a0a5c11c80c5877a1ed418f8dcc80c71ed400e8005008a10342bb814b0bde03bc0b98322808b018c127400d808a216c062800d003a147429080df005a25bc193800518ba0ebc0c683c70e9234941d781af0ede25f451d8904835f23cc51d8950831b227444382bb0f59037e00e851d0a42)))) (q (q (ReplayFast.packedGroup 6 0x61c07c81d30392089c10580010d560892113c991044e013e02780008433074c07c8187045639ec1928d2b043108ae07c814f04160ce2111c14f1c5605a20dac1b50021084e11182eb058e307a05ec0e5042611e4765822b001e002c05e424d9836094c614424b96360b1c671423f88b6042c4048168847b050442f423b800a022205fc137017d0536146814c847337240b4423582860cfa114c235045235ac0e584eb050d08d60e58187046701c442d41cb8a52072c1148d6b18b2377a115c475143908a60028d7d04a213ac727825109d61ed47ce422395ba0b9c56b42058452081411182eb166908a66838ceb05f22caa111c2e70409004e00982cd044508965fc82cd17f5088e17f8ad6843f0a8c13a4217803a116c0728be70425085627281a8842703240d4803b07de169c2d1879b0985083e42d818709d1082e223876283b303e40ec420998b21714128420599ea0b1c59241d783ae081459282e51655081617d82f519d5075e6808b3105d633ca0b2c30503ae0c1c1658c0e811b2f045df82cd17790136035804d058e059202dc05b0119054e0a9885a83fb19d450e809b052a00141f981fd064a010404441fd8142183450e835a83af0c14619830b1821038e07181d683f717840b441f9827e046403e804107e6061c08f807309e606240fac11f01e201cc22681230fd613c208cc04107e6061c08f8073023213ca031c18701ad01160c382ec8083061c08f804100e600cc0fa8063088613c42e08c1d008a2fea0fbc66d02ed07d60c3804103ea07e2034c2e90d250106020800503ee00cc5fd4041808200140fb8c1f0d72047c0c3800503ee0104676815d00d21ad467841f7806a01743cb415583ea0ff40aa41f58c1a07ce0c381c38cee03d20aac187023e01cc07a84f102aa170c33b8e2e82ab047c0c3807309e207cc3f5811f030e01cc27885c10bc605540f986a10d06182c227803305e60bc41d18d3082ab061c08f815500e613cc0e1804b005b113c016404b8b86012a0f9c187031201cc7984063830e018a0ebcc0f183a0b3461341d58bde0b4a00ec255003905260a4801c838f071c00e4039807200720e8c3190039073e18a801c827f04fc00e407980f200720e6c21700390716195801c8383093400e4101820200720dfc2a7003906e6115801c836f370400e41b583ee00720d7cdad003906a60db801c8317062c00e41a784f20072025c04b00390676147801c80e701cc00e419b9d520072076c0ed003906366c1801c830b0aac00e417b949e00720bbc833003905ce400801c82e3135400e416d899200720b4c2690039058e65c801c82bb3b5400e415798ea00720a8cd410039053e85d801c829b31fc00e414b8a9200720a2ce69003904f653f801c827727d400e41359b3a0072096cdab003904a6723801c824b1eac00e41238b3a0072090cd690039047e2ba801c8237163c00e410d8a360072085c577003903e6290801c81ef1b1c00e40f58b360072079c599003903c62ca801c81df164c00e40eb8b220072072c5670039038e0718c1b059e3032071c2e5053a302a06bcdc30039033e00e85770d2e0a4413440c994e60072063cda90fb9031613d85568187363400e406380c6007205fcebf003902e66f2801c80470a7c14d8022816700741d38ebe8143014c0508810805b00b456d8c1d05ae303a047c7af00163a52001c003016a0094054810b011218341304003803a15a463a8003006f3b9c00e4003804a007405a80b91b4e09ac06b80c304ca0a6c691885b1cd200dc2b480a902160e840ff81e507aa0f6c2c78003011e02ca001c10b132216347c280c51fbe112c00180bf1771023e323808f13621b6437d80f48187348c7348da7006e07fc25a812b033606746e3891d0326023c22840bb83de3d8a05cc01d016a216c6d38e690152042c05d89910172030c0b380c70f7e00dc6e38ac8818f0e840ff8647057e0d3c07140c3803a15a46c681e503fe0e8408580a9003a369c7348569016a02ec05c80c3069e0f6c34987bf019a2cda061c3b7004a3c042c780b30c8e0afc07140b9817602d40ff819d0216264400e885b1cd2369c01b80a901ae02e42c783db0b1a030c062c34d1595030e6f08fdf08821a5a05cc01d0216009415983b90ad202e477240bf84762f1205dc01d0ad231d205ac0b5003902a600e810b0ad201b4054885a81730f6c6f240b3806e05742a78dc7025e04b418e8a4d062e155c6b6826f0c2e11a2058c3e904a1028613680531031027600e809d01423a7204ec01d0a3a370c0028189016207744e48aff1dfa15a409d809d074241aa058c01d0a3a370c0c4803303ae1b6c0d3859a814f0adc072409f9c2a075204ecf09017d023e15f834f073a32440f84063862640bc419404980920b443da8336809300940c94009803a00240ff80050092134c053404980120014691856b03fe01243be8d9d03fa02e455982ae8093002410980c90af20dcc6c083a500123adc09586f0801307fc024801d03e615e42b4808f04fe391c0fe80bb01621c940044049803a0014024825d03fe0d7c02483a51b3a03b40a781ff02ae097404e832d055e09ac03180c6813b07fc114404990b6030c024809f00da042c031857903fe027406283bf1cb236046dd80db02c613f408a86ff0e2202cc0df40c586ae2b4c24d8806813f) (q (ReplayFast.packedGroup 6 0xe43ae80190042014422d810b01ca03c401e852918b2267c5f3403d80ba01ba010c01902160394393802100ba00bc033844101e100860108051007a2b42010c0e5003a006408585e50b7e2d84078401982d200e400c801d01d201f200cc03902d2058c0a7805101ae015c0108019000a033c3158b5f15cd00660a7816901ae00840028018804319b4010401982c600e406b805702d2053c0288019002a2b9c0678b5e8033039473681630072035c02b80510032324c573401982d2053c00c80e51cda00ec043816302022d7a043c1630072035c02b8169029e014407283e5041214a4573811316bd015e072822f04b639b200cc0e502c6006430d8e6d03d207ac00e803b002e015c028899d011a1bdc1f2874480fb058c0728727045e0942037c43d006a019e01c808680a301445a1810b1bd901460b1849902d100f600e8273024100e6008800d0d9600a6002814f001a03d407c80a1186100460068039005203e40088005007a014403181c90b3e018c3068fa505a20c942f581cc80a300a407c803d034a053c028403d805203e401c800d00ce01bc03e803d0392023201ec00d007200a407c806700de01f4008803d0472368a01ec00d007200a407c803d00de01f404f80ae80fb31643d087b5090e2b42037c0670052046c002801101f200e400680630392167c037832508b604842f5875e80df00a407c80fd00cf00e40028029007a03e400681a501420144031816b0135018e306807e80a30ad4105820f015d010633088dc807b0d540148693001a00141ed80f9006600f40538c50807b1a4c306803d00de36a201ec60d1a35004601c803d0542004201ec03d029e00140728041005203e401c800d05360f6c06781cb037206447008051064a08442064041805203e4020405181ca0ee40148039073a0d5477c829b1fc6046c22d82c0807b0a8414d800d005203e405080d502fe2d2a014c039001a00a40028033002203d41ea83d91322035c0618541007a0284028829b01aa194455081e7009d0146014800d00720144065403d8186150c06b80f507b20f5401c8029000a00440198063005e024481181c1012604b469585eb0079018e01c80290066019c09681251a56018c65a40678186150c2a080f507b20f5401c8029006601f43288291051206dc1c684871a56019c04e407d80fa030c01c8029000a00347788fa500a2025c0db844d1b92048a04bc02900ae030c01c8005006601f47d2800d00a203d41ea83d90a86042404b83ff007b32d436c803c80fb035c07a83d5007200a40028033001a35947bb807d006a0144050809d05d9032e01480330072183c15690511c75019e550870b02620762031c063005231e401c803303de34c412240638072003414d87a680a334ac68181b6807b32d40f08cac805300e400280110052035c01e80c3031a15042a180c1015a0f6c20081df03ba04ac01f85bb02be068c2a28382807b00f401c80d7005213a4060403d815a00a60148041001a06540614029808205c40208039008a077403381df025610ec01481a3024e16ec82f847b007a1a4c11b402981ea0f6402281dd00ce030c2a1854103be04ac006819302be00f44cd80291ae901161ed80f480830034306403980720034306800d0072046402881768073032c01c806300820fcc022406380c607e43b1403981a20d5406e873d06a6061c1ed819b0a7a00e456840dd830e0302068c18701ae061c06e80cb830e07e481240c7897a14a2042c66f1a0501463068d9b0b8605ca00dc3110f95003600d800d027e25ba00dc08b001a04fc0c280510036022c006813f030a22941d780c7011602147b9827d01b6032a00dc01b11c5032e08589891ff6248a00dc0c700362bdc027c6a3009d031e00d89908117001440d40739022045c3e687d712de15942eb400d80e6003407a808b006604e2045c00d00e6006c06380330115031e07a81b31c5604b2045c01b001a030406b84e880e70034045801b00e6031c06081d50649031e6958677030101ce039808b818e032c006801b0116292c10f408b815a00d41f685cd03de022a065c0c70196001401a836f02c5032e00680c7015a07ec71340c7801a035c00d84e8813b03046fb8cb480e70034071401b823e061c0ae8073003618246bd8187013a0fa43f580ca80e7006c0c381f30182031c176401b81f2006c03981df00970ff4056844f007e012a039c0f900e603d403e804107e63cc40c481f703e9031e1f98040803703e400d81ce817b36a440880c7185a11bc5a9401b806603e40c49025027e05541ac400d801a061c002801101f2069400d8013011a35ec057c21304990236111816302d2084c61482531acd006e3ae810b0036083c05e814f143226741638a1f0c0a08fa00dc07f0f5e06cc00d814f1c5608fa00dc07f021603445608811015e07f4333819d092d004e009801a801b061c002801101f21d7410c80eb001a047402e8487011a1c9c0178f3e823b003410c867102d103f611182d0811b01747528487042e1c9c09e8631023900360c381d301f2003404680fd02d70c94695905120b503f60c38991039205aa046c20b043203e4046400d8416086407c800d011b39ec07e82d0801b082c07c818703a60724113800d20a237cc168400d830e03e40e981c9044e082c112800d1322023426f8c20844b) (ReplayFast.packedGroup 6 0x6c4b28099169501d603a8565013a02845a589cb16a21c742338538812f0ebc05e89030ac602c2037c065010d006600c8989013a07b40498087019e2e045be809903b5004600c80d301522624008885b03da080c04e829b00de264408683fd012e031c04c80a31695034e00c80d3015302a44b740d38022216c11d807100162b62054c3af154e00ba052c16301ae016c052847d0152085a062c3e7024102a6119899c8043042c010408b8152022a001c0030115014e08580c48017002c029808a800b00140bf4083800a020a068c301011502ae00280aa819f002c12440cb800a1bea063c00b05a903060058dc8817f00143df40bd9ee6022a05bc0050c5102d67f0808a81630f4404540af801623b2056c0052029029e0029032814b2b0404540a3800a36e2050c7810115027e7a9808a81030014040409d814a022a04dc10f01150266253808a812f002c4cb4093800a0352044c00b0ca5021e005863880db01b4045407f800a034a03ec00b11bd01ee00588a280eb002c4c34073801625b2034c00b0d95019e0308128801f022c00280b5001e3652032c10b0016039436580f280c704340cb840480c300143d2405b8016018a02ac00b02f501460088646809b002c0b64047821a09c2019c0331ced010e01c8f64807704346f340278072009a01bc67f18cd00b6005860c805700140da4025878203ea00fc0cd15c10076106838f017d006e00280a30036204200bc2c9046a1a4c008815b139d004e033823c801b001480a82408017002c085864d002600347fd8e6308b6007c07f8105005a0794015803d090210e41ff8017004a0072016c005034e19d40a74025809a189a006c00b053e0014006885b002613f4005864d021600ec06d8107005a035401b8327004a01ac044901500b6043412084911322115c03e87d7008e272c4e38b49167e045446c85610972137402840258016004c0218025001a00dc1af83bd06c200ec02a825100c22b4414482df02a62202030c28d0015015663b828d15a100de01d8043006e002c1468f9c806f0014006800b008600ec0829033051a0912016c005001600ec08280ff001a01840168055025238d47038037051a0802016c00500c20cd40f2800b007603fc0838043004a003442d8013045e1a948148e9f04a200b40029087040e01ec7fa4061866a002c01d810501fe0094006861906c100ee005864d0026042c0068175092a016c01d80f280b7001422080888077001400580131aca0034326849502c2042c24b84610086009442d80611d3e0354069803b01da00b602d802d00c90186002800b00263594006864d092a0584085849708c2009442d8061026a04a402a82db00d20ac4088867501790186002800d10b62b041a680728087004c005800d004e17d4326867703162b9421f8da1010d00b60868a60804f001417b401380163594005829f0025007e14f800a8027070c009800d10b6007c1498509204a264200fc1c3002603043b68adb1866091c5ef4013800a003404481c3003e10f402e8fa901ea03dc1fe89910cea0034090885b0a122974009401f800a002c326800d015a125405b8088801700944b7800b0f3e003442d400b80160024452401391b2259403a8902801700640128013012e002c0428f9d168612640a4400b80860274006836107460d7c0138013005a025c08586710cde03cc0a5853d0a8601fc00f8061001605846de825080c30274016800d06be0d8400986710296042c079853d0a8601fc337823100c101fe1d1821d05c2098c1c28dcf0d0d018604b8ad0808700341b08043005a403416f82310026025c3378ad08087026c0094027802619c407a4013800a003404b8013004e05dc06181b7025a0cd4778903102b2024a013c097004e00b40308025001a02747ce8ad106c231dc135821b0fd20cca013c013087e05e2009c0130386010a009c043012e004c6d08677004d004e01680431c4e025c0094043813a025c04c807f04520094006885b0db6010c0324099812e03041f580051de204b2016c0970b46192c04c802d0162101c01e81ac8133001432585a3012e3eec3018ef107e100b6002810b0bc6179424884950132153477882431d2a00b204ec025000a0aba04dc671006d025e002800d1f46022404b84410291025e002800d1f46071204ac3350f51024e48e8220807700142a985550a9a11dc843803b0129023e01d825880df15cc0b385090282158c081836300de3fa4355822c809b1b0c26081a8805f00e442d4029800a00a40448027805e009c2fa820515ca00e42fa875d060e0b1c66d8a93011e00e4026408f842a14a2013c087166a009c6bd83431635009e0438b35005e26fc595875d004e037c2e18092804f00bc0728039004d021e6188087011e0bfc60c408f85d600bc3ae85c31af6023c5438093807205a40d4860d018e32ea047c0391af60394013c02701e5021e17f80390496021c026c85b0db60132043c02f007214a455482050eba0852017c1d7030200bc043808f1a0e0bec59a408f85960af4595408783ae060401781ab166100be017811f01de03946bd402f8276023a007c00f005e06fa03ecfb1153501be1fd8182805b00f401640678286051c40e4057826e03b2028c6df0df900f601c852880430f6c0774019821600640108e2901ca00f421c80f0807b))) (q (q (ReplayFast.packedGroup 5 0x6c005801d0046009c01080cd00520d342fe8033198500a62fe8d1a8043006c00e8009001a00840024023801a00140048013004326cc0084013800200140a280090a2a00340d28012803b0004002801b028a002428a800d00320694086801d002703340098bb2803b06940568009000a006c00689b303320e7400c801d006a038416180470d41007600481a5015a066400c810d0036020402e8f310a7a001401081b0803700240d28005003202fc05b80310f1a032c4d881d10021003600680190036170433e905d038d006e002800d0d4619f4349801b0be226c200dc005001a1a4c3518009034a016453480a703e1003600481a50036003400280090036004451286928037006c00c810d16ce002400c81a5026600ea00dc019000a018c3498a25031e00141a7839d034a000c053804302dd00660d2823a802313d400080408017000403e8009801200140ff8017000900260028127034a002411d878d045e0312004c005024e07fc04883bb1f5e167c0d2823b016e1e3405380350016021c00480af01562d42004c005024e069411d859f016e1e341dd8faf014e00d40f88e711aca0022005c0050b3e069449e829b03e239c4004c1c7010a05da002c0050012004400580010a2a219c02b834b079e1d3438880b48023000400480cd118e000403e851502f9002600480051149002e002800b1121003e15f900b01b1002e19a8054800b1e7c4b74001801e001419a800b0022006400d80b90002039c0344001805618f419a845b0902059c28484d103ca080c09b801d13f606a402984b7025e00dc7768eb500f22f2400084010e1a1aac0de8bbe803b372c644840102c5006e00c84d10056080c00d801d0166019a00ec07702ce051407686930f1e2f2200dc01902ce14242688335040604dc00d801d004601ac01881bb0e1a349454d80db01862f04220809b035e2cfc230807e8047080c00c84d1003600740b3808b159100760158a6100c204ac04a401b803201dc0b384d10056080c00d8a611b9629a4200805f035e125422f8023011203041f8825e80372f0404c800312c9006619a815713210046002802b10b5001600288a48017003c016800a801f0014007885b005601ea007c00500f6000c19a800f02ae2644039801d1e8d003e0388011001e01a4014401180d22b92005c2b701a230a2002c01103da0064002800b007a035c002400b81ae1d7422d80e50dba00e4005805b011a10245f380a5133a2864047809e801703940418e6d04b60482002c1ed012600140058b4a803300440f6801900360194049401b803201344c8801900de00640648573215207b40f18075012e) (ReplayFast.packedGroup 3 0x361ce83870a8200540ab8011069e02ec028400380060012000c00d0116000400780090d26007a007c005034a07fc0ad80050b3e04ac093805f077607fc0d2839d0026067c1a7801b001e414471d82311a09006e002859f034a04ac093805f0026067c15f834f073a0a6c012814d050a1b0c34f8a488027004c0048019821a012a009c0050b3e04ac093805f03fe00240d28013122a0064016825109d6059200cc005034a01240cf4013800a07fc006c1a502b5002e0168260801306940568005001a0064004801b003a002c4d9801103320542005c0010012003400d800b019a004c01385fd187d00760008009001a)) (q (ReplayFast.packedGroup 2 0x141db800100120e744d9834f057e081c8289049064229247af806d134635b2000c00100e20024001875d00b62b644ce8e15007e3b2c36d82170425000e00080710526002456d400180120064002800f00020034002800f0002004402881ef057e0d3c001839d034a40346b08dcb05de26c47a1903b000d) (ReplayFast.packedGroup 1 0x2f0002001408689910006013a002c0710012002a000c0050012000402281a08007000c0028001028a005c49e4003869a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23901 : (runProg 6 (evenMask 217) (s23901,get4 s23901 0) p23901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have u20 := (R (R (R (R (R Z5417 u62 62) u63 63) u84 84) u126 126) u127 127)
  have good : Claims4 f s23901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z722,Z6239,Z722,Z722⟩,⟨(R u103 Z1798 103),(R (R Z7438 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u60 (R u20 Z2648 20) 60)⟩,⟨⟨(R Z188 u84 84),Z5127,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1171 u24 24),Z6580,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1972 u104 104),Z7533,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z343,(R (R Z5479 u62 62) u126 126),Z343,Z343⟩,⟨Z1383,Z6815,Z1383,Z1383⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z7802 u64 64) u104 104),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3395⟩,⟨⟨Z544,(R (R Z5809 u62 62) u126 126),Z544,Z544⟩,⟨(R u93 Z1492 93),(R Z7030 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2435,Z3741⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4911,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z6328 u16 16) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1827,(R (R Z7458 u16 16) u80 80),Z1827,Z1827⟩,Z2750⟩,⟨⟨Z255,(R (R Z5188 u62 62) u126 126),Z255,Z255⟩,⟨(R u88 Z1235 88),Z6648,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2043,(R Z7689 u104 104),Z2043,Z2043⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u88 Z385 88),(R (R Z5583 u63 63) u127 127),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1409,Z6850,Z1409,Z1409⟩,Z2286,Z3462⟩,⟨⟨Z563,Z5978,Z563,Z563⟩,⟨(R u93 Z1529 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4997,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z999 20),Z6408,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1853,(R (R Z7477 u16 16) u80 80),Z1853,Z1853⟩,Z2791⟩,⟨⟨Z287,(R (R Z5257 u63 63) u127 127),Z287,Z287⟩,⟨(R u93 Z1286 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z7718,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u42 Z472 42),Z5654,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u20 Z1427 20),Z6918,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2316 109),Z3572⟩,⟨⟨(R Z591 u16 16),(R Z6028 u64 64),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1593 93),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2550 113),Z4745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5062,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z6524,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7498,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z314,(R (R Z5309 u63 63) u127 127),Z314,Z314⟩,⟨Z1348,(R (R Z6790 u16 16) u80 80),Z1348,Z1348⟩,⟨Z2211,(R Z7753 u64 64),Z2211,Z2211⟩,Z3327⟩,⟨⟨(R Z511 u106 106),(R (R Z5716 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6952,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u45 (R u42 Z2334 42) 45),Z3644⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6120,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u42 Z1723 42),(R (R Z7405 u16 16) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u113 Z2602 113),(R (R Z4812 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4866 u62 62) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z747 u16 16),(R (R Z6298 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1809 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2677 u84 84)⟩,⟨⟨(R Z192 u84 84),(R (R Z5137 u63 63) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1177 88),(R Z6604 u104 104),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2015 103),Z7546,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2946⟩,⟨⟨Z347,(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),Z347,Z347⟩,⟨Z1393,Z6832,Z1393,Z1393⟩,⟨(R u60 Z2252 60),(R (R Z7811 u64 64) u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3422⟩,⟨⟨Z548,(R (R (R (R Z5816 u62 62) u63 63) u126 126) u127 127),Z548,Z548⟩,⟨(R u93 Z1497 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2459 u16 16) u64 64),Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4960,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z941 20),(R (R Z6338 u16 16) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1831,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1831,Z1831⟩,Z2764⟩,⟨⟨Z264,Z5213,Z264,Z264⟩,⟨(R u88 Z1242 88),(R Z6670 u64 64),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2047,(R Z7696 u64 64),Z2047,Z2047⟩,(R u60 Z3055 60)⟩,⟨⟨(R u1 Z408 1),Z5603,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R Z6857 u104 104),Z1414,Z1414⟩,(R (R Z2292 u106 106) u124 124),Z3488⟩,⟨⟨Z568,(R Z6000 u104 104),Z568,Z568⟩,⟨Z1553,Z7208,Z1553,Z1553⟩,(R u113 Z2511 113),Z3840⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5015,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1009 20),Z6432,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1860,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1860,Z1860⟩,(R u103 Z2816 103)⟩,⟨⟨Z291,(R (R Z5267 u63 63) u127 127),Z291,Z291⟩,⟨Z1307,(R (R Z6764 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u42 Z2152 42),(R Z7726 u64 64),(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨Z480,Z5663,Z480,Z480⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z6937 u16 16) u80 80),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u109 Z2320 109),Z3614⟩,⟨⟨Z600,(R (R Z6042 u16 16) u80 80),Z600,Z600⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7304 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2554 113),Z4755⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5072 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1132 88),Z6542,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1935,Z7515,Z1935,Z1935⟩,Z2868⟩,⟨⟨(R Z325 u39 39),Z5432,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1352,Z6795,Z1352,Z1352⟩,⟨Z2223,(R Z7770 u104 104),Z2223,Z2223⟩,Z3339⟩,⟨⟨Z522,(R (R Z5745 u62 62) u126 126),Z522,Z522⟩,⟨(R u29 Z1472 29),Z6956,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2359 109),Z3668⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6168 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z7409 u16 16) u80 80),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u113 Z2612 113),Z4829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4875 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R (R Z6310 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1819,(R (R Z7447 u16 16) u80 80),Z1819,Z1819⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z5146 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1184 88),(R Z6624 u104 104),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7582,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z360,Z5537,Z360,Z360⟩,⟨Z1400,(R Z6838 u64 64),Z1400,Z1400⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z7822 u64 64),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3434⟩,⟨⟨Z555,(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),Z555,Z555⟩,⟨(R u29 Z1501 29),(R Z7180 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2473,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4977 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1835,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z1835,Z1835⟩,Z2776⟩,⟨⟨Z275,Z5231,Z275,Z275⟩,⟨(R u88 (R Z1249 u84 84) 88),Z6694,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R Z2052 u39 39),(R Z7707 u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z5623 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1418 20),(R Z6868 u64 64),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2302 45),Z3506⟩,⟨⟨Z575,Z6008,Z575,Z575⟩,⟨(R u29 Z1564 29),(R (R Z7271 u64 64) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2523 49),Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5028 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R Z6448 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u104 104),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u103 Z2832 103)⟩,⟨⟨Z295,(R (R Z5276 u63 63) u127 127),Z295,Z295⟩,⟨Z1335,(R (R Z6780 u16 16) u80 80),Z1335,Z1335⟩,⟨Z2189,Z7736,Z2189,Z2189⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z496,(R (R Z5678 u62 62) u126 126),Z496,Z496⟩,⟨Z1442,(R (R Z6941 u16 16) u80 80),Z1442,Z1442⟩,(R u109 Z2324 109),Z3618⟩,⟨⟨Z607,Z6060,Z607,Z607⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7376 u64 64) u104 104),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2558 113),Z4769⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5101 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1137 88),Z6552,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1943,Z7520,Z1943,Z1943⟩,(R u88 Z2875 88)⟩,⟨⟨Z331,Z5443,Z331,Z331⟩,⟨Z1356,Z6801,Z1356,Z1356⟩,⟨Z2236,Z7779,Z2236,Z2236⟩,Z3373⟩,⟨⟨Z535,Z5757,Z535,Z535⟩,⟨(R u29 Z1483 29),(R Z6984 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2386 45),Z3691⟩,⟨⟨(R Z694 u16 16),Z6210,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z7417 u16 16) u80 80),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u113 Z2616 113),Z4838⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4900 u63 63) u127 127),Z35,Z35⟩,⟨(R Z908 u17 17),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1823,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1823,Z1823⟩,Z2731⟩,⟨⟨(R u65 Z233 65),(R (R Z5163 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,Z6636,Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7587 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u60 Z3003 60)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5549 u62 62) u126 126),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1405,Z6843,Z1405,Z1405⟩,⟨(R u60 Z2261 60),Z7840,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3455⟩,⟨⟨Z559,Z5956,Z559,Z559⟩,⟨(R u29 Z1506 29),(R (R Z7193 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2485 u80 80) u104 104),Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4981,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z992 20),Z6368,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1846,(R (R Z7472 u16 16) u80 80),Z1846,Z1846⟩,(R Z2784 u126 126)⟩,⟨⟨Z282,Z5247,Z282,Z282⟩,⟨(R u88 (R Z1253 u84 84) 88),(R (R Z6716 u16 16) u80 80),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z7712,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R u60 Z3072 60)⟩,⟨⟨Z460,(R (R Z5648 u62 62) u126 126),Z460,Z460⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z6886 u16 16) u80 80),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u45 Z2312 45),Z3531⟩,⟨⟨Z585,Z6020,Z585,Z585⟩,⟨(R u93 Z1581 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2530 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5053 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u81 81),Z6510,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1894 u33 33) u39 39),Z7492,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2843⟩,⟨⟨Z299,(R (R Z5284 u63 63) u127 127),Z299,Z299⟩,⟨Z1344,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1344,Z1344⟩,⟨Z2198,(R Z7745 u104 104),Z2198,Z2198⟩,Z3319⟩,⟨⟨(R Z507 u106 106),(R (R Z5703 u62 62) u126 126),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6946,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,Z2329,Z3633⟩,⟨⟨(R Z614 u80 80),Z6084,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u88 Z1647 88),(R (R Z7401 u16 16) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2587 49),(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,Z5117,Z178,Z178⟩,⟨Z1161,(R Z6568 u64 64),Z1161,Z1161⟩,⟨Z1967,Z7525,Z1967,Z1967⟩,(R Z2887 u104 104)⟩,⟨⟨(R u103 Z336 103),Z5460,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1360,Z6808,Z1360,Z1360⟩,⟨Z2240,(R Z7797 u104 104),Z2240,Z2240⟩,Z3384⟩,⟨⟨Z539,(R (R Z5785 u63 63) u127 127),Z539,Z539⟩,⟨(R u93 Z1487 93),Z6994,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2412 109),Z3716⟩,⟨⟨(R Z718 u80 80),(R (R Z6234 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7434 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u60 (R u20 Z2637 20) 60),Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z724,Z6270,Z724,Z724⟩,⟨Z1799,(R (R Z7439 u16 16) u80 80),Z1799,Z1799⟩,Z2660⟩,⟨⟨Z189,Z5129,Z189,Z189⟩,⟨(R Z1172 u24 24),Z6584,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1973 u104 104),Z7536,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z344 103),(R (R Z5480 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1388,(R Z6817 u64 64),Z1388,Z1388⟩,⟨(R u42 Z2246 42),(R Z7805 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3399⟩,⟨⟨Z545,(R (R Z5810 u63 63) u127 127),Z545,Z545⟩,⟨(R u93 Z1493 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2456 u64 64),Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4920 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z6330 u16 16) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1828,(R (R Z7459 u16 16) u80 80),Z1828,Z1828⟩,(R Z2755 u62 62)⟩,⟨⟨Z261,(R (R Z5189 u63 63) u127 127),Z261,Z261⟩,⟨(R u88 Z1236 88),Z6656,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2044,Z7691,Z2044,Z2044⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u88 Z391 88),(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1410,Z6851,Z1410,Z1410⟩,(R (R Z2289 u106 106) u124 124),Z3463⟩,⟨⟨Z564,Z5986,Z564,Z564⟩,⟨(R u93 Z1531 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2506 113),Z3826⟩⟩,⟨⟨⟨Z88,(R (R Z5001 u63 63) u127 127),Z88,Z88⟩,⟨(R u20 Z1003 20),Z6424,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1854,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1854,Z1854⟩,Z2794⟩,⟨⟨Z288,Z5259,Z288,Z288⟩,⟨(R u93 Z1287 93),Z6737,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7720,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u42 Z475 42),Z5658,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z6932 u16 16) u80 80),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u109 Z2317 109),Z3575⟩,⟨⟨Z593,Z6032,Z593,Z593⟩,⟨(R Z1604 u127 127),(R (R Z7300 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2551 113),Z4747⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5064,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1122 88),(R Z6532 u64 64),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1924,(R Z7500 u64 64),Z1924,Z1924⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z317,(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),Z317,Z317⟩,⟨Z1349,(R (R Z6791 u16 16) u80 80),Z1349,Z1349⟩,⟨Z2212,(R Z7758 u64 64),Z2212,Z2212⟩,Z3333⟩,⟨⟨Z512,(R (R Z5723 u62 62) u126 126),Z512,Z512⟩,⟨(R u29 Z1468 29),Z6953,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 (R u42 Z2336 42) 45),Z3645⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6128,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1735 u33 33),(R (R Z7406 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2603 113),Z4822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4867 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),(R (R Z6300 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1810 103),(R (R Z7444 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R Z193 u84 84),Z5138,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1179 88),(R Z6606 u104 104),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2016 103),(R Z7556 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 (R u42 Z2949 42) 60)⟩,⟨⟨Z353,(R (R Z5520 u63 63) u127 127),Z353,Z353⟩,⟨Z1394,Z6833,Z1394,Z1394⟩,⟨(R u42 Z2253 42),(R Z7815 u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3427⟩,⟨⟨Z550,(R (R Z5855 u62 62) u126 126),Z550,Z550⟩,⟨(R u93 Z1498 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2460 u16 16) u64 64),Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4964 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z962 u17 17),(R (R Z6342 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1832,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1832,Z1832⟩,Z2770⟩,⟨⟨Z267,(R (R Z5220 u62 62) u126 126),Z267,Z267⟩,⟨(R u88 Z1243 88),(R Z6672 u64 64),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2048,(R Z7697 u104 104),Z2048,Z2048⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5606 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1415 20),(R (R Z6862 u64 64) u104 104),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R Z2293 u124 124),Z3489⟩,⟨⟨Z569,Z6002,Z569,Z569⟩,⟨(R u29 Z1554 29),Z7209,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2512 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5020 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u20 Z1015 20) u24 24),Z6434,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1864,(R (R Z7484 u16 16) u80 80),Z1864,Z1864⟩,(R u103 Z2819 103)⟩,⟨⟨Z292,Z5268,Z292,Z292⟩,⟨Z1327,Z6768,Z1327,Z1327⟩,⟨(R u42 Z2156 42),Z7730,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨Z486,(R (R Z5671 u63 63) u127 127),Z486,Z486⟩,⟨(R u60 Z1432 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2321 109),Z3615⟩,⟨⟨Z601,(R (R Z6043 u16 16) u80 80),Z601,Z601⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2555 113),Z4757⟩⟩,⟨⟨⟨Z141,Z5091,Z141,Z141⟩,⟨(R u88 Z1133 88),Z6544,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1936,Z7516,Z1936,Z1936⟩,(R u88 Z2870 88)⟩,⟨⟨Z328,Z5434,Z328,Z328⟩,⟨Z1353,Z6796,Z1353,Z1353⟩,⟨Z2224,(R (R Z7775 u64 64) u104 104),Z2224,Z2224⟩,Z3351⟩,⟨⟨Z524,(R (R Z5746 u63 63) u127 127),Z524,Z524⟩,⟨(R u29 Z1473 29),Z6957,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2364 109),Z3672⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6174 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u113 Z2613 113),Z4834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4889,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),(R (R Z6312 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1820,(R (R Z7448 u16 16) u80 80),Z1820,Z1820⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z5147 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1186,(R (R Z6626 u64 64) u104 104),Z1186,Z1186⟩,⟨(R (R u103 Z2025 103) u104 104),Z7583,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z366,(R (R Z5541 u63 63) u127 127),Z366,Z366⟩,⟨Z1401,(R Z6840 u104 104),Z1401,Z1401⟩,⟨(R u42 Z2257 42),Z7824,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3451⟩,⟨⟨Z556,(R (R Z5864 u62 62) u126 126),Z556,Z556⟩,⟨(R u29 Z1502 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2482 u104 104),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4978 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z6350,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1836,(R (R Z7468 u16 16) u80 80),Z1836,Z1836⟩,(R Z2781 u126 126)⟩,⟨⟨Z276,(R (R Z5234 u63 63) u127 127),Z276,Z276⟩,⟨(R u88 (R Z1250 u84 84) 88),Z6704,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨(R Z2053 u39 39),(R Z7709 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u65 Z447 65),(R (R Z5624 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1419,Z6869,Z1419,Z1419⟩,(R u45 Z2303 45),Z3508⟩,⟨⟨Z579,Z6012,Z579,Z579⟩,⟨(R u29 Z1565 29),Z7275,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2525 49),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5042,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z6496,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u104 104),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨Z296,Z5279,Z296,Z296⟩,⟨Z1337,(R (R Z6782 u16 16) u80 80),Z1337,Z1337⟩,⟨Z2191,(R Z7740 u64 64),Z2191,Z2191⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z497,(R (R Z5679 u63 63) u127 127),Z497,Z497⟩,⟨Z1445,(R (R Z6943 u16 16) u80 80),Z1445,Z1445⟩,(R u109 Z2325 109),Z3619⟩,⟨⟨Z611,Z6068,Z611,Z611⟩,⟨(R u88 Z1637 88),(R Z7387 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u49 Z2576 49),Z4773⟩⟩,⟨⟨⟨Z163,Z5110,Z163,Z163⟩,⟨Z1140,Z6558,Z1140,Z1140⟩,⟨Z1948,(R Z7521 u64 64),Z1948,Z1948⟩,(R u88 Z2879 88)⟩,⟨⟨(R u103 Z333 103),(R (R Z5452 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1357,Z6803,Z1357,Z1357⟩,⟨Z2237,(R Z7781 u64 64),Z2237,Z2237⟩,Z3375⟩,⟨⟨Z536,(R (R Z5760 u63 63) u127 127),Z536,Z536⟩,⟨(R u93 Z1484 93),Z6986,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2395 45),Z3708⟩,⟨⟨(R Z695 u16 16),Z6224,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1765,(R (R Z7418 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2617 113),(R (R Z4847 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R (R Z6320 u16 16) u80 80) u104 104),Z926,Z926⟩,⟨Z1824,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1824,Z1824⟩,Z2734⟩,⟨⟨Z244,(R (R Z5164 u63 63) u127 127),Z244,Z244⟩,⟨(R u88 Z1229 88),Z6638,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2029 103),Z7616,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5554,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1406,(R Z6847 u64 64),Z1406,Z1406⟩,⟨Z2273,(R Z7841 u64 64),Z2273,Z2273⟩,Z3456⟩,⟨⟨Z560,Z5960,Z560,Z560⟩,⟨(R u29 Z1508 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2486 u80 80) u104 104),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4990 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z993 20),Z6378,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1847,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1847,Z1847⟩,(R Z2785 u126 126)⟩,⟨⟨Z284,Z5249,Z284,Z284⟩,⟨(R u29 Z1255 29),Z6720,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u42 Z2089 42) 45),Z7715,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z465,(R (R Z5649 u63 63) u127 127),Z465,Z465⟩,⟨(R u60 Z1423 60),Z6890,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2313 109),Z3536⟩,⟨⟨(R Z587 u16 16),Z6022,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2531 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z6512,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7494,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2846⟩,⟨⟨Z300,(R (R Z5301 u62 62) u126 126),Z300,Z300⟩,⟨Z1345,(R (R Z6786 u16 16) u80 80),Z1345,Z1345⟩,⟨Z2199,(R (R Z7747 u64 64) u104 104),Z2199,Z2199⟩,Z3320⟩,⟨⟨(R Z508 u106 106),(R (R Z5704 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1462 u124 124),Z6948,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 (R u42 Z2330 42) 45),Z3635⟩,⟨⟨Z615,Z6096,Z615,Z615⟩,⟨(R u88 Z1650 88),(R (R Z7402 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2589 49),Z4800⟩⟩,⟨⟨⟨Z180,Z5118,Z180,Z180⟩,⟨Z1167,(R Z6572 u104 104),Z1167,Z1167⟩,⟨Z1968,Z7526,Z1968,Z1968⟩,Z2916⟩,⟨⟨Z340,(R (R Z5462 u62 62) u126 126),Z340,Z340⟩,⟨Z1368,Z6811,Z1368,Z1368⟩,⟨Z2241,(R Z7798 u104 104),Z2241,Z2241⟩,Z3385⟩,⟨⟨Z541,(R (R (R (R Z5788 u62 62) u63 63) u126 126) u127 127),Z541,Z541⟩,⟨(R u93 Z1488 93),(R Z7009 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3719⟩,⟨⟨(R Z719 u80 80),(R (R Z6236 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1789 u33 33),(R (R Z7435 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u60 Z2645 60),Z4855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z745 u16 16),(R (R Z6294 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1800,(R (R Z7441 u16 16) u80 80),Z1800,Z1800⟩,(R Z2675 u124 124)⟩,⟨⟨(R Z190 u84 84),Z5133,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1173 u24 24),Z6588,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1974 u104 104),Z7537,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z345 103),(R (R Z5497 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1390,Z6829,Z1390,Z1390⟩,⟨(R u60 Z2248 60),(R Z7806 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3412⟩,⟨⟨Z546,(R (R Z5812 u62 62) u126 126),Z546,Z546⟩,⟨(R u93 Z1494 93),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2457 u16 16),Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4935 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z6332 u16 16) u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1829,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1829,Z1829⟩,Z2757⟩,⟨⟨Z262,(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),Z262,Z262⟩,⟨(R u88 Z1237 88),Z6664,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2045,Z7692,Z2045,Z2045⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5587,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1411,(R Z6855 u64 64),Z1411,Z1411⟩,(R Z2290 u106 106),Z3464⟩,⟨⟨Z565,Z5992,Z565,Z565⟩,⟨(R u93 Z1532 93),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2507 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5006,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1004 20),Z6426,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1858,(R (R Z7480 u16 16) u80 80),Z1858,Z1858⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z289,Z5263,Z289,Z289⟩,⟨(R u93 Z1292 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2150 42),Z7721,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z476,(R (R Z5661 u62 62) u126 126),Z476,Z476⟩,⟨(R u60 Z1429 60),(R (R Z6935 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2318 109),Z3591⟩,⟨⟨Z595,Z6036,Z595,Z595⟩,⟨Z1606,(R (R Z7301 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2552 113),(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5069,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1124 88),Z6536,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1925,Z7512,Z1925,Z1925⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z322 u39 39),(R (R Z5429 u62 62) u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1350,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1350,Z1350⟩,⟨Z2217,Z7766,Z2217,Z2217⟩,Z3335⟩,⟨⟨Z518,(R (R Z5724 u63 63) u127 127),Z518,Z518⟩,⟨(R u29 Z1469 29),Z6954,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2338 45),Z3647⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6146,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1750,(R (R Z7407 u16 16) u80 80),Z1750,Z1750⟩,(R u113 Z2604 113),(R (R Z4824 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4872,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R (R Z6306 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1815 u97 97),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2679 u84 84) u124 124)⟩,⟨⟨Z194,Z5139,Z194,Z194⟩,⟨(R u88 Z1180 88),(R Z6608 u104 104),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2021 103),Z7578,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 (R u42 Z2962 42) 60)⟩,⟨⟨Z354,(R (R Z5531 u63 63) u127 127),Z354,Z354⟩,⟨Z1395,Z6834,Z1395,Z1395⟩,⟨(R u60 (R u42 Z2254 42) 60),Z7820,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3432⟩,⟨⟨Z551,(R (R Z5858 u62 62) u126 126),Z551,Z551⟩,⟨(R u93 Z1499 93),(R Z7120 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2461 u16 16) u64 64),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4965 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z6344 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1833,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1833,Z1833⟩,Z2772⟩,⟨⟨Z269,(R (R Z5221 u63 63) u127 127),Z269,Z269⟩,⟨(R u88 Z1247 88),Z6680,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2049,(R Z7705 u104 104),Z2049,Z2049⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z5607 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,Z6863,Z1416,Z1416⟩,(R (R Z2294 u106 106) u124 124),Z3495⟩,⟨⟨Z573,Z6004,Z573,Z573⟩,⟨(R u29 Z1555 29),(R Z7240 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2515 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5023,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z6440,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u104 104),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u103 Z2823 103)⟩,⟨⟨Z293,Z5271,Z293,Z293⟩,⟨Z1330,(R Z6771 u104 104),Z1330,Z1330⟩,⟨(R u42 Z2158 42),(R Z7731 u64 64),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨Z488,Z5674,Z488,Z488⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z6939 u16 16) u80 80),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u109 Z2322 109),Z3616⟩,⟨⟨Z605,(R (R Z6044 u16 16) u80 80),Z605,Z605⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2556 113),(R (R Z4766 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5098,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1134 88),Z6546,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1937,Z7517,Z1937,Z1937⟩,Z2871⟩,⟨⟨Z329,(R (R Z5441 u62 62) u126 126),Z329,Z329⟩,⟨Z1354,Z6799,Z1354,Z1354⟩,⟨Z2225,Z7776,Z2225,Z2225⟩,Z3352⟩,⟨⟨Z531,(R (R Z5748 u62 62) u126 126),Z531,Z531⟩,⟨(R u29 Z1474 29),(R Z6958 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2382,Z3689⟩,⟨⟨Z671,Z6206,Z671,Z671⟩,⟨(R Z1761 u97 97),(R (R Z7412 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2614 113),(R (R Z4836 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4893 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z776,(R (R Z6314 u16 16) u80 80),Z776,Z776⟩,⟨Z1821,(R (R Z7450 u16 16) u80 80),Z1821,Z1821⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z5155 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1187,Z6630,Z1187,Z1187⟩,⟨(R (R u103 Z2026 103) u104 104),Z7585,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5542,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1403,Z6841,Z1403,Z1403⟩,⟨(R u60 (R u42 Z2258 42) 60),Z7830,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3452⟩,⟨⟨Z557,(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),Z557,Z557⟩,⟨(R u29 Z1503 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2483 u80 80) u104 104),Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4979,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z6358,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1837,(R (R Z7469 u16 16) u80 80),Z1837,Z1837⟩,(R Z2782 u126 126)⟩,⟨⟨Z277,(R (R Z5245 u62 62) u126 126),Z277,Z277⟩,⟨(R u88 Z1251 88),(R Z6708 u64 64),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R Z2055 u39 39),(R Z7710 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u60 Z3067 60)⟩,⟨⟨Z455,(R (R Z5642 u63 63) u127 127),Z455,Z455⟩,⟨(R u60 Z1420 60),(R Z6873 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2304 45),Z3510⟩,⟨⟨Z580,Z6016,Z580,Z580⟩,⟨(R u29 Z1567 29),(R Z7282 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2526 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5043,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R Z6504 u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),Z7490,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2840⟩,⟨⟨Z297,Z5281,Z297,Z297⟩,⟨Z1341,(R (R Z6783 u16 16) u80 80),Z1341,Z1341⟩,⟨Z2194,(R Z7741 u104 104),Z2194,Z2194⟩,Z3317⟩,⟨⟨Z499,(R (R Z5697 u63 63) u127 127),Z499,Z499⟩,⟨Z1451,(R (R Z6944 u16 16) u80 80),Z1451,Z1451⟩,(R u109 Z2326 109),Z3620⟩,⟨⟨(R Z612 u80 80),Z6078,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u88 Z1641 88),(R (R Z7398 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2578 49),Z4775⟩⟩,⟨⟨⟨Z172,(R (R Z5114 u63 63) u127 127),Z172,Z172⟩,⟨Z1146,Z6560,Z1146,Z1146⟩,⟨Z1956,Z7522,Z1956,Z1956⟩,(R u88 Z2881 88)⟩,⟨⟨Z334,(R (R Z5453 u63 63) u127 127),Z334,Z334⟩,⟨Z1358,(R Z6805 u64 64),Z1358,Z1358⟩,⟨Z2238,(R Z7786 u64 64),Z2238,Z2238⟩,Z3378⟩,⟨⟨Z537,Z5774,Z537,Z537⟩,⟨(R u93 Z1485 93),Z6987,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2409 109),Z3710⟩,⟨⟨Z696,Z6226,Z696,Z696⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7421 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2628,(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4904,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R (R Z6322 u16 16) u80 80),Z927,Z927⟩,⟨Z1825,(R (R Z7454 u16 16) u80 80),Z1825,Z1825⟩,Z2738⟩,⟨⟨Z247,(R (R Z5181 u62 62) u126 126),Z247,Z247⟩,⟨(R u88 Z1230 88),Z6642,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2041,(R Z7617 u64 64),Z2041,Z2041⟩,Z3045⟩,⟨⟨Z380,(R (R Z5576 u63 63) u127 127),Z380,Z380⟩,⟨Z1407,(R Z6848 u104 104),Z1407,Z1407⟩,⟨Z2275,(R Z7842 u64 64),Z2275,Z2275⟩,Z3458⟩,⟨⟨Z561,(R (R Z5970 u16 16) u80 80),Z561,Z561⟩,⟨(R u93 Z1527 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2487 u80 80) u104 104),Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4991,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z997 20),Z6386,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1848,(R (R Z7474 u16 16) u80 80),Z1848,Z1848⟩,(R Z2786 u126 126)⟩,⟨⟨Z285,Z5253,Z285,Z285⟩,⟨(R u29 Z1267 29),Z6722,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z7716,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u42 Z466 42),(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1425,Z6903,Z1425,Z1425⟩,(R u109 Z2314 109),Z3566⟩,⟨⟨(R Z588 u16 16),Z6024,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z7297 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2532 49),Z4733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5058,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z6516,Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z7495,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2852⟩,⟨⟨Z302,(R (R Z5302 u63 63) u127 127),Z302,Z302⟩,⟨Z1346,(R (R Z6787 u16 16) u80 80),Z1346,Z1346⟩,⟨Z2207,Z7748,Z2207,Z2207⟩,Z3321⟩,⟨⟨(R Z509 u106 106),(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6949,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u45 Z2331 45),Z3639⟩,⟨⟨(R Z616 u80 80),(R (R Z6110 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2590 49),Z4802⟩⟩,⟨⟨⟨Z182,(R (R Z5125 u62 62) u126 126),Z182,Z182⟩,⟨(R Z1169 u24 24),Z6576,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,Z7527,Z1969,Z1969⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z341 103),(R (R Z5463 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,Z6812,Z1380,Z1380⟩,⟨Z2242,(R Z7800 u104 104),Z2242,Z2242⟩,Z3393⟩,⟨⟨Z542,(R (R Z5805 u62 62) u126 126),Z542,Z542⟩,⟨(R u93 Z1489 93),(R Z7011 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2421 109),Z3733⟩,⟨⟨(R Z720 u80 80),Z6237,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1796 103),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u60 (R u20 Z2646 20) 60),(R (R Z4857 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z746 u16 16),(R (R Z6296 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1808 103),(R (R Z7442 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2676 u84 84) u124 124)⟩,⟨⟨(R Z191 u84 84),(R (R Z5136 u62 62) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1175 88),(R Z6598 u64 64),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1976 u104 104),(R Z7538 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2942⟩,⟨⟨(R u103 Z346 103),(R (R Z5498 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1391,(R Z6831 u104 104),Z1391,Z1391⟩,⟨Z2249,(R (R Z7807 u64 64) u104 104),Z2249,Z2249⟩,Z3413⟩,⟨⟨Z547,(R (R Z5813 u63 63) u127 127),Z547,Z547⟩,⟨(R u93 Z1495 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2458 u16 16) u64 64),Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4936 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z6336 u16 16) u80 80),Z936,Z936⟩,⟨Z1830,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1830,Z1830⟩,Z2763⟩,⟨⟨Z263,Z5211,Z263,Z263⟩,⟨(R u88 Z1241 88),Z6666,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2046,Z7694,Z2046,Z2046⟩,(R u60 Z3054 60)⟩,⟨⟨Z406,(R (R Z5597 u63 63) u127 127),Z406,Z406⟩,⟨Z1413,(R Z6856 u104 104),Z1413,Z1413⟩,(R (R Z2291 u106 106) u124 124),Z3467⟩,⟨⟨Z567,Z5996,Z567,Z567⟩,⟨(R u93 Z1534 93),Z7205,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2508 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5011 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1005 20),Z6428,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1859,(R (R Z7481 u16 16) u80 80),Z1859,Z1859⟩,(R Z2810 u39 39)⟩,⟨⟨Z290,(R (R Z5266 u62 62) u126 126),Z290,Z290⟩,⟨(R Z1304 u81 81),(R Z6756 u104 104),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u42 Z2151 42),(R Z7722 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3310⟩,⟨⟨(R u42 Z478 42),(R (R Z5662 u63 63) u127 127),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u20 Z1430 20),(R (R Z6936 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u109 Z2319 109),Z3613⟩,⟨⟨Z599,(R (R Z6041 u16 16) u80 80),Z599,Z599⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7302 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2553 113),Z4751⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5071 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1125 88),(R Z6540 u104 104),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1927,Z7513,Z1927,Z1927⟩,Z2867⟩,⟨⟨(R Z323 u39 39),(R (R Z5430 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1351,Z6793,Z1351,Z1351⟩,⟨Z2220,(R Z7769 u104 104),Z2220,Z2220⟩,Z3337⟩,⟨⟨Z519,(R (R Z5742 u63 63) u127 127),Z519,Z519⟩,⟨(R u29 Z1470 29),Z6955,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2357 109),Z3651⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6148,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1751,(R (R Z7408 u16 16) u80 80),Z1751,Z1751⟩,(R u113 Z2605 113),(R (R Z4825 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4874 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R Z6308 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1818,(R (R Z7446 u16 16) u80 80),Z1818,Z1818⟩,(R (R Z2680 u84 84) u124 124)⟩,⟨⟨(R u1 Z195 1),Z5144,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1181 88),(R Z6620 u104 104),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2022 103),Z7581,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z357,Z5533,Z357,Z357⟩,⟨Z1396,Z6836,Z1396,Z1396⟩,⟨(R u42 Z2255 42),Z7821,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3433⟩,⟨⟨Z554,(R (R Z5859 u63 63) u127 127),Z554,Z554⟩,⟨Z1500,(R (R Z7173 u16 16) u80 80),Z1500,Z1500⟩,Z2467,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4974,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1834,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1834,Z1834⟩,Z2773⟩,⟨⟨Z270,Z5226,Z270,Z270⟩,⟨(R u88 (R Z1248 u84 84) 88),Z6690,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z2050,(R Z7706 u104 104),Z2050,Z2050⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z441 65),(R (R Z5615 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),Z6864,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2297 45),Z3500⟩,⟨⟨Z574,Z6006,Z574,Z574⟩,⟨(R u29 Z1556 29),Z7245,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5027 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1056 29),Z6444,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1866 u104 104),(R (R Z7486 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u103 Z2829 103)⟩,⟨⟨Z294,(R (R Z5275 u62 62) u126 126),Z294,Z294⟩,⟨Z1333,(R (R Z6779 u16 16) u80 80),Z1333,Z1333⟩,⟨(R u42 Z2159 42),(R Z7732 u64 64),(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z491,Z5675,Z491,Z491⟩,⟨Z1440,(R (R Z6940 u16 16) u80 80),Z1440,Z1440⟩,(R u109 Z2323 109),Z3617⟩,⟨⟨Z606,Z6052,Z606,Z606⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7345 u104 104),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2557 113),(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5100 u62 62) u126 126),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1135 88),Z6548,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1940,Z7519,Z1940,Z1940⟩,(R u88 Z2873 88)⟩,⟨⟨(R u103 Z330 103),(R (R Z5442 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1355,Z6800,Z1355,Z1355⟩,⟨Z2235,Z7777,Z2235,Z2235⟩,Z3359⟩,⟨⟨Z534,(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),Z534,Z534⟩,⟨(R u29 Z1477 29),Z6982,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2383 45),Z3690⟩,⟨⟨(R Z693 u16 16),Z6208,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2615 113),(R (R Z4837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4899 u62 62) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z894 20),(R (R Z6316 u16 16) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1822,(R (R Z7451 u16 16) u80 80),Z1822,Z1822⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z232 65),Z5161,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,Z6632,Z1192,Z1192⟩,⟨(R (R u103 Z2027 103) u104 104),Z7586,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5545,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1404,Z6842,Z1404,Z1404⟩,⟨(R u60 Z2259 60),(R Z7832 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3454⟩,⟨⟨Z558,(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),Z558,Z558⟩,⟨(R u29 Z1505 29),(R (R Z7192 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2484 u80 80),Z3811⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4980,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z991 20),Z6366,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1838,(R (R Z7471 u16 16) u80 80),Z1838,Z1838⟩,Z2783⟩,⟨⟨Z281,(R (R Z5246 u63 63) u127 127),Z281,Z281⟩,⟨(R u88 (R Z1252 u84 84) 88),(R Z6712 u64 64),(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z2083,(R (R Z7711 u64 64) u104 104),Z2083,Z2083⟩,(R u60 Z3068 60)⟩,⟨⟨Z459,(R (R Z5645 u62 62) u126 126),Z459,Z459⟩,⟨(R u20 Z1421 20),(R Z6882 u64 64),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u45 Z2305 45),Z3512⟩,⟨⟨Z581,Z6018,Z581,Z581⟩,⟨(R u93 Z1580 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2528 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5046 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z6508,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z7491,Z1871,Z1871⟩,Z2841⟩,⟨⟨Z298,(R (R Z5283 u62 62) u126 126),Z298,Z298⟩,⟨Z1342,(R (R Z6784 u16 16) u80 80),Z1342,Z1342⟩,⟨Z2197,(R Z7742 u104 104),Z2197,Z2197⟩,Z3318⟩,⟨⟨Z502,(R (R Z5701 u63 63) u127 127),Z502,Z502⟩,⟨(R Z1460 u84 84),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u109 Z2328 109),Z3632⟩,⟨⟨(R Z613 u80 80),Z6080,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1645,(R (R Z7400 u16 16) u80 80),Z1645,Z1645⟩,(R u49 Z2579 49),(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,Z5116,Z176,Z176⟩,⟨Z1148,Z6564,Z1148,Z1148⟩,⟨Z1957,Z7524,Z1957,Z1957⟩,(R u88 Z2884 88)⟩,⟨⟨(R u103 Z335 103),Z5455,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1359,Z6807,Z1359,Z1359⟩,⟨Z2239,Z7794,Z2239,Z2239⟩,Z3382⟩,⟨⟨Z538,Z5775,Z538,Z538⟩,⟨(R u93 Z1486 93),(R Z6991 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3715⟩,⟨⟨Z714,(R Z6232 u64 64),Z714,Z714⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u60 Z2633 60),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4910,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z6326 u16 16) u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1826,(R (R Z7455 u16 16) u80 80),Z1826,Z1826⟩,Z2747⟩,⟨⟨Z249,(R (R Z5182 u63 63) u127 127),Z249,Z249⟩,⟨(R u88 Z1231 88),Z6644,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2042,(R Z7622 u64 64),Z2042,Z2042⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u88 Z382 88),(R (R Z5582 u62 62) u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1408,Z6849,Z1408,Z1408⟩,⟨Z2277,(R Z7852 u64 64),Z2277,Z2277⟩,Z3460⟩,⟨⟨Z562,Z5974,Z562,Z562⟩,⟨(R u93 Z1528 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2490 49),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4992,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z998 20),Z6406,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1852,(R (R Z7476 u16 16) u80 80),Z1852,Z1852⟩,Z2787⟩,⟨⟨Z286,(R (R Z5256 u62 62) u126 126),Z286,Z286⟩,⟨(R u93 Z1281 93),Z6725,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z7717 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z471,Z5653,Z471,Z471⟩,⟨(R u60 Z1426 60),(R (R Z6917 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2315 109),Z3570⟩,⟨⟨(R Z590 u16 16),(R Z6026 u64 64),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2549 113),Z4738⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5060,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1116 u24 24),Z6518,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7496,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z308,(R (R Z5308 u62 62) u126 126),Z308,Z308⟩,⟨Z1347,(R (R Z6788 u16 16) u80 80),Z1347,Z1347⟩,⟨Z2209,Z7749,Z2209,Z2209⟩,Z3323⟩,⟨⟨(R Z510 u106 106),(R (R Z5715 u62 62) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6950,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u45 Z2333 45),Z3642⟩,⟨⟨(R Z617 u80 80),Z6114,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1712,(R (R Z7404 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2591 49),(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨Z185,(R (R Z5126 u63 63) u127 127),Z185,Z185⟩,⟨(R Z1170 u24 24),Z6578,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1971 u104 104),Z7532,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z342 103),Z5477,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1382,Z6813,Z1382,Z1382⟩,⟨(R u42 Z2243 42),(R Z7801 u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3394⟩,⟨⟨Z543,(R (R Z5806 u63 63) u127 127),Z543,Z543⟩,⟨(R u93 Z1490 93),Z7017,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3735⟩,⟨⟨(R Z721 u80 80),Z6238,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z1797 103),(R (R Z7437 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u20 Z2647 20),(R (R Z4858 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23901 ok23901)
