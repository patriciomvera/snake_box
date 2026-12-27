import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 1098979471933243440) (lf 57349)) (node (lf 1384489) (lf 774706000279355420) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 954858786031042606) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 91268860657676) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552868493) (lf 3219847) (lf 140750642413636) (lf 112711552868493)) (node (lf 1071961176664260750) (lf 1135019264605519900) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 9298113881832055013440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 11140792358) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 1008885487810871312) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 10603839518) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 16845488142) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 17181818990) (lf 7986667575) (lf 7986667575))) (node (node (lf 8191210140077751713934) (lf 83567715778584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 138549740404776) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130538757541249062) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 1044916484390453268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 1062963868517138480) (lf 2483134469)) (node (lf 127554691580068) (lf 918826688060915740) (lf 127554691580068) (lf 127554691580068)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 108861181181966) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365067) (lf 86866250981406) (lf 9076843028238220197958) (lf 87420906365067)) (node (lf 35737416605713) (lf 917532) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 116555749425224) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 2097200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985504407) (lf 7527046280379342618640) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 7895981175048344272936) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 13959913552) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597305) (lf 9076680866765797359628) (lf 7852597305) (lf 7852597305))) (node (node (lf 6510092317) (lf 8264898033328603856920) (lf 6510092317) (lf 6510092317)) (node (lf 1548349) (lf 819749697698054188) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1130517868027969592) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 9076734915458884042774) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 1099008059235991600) (lf 2617434119)) (node (lf 26941055082509) (lf 1135002771930857500) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 9298167918430513791028) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161833) (lf 129752305074196) (lf 7584161833) (lf 7584161833))) (node (node (lf 3288473615) (lf 12214362166) (lf 9076870055333542608976) (lf 3288473615)) (node (lf 12282388627) (lf 9297933719155262193694) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 1008918474234003532) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 17181474884) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900678) (lf 819734302253563920) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 810740299420041256) (lf 3825655861) (lf 3825655861)) (node (lf 48934106505241) (lf 698136016963354636) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020088513050138345532) (lf 828740400520232974) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274378863047984037892) (lf 819738699897421848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 112161729380396) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490641) (lf 140750642700356) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244337) (lf 8707691955289546227748) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13624500363) (lf 3375473) (lf 8781695115361749106744) (lf 13624500363)) (node (lf 1062952877763625100) (lf 918839882200645660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 9298167919530025418806) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 101166076067876) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 6198790635077291409424) (lf 140753998102616) (lf 14161191059)) (node (lf 134702591025331) (lf 819742001116659742) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929188018558074372242) (lf 123159530176596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 15570108504) (lf 7852433461) (lf 7852433461))) (node (node (lf 12349284500) (lf 112159850332176) (lf 12349284500) (lf 12349284500)) (node (lf 106115288719513) (lf 918826690477129768) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007691) (lf 1130534358286712852) (lf 1007691) (lf 1007691)) (node (lf 3162371) (lf 8781695092272004923406) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 963853888912998424) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362543153) (lf 11543642156) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 882796792335859750) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 107758045659184) (lf 1106053)) (node (lf 31339370061863) (lf 86866653331484) (lf 31339370061863) (lf 31339370061863)) (node (lf 42336097181701) (lf 117659421818926) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443613413) (lf 108861046964236) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 1153055658179723332) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 639004) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 1008911877164236864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930401964) (lf 134151559610406) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 954862087049461892) (lf 6715326490739862650896) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 8265105202209998159902) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 11007123492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805928259798) (lf 9002677717688710758412) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 6509813789) (lf 10200776728) (lf 6509813789) (lf 6509813789)) (node (lf 2056381) (lf 7822203208151649861676) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 16845045808) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 9076843000750429503508) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 140751447654448) (lf 4630814725)) (node (lf 1400875) (lf 11274616860) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 1135006070465953844) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 129751902421006) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 11275624488) (lf 1153052359779008582) (lf 96217938927759)) (node (lf 62126769446953) (lf 6641584558137745408030) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 14362001480) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 12348751928) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782161559) (lf 9297933711458680799248) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418967) (lf 94569274638376) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951382) (lf 15570526312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693418338862694456) (lf 1062926485121859596) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6510092305) (lf 774702706307989528) (lf 6510092305) (lf 6510092305)) (node (lf 8389140541) (lf 864785691690139692) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 1107986671658254392) (lf 6510338135) (lf 6510338135)) (node (lf 3375405) (lf 9076870023447705403414) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 140753461166128) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 98961281417244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 138550545711156) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638249700) (lf 91269531746326) (lf 15638249700) (lf 15638249700))) (node (node (lf 5435957261) (lf 589891) (lf 1071984262045827160) (lf 5435957261)) (node (lf 1482805) (lf 8264925058224903012382) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 138552156323916) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880275) (lf 129755660517446) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410071) (lf 7822284257551779889168) (lf 3825410071) (lf 3825410071)) (node (lf 35737953542185) (lf 8264961092519480180776) (lf 35737953542185) (lf 35737953542185)) (node (lf 48933972287513) (lf 137998104920076) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224653533) (lf 828740402667782158) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 95119098552453) (lf 7896071238244798824472) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 11543363628) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 1107994368239648838) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 8781541981979301953572) (lf 3506485) (lf 3506485)))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 9003074058645175894072) (lf 42333143965709)) (node (lf 61026184060967) (lf 1008911876090232860) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 138550679928886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 11006574628) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 7822104113566684741648) (lf 1153052362060709992) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 7896071241543333707806) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 9298167937122211463254) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 16509747288) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 9298113855443775946768) (lf 1269907) (lf 1269907)) (node (lf 101716973658265) (lf 11274928168) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810643) (lf 747687708499165220) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 9003074035555431710734) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120685952352403462) (lf 8265096191712208519192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 7896026214343152943150) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 1130538761970434152) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 1044926379995103270) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 140750642249776) (lf 1597573)) (node (lf 57727649128485) (lf 86868935032860) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 11677859886) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 129751768203276) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3383707) (lf 9076734941847163109446) (lf 1171471)) (node (lf 26941189333009) (lf 14227767324) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028331806735) (lf 12885819456) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 13288128560) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447000599) (lf 8264852992934283558928) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 123155906297886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 1269808) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805122822326) (lf 76971719917580) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 4362330129) (lf 7084261376612771282968) (lf 4362330129) (lf 4362330129)) (node (lf 2056383) (lf 7527082324569524437036) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 138004547862576) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 1153055654958497812) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 135247849783344) (lf 11074183301)) (node (lf 15772000427) (lf 963864884028997660) (lf 15772000427) (lf 15772000427)) (node (lf 126458200121538) (lf 112162266251316) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911047) (lf 82473304375316) (lf 16040911047) (lf 16040911047))) (node (node (lf 711647915559436422) (lf 918828892922937388) (lf 8781695128555888640080) (lf 711647915559436422)) (node (lf 91882494582086001678942224) (lf 756691606333358110) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434513) (lf 917576) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 108864805060676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100615985488007) (lf 95667175669776) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 7822203205952626606120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 15973179502) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007731) (lf 8707908114877520871436) (lf 1007731) (lf 1007731))) (node (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 864785693971841068) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 107762542116932) (lf 6376054815) (lf 6376054815)) (node (lf 3522861) (lf 828752495148138532) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 8781587028970692018232) (lf 13356032135)) (node (lf 130303739125925) (lf 1135006070465789980) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 12214403126) (lf 5302231115) (lf 5302231115)) (node (lf 15638249640) (lf 114359276273686) (lf 15638249640) (lf 15638249640))) (node (node (lf 114908697059469) (lf 639043) (lf 1071986461069115480) (lf 114908697059469)) (node (lf 64324987297813) (lf 810734799580200990) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097808) (lf 14362001486) (lf 15034097808) (lf 15034097808)) (node (lf 2007157) (lf 17181491270) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 918813493921644560) (lf 5972893717) (lf 5972893717)) (node (lf 3825639449) (lf 7822284270745919422504) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 747682759824424974) (lf 5973286937) (lf 5973286937)) (node (lf 9335178535360133824700) (lf 9076626824669780443150) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229502117) (lf 954846689523990552) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 116559775957036) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 1130537660848177232) (lf 843843) (lf 843843)) (node (lf 3424567) (lf 8707908128071660404772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 1153055657374416952) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 116553870278684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 918839882334961728) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 134151425392676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 711647907975233552) (lf 9003083094431732973676) (lf 46732801155093)) (node (lf 134702591025301) (lf 86866653675550) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 138552827412566) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134705544077493) (lf 134155988795496) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302559) (lf 1134986279256981520) (lf 1302559) (lf 1302559)) (node (lf 833265998702641304) (lf 963862686750916648) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827027) (lf 1107975676541976612) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 6789140490831622602772) (lf 3383707) (lf 3383707))) (node (node (lf 127004935774343) (lf 117657945423896) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922744) (lf 864786793483468846) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 1130537662861443182) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 8781695105466144456742) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1107994367903711280) (lf 1204363)) (node (lf 128104447402149) (lf 783718697226534940) (lf 128104447402149) (lf 128104447402149)) (node (lf 954875284410613892) (lf 100067638165556) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274567) (lf 91268994875406) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863536651) (lf 107213926793244) (lf 1107994367903858758) (lf 43433863536651)) (node (lf 62125695688721) (lf 123152819290140) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929465358) (lf 13690830920) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877742) (lf 15838576688) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87421443301523) (lf 7084306408210998558736) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957911) (lf 6420241649148895789096) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 13154607172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815065) (lf 828739303156154380) (lf 7986815065) (lf 7986815065))) (node (node (lf 4362313753) (lf 86871619387416) (lf 4362313753) (lf 4362313753)) (node (lf 1400987) (lf 9297969755648862617644) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 134148203610139) (lf 8389369885) (lf 8389369885)) (node (lf 3227941) (lf 8560027923010472411158) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1099005860212703280) (lf 1105927)) (node (lf 8633859947400709554314) (lf 864786790262095900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 9298113875234985246772) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 107762072190996) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 94568939651116) (lf 8781713142954398154832) (lf 783713206178758790)) (node (lf 3691421747) (lf 7084324430306089467934) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 13690847308) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 129755526299716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6715326495144419672198) (lf 9297969740255699828752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 7084360464600666636328) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 16510050422) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 1153052355886694412) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 8264952076524132401176) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 11543314476) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 1130533261996294212) (lf 14967038111) (lf 14967038111)) (node (lf 3506479) (lf 1071946878650023972) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11476770955) (lf 3342701) (lf 1098979471933505592) (lf 11476770955)) (node (lf 1062952877763674276) (lf 100063074762780) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 954863184077553718) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 130851950936086) (lf 16040960235) (lf 16040960235))) (node (node (lf 13959831694) (lf 917571) (lf 1108016358136594520) (lf 13959831694)) (node (lf 93091568025196665124454420) (lf 810734801861902366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309199059) (lf 16912449614) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415253) (lf 130855843250256) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268885140) (lf 1134986279256653840) (lf 10268885140) (lf 10268885140)) (node (lf 106115288719541) (lf 1008898681950765096) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1071934784895041550) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 1071934784022446094) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412526037914533249156) (lf 10201137176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 1008900882047959084) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 138004279394392) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 91265371078694) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112709673787531) (lf 3473785) (lf 9076734940747651481668) (lf 112709673787531)) (node (lf 131403384938639) (lf 954875276826345500) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 1008911876090347584) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 101166210285606) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283283) (lf 864770297587531792) (lf 1153056760912593012) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 918821192918990878) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 16912449648) (lf 134705007206597) (lf 134705007206597)) (node (lf 1103514964915290292) (lf 134156257230956) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 855771350710796430) (lf 756688302966538264) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516139) (lf 9298167911833444024360) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1044926383417786406) (lf 1728715) (lf 1728715)) (node (lf 3211535) (lf 1098959680723877908) (lf 3211535) (lf 3211535))) (node (node (lf 8486322024707362447522) (lf 1134990677303492632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 112161863598126) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 140753461272686) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 101160975794224) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3408201) (lf 1107986671322202160) (lf 90117)) (node (lf 26940786663461) (lf 810734797835190300) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 9395634188) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3375485) (lf 8707908145663846449220) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 13690830876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 116561118134336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 127554489745446) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 810731505810817156) (lf 9663905808) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 954849989938020382) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 10403086356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 65428660084791) (lf 17181868148) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 2080612377) (lf 918817891967795224) (lf 2080612377) (lf 2080612377)) (node (lf 1548467) (lf 6641611587432091074604) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 101163324604464) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 1062930883168370708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 1071971067906097200) (lf 4630618117)) (node (lf 1044936279962468516) (lf 954855485616750620) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 47834058006599) (lf 918833285130944564) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 114358739402766) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 1008895937332641822) (lf 8781713137456840015942) (lf 96216999387275)) (node (lf 62126769446957) (lf 16912449564) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 1135023662652096584) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 107764488110136) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171548823) (lf 774698305979777040) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 8264916056523206393896) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 16846028880) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852466233) (lf 9076689873965052117004) (lf 7852466233) (lf 7852466233))) (node (node (lf 4362280977) (lf 756688307798474776) (lf 4362280977) (lf 4362280977)) (node (lf 4362575925) (lf 9297978762848117375020) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 138001058037816) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 1044917583902081046) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 140753326932016) (lf 4764917767)) (node (lf 59926672416805) (lf 11677319196) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 123157382692916) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 130851816718356) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5435957263) (lf 1008911880586788928) (lf 1153052360450097232) (lf 5435957263)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 62127843385361) (lf 9298167931624653324364) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 114362497499206) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551422750854) (lf 100065222246416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 9297969753449839362088) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 738675560435449868) (lf 5973401625) (lf 5973401625)) (node (lf 114852565098911132447113276) (lf 78071231545358) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 100065759117336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 963864884029276204) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 108862053744710) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326257) (lf 8781478931584518651940) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7453250302387237781643) (lf 3408241) (lf 9003056044246666379320) (lf 7453250302387237781643)) (node (lf 1433647) (lf 105558351282204) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 123157516910646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 107763145932836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 6641512492847125954576) (lf 8781713156148537688168) (lf 12013723795)) (node (lf 134702322573477) (lf 100066161770526) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 1135023662652325972) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 15838576728) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 79172354031632) (lf 237595) (lf 237595)) (node (lf 101717107875993) (lf 9298077839840896450600) (lf 101717107875993) (lf 101717107875993)) (node (lf 614427) (lf 1098963531162615828) (lf 614427) (lf 614427)) (node (lf 3187075) (lf 9003056021156922195982) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 83570400542744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11806208975238779568176) (lf 138550008840236) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1130534363923857512) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 891803991590617126) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1044942872669356080) (lf 1138821)) (node (lf 57727649128487) (lf 954849988058529820) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 1008901981559586862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 114358605185036) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401546) (lf 3473789) (lf 8560226107782356140102) (lf 918828891648401546)) (node (lf 26941189365777) (lf 963886874261880860) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898083468) (lf 9298167925027583557696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 17181229094) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087250813060) (lf 7084261372214724771856) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424633159703) (lf 117658348077086) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 16845668388) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 675616915825278988) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 2080579601) (lf 6198817661073102192664) (lf 2080579601) (lf 2080579601)) (node (lf 1564851) (lf 783720900679024684) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 127553751547952) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 9003074038853966594068) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 127550328864816) (lf 10000375941)) (node (lf 3154485291) (lf 810742494416699420) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 12080185396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 134149948997646) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 783720904101576748) (lf 1071971067906162768) (lf 96217938911371)) (node (lf 62125695639569) (lf 7084306415907579953182) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535523123217) (lf 123152819290184) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856716849) (lf 127555697705016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488019) (lf 94567664025616) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 6715398561528040243240) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 16846225512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693418338057388088) (lf 1098955282677694476) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10625612833327407104016) (lf 9297933715856727310360) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 4094074925) (lf 7822284272944942678060) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 140754334187576) (lf 6510338127) (lf 6510338127)) (node (lf 3391789) (lf 6789149506826970382372) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 140753863868464) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 954862082686615580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333810761) (lf 864791191529979958) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542568) (lf 101165136543766) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44533509398541) (lf 1597512) (lf 1099005860212703320) (lf 44533509398541)) (node (lf 31339638464533) (lf 783713204097630238) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034097868) (lf 116555749425230) (lf 15034097868) (lf 15034097868)) (node (lf 16577880243) (lf 130855172161606) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972893719) (lf 8265006115321614434320) (lf 5972893719) (lf 5972893719)) (node (lf 4362543157) (lf 100066832859176) (lf 4362543157) (lf 4362543157)) (node (lf 5973385241) (lf 1062934733606715404) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131228) (lf 8560117990604973473806) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125905692598437) (lf 8265006119719660945432) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668560) (lf 140750776918086) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522869) (lf 1062939679261392932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 42334217707533) (lf 3506545) (lf 9076870042139403075640) (lf 42334217707533)) (node (lf 61026184060943) (lf 105560632983580) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114897932) (lf 954868679756546112) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930564993069) (lf 127554355527716) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1220629) (lf 8264825971336519286800) (lf 9076897090125446414440) (lf 1220629)) (node (lf 134702859493557) (lf 8265006123018195828766) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632900) (lf 123159664394326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 2097240) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269899) (lf 116557896908816) (lf 1269899) (lf 1269899)) (node (lf 106115288604825) (lf 954855487496159272) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810635) (lf 90170355744804) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 9003083042754686468110) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 954846691403137048) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 100067235512366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 140753058619496) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 1062940778773020710) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 108857557303344) (lf 1138823)) (node (lf 57728185999397) (lf 1134993975837704220) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 138550143057966) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 134149814779916) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 9664225296) (lf 1044943972181147718) (lf 25840603766799)) (node (lf 62125695688745) (lf 1008923970718318620) (lf 62125695688745) (lf 62125695688745)) (node (lf 61028197523471) (lf 138551351017536) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 13959299120) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 30238650327059) (lf 86871082516496) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104703966975552176150) (lf 1134993975838375966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 2056240) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913385) (lf 1044912086343614476) (lf 7986913385) (lf 7986913385))) (node (node (lf 6509813777) (lf 711652309242986520) (lf 6509813777) (lf 6509813777)) (node (lf 1466539) (lf 7822230229749414133804) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 130852286480432) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 6125057705276382412822) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 17180590128) (lf 13221666949)) (node (lf 11745452171) (lf 1008900880973791260) (lf 11745452171) (lf 11745452171)) (node (lf 117661100425350) (lf 1008905279020580916) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911015) (lf 90169885884436) (lf 16040911015) (lf 16040911015))) (node (node (lf 783705509597364358) (lf 918841537910636588) (lf 9003056057440805912656) (lf 783705509597364358)) (node (lf 91882494649641645491191824) (lf 92369580261406) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750395977) (lf 16912449608) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 114362363281476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118208171532423) (lf 810727102596153360) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 8264925063722461151272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 16846274670) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072827) (lf 9003056020057410568204) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 6715425574329711493144) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 105564659515436) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 138001863344196) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 90165859450916) (lf 3359023) (lf 3359023)))) (node (node (node (lf 891803995751956615) (lf 3195245) (lf 1044936275599753272) (lf 891803995751956615)) (node (lf 130303739125901) (lf 12080021532) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 112162400469046) (lf 15772262603) (lf 15772262603)) (node (lf 15638233256) (lf 10067050518) (lf 15638233256) (lf 15638233256))) (node (node (lf 9731948684) (lf 14227767363) (lf 1099008059235991640) (lf 9731948684)) (node (lf 93089501971846011145191444) (lf 7822230222052832739358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 15033172046) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 13959364688) (lf 8389566579) (lf 8389566579))) (node (node (lf 5973155865) (lf 79170072281104) (lf 5973155865) (lf 5973155865)) (node (lf 4362543145) (lf 8265006128515753967656) (lf 4362543145) (lf 4362543145)) (node (lf 103971162662587912732344344) (lf 85221681004558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224555201) (lf 7305793436785970806798) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6641602578041397330052) (lf 963853888912949272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 963864885774172204) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 1130538760359821392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 8781695104366632828964) (lf 3506487) (lf 3506487)))) (node (node (node (lf 81000834017453136398098442) (lf 3408249) (lf 891820484265033796) (lf 81000834017453136398098442)) (node (lf 91277957943850287122169870) (lf 7516782620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 7896125303430559924288) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930162339885) (lf 135250937036836) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46732801187861) (lf 756683904920027152) (lf 1153052362329145452) (lf 46732801187861)) (node (lf 134702322458773) (lf 86868935376926) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 1135030259722092640) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980628) (lf 135255500439656) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080563215) (lf 9664593936) (lf 2080563215) (lf 2080563215)) (node (lf 864792845495894168) (lf 9298122875837170237480) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827019) (lf 91269867372582) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 8781397857995132813332) (lf 3195149) (lf 3195149))) (node (node (lf 100617059360903) (lf 1008889886931681304) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 105564793733166) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 1108016360619688046) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 9076870032243798425638) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597587) (lf 3539279) (lf 140750776483888) (lf 1597587)) (node (lf 128105521160359) (lf 810740295393411100) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026932878448541828) (lf 7527136372163099492404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 9529851918) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 123156241842204) (lf 140750776631366) (lf 43433863667727)) (node (lf 35737416605737) (lf 1135030259721961500) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644899552838074382) (lf 7516831816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131407344877742) (lf 15972810800) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834835) (lf 92368640737296) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669491) (lf 7084324435803647606824) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 16845930564) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815033) (lf 8560117989505461846028) (lf 7986815033) (lf 7986815033))) (node (node (lf 6509797401) (lf 6641584554839210524696) (lf 6509797401) (lf 6509797401)) (node (lf 2056363) (lf 98967589650476) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 135250333057072) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 747680007421476886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1108013059601662000) (lf 1543626759)) (node (lf 1417261) (lf 95662746484764) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 116560312827956) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 114359142055956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 107213927350316) (lf 9003074071839315427408) (lf 1187857)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 954875278705459276) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 130855037943876) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7895918115861830975622) (lf 98965710602256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 810740296735686696) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 16846340214) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347548) (lf 738668410120208398) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351717) (lf 810731503327019032) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 918828887218683948) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1071964473856475204) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 140748494602276) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13624254603) (lf 3162479) (lf 1107986671322464312) (lf 13624254603)) (node (lf 1062944631225090188) (lf 1135007169977434140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 116560447045686) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 134150485868566) (lf 15906726091) (lf 15906726091))) (node (node (lf 13959831692) (lf 16912449603) (lf 140753461166168) (lf 13959831692)) (node (lf 93091568025198314593222676) (lf 9297969747952281223198) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 963886876006727764) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 134154378182736) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165338640532) (lf 9664266256) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107974313) (lf 92366493515816) (lf 101717107974313) (lf 101717107974313)) (node (lf 778315) (lf 1130534357884059662) (lf 778315) (lf 778315)) (node (lf 141304157438144) (lf 1098956382189322254) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412526040113556504708) (lf 918817892102406168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 9298167914032467279916) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 138004682096728) (lf 1876163) (lf 1876163)) (node (lf 3440955) (lf 1044926379994775590) (lf 3440955) (lf 3440955)))) (node (node (node (lf 112711552835723) (lf 3506553) (lf 1044942872669519940) (lf 112711552835723)) (node (lf 855780147877691534) (lf 963882476215304220) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323533) (lf 105560633098304) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 107763280150566) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190661) (lf 79169669267472) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 9298077834343338311710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 10403020812) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041811574325428) (lf 135255768875116) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 999886538786652302) (lf 774702701744455704) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 417835) (lf 123156577386536) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 1107966880112836628) (lf 3244303) (lf 3244303))) (node (node (lf 8486285992611741450374) (lf 10201464856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 963865983540903982) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 78074720927756) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 1044936275599491120) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3424585) (lf 140749836845104) (lf 155659)) (node (lf 31338833174565) (lf 864777994168942620) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 101164465455116) (lf 15638241477) (lf 15638241477))) (node (node (lf 774698310208405636) (lf 3391869) (lf 8781695121958818873412) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 116553870327836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 963875880890449984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598572) (lf 129753513033766) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954846693886673028) (lf 6198817656675055681552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772796951) (lf 9298113863140357341214) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098995421161226388) (lf 10403102742) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805995245751) (lf 17181884534) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 2080612369) (lf 1008889885857382424) (lf 2080612369) (lf 2080612369)) (node (lf 1548459) (lf 6715398563727063498796) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 107762541953072) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 1071938082557329428) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 1098992666072973360) (lf 2483200005)) (node (lf 127555698237606) (lf 1008898681950502940) (lf 127555698237606) (lf 127555698237606)) (node (lf 56630151028807) (lf 954862082686779444) (lf 56630151028807) (lf 56630151028807)) (node (lf 6912794663) (lf 9530179598) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 10603749406) (lf 9003083073541012045894) (lf 87420906365063)) (node (lf 62125695672337) (lf 6346436652957855711262) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523155985) (lf 14227767368) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946225) (lf 108863999754296) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615582834823) (lf 8264916043329066860560) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 774711502401011752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 1269848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7047159865) (lf 1153035863212032012) (lf 7047159865) (lf 7047159865))) (node (node (lf 6509764625) (lf 92369177608216) (lf 6509764625) (lf 6509764625)) (node (lf 4362575917) (lf 100067101294636) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1130531062167699512) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 1107967979624792086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 1099009158747635760) (lf 4765048839)) (node (lf 59926672416781) (lf 98960878764060) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852101) (lf 1135006070466281524) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047028777) (lf 134150351650836) (lf 7047028777) (lf 7047028777))) (node (node (lf 44533509398543) (lf 12885426211) (lf 1153055658985029712) (lf 44533509398543)) (node (lf 16308920467) (lf 7084333437505344225310) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192721) (lf 123158993305676) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 13288276038) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 864770298124697616) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 98967321215016) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 747682759690207244) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719085) (lf 1071934784022118414) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 864774696171208728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 1008900880974069804) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 1044943975603830854) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391797) (lf 9002839860469435924516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155085) (lf 3441009) (lf 9076843020541638803512) (lf 1155085)) (node (lf 26941189349415) (lf 954868679756480540) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 1135007169977909302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 108862657576996) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 7084234350616960499728) (lf 1153051262549065832) (lf 14161207443)) (node (lf 134702322573461) (lf 7527136360068471586846) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 14227996756) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 15972810840) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253979) (lf 1134986279256702992) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 112161460944936) (lf 106115288703145) (lf 106115288703145)) (node (lf 104576584825608356753915930) (lf 1130537656821645332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 9076842997451894620174) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 10201186328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744825) (lf 7822230230848925761582) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 1130537662458789992) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 8560181054193896308774) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1071964470836232240) (lf 1204357)) (node (lf 57728185999399) (lf 963857187447488540) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 9298167915131978907694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9395961868) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3506557) (lf 8781587036667273412678) (lf 918828891447050372)) (node (lf 62125695688749) (lf 116555749425180) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028331806791) (lf 123158187999296) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413527748780) (lf 12348489776) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1237015) (lf 711647911196475408) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1008893185466564638) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 11141341222) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928128694) (lf 738667310608580620) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 4362330137) (lf 6346391613663047041048) (lf 4362330137) (lf 4362330137)) (node (lf 1564843) (lf 95669054717996) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 138004279394352) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 9003083046053221351444) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 129749620555824) (lf 11074117765)) (node (lf 11745468587) (lf 918828887084204060) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 918833287546896436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 135249460641806) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 878297596391964716) (lf 1107999865461997648) (lf 96217938911367)) (node (lf 62126769446929) (lf 756691604051656734) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192783) (lf 15033172040) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 129754720993336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 6715398548333900709904) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 7084333443002902364200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 15838961772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1693417238545760312) (lf 1107962482066653196) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10625756967207314849808) (lf 94568200896536) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 4094074909) (lf 7896071249239915102252) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 891820488761327684) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 140753998102576) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 1008905279020367900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135754527527676485877828) (lf 105565330604086) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542568) (lf 107762206408726) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5436219409) (lf 13690830915) (lf 1108013059601662040) (lf 5436219409)) (node (lf 64325255864357) (lf 9297942726354516951070) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027423888) (lf 14227767374) (lf 14027423888) (lf 14027423888)) (node (lf 16309182643) (lf 134153707094086) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846103) (lf 864770300809052176) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339638497305) (lf 7527136365566029725736) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 1071941932861472780) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 8781478919489890746382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517145063557) (lf 864774698855563288) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 954857686519414828) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652176) (lf 138002668650576) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359031) (lf 1071946878650351652) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42334217805837) (lf 3539313) (lf 1153052358839484472) (lf 42334217805837)) (node (lf 61026049777679) (lf 1135012667535654940) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 963875879145504832) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 129753378816036) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004497941) (lf 684626315713904656) (lf 1153055660595642472) (lf 29139004497941)) (node (lf 101716973625493) (lf 864777997390446622) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 1135024762163953750) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 129757942218856) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1946329101) (lf 117657408552976) (lf 1946329101) (lf 1946329101)) (node (lf 864792845495992488) (lf 9298113868637915480104) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056413) (lf 1044925283906158628) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 1153052356020912142) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196615) (lf 116558433779736) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 7896071250339426730030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1130534364192292972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 1071947978161979430) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 1044943972181000240) (lf 1204359)) (node (lf 57728186064937) (lf 10603446300) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377182341) (lf 7084369478396991160372) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 135249326424076) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 1008895936929988632) (lf 1062958370959065158) (lf 43432789811215)) (node (lf 35737416622097) (lf 117655261069340) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465414) (lf 112155421147208) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110620845065368920025317422) (lf 720944) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447049751) (lf 6346436645261274316816) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 10604118046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 12349300792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913369) (lf 1098955282677366796) (lf 7986913369) (lf 7986913369))) (node (node (lf 6510092319) (lf 8264852997332330070040) (lf 6510092319) (lf 6510092319)) (node (lf 1466523) (lf 8264952087519248678956) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 130850138996784) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 738672805482364950) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 1062977062656868400) (lf 13221798021)) (node (lf 15772016811) (lf 94565516541980) (lf 15772016811) (lf 15772016811)) (node (lf 126457193447558) (lf 12080234548) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781959) (lf 91269397528596) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908618) (lf 94568939372588) (lf 9076843033735778336848) (lf 783713206245908618)) (node (lf 91882494649641645491159056) (lf 6420241643651337650206) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843418185) (lf 963882476215320652) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 13154058308) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782210711) (lf 7527082309176361648144) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 783718701655769128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 16375832692) (lf 5973401685) (lf 5973401685)) (node (lf 2056435) (lf 9076842996352382992396) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 7084360455804573614104) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 918828887084433452) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 1044942876092203076) (lf 15101321431) (lf 15101321431)) (node (lf 3408175) (lf 1044925280483147812) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006739467) (lf 3244397) (lf 1062950674377670712) (lf 1006739467)) (node (lf 130303739076749) (lf 100060390408220) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1008906378532208694) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 127553416003606) (lf 1925227) (lf 1925227))) (node (node (lf 114358941237388) (lf 14362001475) (lf 140753326932056) (lf 114358941237388)) (node (lf 93091568025198314593337380) (lf 7896017198347805163550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 138546787516494) (lf 5839167571) (lf 5839167571)) (node (lf 7852679253) (lf 127557308317776) (lf 7852679253) (lf 7852679253))) (node (node (lf 101715094462613) (lf 954842291477479440) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 864783494948585512) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 882790748645785614) (lf 778333) (lf 778333)) (node (lf 17249042656) (lf 1044913185855569934) (lf 17249042656) (lf 17249042656))) (node (node (lf 8412526040113757855906) (lf 1008889885857742872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 9298122878036193493036) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 140751448268880) (lf 1892581) (lf 1892581)) (node (lf 3522871) (lf 1153056755543883812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 81000834017453136398098436) (lf 3424633) (lf 8707755023276515573828) (lf 81000834017453136398098436)) (node (lf 96218744414351) (lf 589852) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 8265060184905422045248) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 17181212708) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190675) (lf 783705503086903312) (lf 9076897093423981297774) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 10603790366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 15033303136) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980596) (lf 17181769832) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 86441664369572064459407374) (lf 138548129792016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845361676440) (lf 117659019165736) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056415) (lf 91267719888934) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 9076545763175022510100) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 9298167903037351002136) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 95662746697774) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1108016358472204398) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 1153052357631524902) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 114355115524144) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 864783491727163420) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276495052932) (lf 7822284277342989189172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 101164599672846) (lf 7449927751) (lf 7449927751))) (node (node (lf 81604190059559036492267526) (lf 548892) (lf 8707908146763358076998) (lf 81604190059559036492267526)) (node (lf 26941055115281) (lf 15033171996) (lf 26941055115281) (lf 26941055115281)) (node (lf 1712209) (lf 639048) (lf 1712209) (lf 1712209)) (node (lf 16040935598) (lf 16375513136) (lf 16040935598) (lf 16040935598))) (node (node (lf 118207768879251) (lf 6641602564839673528336) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 7527046293573482151976) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 13288824902) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986683961) (lf 8707691942095406694412) (lf 7986683961) (lf 7986683961))) (node (node (lf 4362313745) (lf 7084306412609045069848) (lf 4362313745) (lf 4362313745)) (node (lf 2056347) (lf 7084369473998944649260) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 138005219033136) (lf 15101305037) (lf 15101305037)) (node (lf 3326245) (lf 82469278056470) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 140753058463792) (lf 2617368583)) (node (lf 26941055131685) (lf 963865983540641820) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 8265105214304626065460) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 9932832788) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 107214061289518) (lf 1153051260938453072) (lf 1140973581)) (node (lf 12148170899) (lf 8264916051025648255006) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 116561923440716) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 134153572876356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7896026205551489900690) (lf 819734301850910736) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813353) (lf 7822230227550390878248) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348761) (lf 2097307) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347516) (lf 747675609374965774) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078370853) (lf 98966247473176) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 7896125292435443646508) (lf 12685058221) (lf 12685058221)) (node (lf 6510288977) (lf 1130537660042870852) (lf 6510288977) (lf 6510288977)) (node (lf 3178801) (lf 7231952429390097743908) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11476787339) (lf 3309935) (lf 140749837107256) (lf 11476787339)) (node (lf 1062952877763674252) (lf 12214255644) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 91270471270436) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 684626310076760080) (lf 1108019656671527000) (lf 10134659219)) (node (lf 101716973740197) (lf 98966650126366) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 117661971955796) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 135253889826896) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165338640532) (lf 918813496337596432) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107974297) (lf 1134999473396187176) (lf 101717107974297) (lf 101717107974297)) (node (lf 778267) (lf 137998642118676) (lf 778267) (lf 778267)) (node (lf 17248813248) (lf 1107963581578280974) (lf 17248813248) (lf 17248813248))) (node (node (lf 1368103) (lf 918817894384107544) (lf 1368103) (lf 1368103)) (node (lf 864796144030826654) (lf 123156845821996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876131) (lf 138005084799064) (lf 1876131) (lf 1876131)) (node (lf 3473723) (lf 1071947978161651750) (lf 3473723) (lf 3473723)))) (node (node (node (lf 95117487743109) (lf 3539321) (lf 1062957271447437380) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 1008918473160097820) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629957) (lf 12885540928) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 108862791794726) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108257235077) (lf 79170071920656) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 112160789856286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 16845471756) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 17181802604) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459926) (lf 810731499300290584) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1007667) (lf 1134999473396514856) (lf 1007667) (lf 1007667)) (node (lf 1728667) (lf 1071947981182058534) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 882786896731209748) (lf 3457297) (lf 3457297))) (node (node (lf 8486322021408760414342) (lf 138548666662936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 95665028448302) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 82472767504396) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 1062950674377408560) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 891820483057057840) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 918821190502694940) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 963865985285799982) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 107761535320076) (lf 15638241445) (lf 15638241445))) (node (node (lf 918813498284261508) (lf 3416479) (lf 1153052359644790852) (lf 918813498284261508)) (node (lf 26941189365801) (lf 7516831772) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898132620) (lf 117660629778496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 130853024677926) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087250813074) (lf 6420178585559972954128) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772698647) (lf 116558836432926) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 16845553686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805189939383) (lf 666609716570521612) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 4362330141) (lf 83570400133144) (lf 4362330141) (lf 4362330141)) (node (lf 1548443) (lf 7084333445201925619756) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 138001997414448) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 1098959680724205588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 1107999865461932080) (lf 4630683653)) (node (lf 127555698237604) (lf 92366493253660) (lf 127555698237604) (lf 127555698237604)) (node (lf 43435608825863) (lf 98963563282484) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040927463) (lf 127552879132686) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 1008898686447255592) (lf 9076870049835984470086) (lf 96216999387271)) (node (lf 35737416572945) (lf 6420223629252828135454) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 117655261069384) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 114361557975096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879239) (lf 774698308261478416) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 9297933724652820332584) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 2056280) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1693418338862825528) (lf 1044912086343942156) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 6510092313) (lf 8264916047727113371672) (lf 6510092313) (lf 6510092313)) (node (lf 4362575901) (lf 7527136367765052981292) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 8781695096670051434518) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 1108016358136594480) (lf 10134610055)) (node (lf 59926403915789) (lf 918833285130780700) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 12080513076) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 90170020102166) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473613) (lf 12885450816) (lf 1062977062656868440) (lf 3288473613)) (node (lf 8929043885775664726162) (lf 7895990176750040891422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901283135817486237712) (lf 13691125836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443662515) (lf 127556637229126) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910037) (lf 864770298527350800) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 819747495990444072) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 85221546786828) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719037) (lf 140747018207246) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517413531813) (lf 864774696573861912) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 94565516820524) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 1071965571220619334) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424565) (lf 1153029267752779812) (lf 3424565) (lf 3424565)))) (node (node (node (lf 24740957921293) (lf 3457393) (lf 1153049060304551992) (lf 24740957921293)) (node (lf 26941189316623) (lf 963875879145439260) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 12214730806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722712141) (lf 114360215797796) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161436819) (lf 684626313029550096) (lf 9076870068527682142312) (lf 14161436819)) (node (lf 103916265447589) (lf 864777995108745246) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 138552693194836) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 16375513176) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 9664315408) (lf 1302683) (lf 1302683)) (node (lf 106115288703129) (lf 92366493564968) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 85222218203158) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 1153049057485979662) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120682653817520134) (lf 7896161310237346398232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197728441) (lf 98967723868206) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 1108013062084804712) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 8560226090190170095654) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1098986069003108400) (lf 1335429)) (node (lf 31339370061861) (lf 1008893184392282140) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 123156980039726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 127552744914956) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401540) (lf 3539325) (lf 9002947965552190685254) (lf 918828891648401540)) (node (lf 35737416622121) (lf 1135023662652096540) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523106831) (lf 1135012667536048192) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 13153894448) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 7895918111459421437968) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855654) (lf 9298167906335885885470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 16845684774) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 9076545758776975998988) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6509813785) (lf 6641539518842936737816) (lf 6509813785) (lf 6509813785)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 129752774836272) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 9076870022348193775636) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 130849266401328) (lf 13221601413)) (node (lf 11611234443) (lf 94563234840604) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044231) (lf 9298077846437966217268) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 17181032462) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 878307491996762156) (lf 8707908152260916215888) (lf 6420178585566483398790)) (node (lf 91880723694654925561987088) (lf 8264898036627138740254) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750412305) (lf 138546787516488) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 130854232637496) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782145171) (lf 7084333429808762830864) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 783718699374067752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 16846258284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 140746884317196) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 783709905562746904) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 8265006130714777223212) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 1130512371275055172) (lf 6376054863) (lf 6376054863)) (node (lf 3506477) (lf 8781397866791225835556) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 8560181064089500958776) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 98963563118620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1008906378532159542) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 108861718052886) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10035389090457605750796) (lf 117653516173379) (lf 140753058463832) (lf 10035389090457605750796)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734800) (lf 117655261069390) (lf 123159329734800) (lf 123159329734800)) (node (lf 9224480056519836713138) (lf 135253218738246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410069) (lf 105562780467216) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 864783492666884136) (lf 3825639465) (lf 3825639465)) (node (lf 6510288921) (lf 1130534357749841932) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513899808129212) (lf 9002839848374808018958) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499013) (lf 105563317338136) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 9298113870836938735660) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 1130531063778312272) (lf 876645) (lf 876645)) (node (lf 3408183) (lf 1098968476817227812) (lf 3408183) (lf 3408183)))) (node (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 9076897063737167347768) (lf 81000833945388945089052676)) (node (lf 91276186993368266130636814) (lf 12885426204) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323595) (lf 12885491776) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 130852890460196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 83572547584016) (lf 1153056760107286632) (lf 46731190542357)) (node (lf 134702591025317) (lf 105563719991326) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 14362214486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 130857453863016) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663780156267462668) (lf 123154966773776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495992472) (lf 116559507521576) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 9076897040647423164430) (lf 3547567) (lf 3547567))) (node (node (lf 127005338443943) (lf 963853890657894424) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922748) (lf 8265006131814288850990) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1130537662727225452) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 1098969576328855590) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1071965570347876400) (lf 1597575)) (node (lf 101716168335525) (lf 774711497837576220) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276964839618) (lf 8264961099116549947444) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449944167) (lf 90169483231246) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863553039) (lf 10201096216) (lf 1071965570348023878) (lf 43433863553039)) (node (lf 62126769446959) (lf 14362001436) (lf 62126769446959) (lf 62126769446959)) (node (lf 100948774286038799349235726) (lf 112157702848584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040935654) (lf 15570108464) (lf 16040935654) (lf 16040935654))) (node (node (lf 84023517438318590189256710) (lf 6420223621556246741008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957927) (lf 138549069316126) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 16845832248) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913337) (lf 1107962482066325516) (lf 7986913337) (lf 7986913337))) (node (node (lf 1946361873) (lf 711652311524687896) (lf 1946361873) (lf 1946361873)) (node (lf 2056371) (lf 810742498443296812) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 138004682096688) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 738672808166719510) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882795696851353733) (lf 3391835) (lf 1071984262045827120) (lf 882795696851353733)) (node (lf 15771984011) (lf 11543085084) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575395639430) (lf 8265096207105371308084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 101165002326036) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908614) (lf 107213927071788) (lf 1153049061915164752) (lf 783713206245908614)) (node (lf 1466419) (lf 6641602572536254922782) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 112157702864972) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510992432) (lf 127556503011396) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782145159) (lf 7822230214356251344912) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 95668786282536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 16846323828) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 9003074034455920082956) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 810731500642664472) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 94565516771372) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1130531062973005892) (lf 15101321375) (lf 15101321375)) (node (lf 3457327) (lf 1062939679261065252) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597722763) (lf 3309933) (lf 1071957873766629432) (lf 9597722763)) (node (lf 846771849111306380) (lf 100060793061404) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 12214452278) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 129752439291926) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941237388) (lf 15033172035) (lf 1099009158747635800) (lf 114358941237388)) (node (lf 93091568025198314593337364) (lf 8264952079822667284510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 917582) (lf 14430150867) (lf 14430150867)) (node (lf 7852679221) (lf 129756331606096) (lf 7852679221) (lf 7852679221))) (node (node (lf 101165338640532) (lf 79172353982480) (lf 101165338640532) (lf 101165338640532)) (node (lf 3825541145) (lf 105564391079976) (lf 3825541145) (lf 3825541145)) (node (lf 761939) (lf 1071941932995690510) (lf 761939) (lf 761939)) (node (lf 17249042624) (lf 1062927584633487374) (lf 17249042624) (lf 17249042624))) (node (node (lf 8412490009117514285188) (lf 83570400493592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 117659287601196) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 127553751547992) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 828753594659766310) (lf 3359035) (lf 3359035)))) (node (node (node (lf 95117487743115) (lf 3449251) (lf 9076689904751377694788) (lf 95117487743115)) (node (lf 131403384971407) (lf 112155421147164) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 112163071557696) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 11140464678) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235091) (lf 810727101253779472) (lf 1153056760509939822) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 8265060166213724373022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 138553498501216) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513849524) (lf 130857722298476) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 105014031999119) (lf 711652306021744664) (lf 105014031999119) (lf 105014031999119)) (node (lf 516147) (lf 1008898683024703528) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 137999850078246) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 1044916484390125588) (lf 3162383) (lf 3162383))) (node (node (lf 6715398561535624495238) (lf 123155503644696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 11677532206) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1130538762373087342) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 1153056755678101542) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1089541) (lf 3211601) (lf 1044949469739221040) (lf 1089541)) (node (lf 101166412513444) (lf 92363808899100) (lf 101166412513444) (lf 101166412513444)) (node (lf 8412670172895966150788) (lf 9298023803242437673012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 107761669537806) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723237347941498886) (lf 878296495940796446) (lf 8781695123058330501190) (lf 81605370723237347941498886)) (node (lf 62125695672361) (lf 138546787516444) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523156041) (lf 1008922871206674504) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040902830) (lf 16509747248) (lf 16040902830) (lf 16040902830))) (node (node (lf 87421443301511) (lf 6715389541134645952528) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091735) (lf 774711500119310376) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164759) (lf 16845946950) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597337) (lf 9002839847275296391180) (lf 7852597337) (lf 7852597337))) (node (node (lf 6509797393) (lf 7822176175558769311768) (lf 6509797393) (lf 6509797393)) (node (lf 9224227824150015983770) (lf 8264961094718503436332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 1130511270958104632) (lf 16980386013) (lf 16980386013)) (node (lf 3162407) (lf 140747555078166) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 1071986461069115440) (lf 4764852231)) (node (lf 26941055131661) (lf 95665028186140) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852103) (lf 117659824472116) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161865) (lf 127553281785876) (lf 7584161865) (lf 7584161865))) (node (node (lf 26939175854093) (lf 11677491246) (lf 9003083079038570184784) (lf 26939175854093)) (node (lf 16308936883) (lf 774706004842872862) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 117661435084876) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 135253084520516) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 7527091316375616405520) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 8264952085320225423400) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 2097403) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675216444) (lf 1153012773601722382) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274414894044227608610) (lf 7084369463003828371480) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091061) (lf 8265060173910305767468) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 1130538759554515012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 8560118002699601379364) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13624270987) (lf 3342703) (lf 8707908139066776682552) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 105557948629020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 117659958689846) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 11006246948) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 5829855753602429288464) (lf 140753863868504) (lf 12013707411)) (node (lf 101716973740181) (lf 8264961087021922041886) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 9298167936022699835476) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 17181573200) (lf 7852564533) (lf 7852564533))) (node (node (lf 12349284502) (lf 9298077826646756917264) (lf 12349284502) (lf 12349284502)) (node (lf 106115288719529) (lf 11274879016) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007699) (lf 1130531059751780372) (lf 1007699) (lf 1007699)) (node (lf 141304157438144) (lf 140747018534926) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 30239724216359) (lf 112160387203096) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 1135001672419770412) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 138005219033176) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 140748628820006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112709673787525) (lf 3187075) (lf 1071964470836396100) (lf 112709673787525)) (node (lf 1071952929991475342) (lf 112157702848540) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 954868681635692608) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 114360350015526) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136316053) (lf 954842291477118992) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 963857187447881758) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 10403037198) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896951) (lf 135255903092846) (lf 7986896951) (lf 7986896951))) (node (node (lf 999903581552459918) (lf 864774695634042904) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 94905178124558540946620442) (lf 11275206696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 1130537658029604902) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 9002947938064399990804) (lf 3162391) (lf 3162391))) (node (node (lf 8486322024707295297670) (lf 756691601501437980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 11677581358) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 1071957873766367280) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p32187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3638685e10e21407e81090230d42407a916c6810ea948ae9158197034a2a72915d22913ed47c61bf91f1110548a60cf8988a27b059c89e8582a44f06d4912c63703fd47468e88197130e06144cb522387a6464a8e7d1cf030a266290fc19d1311472e1c682588b9b472c90f45cb8b9a159c2e547d190ee1f42910c7011385487e90f8985030a265290fc18b032e283a90ec70b0e120cac293521b864e149a3a7c74f035206940cf897ea43316dc2e25217a42e068c0c8819d12ed485e90b897f030a264290bc18b032e281290ac057010d484e0b58086a04b015c0585003a04a407a7fccff9200548460db822f0039483e3138696a1bb0f4c1f4506f8c4a10ae1fb842aa0b741bc390871f20b541be837872521b948363188696a4170fdc022842ca4130aec1cf50538e2e1c54829520780660412902c1b50c6617b24b4c263016d24e64b489390db624da4b4c6dd0dc225a23e0c86f0f81480e32381e524031a7442747bd90fe1ef28ffc015003202c28fec4411a3d47ee116827aa3f313ac8fbc889104b21dc41251118e5e4442812d0250e26409a8fac5ed0e6a1b242c151f38c4e192a8f8c8910fad47be0d79187038947b61e383e29347268c32289d690eb222439487698ed221d28f5c7012121102e1fa840a8fef21fc3fb44838ade160424151e9835e070239ec72f0e79479e46f818711c91a6e13d869a8e771cbc39d51e59a0a051c68151e38e5e0ebc39e51e18c4e19228edc73523b5477e3ba8798a3bb08b41cf51db8d8a160a8ecc6ef0e99475e06e8104811f05f41ed80b68117022c005808ea2430f6489051d58dd61b942f64559876619d43a0446b908a211c3f4417d82ce05f2233c4670ab211aa8e9c5950cda44428e8c987031628428e7c989239b062c50a51cb834a067c0c989768e9f1d3c4c2819d13951d3e0cb81a314d10fce2d2874e82171ccc3a6874f0d8618242f64107820e003408543f187e60e041f851c98066106200dc4df0036005429485270c6a10d28e3c65f08b1022602d8471011110de02783ff0a4618d421b5003a0563fec38e903a9ff3400c7fc871b2061400e3928719200547163028416a38706d4191821b03f913e627984f90b050b0e161839ea3830aec1974f65a37e3d947ae87251ea146fe8df8f550e363d228dfc71d0e323d2a8dec3fd036600d400e51bb89ae160a8dcc22d04ad216e43f885a9aaf356c6ab8582a36f184c01a841a8fe720ec3f9479791021e5a8dac62b23651e7606f839e8ecb1d943ce406382d6018a219c3ff086546ce1ff8434a36318c48d7c63904f946861ff91a0a35b16642c68bda978b16b42d98bc4a35700640a151a984ea0e7a8d3c4970ed61e428d2c6590d2d468e24b88551105468631c8434a33f18dc0fe519d836a07fa8cdc0e30271466606e81389027204c448883ca32f03dc07e801ca32b179c37a5193845a0a028c8c5a10a01463e1ff8436a31b0ffc31c8436a31706d431c81fe8eeb21bc3ba48559122204a3e5c86f10a91dbe3b787caa3131ccc3a747f191021fc2414c63903f9205e44888288ed71dac40b47ab907e221c3d548319062211c3e951878fe620ec3cd51858b4a12228c1c3b922ad20ce3f8888110651e0e3e388770f0546063f8888110a145fe0b3816b016145f63209036a2f71b741d7873ea2f319040de8fb4a2ef196434247718ee229d28bac7c710ee22228b9c62f0d2d45c6116827ca2df18a4324511b8c061bd42f086489097175438546538a963282328c6510baa194a3b8c84b0ea6446c26485c10ee145b62f085e70d2d45ae2ea85d70d2d45a63b6888c90c718bc3854767910a19bc3b388630d79459e3208b5ea2c7189c328477199621dc48b148678ed6219a898c3b122611dc60b3817d021a256c659819713b244840918c5119521c041da915b1856452436e83410572220c44288890ee21d9c3b487cd10e61f1c189872705aa077431e8641037645961108b5ea2c7256c0c28af4a2c30ee41f45149875a45228afc3b922bb0dac1f4515b86ce4412425c4c9109545660db81b9073d455e116825ca2ab04a40ac515388aa160a8a8c38504f9453e39983c10d021d428a6c6410d7544963979124a297056416f815ea2931cbc2cc86dd0e7d451e1e291288f03221c3c05145a2560f8a8a1c47b04b145060e383bd04ad44fe056817ea27b03940be47c5910e1f1289dc4010806160a89cc2b905ad44de29a84d509dd44d626a8518a21f443c35e51338cde0932898c5990cde1d02897c2bb225b08b41de839ea25744343f145558e5e0ecc33786b910c2218c3b88767102622143a08555221123ee1de825c91cf239c0cc81a311f5239e473819d130144a615c8310a24f0d8c0af51258b321cfa891c0ff02c144860b3812102f9447e3018648a23b183c20e469f8f2a1a7643f879e816f1a742ef869e816b02d400980b68fd71dbc3f547bb8ede1eea88dc4c92236212e4ad8c6f033a29d23b1c7631096174a88dc3d5223344644ad47b790d21eda88ccaf5030a29d23d9c8910f65445e06e801ca22b059c0bf511389ae140a888c6b90e82443e431910d910e22123c5c8910f15442e1c1832ea213156424c510786ca44161db83e8a2070ef412c51018ba6213c43f884a8f0f0de4126476d8eda1e1a87fc2970d221aea87ec453090143ee33183990b05) (ReplayFast.packedGroup 6 0x3e407452c38bf6103295fc26703c94aae1c08336a537181420d409f84ce027a930c3d502f14876273921c9f573eac1058fb0a4b315cc2e2524f8b6e05ea925c4fd2239490622a8062a40348048ec521da3b217cc01388510fe210324e9c53b0a9e274a901c03d04ce186c0f251d98be6191a7d6cfad20dd474e305841aa2f745ac8f05147a2da4ac27dac5b7222921be31391a4813f027c43781e49f5b1ffc3d381e493973ed41048fac932b18cc0fd4985939626540c38984a27f182492c5133a2764aaa898c637243943ee01e924aa0a71cbc8e948918c36480a443c5f12535220630e926090ff0ecc92048778e6e43ea434c3b3226521361fe92be8bef1a942fb4335808a0cd2423c71320a515663978558908b1ccc8ec47438e5e1d0a0dfc1af037d07160d781c4838706bc0e1416f82c605ba207c3f5081d20ee19d914682eb05940ba41e9836207a20f1c1b103c510b61fb842c83cb06c40f2483787b644fa41ac72f22612066397917a8e7f1cbc39f47418e5e1d023f6c449249d1f563f687d48f131fb43c4480f908e2112406c84710311f7e423880e8f871f7c3e147fd90761ff2405c8691019201e43488068efb21a43be480590ee20123e3c8770f8d1f6e44387da8ec3221c3b047dd910e202a2b2c8910ac91f3644887cc8ee722043b9400790fe001a2e9c84d0ba5159641a85648fb720dc2b2437f8fb60dfa3ecc7dd06fd1d863ec837e800f1d8400352578e8a182492b52c18bce1a12947c631086149a601f928ea473011493442ff87fe0bfa0ffc1b503fd471e0d99238838317e40e0506f808a41ba200c401238d0fce39983f2a3930ff48e451c587a645823a6c3fd238903a60b480e88d9f1cd43674239836e08e20fdc1b503f507e60da81f888b3100422c41db8366076a0ecc1b303b107560d981d483af06cc0eb41f7836a07da20cc3fd0831107e1fe841e8cc71cdc331474b8e661d32270c7330e950b1e0dc82c68807100c27041d38366074a0bdc16702f506060b3818082f3059c0bc47518e661d42892c3b52249106e1fe841a882f0ff420b519f809a467a8e1c04d2385462e028918aa36f0ff48db514f8b4a453a95fc47908354af61c9838d065d4aee26b85248b9f046400e42618b9e1a5212dc25b070a0982927c027249d480e1059202a57318c48d952b78cb21a0a93dc60b24f544be1eb912e8f4f1f7c3d3529b842a4a6a95ac5690a494ace18b839ea56318bc3845203836209a43549202a55f4804323519f836a0cac8cf52ad836a0c9431b81f8a4ef06d493b4823910e208a927c3f50be6493a955d1db0b06039427052a980a2463291bc0e10b0513ee27d9236a54f06c413681e4881b0fd420641e78362079a930c1b1251e09b493052a58c5e48d2912c04d036a0cac912525b8066007241cc1b124b520a60da8325105120b628a8565105a21dc41c52a38096463a950c5f30c2e1aa432352778c6e49da94fc65b0b054a763a28682a5371abc32352838a424a0a94cc5a10a05214e44088528eef21fc3bb45f7848a17dc23086768f3f1e7c1585297803202e215ac1b10569217e34a87a70fbe217a3ebc8910fae0dfa94ac62b02814a4e10d8650a523180493c528f8c3a124c21547fb8d861c2a284c1b51051141628285690a1110761fe841c8ef7027c3bd87fa8f7b15e42b98524856b079415a879f8f7a1e7a946c38504f54a2e32785d90e114a261e8832d07060fa23bfc87f0efd49ee1fe927a85bf0ba416f839e8cef195c33b52878bc6179400e525f86320e7a19ac3f706160cd4934925f0ff94a161ff860124f700bc93d52838a36160a940c62d0c9d49fe094815ea4fb18ac324527b88fe106a0fec1b503f921763fe86951076217293cc6590d0d49de19281fca4b349643a2822d22821a32935c3fd24d549d610d864aa4ab495434152738c021922938c235073d49be0d886230616079a936c6c30e1149ae019841ca4d306c431281e6a38718b48e152678c0649963168648a4c70ff4302841ca4c31ff492f81e48c430fdc310850d08591fe63f887f8a4bf20ec3d2525d8ae6120292dc26903c949663a292578d0a49562f386f28a5b0fd42fd84e5081914ae29585710a59494e02891a0a4a3135c294524f89ce103288ec3fd22390cd6310851308590cce199838b0669045e01d8173022d4936301864ea49706c413381e5013a21be3d1877b90de1dea924c00d001204e221ac009027510c61ff843085ff012c21a42fb85fe0e0c17d52478b3649162da85c4905301444145243824616e429441418c0a192209ec141002a04f237dc1b3005a074a37bc0dd02051a3637d85d90ded1a2634685d70d114906397859500d6156433a824d247f222c3d6c8690f59320636e86e1190148f63ab85ca8f631fb43d85229834a48a291dc22b04e548e630981daa46f13d42c1455589620a942aa488584e6221444387b4a46b196434c523380ae0212918c6c30de948be361860f0de905fe1c383810b6e05fa7b1c59f0ead07fe1ec83db03fd3d2e1eb832c9e4f3d8c7a54f1f81ba04ea78ccf271e323c7c78d50238baa175c34c4f4b9e923d2c38f8f4e9ec73d8c39287211eb53d8e7aa87231ec54086305847f0d193cae405888710293c9e8108f2b0e423c9a810c7250e463cca78fc71f1e3d07060d78021048e0702388c0570165)) (q (ReplayFast.packedGroup 6 0x19d42ac8fe913ad278e22784510b06326c29f8547199e135c66549d788d2019406949bb8b2a26ec4f189a9130e2064228867513ad26be3c283d11f6a0d8457989ae9fd31f7c4464b618c220752579c9fb15b3154457949af89923da43c290f107ce0d7c1b083390ea60f447da8f1b16c24cbc4d1902b135e284456c91490dba3d5644487690e5926be7aa8fa3269a0c8c1168fe904ce28fc0c189ae9347268c5798645144e060c5584af394e6060c5794b6189923da43c290f106be1d4c3448ee1268a2d849a99349195d4d4e33a8ee2a69b37646eb925f1f4543c61e88fb507de0fc41dc83bb06c20d7c87885c70b36194c9a6932fa65e2c4a9a6c689269a4d4a7d1cf5502e63e8a9a9caf915622bcc55f86450cea431a878c6891f6a16d4799934d15f243c4589534d8d124cbc8788cc6a65f2a7c0c189f8a1e3433c86a867526893c7622c858293af01b445cc88b101611a23c2cf1b1ed20f44264849d01a24d3c9ab87530b86170445c83b907d20d841af8f071e3a1e1487889d6a3b7095c1188682a20b1b6c65750f1a1e23b84658864516fd43c6799865309ae413e28184ff1efb00cc8e949d784ba096c1cc839b00ba08c48db84590b063e0c2828f7d0ca7194c4eb854713d5194e2a886529f0700c49974f7d9e1211840b68f829e673ccc4eb853f13dd3cce2a18551194d3c260b68f7c9e0f309c12e825b00ba08c4308839908b2476c37a4c278c121bd45a0c5e70d051e1678e8f090cca2d044eb8c2701da1e125a0cb410f0a03ac0768f0713f21b747994f099e3a09748ab825b00ba08c422c8f0896832d044dd86451e63154477047858b2e0eb40b787850f12202c44784692292114466a4f1d94e6289c54f8a4f0c8a1b747784f0987360e6489d805d1e62029489e921100623c744eb8c27195e03b436e8f089e6302e400a8009020632c478ece0f1e0f268c3228551168203b478348b989923da4068934f26ae170c3a98f1b0d1222e41af8227236e3c747988a35153e293c9a590f09e631a249a9934c9e3b1a3430881db0dea00c436285009e370f441ac910491734d5c3a9868907a222e41b0815f02524cf48278f1b26b63c741a78645172e3cc46224f1d964a2df45b8806d0cea14fc7944f1b8d124d5478d8b251e3a2df29aacbb7195e3c7603686751e393c6e3228f1b26a701b45f0504f94e6289c5438a4f152a0d3c3228423209d22e69ac93551172289c1a78a4e91734d649aa935b11724d4a9adcb5b069e309a9acd35926a60ec445c8bb6a6b328d41d58a4ea6af0f441f783f107420edc1dc83bb06720d841af868926ab4d545398a27146a2a7c32286751dd94d562cb935311722d6c6138bb7195e1b7407681bd00da05bc3c182daa6a726a44fc89a31e6122e645c934500da384433a93498c8a2df245cce0f1dda060c9a4806d02da118405285b702fa028445c88bb1c7e3adc095925aa6a300c40e9534f8992331a7b4c3d109924d1c1f883e90ea6170c3288385076e0ee47b480d1198e446c344934d17c201b454f8a4f0cea1b7477c534da69a33e433a8b970dba384a9a6cf1d1e521c8c79b534b80da2a829a4cabf00da2842878c6dd1e6e19d45f04f69a2361324344849d1f6a034c0329305198e410458a8f69188d41060f5827a9ed302dc9a48bc717fa335433a86dd208243c41358f68a69305942d9845119f21cbc2ca88191106222c2b2880b09a6119423484ff0cea2edc2038bcca68f0d7c3284b61992e19145b05345964a19145db53438c0e07529a0cbc7196e01b45434f3180da19d4798533f81362cd299ec04f08654cee1e8836107d9010e99d80450086392299dce7d0082393a99cc5ff25ed4cde10792f6a26715a427b9132a66b181c8f05117808e445a999c62503c94cc606f82c6a5b3012496c5297808e4a5c0a1532f81c2040a996c5b902f94cae13987b70fb14ca602592b8a58713a496149698d3a25a40f2499580922652993c7d70f520932992c60523c14c8e0278528a613184c984483190621462990c03126054c7e2dc9114a63b00240ec531b8d8e0b1a98cc02b02114c5e026832303f94c56018861105e60762989c9e3094227ca988c82b0a294c3e01784188beb17d497b530d87a2456a200c05b08014c2e2f385d70df14bae2fa86170d524bac97b5309806a1072983c61310994c16302884ca49700cc925484d805e213241cc61f10714c0e10e860726030bb40ec52fd859a4bf297fc04f23694bf62fe81c2a5f718ac17f52f9840219428c0c40b2302191a97bc021048247a297ac61103b14bce2b38528890b020424252f181fe444a977c11d01d14bb630381d6a5d71e5c4288646a5cf14043fac5710b891d9601485ff25ce0b2c3fa876503854ba6022862510714b9e273840c856b00f4133861b056910b6287843f08594b962ff91e9230e1032971c61303b14b861dc83e925bf0e3412e52dd8c26075a96dc7970385480630d920089171f3c1884485890a15ac2454fad8c4a0114134848d1f594b6613c86332339265613c8994a5a30d841f4526984a6197496843eb87a20faa3bdc03f24d209ac3bd52d7846a17b28ecc7f723b14b5627e841ea5a7177c34152d180b208e2967c3d507dd4b363139234a597189c300864a89c3167c27052c9863204fa963c59b0a01476642791d8a403480c3599200a58b) (ReplayFast.packedGroup 6 0xebc9bd478f879a16c408a870102ea0c443e8878ea713183c20d538780920a029c2c4db01d14dfe0f9937d814e09ea9b2c789104d499e0c38a7493471fac43e430d861a05cc137415ba232469c0b2937d19664dfc6568a7502b60d8462883cd06ce30ac36e836118a20ae41b58b5f067216641da872f077245246588883111219043eb87c70ed21c9c114938505aa1c044d180eb037632a4652825904ae135c2cd927b0a01056e1dc8a75238a0fa45fb838b07860f446588c5102b6308c9b781c7044e499c10f4c2399622d7c328936482b70ed405d8c2b18460ae436e8341110622243c587c705ae03ac0ad8c9d021a16cc04d8174a70b0ce41b082d7057231429c1c2570c1a07629bed37d270332b49bfc18914e94df63a9936d07e22fdc1b58cb10ca22d7c320829320794dee16b87c711121cfa9bcc64105561af29bbc36b02bd4dd6887873aa44b48941125373838e4dbc9b8c74504b14dbe0e382f6a6db0ee49a9536b89ae149a9b4c1df061d31662cc8c5898470ed42cc91490e8224cc3368c2326cf020426480daa6cb190414983451ff54d8e2288498a6c34964243535f8c821c9a9aec04900392d062ec8b40a6b713342e553598db61b74612426584ca0c3a8d3d1a713b14d1644692cf901e16fa8d3c18314e94416040825c9e0f164440c4ccb85e21a32632c04f2331194e2db91208b0b0eec9a944d387b6332a233c63508610ad615a8c6708ce0ee4269858507de1d4c67c45858b0a134c264849d07860f4c1ea8cc719f232c466b8b15182211443a991a68b0b134c2cf8cf889a7119c1dc82b509a616142e1859b07e20fbc19c838d0ca6311c5508c6719ca316615c89a3875e1b8c07982d70f921f1c3b6888902de1d0c032866504b9194e23384d30b860fc41dc92cf0b360d9c1b286531345134e39c846707720ad4264849d18ca44149a285c109a6311c6638aa118ce335c58a83af057220641a086dd08a20f54444888b1f6a1f1c40580d11e0e0b5c62c80eb01e6141467244d382ca44143978c47198e2a846338cd7075e0ae440c84510b660d0436e88831112222c2b287c71016134c16b8c5901d603cc2808ce4a68b119c1dc82b5099212749a992cf07de0f0c6638cb118ce335c6088b1508a2469e04d91a71fd633ba9a0c18313f5469e2d981150846469c0ba532f81e63e428e5c5df0c9144162ca859914fd41ee15c83af0dba2064076917505ad3e06886881898cb31941f8836713f6119c1dc92cf15423c260c18b14934719444d190ce98cb4d3c233849d09920ad42e08c6519ae11442ca8aa119ca32c420385470db64494444888b104a202c2788c5908ca03ac7844f338cc21162632cc6519ad33b617e839304b1319663384510b2a0ee43978aa102c60ed4632882b19da1b4489288831116202c62c8f330a02134c26b85650b5e33ba799c0ff05e227ec1f4818307aa2c52676c4510b2a33b48db8c591016222c3a0866504b6096403b839307320e6c118845909f60bf2676ccb109fe141426984d701fe3ccc67785af08461c0428a4c6588a216543ee910d18ca316489285af0da233bc66dc4d709fd33568e583e898b3101462c866508c5319688687dd0b2a1cbc0b183b5224a1f6c3a086d109a6199427f8c59880a46dc232806504b52966032816e88cf132424e84670ea633e452c8cc6976f164436d873e94b316545f085591116202c66b86750b2a1144997482d8db64492233d345076e1324233859b108a331c67c84c908ce166c9a283b7108a1a247f582b50e1a33bc5f08c670cea1c0477d446789924d141db84670b3e4d3c96783f106ce0d9432986510d12268c8638a59105a27ae4f581831605296634490c7105a29647c080ef13f219d44d44a59a3920bc483d90cb080e4412416ca350dcf19d454f44678992331c24e82b509924d143738feb18ca16543978689105a0ecc33a8a5908ce316466d87010e1a3bea416cba1176e2f1c5e98bcd146a14cc22885af0e02108c26a81631059119e2ca86db0e86222c405846908ce11442038c9a94b34d04036845114e6296454a8a8d080e14cc2d78701084613542318515102e2022632ccd5195e31945ef8ce319da114420385330b1e16bc380842309aa145441587dd08ca01b454f46e7876e1d2c8c486e70dda1a1c20b85df0e163fac2188cb118ce335c6638ce519de101c380842320ed4d1615a8c6709920ad49a2859f0ea60eec3a591890c121a1c2f385df0e163fac66b8cb119de10c49abc70126994d5621190a6a6a70f4c1f7534d884614fc84c534b87a60a029a2c4c9198e4d1467c534982220c429a2ccd717c2311c1d986750b2a114424e86dd0e86222c405932fa69611a2878c2b90fad3fae2da85c69ed30eac2c7806d1eaf03cc0b74ccb81523ed2579c59b0b8d2b661b583f093c702a414049d78c5a07e240dc7bb103526ee39389af8ed222223c2c183157d0ad61e887851f6a3c6c7b484c9093a43c43a985c30b8226bc1f4838707120ee4663868913ae0ad44dd8ad913c62f8256cc351188d278e82a86751626060c54f49bb937627e215ac49d09920f447b487851f6a43c43a985c30b8226bc1f4838707120ee466389d70d120f7c05d8cf917c219d482a90c7205a3d5c10a871b056a3bec7f5832b02bd275e56c89e313ae32bc4fc853f24fe33b24ebcbe10b2a))) (q (q (ReplayFast.packedGroup 6 0x7143cc8775084e33fc15980b0884f015405f8070884b16042b78405087612245da41c58bf206ec12281c1038a08046bc821105a218cc694924d1a690ace95c8d1d037609140b3815b02da034c6a28a2f04c609e421384251a1a35e40f2869f0381004642b87f30815003e429820107320e3c455827d0ade15dc2c0857d10ee22640078011072a0acc20288b10422083c6948d150c5a181493b85ed249a1b3a159ccfb048a0e1c1cc825d071e22ac1408d310d4a16042b7816b02ce122468c85f708c221645168abb0f8602c413180bb030e0aca429c399071e22ac1408263113205ac0b388af1a62214c67d47bf8f2e1efa429c6a5048a0ac43df88530f2e17dc0e088b19a3200d468448af817602c2455c8ab1a1222ac45782011af208440fd862d1a5122be67d88ab1a621a946a5816b02ce07043cc87c1115a02e467f48ad84d602fc15848ab8ade16040b58169237a12241c3839904ba33ec1228d19113f11845e048999a222264696824519f522661c3839904ba22ac0b58169036600742ed81db11660e3c0b3889f115e2262455c8ad070e0e6412e8169071e05ac6a18d411a9622c4455827d036a00746968d511a9a1a9445d4d5188c23542455cd4b1a5a22ac0b58167017205a40b58d47036a00741fe8d549aa30ff445d86a51b75352e6a894151a9535066a188ad070e0e6412e858102d20e3c2b7816b09120ff400e81b504fa35146a388ab1aa235046a54d51848209146b74d479a8e09ac1338d7c9a8f16042bb856f0afa35441348d569a8b05ac0b380b89a8722b41c3839904ba16040b4838f0ade05ac0b38d8f1a8e364c6b58d43048e12241fe801d036a09f46b988ab04da02e46a94d439ad6091c0b4816b116211846c283fd003a177420d4d419a8a35046a18267048622aa459c16902d6075c0d985db003922be8838187115d22b60b4816b116600742f188ac916717942f58696916305a40b588b1116600726aac167116e22cc44f809b1aaa11846a04d799a12080c6864d699af208441058d689af335b41018d78915b17a434b48ab82d205ac45688ab003950561218d42908b168c1df8844a77306a49dc541385de0752a08c1eb06c60892a07c0ff06d20572a06c60b0c1213faa05c7370cbe160aa04c1a1034e2372a03c12d02660072a02c2f30505440611982808ce716249d9466b8ce619ac880540387b216e409a817ca80317842ea86f8a7ff0f640908178a7fb16e4091817aa7f7125c3b5882ea7f316e4091817ca7ef0f640988178a7eb15e42b98528921723e40c4890aa773067c0c98a04a2034404323537d8cb61162933c59511724ee28bac385070207b49be42dba2ea0b6a141c61103b509fe141838d04fd15662c493450ab1056e0ad926715e94fce14f93a4a7e313542b253ef812205d295ec1eb257a09f29f6c60703b54f1e36e83b30cde1cf4444888b0f8e1eb49e353eb81a20a02651c6dd0dc2328a9f3c2b90f1d4f762cf93dc82b7056c65853d787a609f29e1c63703f14ebe2c5881890ff08ac145887ea34f1b8c16b511989be03a27bbc3d322b9254e256895282b7056c88c4c2387761d4c99d423d877646220add1a715ea056c11e8bb8968f01240fb423d847a2d1c9a98c231eed4e06146822b0ce201b41264f7795b2194405b8b5f0c8243a2611cc2317ed2d76115809b04e52d1e9c0875319662d1c3378b5d06ce19445af93d718561f448bc4b5d968e08f486e8b5c9e274ebc4444c238d2232725aed2d117ee308c6284b47a7021d4c659866f06d64e043a98cb302be043411e836b07d20f0c9c08a75106a1664441888b0f16202c5a3809116ba05d211ed38107060e041c283bb047a0dac1f88cb314ea19bc41a85991106222c3c5880b1e26057a52cca5901b53c4e0868b4701222d740ba83cd079e31445fb81eb025209f48a3832e96bb16cc64e4b4781b2034c24e877100ca32649d98c9c847b08f41db8b5f278630aa11ec3b707760e849c0833906c20f9c11e4b3b8c820a7c8bc81d30df600c4789816d1eed08f6328816527ce287c5ae8b3b168e1cbc33788350dba0f3415c888311121f5c3e3823d20861a249f4c4c90b954f9e320829f20794f963aa83f0a7c70eac0de834f05b54f8604d881b84e6206c24c53df87a6456a9eec75323114f6e1e883e8a7b316543a05179853e45e29ebc65116be0a7c3209034a34f469c57a53d590ea44929e9c09b0f1d1ea63eb87a904954f4602681f68fa318340ea430d879a05941bf87d90fa21edc18653cfa2ea0b528b4d3b922d205ba9e6c6dd05b54f2e2cd8feaa79311a42ad85bea78f0a7c0de824b06f60b529e2c1eb04f94f0e100829f0c820d3c3288ffaa783161c2a285bea77f0754308860d0ea14ef605b90e8a77708ac146824ca77319d42ca8742a76f16542ac423d86f608f416a53b586ee0b529d9c45108d14ec62da85c88edf1dbc43e53af904a13ba0adc15b15e94b461e892d0a75b0d7c1f453ab8e524ea62df93a7901e21ea9d2c6410d79056e0ad9267a4ce31ba9d1c4c90b3a17129cfc07d273d0d261a482a907c54e860e382f4a73f01dc00e539d838e087a9cdc4c901021a049b05399a28a1cfa413c76f104d4e5e15c93958dc64dea4d7c5910e5226bc39f53938cda4e461f1912b0e81118e7f48462a71f1144231538d8c821caa9c5c2b926f7) (ReplayFast.packedGroup 6 0x25fa471c8f511c603bc47b48f581e603c446e464d8afa002469685770436470c32688f50a5246324c9c62b24e525a60d9802d0039248e305884c85970e641c782cb124609ea49ac00922fd248e068917e923f18cc91a440b8be6102a48ec2632469243e23b91b6920f34b497c8201013e344469488af04223422457c02d115d23d61cc838f255a4e1c93b48b79af2344245ac64502b522ce8d08d0c915f183412a81d6915b11ec909486fa42e479c46e481f923a01b449a481d805e11e4909477787320e1c0b58087011600b412c45d182d205ac0da80510039044e026832303ed001e0d887770d3a07940f1809d0ba2044c00347bf8f7e2b9c0c189c68f7f06640c389928f3f002405c477b83122b9234fc049017117d65a98a25030e2aba263c91103062402185c599076a1d02183c8af04c31efc158409f801e027c67f80491a1a011c68284c70d3e098410e8d15060e33ec688830b1a5a09141c3839904ba0e541c7832d0282247c0538b8517420a5c1f48b9c84c3003c0048d11013e33fc02484c7070e0e64185825d0bea00e40a08d2d19f60914130804b1a3a34343128d09038225a43ca469f8ca2131a2fac20125da35e2130cd0d1a220e641c78d3104fa09a435282610402144a185c4c7001e027c67f804b009234340238d1107320e3c30085f51a6209f4134916f061517d643784c68a2709a43cf8838898f003c04f8cff1a52012c241cd1d08bf059c5da815a861734146868d1d0aee0e3c1ca857d1a720cdc297851306162fa2130d2ed1af22c6204fc00f013e34740278d051a2201446868267071e02441cc827b04c10b2e318923484c302440a0816701a605cc483409f9a4a024467d8d110282003c0048399071e034c130804d1a1a09ec133809f11ea35e4105820902da34a468a93031a05098621085770afa059c682852702e6143c487409f8122003c0ee838f073209ec688862519f601540a08039013e124c05b8d30828334440638cfa81ab050406a843d0892370a0a0cdad1b6a110c6d840d59b8a10ec6eb40bf888e056a007c0bf1a42035422d8d110bea0504694800f073205a41c3816b19f6347422f8d19237a095c6849291048234c4355848d178d03560078d110bea0504694816902d633ec06a8d09237a34644378d1d0872008c065816b02ce34c4355848d0c3a1dec2638cff103e207405c87f110b6098c130840a81ab344467d81411a3a17d4694800f07320e1c2bb857d0376090412b80d50402083c6bc8d15238649dc682852f1a72144c9658bc3091a34c206ac387073206ec12b8cfb1a22090400785f5017e0504694860101aa340c8f082ca884b0da410f42cb9a3a05a40b58d31091a2eec45a88b724b6120a06ac387073206ec12b8cfb1a22090406581411a3a17d405f8d29071e05ac0b380eb115a34c4355848d163e248c165842501a9195669e87451a69131e355848d098d193610d92ca82bb04a40ae42cb9a060e1c1ca821b1a2a0bd41658b96828346d46a040bf8bea34a40078399070e180405f82570c92109c0e48650817f003c0a080be8bd70e1c1c783e88bd3087432841c5a32a1a120a0c60108ee1a1c2ef8140817f22b46988cfb001e1804688839902d20e3c0b581c50d0a1a2432a85e90bd6177c00e869f0c9a343413e861f1a8a33fc02a80bf007a1b6404f8201041235e4a098d148db3124c8da8d1c8c9b3444456800f0c0233ec0e286890d0a19542ef816b02d217ac2f4801d0d3e346436c864d02d605a400786010d0a17ac2f4801d0bce086401b8d3d227e040437a46d988b6008c0fd8d450432086c67f8d091a2a015405f82410bfe4cdc038d1df00e11a7e68c8d3107320e3c34f86d919fe0a041358b308db3116c97d8d1d0c3a49d436c821911651b6668a8d350bf6008c1fa8387072a342417b81af04820b3499b8b990f2a1e6c3b187f30db2103a598cd35070e0e540fd82190436342468a82f704820b345c1469f9a3234d42fd8d3107320e1c1c7856f072a15f4686827d04d2351467f803d0d3e00c45988d030a0e0be45f28d148d3f34346848d7925ee1a7c41c4b31843a19320e2cd191a6218041cc838f0ade15f46a181c51a1a09f41348d4b043a504c9908d351a06141c2748b8918020a7c5984d4b9a2a34f43a28d3524e618a438b8d3897cb13a4167c2cf17c922ce1c38395268622cc01882f89a8734c49398d090c2a18b43158d0d1af23474134804526721a7c0f24d418bea34a2517c031280922b62fa800f10de34a22fac00f073205a41c3816b056617d44568a2f237a095c44c4a2fa572347421e8d18915b0acc690844b1a4917d651782b31a2233ec6988d090d52090410885f50f321f044568cff117634745dac4431a4928be159816902d646f468c84491a4922ee1cc838f02d6059c05c91af05fd22c605c80d29133182c44c477b80aa02fc249877a915f08442fa48ab8c62469244cc47724f12166018810890af19649024853864a1c2a3e1c5df0d0d1dd60e782568d9f182c23b841a884f05a40b59286884b09f405c400f9a22003c69642b382ce056a0e2c2192501003e44c800f19f6007c69292b91a3a0acc23088b11a3217e40198d03038a1e5c42893251a521abc10886190886191a159c00f11320e1c1cc825d19f64ae468e8d25048a007c0b58167084a22c468c80331a06)) (q (ReplayFast.packedGroup 6 0x4a96140827b0c6607f28ddc5a123754a4600480b2a50f318c5bd81df181d1b4e3698762a50b1b0c42586f2a4ef1c049a4527589be160a0ebc2f70c1a075a92dc24d264e1ebc2b187df08d1495633887510b4a3312926c04702714876316919ca42716e40c047918b7204d40c0478d8796318a181c78d0f221d843db8302a4070f548ad4d5383be354a82dd05b0661480673c8e5d04263a0a8f3c57b0ada14028efc4df0a4d47660158104a38f1d748c451bda37a3a5a171c39305c609628bfc733077a2e8412c856f05de1d4216ec3bd05ba45fa8dece5f040e39da34ccd570d3146be77a82111ce9468698b8d1502f1465621e8ec2a31b3a2c750820b1de90cb615d832ca2ff09441cf513f82fa011c88a47118e2205e289dcd131a2e08546954fd783be0d147eb51358726095a899c62924e537166e28e8aa0b718dc02481faa0b318a438550418806160a802c69119a5354e1a28d529fd30f4c8834f4ba05e40ac350902c9e830f6c8964dd7a786462c0fb804d0a55371673a82071de9370e099817a9b770ea439f4db5874e0e945194db181fe0bea6d6c63f0e59042e89d810a9b270d0c63149d793ae3fea6c7c0fb05e9361601785009afb011c0ac4d738c7e1af26b7d2530a5535ae2b48579091106e60dc8d2c9aaf1cdc118839e8b9f047c2e74d5582d20af48964d35815a34d24d7c6db0a9626ba5c2d3b71fd22e126a9cf41168e3f5a6a8d11500ae33ea6a6c80d0fd1352e034880b09492e162ca8675170935161e383c91591350ea03817c9a83115467d4d3d87260e141cc8d1c9a730e4c1c282f69a6b02ac00e42f982fa44f409f41d785ee0be401881d69a63219c3f34bbf8cde2efa696c2bd0039348613e8d15050134768ac92d7073d345602481fc9a130afc1cf425f84be0bf2682c39f22b208c42f64ba1877a2e8267dc17d222a2f9602380b29787006409f4bbb88fe44b211cc05d04712ed60e7825a974309645cec2dd073d2e1603584a5894a4eca1a9c353200912f633684bd221e2e0e33693d884bf0e4c12f4b318fbe1eba4e9c22d04b1264e2bc91328c9b167c9cd45fd8b521932159c18b05650ac62fe82b08ce71284339497f835250224b4c34f278d248e1de936e923f0844975491d80524b92461c0e3259122f62a689d2916700f495f48ad808a4cca453c6112825009e01392c291470f547da469589261a9430e826b0cae1a5241bd05b0e261c6c38c905885cb059c41b40df85ca037a216c60f0859226e01a92dc912b0eec9ee4881806a471a3ffc3d527f11ff62db85c68f4b46dc93d82568f470efc07f86ef05f11d960f58f4a8cd719c433546d9871a0e0412c4655852e47b2326c531226917461eb90408b7b04841ec832c892344540ad447f87260e0c0e3825888fb09f4140805726b911ce1d48bb687e71a041f94303860609ba18ac47308fa160a189c31506ee0c4a0ffc1ff02f9117e2d784d527f6145a06fc0df263510b601992d4885700a42ff840c859f05a40b589688597182492a42b38306063c48042b185a2070a0f2d2af03c9086602380b8818b061c63a40179a5a0e641c7809f1a2234942168cff002e348406282b11a3a18ac9428d19088a0864686827b04ce2fd424892351a61086669280171a42031404f8d2d056234749428d19088a0ffc48385d1043200ac6848d030eca193468a42b1802e3494690843f0565031600b8d21085a33fc6928d11013e241c6968d290d66112c0628d1d091e00fc30c927b0856476468c40c59a4a005c6908d2908963444359842d19fe031404f89071a5a05ac1ff82cb0ba234341339201240634643d1847f0f82023411d82b0859734946908d290896344404f8009005e346490088b2802f10b41cc838f002e0b2c14082cf25723472167c2cf08be34a2167cd2d085a0e641c782cb0502196413d8017013e11ec69289070c02086498291b525221a0c6848d191a3a08ec014843b25ca139432a42cb802e10b404f89071a5a0b2c2de862d043248d431681fb0436345404f93051a3234240da8cff1a4a34440b4816b1a6209ac36c82cf1a3a10ec45e8765003a00ac68142cf9a2a4c1468c862d1a4a0e1c2b783950afa0ffc2e8802b223e340c28082f51a6a139c16745bd859610b467f8d251a22027c4838d2d1a5216f4698826b0d52185c3d28d1d07fe1744491802b1a32340c224921c8f4b110c2498bf48b7b0b2c48f8d2c8597005c2168cff1a4a34444838d2d1a1a099c01e82cb1a3a4ccc3d287fd0b7a34a422188810c4234c49528d388b7b34b46928017085a33fc686803d0596347404f8907260a346421d8881259a34c2165cd0d013e344449182cb1a3234c44c985f30892224200bc09f1a5a11ec2168d251a22241c1cc838f02d6005c0048039011a08ec12a8d09056649ec68c843b08922c7c68e8d290f2a174434e8d0d04f620e44bf8d30885b027c69685bd001210b406888ac885b16f40258d1d1a4a011c68280491a1a189401c8d11120e34b4690843f1f5a10b419a8d310ffe34e43d3862f123a4cca2dec09f02ce4094692809f120e15dc2b7816701a234842e285bd112a3464222815a912b05a40b5816707fa00bc8de801d036a229c44d88a3043e061c0c188c306d622524c9c9931a512c7e01485ff23d125fe3159234843308644574977834206544bb48f58312) (q (ReplayFast.packedGroup 6 0x47bc2074951897e13144a852eb802a4baaa4cc08104b54bf601492fd230f461c20743ed876e51ac1f64b278ce22c9aa4bc4ff0ae2171a6a1c3d51a8550363a9874aa227166c889529fa81a1a0c39b929ea92b0eec3a983eea92719041a2872ca9230d9c9f24dbb90ea36eaa47c3b925a152364338842a9170a8c1f154898b1a240aa43c33b07c5521631584308cfb19f43758750a82716ec3ae83f29e273c1c3718f12a63b07e40fb85d5263922ee99488ba88fb0d8ca0942b18b361ff2012c025056106de1cc80170cca0e1c12e403b836e11f2003c03b000d4dce1de9372a85f05a4a175159a2b23a52a41ca1503362662a40c0e50a493f667ec898b033627faa3fc3c7078a2faaa2fceb5088e3b827ecc189031e25e279ec2f724960bd2136c26d1e7a3d641348f4284db517c1368fd8a8fb0ecc39f547b87020cc2a3cc01300120232788c0f51e21016602c839ea8ef0f741cf54758026002404254738c7217b28cfc54f0a9a2762331d19f0a4908de11b866284bf097c20c54519d6a514477054719d2e3a3c21e8e90a8df15e42b58502a8db0efc3a8546b87160e0417b546980ba0e7aa33c39305763482159c5bb05653eae26d8faaa8c3136c0a15201a4025182a32ceb528a310f47624f1189be3c4253cd1b7082e472430782fa91e3180c30382f691bf0f441e9918a91bb16342c4858714f1097e01a825e8567173415985bb0b9a237c0cd88f085670acc0c488dca5df1da439542e3877a0b8a962c53b0a8a3372064d451019203347015201a402082c10a8e78a4033a0c1048eaaa0830af41cb82bf2081456674082031cd131b62a68c6c9f7f01fc00e4fab857a4b12788c2bd25dd03a609e80e89a0b0bb48ac4ced877a3412502ca05032a06844ff4b9d8b1616342c38a8e940b2814555477b973a1dec5304b9d832a06845034a05831228724c8c28f237925de1de8cec91eb25dc47a89771322066c5024977834e25da47ac18f11e92a96305841693cf2a9478849cb81f600da4bfc54f0a7615144f342e785ce2e7247cc15905da057a106c8f9041a3eac1039200841b23e4106920091f323e47558205240123e64e58fbe91cb3b8473482071d011d3e2dd897f0e9e23e40cd88e484bf0ef4017803304bd518e23f83691245518673b8e97041a3a329dcc5e108050cb602380490659242e9dc890b034206544785159a36e0bbc2824d2da2b234b41cf545f84d6099c7f6426d84da40ba7d9c5e10baa1bca212c1c708493c465558ac5050e2ae2123cf11048e3eca635c54d0a8a31aa9b4c3cb26d12a96a2f8aa705122a92a2fc28f05362ad228ac5a90a292f0e0098bc2a4cf19d41d99266a8bb0054004810884e30a1c1158270a8b74bdc81d545986c20fc27ddc1bd053e3eeaa2bcabd0306269aa2ac9f728a72c440c18a9ca6731b7499c504b8d1a337c8254317873e0c5c13d51778c0245daa23c6110de9337ea238cdf1881511e36e94468d970d7c1b282c6890322040ed860d090102be057924c86530ca436554519c16031c749529180164a42a27c00b001202c2057c019002a02ba365c0e30d9507360e6821e8d971b2c163544d991a067454e4f57875a164c7ab4f2582c6059450744cf899e3c92a09c11b2825512ea25819d0322283aa25ca69030a2baa895d12b23d9350e2dc8d42897b190425e541da83a0b1aa24c5b924a14b5e9a892d6a88f1b6c61b473d8cde1cf27efc26d1fbd51161d182d6a887043441d544187521d02a1fce951d2e110c74851f58c6a47d26a0c5731a8133ce1e68c62998708ac1d587608e7b1b7439e4743875e1d0a660d10d17052f668b592b6977f2efc6618bdb0ce233ca5dfcbd90cda2efa5ecccc117b10fce1e083f2a87b0f041cf45bd83d60d8c2de426584ca1f5a243c5a109a2121aa1dc2570cb250e630686828e531c0429a8728a86f50241cf54358032005405947b5882600da2aec27310361ed42ae8760a867175c37a4cdf8dc2337a878c3cb21e11b1e36386f4a8630f043409337229d0b5615c82d4a85f1cd4162839ea85b00640068086a6f71b8c2c880f126f550ae3aa936ca75b0f449d65429875e2e0aa0bd417181d509e0798782a84b0724041825aa2bb0f548ae542385820cc2a10c3d507720fbaa0fc3c518c550768b682848dbf199436887508daf1c3431d45d38dae1b7c2e9541b81e61b8416b54198c5617b2a0bd00519e94f0e36893c28f230f643c854158ba20e4c3b2541385821d92a04c4db09b20b1aa02c35f07e1071630481c4a0b74ffc090905b0b794fee0f9827a9a97352c44553dd85820e7a9ecc22d22ae096401693c78c0e07629e1c1bb05a94e6e301864b0bc21bd29cac60704b5469e07991a6a70f16640799394a6df175437a535d81c60b1a971c03525c54d2630186f48f071e0c16b53398b324dea99bc25d04b24cce01692f4a64f00b401582f4a607318c97bc70119d54bb63809030849b0e9412652eb801204120ebc3bf03ae1d426c7c1cd1b1d4b961df86ef25bb168c3a85191882604048c852d78b4212242bc8506993f4b5c2a8854b193d4b5e4f4854713a94b3632092cd176d4b561db90dca59b152c36d8f54998319d466047d58faa21f20dbc1b7036a09f2938c73724e121b63d8886ca593177c34252c3826204ac00e52bfa54a013413d52af89ae04fa684c7351a11) (ReplayFast.packedGroup 6 0x166c2e24335940a17d2184c3f107d20eec3aa41e983d22ddc31f8b5883d319043228caa836300a420640278b3e5032008c027036237340088d7f130a4b8c1848da105de374438f871503d10c2638e872503d3374c3148dce83cb1dc42e341b1a0b20042065cd871b3a14346c44027930a004497180cb05de009c68f8d371b7e511c69540cb804e00446bf861307fa261439b857f073a15d41c8856d072e06cc68f8d171b7e283c8fa86311a56343c1978d3b06122caa013c49d0e6e00441fe87350c2606c49028d7f0c5a009c4c28d2f1a2634ac69988af260e123467e80cb01b6258a0d8c0111afe131c0d8839b0722344c6878d2b0c4e09f4699848d03d106c626385f71a26343c699820b1f59009e0088d7f0c2626140d980271a561ab40f281b11a3d07966898d2b07360e4450786311a1e34cc13e820b1b7906c64c28011113619941cd838904ba131c1fe86131afe009c69586ad0be2123c02b8d130c2a1ccc21085cd1a1e14b410581e50c5e191c1318d3b109e0cd40d88d0701022f922e6c0271a561ab44c28011113619941cd838904ba35fc30983fd0e6e1cd490286371a6634ec2468b67227644b4a5b448f9a2634ac39b839b0e6a0e4468094af1a1e18e49028d1f1a660a0424794ba804f00446bf8615098e18f46df86270c5a009c296448f891e12346ad452d9a3e344c6998d0f0cae1234134885d20dd009e35886a31b1a189c6cb40238d4619da008c027002234ac6df8d1e8023004439b85cd241a34ca008cd131a36173401185f1098e261400885fb19fa44b469b852d0fe22144950840b0e26214c69d452d898e2614693852d0e26000469d88911052343a2fdc63d262917360138d1e8047009c68f8dbf1a561cdc906802324a6344c205c20b1a1d008e0118027036636e43068d9f1b5d008e1ff84c70e6e15fc1ce85750ada06cc011840b110e4a843068a0f23ea186c6fb94192971102e1ff87370afe0e742ba856d0366364430691f51b3a37bc38c91e68047131c4c288510fe217ec6c888af1a92008c205845b0b9917ee42887f1098e26142fd8ded115e353c0118ddb0fda14b46b045fb898e26143548b5a8bef17dc39b839b07221a5c05b863304f517de4c289951a1e4c041058d128b9b1cdc399943883d309a45fa41b18fee1a741fb81b1247217dc3818763170219a45b2402791d617ec6db81e9098e15b4399857b0b9a13fc6f28ca30e46139438a8c251b4a37a417680271abd17ee0f4871f0b9a34da274c50d1b0107a630c947303d21c846d141e991d634aa013cdb70bf6214c6bd80450c4a06c41fb856d0e6615ec07584e9004e141c3f7869d0fee35742fb906f0c5e142c6f1870d060207a434986d319cd214e39a863710a5357639a87090e16142c19285f71af518666f888eb0842131c4c287350aea15b42bd8dd91b66377c30c941909fe37748988d5d23fa1754384921b0e1544c621087350af615d48988d77008a009c27487ef0d3a1fdc83785f70a16451c3868ddb060207a43488ce4a97b00340048323027d51ce6ee85cd8c22173298ad13b2603131c4c28b5e9be337c498091e78e26479a980cdef1be147f60189300a3cf50646ee4df191d637622e6c9850e6a1ccc98a85cc9ac337c498a8d609a4732743488cb091d7261432845cda3ce1bca263c9850ca2348c69542b38b9a0acc26388ea9a4751cc8fe94bd087a348c68d54bda8e6347aa5dc26b17f936f61348b349b3f1c6c3898d9f283236f2a5cc7131be151cea398d1b1b7e34aca5c8d23a0b2348aa5cc44b1a4d52de3898d36a0b3261482c889a965734cc687839b072209f4689820b165551cea3984491a4d51ce6958dbf8366181c6df4b2b84d22caa507c7370e6a0ffca394985941e085c4c28d3ea60f1acc3538d96941f4c1c5078d37288f1c7c6934a0fa832283a82cc03507360e2482c54198e6a1ccc1779446a60f283c10e8d2a8d374ca434d45138d4a144a82cd3070d9e09726d5c6070c91283e82c8dab1a56181c3248d0f1a260e6c1c883970c52189c1978d3b04fa283c6994dbf8e6e1cd41ff94189b5f1cdc2bf839d0aea15b46df8daf07fe47d2a25c62b044936ae4c28daaa0b318f41124a698e6e4832507c30904d22faa4c2c38907221ccc488c3e90ead242e39a90589203242ca2589111296061c48048f591ea2614507818d030629a2507caeb0332283aa5ac63505fd52ce994827c9bdf1c6c38c8da29b4f17543844d7f8e6e1cd40d983fd0c2617b230dc7370c36367c950920d1b4d186e1ff87370afe1cd41ce85750ada06cc30d91f50bda18c46bf871b1b7d35fe950871b1bed221e6f692a11b71186e3068611110e186c3908d7e910f221c3908deea81b0eeca0641e5841601140f254b1848647a2a4bc59b292d52be01e820b04ce0792786c2431e1925c6307911283ff0c8c0ff495da95e25c433a895ca95f19c4337895ea95b189c319822083cb186c0f254ab82fa056a999c5b707aa05f28f7c5ff23dd44b617793328d330ef48968698a417482c76845218a42119aa54ceeb1dbe10fc768520b9dd610ec76045f78c4a482a008c461004600442fb51878052461aa53c61d0ec55296747843b1d21528e751843b1d4952860de834d1f6132ee5e686751975527e2da936aa93b52744ab84b312b9527626084bb192d526e2d084fea3df))))) (q (q (q (ReplayFast.packedGroup 6 0x354a17cd13f05f1042e399810a862f0f5c18b425f954a097a1cac3952081363e1c594668e7b0eac39e4a33868e49da4c9c3b5234d0b7600882dc915315f44c942e780220b9a327c3691b1d17961cd8a328bbb0f043409104836b36bc7b682671fe901c6399943c8043008403891e88367193c2f285dd036a06cc6db88a89bb30a5c6e9c6912091193e100864f1ba606d40d991bc9ba7179410085dd0c9606cc6e982031a85374e0d981b51cba06d46a74dd19cc2080c73c4dcf86760ae4a224dcd88063c72442c22b0d22221441a4d3d899234f26dfc5b702f936f63ab82b09b77164436d85351b7536e615c937a9b6f19241104db38cde4dd26d7c68f1b1a09ac1348f3e9b4b08ac8f84d779e2a05b47bc464f8bca17743274d43841639aa0a9cd4302a2054c71b4d439d52053c71e41479a8638f40a38e529a8705440a58e309a7f054ca514d3d8b3a4d8269bc5ad0b66334a4eec4a326c5258e0e4821e92bb1bbc97849578c564a8a4a9c4c112a6255a260c4c1097e129c4b1492980d601a451b4927924e415438a9068924f1c5c38e90d29243257449089270cda24a24edc5bb13b64c4c4ee49db895a12e44ed4d358bc63ac2043c0130012021a699c3d5292934be08a83410e020f348944d1d8026002468e4d2d87b63ed2693c3db015205e2278c547080e163c2784d1f851247b268ec5b70b9e02940bd4d1ba66633b4451498d845a2632687c22d2326263613d9157131a095a172c5b705c9342e2db8fb507fa05f2381c0490e0533b602b802b07f932de0258432994716d495d4c978b3a13242e44c45823604945004c2f8c1e1d42616c65b00b611621fec3fd222d2fd61fe8d4297330ff467641b987fa06e25cbc3fd1a592e2e1fe92c28b9f0ff42e74a6987fa34d252fc3fd1a3928ce1fe8d3c80770ff401d42cf87fa0b3a42bc3fd10ad25ee1fe9406928b0ff48cb491f87fa4e7a488c3fd2421239e1fe920490a30ff48ea45ed87fa17b200ec3fd00391fc61fb94a68d3746cc2ef84588d17239c4e28945032e297a30bc4d302b517ce26a840b8b223c4a142c28508162e443368b96881719d43378c2c850b30bc5cc86711889032e3998d3f01960e241c889108363180434240cb8362032c69541b1850a032c68981b114d20e6c1c8827d0816004468782211a661aa46de449192f6515c51942858c2e344c0d8840b019617ca0d8cd1324a6185c0088d0b0aea0e44a55849106464b6469986a9123e33f414281b124f6346a142c01107360e2412c82851771185e68f84431a4d17ce0089164850b004468582431a5d070e008839b0712095c93d8bf4836334cc0088d0b042200a42f987370e66185c9508cb710a2116c3f8879703622c7c0e1823b0d1618243708d3681974a4c008873707360e241c880cb0c561a6c97d8649050a180412c8d130022343c6858d33171634ba34dc62b0d352e2e12182690d4a2e2a485c2430a25032e39b920f1216347c2ba839b1a660e4413e857b0a4a30a406584e999a230243488cee8197032c2118bff04d213a46bb4c299a462fda485c5750af6242c90d87350c521c2257bcca326b230a2196c3fd07ae08b415d912f1aaa05ac0db9327003a0cb49fd4a7d876a01b48b442f587260e1417a4307842209041834a0187fa01e47df45f59c6e051c72545f18bea17c24cec98b133a061c4bc498d87fa183442b443587fa0b3c007440d801a10d21cec39d081a325a259c45b096612842068c9a8ef7058418c8158818b1dec57b80c514f925ee4bd8a01033626324bdc189031e25ea1a4c3a30691368e05493fe9b4302a41ed919293c70f6c4f14d9f8b7219da6cec53b0b7d365e1ac91c09b23190481d4d8d9e8e3f7c8244d8987a645c26c3c3b91eed36062a785be9aff206429d93449af70a7c8de4d618b16357e9a2852c97eb0e6c5fa4d5d88823ac26adc59109aa03c47894d4f840608447414d498022095a69dc36123890fae1db83ea9a2f076c1134c959d8232547684d078772457265bc5f3005208448c04677815219da655c385064609ea64ac43d1de92fd6008825897cb00441cd838904b12d6e1d48b8292a3527425c895096b3108c24a4813902616fa595c5bf1f0220fa511c5a10a0d22e625184511171283e2c986e1226d099615c8264940b128c9d94995852646f24c2c64120c123ae1b283f087d70d641f548cb87524e62457c3af228a3c1a23fc47f124522462508558910f20fc2df485f9d32031c708485d8b6a1492429c2b9270d213e2da852687fb0ff4465482987aa4c7a3fbc38d04ad1f0e1e991fa8ee317e4a58472184862c7a381c279016519a61ed93f88c3b1874334469384823ca22f1c43b08863ada2edce4f087639321ffc02923dd0ff61fe83ff0bc6176c34994650c923b82349c5db0bc60ffc381843b0d251c0e2ed85e307fa3ad41ff8eb10886192475b46d388923b1a349c4490c923b1a33bc3db222919a6022826910be20e232cc44508763b0a323c2bb077a4e82231c59908c60c2a30dc8670d6918661ed817c8c2b0a4c8a64613876e0fba18ec31d256517ee32c865d050117de2ea87c28beb03c40768a228be32cf450d80ef1335173674a857f81823892296c3b30cde162c3a044c7830e06644c5448f8c8a18fc55844218a024e24281440d897212b464a439d896612fc2538cb6872f) (ReplayFast.packedGroup 6 0xd0461f45638ac64caa468c641069e1cb2464c8c9158e025c57f406b91a201ac0348a3091a32ef40338a7a8ba719b43378bbc8037006c2e9466b803619aa3b1c01b0ec5232e46589f0919f18fc39548cd87a60ee4116925f2389232e4b68197152d2326049809517f5155634880970aa9231e1e28be89183101423248bf833e2a5a452c5ab13c122861d98de8913b12bc25d8cb4913716ac66848978a961b6c7aa882c91271b744654891968e07dc0269260905f0f6c696817d023229a22b2cf7b02da3c5a0e9c1d316c2226a1fdc63f095243fa1fcc60f082d0fde1dd92d08037227400d81a1118e228444e801b033e066c2c6816307f60fdc1ea889711264fe446a856511a214ec1fc870d11821c044da8515112237244178df5100e236499e8fdf136d0fe600d88a107aa22740cd889727f2235429d819f112623442b2858d27fe368c04888bf11b21a441fc48a1913a006c0c488a48acb159400d489187ee4a3c6e448878cb64622415cb312775204e34883cf16b920160768351227115962d48564900316ac44845658b56233a28bd3b7051244aa24dc4ad0b7d0fe61fb83f9093612b440944eb8fba221a239c0a5014200721fac0a527ed043e0ef83128037235c44e8e79100a16c445083f50036043c44b401b9002201445085b107ea045446083d1021a006c2c981630aca0d8499d8c230706236c466833087eb006c2c9816310020fd41fd83f70a2e11cc415872f1046236c71884ea914314d400d48058036232445085351009232600d8533114a2016469880100360fdc1fc88a326660244086845f11a1159646988010ea6006c40288d51192236c44e88d90a6620b42b28dea91a7232446884a911b1233639786fd1369159688688028037006c46388d3113a23340b188c9100a23542e5875311b2234446d853f0e5e16642b248cd9192201446a859b119a225c29f8dc111b61d4c61187fd0e1a230445288d10e0204549a6933d1f49370640288d5119214fc0b1872f0b3223642b288d0919b232440288d50a82127478984c9056a370446687531b953c4e0cb88929b83058c464880511aa132415a88cd11a218fc2cb8dc10ac926d61fd83f7136939e640288d49cc3132490c4e378ea60fca6f5c3f507ee1f6a6e5ce3711b5201600d88c70b6a201446c88cd113a372c6e388da9b973c4c4644dc78b3e1d4c2e348058b6a16742e284c9100a224c0c2889c900b006c46388a50ffe224c730889c9003231c00dc01b11b111ce1fd83f71cf1006e46884730b3e232431f84a9113a20046e388d30a8e06647ef8897100a4914432801b21fe224c45f86691ed9371e2da92470036224c7b681a31e52225a400c8c9113a12a41fd83f707f2235429f85af1fbe200442a8817092e145c048810d249e371a6e0c3f507ee372c6e092951bd511ce4648ff508e6236a7fac3df0eae232446d8ff52796234a7fac72f113a234446a81630b3214fc2b244738a8e11ca2b2c3fb07f23f7c2d78565100107962ce81e50b893f7e1fa83f70c7e12a42264fbf8b6a49427d6c945003a104c280401b803613244664f818196160a7b6c19111493d1e21884330baa002420d4f41883630b2794d3fd0246494426b8f15a96a149a00dc01b11b1371e0c388a4936b26d4988401b913a061c00d47db8c7e113200dc89d114a067444981990b2e058c26983f507f60fdc1fc80b7117e0a5c4688691112e347400d88d5086616bc6e387db102a128c24a401b9a3a16dc9fe81230142006c0ac801d0066403271bc3f507f238da789c66d07ea0fe425a84629d070a5c1d484a30d22414a73cc9b51056145a730c197112d393607581609c9719b41854e378cda118a239c3f507f61b6c2c891f908e538c636880269c2316e49b5418194d206024dac3f907f61f6a3fcc343068e0d044da46218b3e1d42215c045087618843fc842a9bef16dc5c5817c9be311dc5524c25874a522a538c3d706be4af24e8c12127fe055c05080a5128926de6938c28930302a413f461b8c36222a0f9c1f3136e260407989d0936f03b40788a7083e729144db80ef1849078e133803d03c506ce0d981f2898f06cc2634ced836633b268ec1b31a3931160d98c449a1706cc6854d1b8366346a196c1b3065928060d98a0087fb06cc1fe4bf583662fd25c5c1b31715173e0d985ce94d306cc534410b8366042a4bdc1b312f525160d98944923f06cc48f4851836621422f6c1b30bd900760d9801c808301049374d0f806a343a104c209041e3972595c58b0a9a16ac2538b2a9bdf15c42834ded83be3fca6f4c66f095a162c888402180aa00826f2c58b268a3c1a465c34b1195378e1ed80708397072c4e9489b9136377e01885048cc714243314ddd8b4a1d420dcc1cf037105de9298224815f011c05780b302ee51a2130c771048609826edc58b0dba21d440c4db786a21b747aa873c9b5f0d843864d0f85de4bd24cec00d001204fa263c169123e06da259ca2916f6066c4d242c3933a0b0c4ff84c715550b0e0c1818d143907ce1eb822d04f607cc39983c10586247c0b493dc85870f0439983d7045a06dc1618d0e873b12cc1ce4a7d8b2e29f2507c0f3141d365e0b38f40888f111c8ca48a98ae222a266dc3d11b2d30b62cd8cda8cfb169433e45e5871a179245dc04b117511d623a8c2c86070f2c1814d538402)) (q (ReplayFast.packedGroup 6 0x499e14993a48fbf01b422884a10dba499a3d7c4b90fbe1ebc9dd4271879609c23b5c76b13be47d60cd8a8284e3077c138476b8ed6467e97889b09b030a3411583cf08a21a449f047df8b12203c3ef93c88ed747d46c092f313f6279434885ab105202444ee876b108612e42c4919f0b7d4bce9598d818336063c50a882901222a2455085ab0d2227743b58843151212842d585891b014bc60cd8a42a5a7066c961c1a512054b060c78a14a57b06244cc52bb95462a244008a36a56726640c48988a54315342df5293831e066c50a46e78ce21b9a93bc67519f12a1e0c9890292cb128425c8a86897712ec4b252758b1a2a0a937c1c9228919863308458974751e406949ab8cda19c44d54ac18cda19c4560499f8cda19c45d1499b92f2267c079899aa4bf276420389eca45324a4481806d12550a2e145829917c11986330839ea3d3277434889b0a27716ec184512b894648a288bd11723d13c76019913a9bef002478e49538d6244aa260c4c112a520161d688049ab70f646fb45378a6e356a87fc3a321fd22a611685d08af715ec4545181a38a08b41e981b707724602442c28d1109354e1318d5297432f945d045f1828a17c2196c3bd0659497653584ad14c548fe3369440a47716ac5805239845e08c422c4ddf80fa096c8db8ddea4531a448f7c67123dd48464bd817c9a3f0e9468f51f5a3ea483e0d392058342262228bc3a90a2d47ee146905299830ed46608814a3f3247c12e51f5939e47c60cd8a6ea3df0a3435c445797c219b45f1423788ae08da3bbc0170eee06da8f4c9311226026c4b351e78c5614928edc83721954756498829312e547061dc93aca34f0d0482847a5a36e1e9412c4d8d8b42104428041b5836a3632882c7050e0e44128cbc91104ad0bf630482fca32b0dac1124f1d801a07247ef4c81845a0ee464047498e9219ec78e4b05808e466a3bbc6650eed2ab63708b04812f025c556518b928a05828c0c2e704ad441618d9104a2d318049ca51658ace49728a6c05f26f945161ea87ff28060dc41f4484b8bb2212a8a0c6350ff544ee8e9924b0ea144e6929944b1b5708946d5821ea26f089499a821ea26316342c38a909903460c6408258a22f44c40499116a2632c0404b8acea25f08b41dc9383230542e62ea92d2a03f407c89590af0d5242e2895c6a50d5e42c23cec1690f3944a68ed825a9cbb462c913852a9a8746f46a78d431cb9234e1e983b924461f0c469916d22d649c447348d387a608b49529223002a234a88bc09517fd44166ab85eca1ff0ebc1d68a6ca1a74f3c3a1506f88923aca4aec5a312b9097e20b860f04bd39e602f85828de31bc473c505989ae14940279250852b0ab414a82a716694156315852a910f0ab414a8c108217221c08550418b1616345364a658b1a161c532500d8dba30ea78ad30904b5378e09185b91e2a490a64dc22d1bc5130625784c1098a326a640c02d242924de85b86a1217923fe0b4927491d300cc0ac48e391c623fc47480ed126d307e8db8605041925964b284a112bd30563088220937f197c3fcc05f08b104de09b87f89367355c22c47f98ff226fa09bc7f9136504be09b812f003926ce1aa834b136526fe4df8351182930766408c1f0db630727facd3904ad3f7e16385e103f93dee2b492f29edb0aec19b44ef8db613ba794ced5088e3aca0c0c3db03013c5e97192f509fd3c4e28e869b0b0539e6208949a9c63494c99491709bd7006426f8f1c97f7049c5fd4de98a8a153c4f64dcb88b2179c2ef870a9b930e3489f89109a9716e41ed911502fa04b45344b31966206246a589029b830d149b44db9824e4dda598cb311226352e0cf8b31196b064c50a4c238b1616ac34885bf291a45325fdc11d00392fa634889e4867f0cfc6dc4bbd809600725b8c20d123519ce275867296632cc45b88b858352067c5374b7196622d764a78b478342240a598c7ff164348a44818aff833623ba17dc03511b61d4c46b42f585ea4dc417d4ac7838e450412d87451a7128c605b8e9a8e4f151c370872c8dbf19049bc86df0e4d2786348923a8d931b24072840291ab19fc33d85ec919716ac04b88c98d22277201ac96d006a23245eb82a519dd232601a88cb12da236c1dc88c91eee33bc1558b7491a745b416348c9806a25b4604829919dd214e4298b21054a2dc2429c2ab053a2f4a01ac03519e118362ec92c0897b16742e08f80806b00d44f08a96872b08b41dc918304ae18348fe92e30a0900d667788cb11ae236c54b8395097a4ccc99e803510a625b201ac5b72666228c05585cf077208b468380830ca2095c0f2803528e112f64b688d5097a33ba43fcc27266d0e561ca896d016a02dc46484e91e890e5654b896d072a33bc429cbd7195220d431f866f0986443a1cac8cb11ae236c43f80cb0ca6228c1ea8a9707720e545188c3f18be234c4298cdc9463194c2db81670b3a33ec02f805d286e160a1cac5b70b3a228c1b3912307720f540b38cfb00be01741ca839e93c327844b6487f952e25b44f08cef12da21fc25ec8db11962a5c1da896d1a0e32fc25e8b7493c3061458549b5876a16643368d4b1705236e4b688db190d1196203846491b7067454b48d98686195246bcceb117e25b2463c3c7118d23566688bd7170a32fa434c835247e21a243fcbd7197e21fc60448d398be) (ReplayFast.packedGroup 6 0x3ee2214d37108525152512caaf030628929c0cc4322f22dea9b8d37117b9496e146822b0f1a36546218c63153a331466983ab0572165c03686710946496a9b8cffb016e303c1468e9aa3d30ec49c05005853e3ee27fdd005181d3ec67fd93431f61364e6468cf517ba4a4c6c95173846a45ca6c9c3df049a364c6e780a91a4e27dc8e3c11f023241b650080d29bf30efc8e34db591021f442444d93a3d236d44fb8d93016e507c15183df27321f843d98c0f0456318c669869104e22dec6fc83690eba41b26fcc75d016e2a746698c4318c6058c34882b91bf21f5a8f4cdb513ee373c9ff83f5024202849b8835d23d14dc69ff809126e20d2c621537185464e649b887e0a73347b4607537185461ecc6078cd3078e27826e7cdcf1621209e50788271d05233e29f88cea6cb18fc25486bca527066454e46098c1217ec343525f9bc64ff2660c7c50ec208a466051fb814247a65ac8156a3a30d8c4e8424d849a3312829c07717f6057a7dcc1bd1f7109361268c8c9e57218430a4e83875a506a6e9c3ad1eae1b84a134d819eae4d94507424d91da09346c08dd31b9e2c44737cd270152258e08c811f123e034a23ec1eb08fa22a41b189629ba733dc67a8c0f1d06334a6c0c24d0d122efc67a875b17ba0a8c821424d99ea23b41268d811b9e2c4469383db0152046408f93709b9f061c54e4963814e028c4b1801c9b03303c14b875d19a602dc6e94cc187824a4a4dac0f3136920ae2d9858f81362322126ccf511da334c4158a9d17ba165c2518451054619c40368469030e20443f587b1049a0de45888da30b1e318a612c34b184920ae2518451181e2f741d28671153a165c036882b08d119561a5865496b303d407d801c936b1b846e749ab85520a5c599498b871a0e2c1b4937291db27dc9d281ad11d925e670f80c11d1d23b64ef89fb11da23bc4fe8989136a2792476cd330b9123868e888ec901723844bc8185131517268e788ee88c7167c3a985c8876718fc87441ad96b202ec9d283df13ee0ecc0b881ad0f261e5c4fd89df1a66228c050933312f6134c405823b13ca26244d880b713fa11442518be90cda0ed423190530526269458f81c91cdd202e69984d30d1226ac4d689b1016e2fa4146903e87670ecc1dc898913be27ec4cc89e50b2e36044fe866d076a330440a8f2b238a08b419c8b831112222c3e3880b140a01940b6918104ae26f40dd93cc9e5716cc4d8809b23d136064f285b3094611442c288950ea626c433293cb17d2026c92f84991e564e3a1d9c9fb13be47ec4fe89ad13ca16541d98b831116202c6c0806d131147ee2c28999135a4e644d84d8193562812660d10d1c952d669d289f71b0226244f889fb13be27942d78b591146134c699809113fa33048f44b5993e20ee44ef89fb131227942cb899927b627f43368e4b1106222444588550f9a1da44058a0500ca056c31f8b590a7e47ec5f489bd230226c29edc99913e227ec2c29495136202dc1e88be9027a270c38681150e023ea28fdc6dd1a5e1cb44e1833927b536069d289f71b02277c69984d313f626b44f28989136227f425183b517d247ea6c0d3a513ee277c6c085950e7227ec4c489ad13ca26ac725806d117136064fd899913e226b44fe89e50b6216142518d81136113be26a84eea76732540ad53a5a74a273a8fccfb502fe493c1c68133025a47e29d2d3a527654f263869046a74b27ec4fb93c927494f3e3809046a793134c4d884d3016e0a5c5f48e9aa787208c50753bb8b5e4fc29dbc4b50c7e1ad217bc35b05ed4ece90f88ee8b1f0d0c61244658b1e114424f8464a74b26649d0c9cf030e26229cfc34b1a3d4e669ca89e496b316bc228849f16b148462dc9210a72b128c2d98d80a71316d44f853878b36140a9bdc91f04b54dde12a8220a5a74b4c21845858ea616129bac3c10ea24b9499b42e385c64cda98fc3c10cfe180c3a8520985fe03621b9c37524120dca969ccb723e94aee5f489b09a6b34d4a2851f58c62494c13f42fda2520e4c17e4ddb8e02376a04cc09923e9357e2568d5e956b2b2c1518ab4a52709649e187509b2f0f2c1884ccf8942333a65dccbb19c5333e25c8cce8133069c04c4d49877a08b46a48d9681330264969512b8e022d2a465ca4311962a2228cc1110e02146287dd31f1085075e1ac82bb03ad0266949937523e214f42d481710b121dac2dd83d503362a8425c85bf107a210c42a87cd10ce4aec52e8111013210a6054931481332a242288aa10176290c05b912b0d2228dc4ee84950772026421483e90672297438687010c2a411c87d8312a57712e454483d502ce4ddc95d8a42a6ef44ac3488a3707720fa41af861514514aee33b8d270aea233451b92bb0ce20eec1f4835f27e628a29bac76b26e9215e05483d5077208b48e292230f864ddc8b6916b10ae085c4e9537988e6034a29bcc350a6e33329bbc0a9257e349a9bac19b152d226e2d4889a94ef12b453b424b837a092a9b8d193123e0f048b6898c8ed71dac5984c8f8ce2323a9b1c5ab18f91dae95985b90cee1daa959d29325654d8655f8675162548261eb9208a6b307d40f78370a66b028c053801ca64f2204110531f90ce4fca98ac4cb01b14c4e25c8558a6233c6c52948a18d220a3445053079eaa2062980c3cb11091ebe1d8806d0ce21eba979d48d0c29))) (q (q (ReplayFast.packedGroup 6 0x239c3ae81a1154229741d98a970e1a1c0405b8a891fdb1a4487b43b395423c449fc80b715120e2c1c086910c9e29d432883b29fbb14ec2a28a8a9faf2f5c3808ba49f6332fc3808c529f5b12842df4fa98b562a22452c5a911493e3e04c89888fef0ef478893f900fa073c3fb4f8599b21a4467c4f739e2203ec76ac12302b13abe04c89b09b771c046dd44af895e2a226fbc54d0a8a32926e9c75d108936d60d48b469aeb4d1491f4d378dee33ce01580d29937393416b448b85720f2c661848a981734bc3ea8728976b16847d649ab988a0b0450049858df636d216dcf070dc603cc16d46d78236508a319c6d71ce10bd631982f492470e0c955479f801a00240a146d79de2081c74446338c6641bc76a4633888a112c75b43039daa3b4c2218ec285eb517c76942538066106a0fbc00b0f3d06b666f907082230c0c1e081110d02453c4c294990bba0e340d682ef07d106b61818111130a17741178231071a0f04040868122ae1694a0b80b72932453c0d6814519e64b8406980a503ee094c42882f525c635ac28042f586be509410e821717ea10cc36b4253828a327c77241f7820e00c427e83fd230a15cc0be41f18bba0e341e083e883030374903411186060f04399811119e6059c0f8822d13c602a41ed8c9b1a12263413d8d5500fa247c31981ed009a23540c082e30ace51b20f8ccf3022206b40a28303130a50840f88f1b03ee2244a0b80b7250e3dcc0a88fec83ef0c0c1e0898519e60f541f481111e3606b40a2942103e2059c39982df05da07dc97280f90202094c9bc41f7a82e02dc0a292eb03ee0bd49438faf16f608443288ff085eb505c05b92871fb90af603e8bb483e30f040e38365158e0bd403e82bf057a07c215fc36526e60e3488341f1820a4b943778ac71246247c15f88d503e24e723a4c7491356302c1478b768e932fbc644829316a50446181811119e608b40b389e30152326c693916d03664d72088cc43035a04441818985028a0f043998cf5153a03b4a29816707aa50842dc80b71ff620a48a2817d227e0284096897b123e072412d874909ae041c670854b1f0904460d68d37016e1c340a28cf5153a318c6758ffb01da4bdc0888f8f1f5235664ce86f69a6f261418181ad078233cca0193ad016e33d46078ceb16f63fec2a18293205d33cea2981ac99830024081430d8cca0c324ebd2390b0526166469293035924760af82f102b12056092811b123d1e261778308893317548b58d20861b1b4496e42d3809a057a126c5a326e906b60d6830301021a041e091571d5e27dc67a8c8d181e02dc7fd92d125c2526448e836b263a2dec94382931fb906b60d682d3060639bc7d8824d1a0e1ffc5bd8c6319ea303c97b829313090b4e7d881ad0606093467a82d327be0d9c8ad8c0f07e2262c24c42d386062c44169807700ca2a74662859719e633d46318f250782310c1d682b90682374c67085a3061a1d446698d370f12303c7fd80b70136232440a8781198205bc6ac80eb1afa02e23c4c22d1eee4cda186c303153a310c1a080650572374c67085a3075a33142cb8cf5078219941298cd3140a1f7440887cf0f1234bc0b78ceb01d6135c3d2850085a70c0c67a8a9d18c60f0448e8c4305a60eb415c834125c2460c12d825d06d6303c98e822916f64a1c1498d75061924768c08367181e0fc4563849996f60a4c4eb42d3860606dc1e082d3045a0f4c7bb912f04ae01c40068df7058e45b46c442d398c6310c1a082b90606303c54e8c43075a1994662859719ea08ec6698d371ff6114404d84a30932205442a87c50fba21847418a05271e4edc30a816d123a0b4a7e1ce831f731dbc3934fb1860606b475783c125a23232788d3fd1e2211ca757ceaf07be0932757c30307e60f7c3ae48e7a7fe04841fa835d23f5197e32f88e69b27135c92f4b61a8f22d826c2d1f523652d8604689451b092cce051910085830b0407b93848ec31d843e78dc088530a24607430585360a24599430399ea2f74182829f1b260c0c1dd84291eee4f7c62186411d5e19449c0903516c24952757c7d119b719448bc4aaf8df6034a182cd9306060eec2148f7716f50c0e5ee8c0f0606364c214830506ce4c3414689d796f6318c3208fd7068a275a182cbdd060a303a4c2c7ff016e3fec9e443059886364c1818429060a0d845bd83bb016e3fec8028b610fa2377492d478d8c820d3c7d8430597ba310c1818b7b037a19041a780b71ff641849a18fc2860710a46c983bb06d64eb48ae83e907863c945ee8b11181e318c54e828d04560ec405b8ffb19a634dc7ff8d9501364cac181830502e910a66c983bb085251541ea91070f1a43746cf8d271e3626045bd870d17ba318c14f864128b526068b191c313011e366c9842928aa0f5488383bb016e3fec3c683e917ba2dec943829f0c823f7481b862d23411e366c9945508520f5488383bb06b21e347fd80b713ee26145bd4a25944a2682519ceaf029239624c2c35713091e361ac82bb11e2192c940862919b510a6a2a878d1b3e10a4969870d18c6334c6758cad25ee4d32214c78d1a4e02a421483f5025641b23c6cbdd1b262abca2a80b718863fec4fb83ab18c6303c54e82b9051a08ac3c681631b2a330c99587cf012228cc4148cea955f364c21485a507764eb49df80b718863fec6078b7b051a) (ReplayFast.packedGroup 6 0x1fe6e9904080df284c6e98a0a80ab349c05491c6807f07c401f82eb0e9d00fe175803f03e2026490289ce807f0b241758d750b7607c447a80a91a4e367c03c845b0176098c3d181cd02622e2c00f807f117a4cf43ae86511ebe3cbc84d90cf00aa00fc04e87790ee601bc0cd81a1139a18fc4e241cd85920bac6ba85bb03e223d46cf889b0eba07346e9920f0cee25942df854f0a7627220e6d20f190e47c40e64965907e44345d98a6d0336273a33bd25d0336273425689c6877f29dc4b242eba2122d7416481d71a4e046408f80a920da2d74164910903ae19dc2ba85670ae202a41ed93f902ce07c41df8af103423f7407f91230a060b84175839f04662d840694af18592075c1ed93f918450efe164910903ae2d741ed93f90cee159c44d80a903e216ec1df923b15e246bc63b81a115052bc65d981a115e228b291dcc9303422a8a8d7c8012626335a578c1a115e228d28d5c66527e544263d181f11fd92e163cf9479235602325aec1f113032e145ae41f1859207c46ba91af1e363fa48848d9f1a4e0edc86e8981117a48ec0cd923f8e1a28dc5148aa114ba2a5c14f92eca4771c344e189fb135a26944f88701053e36426afc967125625cc6af8974a35f07c4590518581322662884c1f10f46520a7cfcbd520de1ce401a852d111a203c7cf853121f725ac0cf8a909f3f16a487d4c6d8eaa2b6236fc19f12e907c690181f08a7341bc2d4853913c2067c26285bf108621044338769098a2f045418a290e020d142d286de93c316a44a1891b09821c0463645398b5212e47cf41f185924f7c0f885392212278229cc53902b5442698687a3162a0b249ef83b3051a07c43d1850b0e1a4bb457149e1859227849ef81d6a1f713042df4bd5946e067c49549e18f462b0a43ac87528f91e8e884818f031226244f09109230a16ec1b387a317aa0b249ef925b076512e633884b921f616fa5eac189146d29b6536852d14d51e8e3d1838b06112f4e2a68a749783250c0cf8a5c8ba72f4c2e98bd488af115c5e04df98b5a48ea304c0a901b2034c50084ca877f0efc3ae8df90c121d2a7cfc91b033e28a2288cf9f206614448264f6d85460a7c48c41f583ea3db203cc2330146115403c8062a1fb036406d80a71401434687e86969a6b07b402946d38b1a16244c145e3a8a234d42f186d292ff46c495142a185422c922e8d1af1d410736285870d244225fc870413182620d6ca0a413183d61744098835b025608cc0e6801c8bcb4aa42f2827e9e973d2c86886a50d52431a868d0d10d5e43226d0c0d908f6034a684c29f1255179613d916d22d618c42f2498d81520f6c0b3822d077a36840408d0913191dd611683bd0ee9481e4fd84ad13c9464626b9190a0df25cc0cf8aa09aeb075c9594af1897235d20f8c1f103ae2c2c0c48a9683e341bc1d981d703e2116c3b583670b764f94578818908b61dac1b383b7240e4b441f883e913162a846a9ca5d14522a24149809b1aa5481e57881891542062451b8189272a2a22578caf108b627843b54af188b61dac1b383b715e24b441f883e9131647ec05b8b1515c62acc14983451ffd2bc622d876b12ba285458a8ac3160e15143d741f1a0de0ecc578920703122a0c4f0923f03120d9c94981f1146d4a4e4ae925b831249561e785ad15422a4454485450136219425686910fed48fe0c981891205481e57891858312063c4c44af1a0de0ecc0eb9185225e2bf41b385bb27ca0d9c0f891fb12ba3c440ad8b1524762bc42a6863f0b7e210c43386bb051a2b0a3b3c7670a5947ee58086911629467e676815ea30b075ca41512f9226067c50a506fa0de44260c4819514dd41be0eb8fed95de068450a4f118b1a161c5054d61880a46124b2c96514fd34e60ca8a1495e312b425f8af0957f34e414b8289157d34e6576828d157127862dd94908767075c56781891485075e1d981d713c22f9c9018bf298db19041a285bf17234e9c39549e183ae467a450d3091a71219614689e090c317849b741d783ae219405b8b910ffe30d46238c3f0d2221845cd83b91a0e4b445a28c190e1a0a4c9e74861986a311c34884ad0b561ffc61f88a118920eec29d915d168a1854430886b0f662034138809127fe30625c8c1d714a6066c4de4a2b8e02306243ec5a91456293c528853b098a3582366c6cd058d01a60348067172121960eb83b318411fde40687b88f770d149c6426f9036158499541d78766075c432920311ce31342dd8c7d04de1c3464387010eba324405b8fec8c9f1eec43e426f98fa0f2c5378f1127f24ff41c58381012231bc3278b5703be09bc3fb8bb284df1634115828704de1ee44079070984714ec636486583ae0ecc9018864950b1c044a14865929e067c9018a6e901b203c40691090b7d1e269e08a8483af0ecc837912f131229bc1ea91070b7602645448a290a9e0d5c5508691095a0a4c3208615184621844328aa30f661da42d287890e5a28dc368827103ae2972897d06f225d46863488c7ca25f4b0c4c4506f8b1a0ecc837819b139e0f5488389a513f60a4c3208be9095a1aec435880f20e227623c4d14f0d021e24a4c50718b56129c950506f8336279257fc19f15fd4016077896a876706841d98a529b770d0c6dd43b387663fc60d08a429b6b108c84d43b3876636d253bc96514ed0ece1ef85bb241e)) (q (ReplayFast.packedGroup 6 0x317c5eb867d22ba2dd444881d507c5042e3ae810b190d11ae285870d0b520f1c01f806b00aa02dc0eb85bb09720eec33e915d1122075423581630b1a0eb426a8c5718ce2d2c29d84ad0d224bcc2df44d585720f2c29d870109da133c5f084d516fd13b61e582b917922da426ac22b037a35c43b044cf87960ae42d484ad0d2216fc6fa8ff3107e077c6618b2888d711ac51b44b98a161c343ae8c9118fa12e462643c780d601542dd83df0eba0f1c08584c583422a5a085c7330b42059c08543c7816e142c38685bb07be1d741e381a115422a2425cc6910e0243da257c06b00aa16ec7f884af09721ccc2d0816717da1d7408544bb97e612e63ff8c08895f01547f8840b8b52075c5218bff17e62fac608858d077612b429d8701068245742df8b3710821904977410b8b724fe409184d70a4e490c8dd83810c6a042a1e3c1a114b9073637081cc84e30f1c521409d895e240a037c34f26bd01ae04e90fb013a01bc46e806b033e1d3c4c087ff12da16a426a827103ae03cc20584b907ee257c25d84ec8973067c4c087ff12da075c25c85a909da12841398940897309cc49f4271813a01ac0cf89810e9e00fc13883f70d7109c604e806b033e26043ff896d09aa1d3c01f893b01e6102c36f806f11ba027403589810e9e14e2035c09d00d626043ff8a9680d701ac04e806f11ba00fc2d48531130209c41fb864e84e3075c29884c480d701bc04e808b0b7619a4138896d113a0bec03584ce84e302744c085f3013a19a47ee889b007e193c03788dd013a19a47ee82711301125629d8494813b02742fe81a109721de664187ff19b912e62fe81a1013a01bc46e85a90a1632f46418bd1258a33344008ce70776457467284b916dd17f6548809d80de237404e81a10ef217f43d187ff11362f5c65f8cd11ed212843c0883f258a16fa3d1c7ff007e30fa276c53109d917f62fe85310ffe226c9e1883f073a16fa2fec5310ffe226c0eb8d270152368c08680d9093a16fc41e88170bfa00fc5154779807e31dc5d98c211ed24d8c63e8781094220fc63585be813b01bc46e809d0ffe2a5c29885a79f522a0c51b8a8910022a8c1dd915d154212e4514426f8e02297204ec06f11ba09bc04e9403152e44842d3803f14a614c433bca83146e29bc5448a43094216fc42487eb273d027603788dd04de3ea401f8a530a8a027219dc5a9013b2a0c51b8a5d14de2a24521833b0942027468f426f80de19a40548a971f52237429880d901a6127403285bf107e1f745418a8908ca29d2037d13104de06840cf806f0cee1d3c4a487ff0a7625b23a7c19f0a621ca64b687ff13011ae63ff896d09aa24ec079840b12e919de137819f00de25ac037826f0cee26040cf87ff12da067c2d48d5e8cef01bc4c083bb25a201bc1378981098219da29cc19f0a7119de0cf87ff12da16a42df883f104614e450781d68a731ffc138896c84df2a4413787ff1fba14e2327c90314a62a8c2578de48a7309bc3ff8a9704de14e42f9c3d50b76161e1b083088a7309bc3ff806f0a723e7c551453984de01bc13881d7098b16a44818bc120de131437083410e024eaa138c3bb1eee14e45ea426f80de26020e6c3410e5101be03781cd00aa075c3ff826f0b0e09c466e8ce7258a316c24ac3411bb509c607992c504e2317c6788341272d09c607984d5081609cc634426f8ffe125402a81d707760fdc05b915d112209bc3868cdd18b633346728b6f0e021a446f6426f8a8a226c1378bd709d233bc62f8b7504e21b84327949284df19dc2f98b6918ae0cf4137467784e6319a2f9c4ad09db16fc9e1883e892b015460187ff00aa075c2c38c0904e62faa0e6c06f039a01540eb87ff092a3f742c38a9109da28da2c3c05507aa0d8409092d10706449c82d44ed952e2a8c52e86e306821c0443a449580aa075c01f85a5077628dc05b915d277e0fdc448846b95122a845148a5d0d220f8e0de81df1f5d073602a8a4280df01540e681d700de06845f983e31906500c0d080f31926321c29885f287c7075c87f81a11906058c6498c4d17661cbc78382eb87960ae46d242898512224a0e6c05500de06840e6427385720d04413426f8572209a0e6c1d7039a44849ff94030ae602445f9936318fa320c6488bb3190e12b40798691051a14c426a85bf101a20fc435878110461ae47ab84ed0cca01946b041cd83ae0eb40b18bf3039a4ff49fc809107864d8c63e8c4d19222ecc25682b90d220a34115826e839b2fcc6488bb3051a4d8c1d6816318fa320c6268c911766321c07983cb057212b4348822b0a6213542df883d107e210c42a87d71046219c2b084ed0d76125421e8c6e813b11ac2df406f80aa01bc9ff9403012229bc7d48a91151228dc5508a43152e08ac25682a3078e1a4429887f704e501be02a806e80ff0a241478a1680df2a4453781d7074651fc7d48a89146e2a8452e8a43095a0a8c19d83e30fc21fa43d9880f10ca16fc048853127fa2a5a01fc03f0b1a1624037809d00fe4aca04ec099130501fe0378b21059201bc6ba809d007e16342c58aa301523684972406f807e1634164806f2912064c03f81d7142901fe04e93df007e01bca4481a900fd01be01f806f0263162493a406f859201bc0eb910880ff16ec03f409da26200fa037c03f27be01542c3858d0b1616ec037819514ca) (q (ReplayFast.packedGroup 6 0xdfe02a837f16291456113821f0c5a467402480d30c9219f4a3c446b877619f40ed800b001200b4458437f8a2a0a242d1819507760c441d580550b762854567816304560a34235836b275a0c2457183c306820ae46c1837f0fb21f1c3d687b7193647a43688afd0ea236840488865160111ae02a81950512168c1dd8311007e11aa28ac2890b4606541dd831100aa00fc7bb846ba77e2c5466d8ab2851311ac0c48289146d11ae144846a89db0d840af44eba3f62b3a123c4eb048b091c1228f0c89d73f2c349902c89ab036c06c82d5a33e0582144cdf7007e015416a85bb0eaa0a243468f030dba1b846734289973a3124623852d111a203c19d828885ab135416a818915410b5626a818909aa13ac0ca83bb05aa145452e42d595221b8416a8a291eee13b216ac2d50ede524a275c4d5007e13aa26ac055032a0eec01f8add0a624eb450a8b0715662bd407984d48a6300fc02a8f1115ba2c1c57183410572285458a8e830f92203c19d8b008a2b0d8486e84eda4aa290a275c18914a51356370834f0c8a3ee49f144cf8dc20d0460544c58cea323a16ac3ab037a0b5225cc129224d12be3c38c24878b0f14a4344a78cde332219ecccd0dc630d216ac33d05a9128699a80d283c3057c06e8108822b059408a81e08583190c3b3411b82360b0224dcd2f0faa02b2243c16b047111ae02a8ac28623015418843e3957e2ad219dc5ab09350c562d58fac862300fc56e419580aa0654537818915dd06560ca8fec861f04240b4923685132b440c48a48850f11dc01b42398b42160c22a8bb480b3135c2dc81230a4e494431a81670e6646ec22988512936378c18a92130702377202ac05900aa08e43ff88be80ab015402c87288493378c3c840598492067c02c805512a216a451b8aa115122a0c29d8589245219c4339424980b20154a4489510b5225844b389731256092422886710a7613ac2344249a452258202cc23907aa16ec2c3805900aa2f0211cc0551301016602a80590b1a067c4c083d5060244ec1b5906f0a762782056c3410e02233a035d1d51235016602c805500d61254551406b807e21f447b405980aa0c040358167007e16ec39980ad13020f541dd82491a820fbc3a2848728ea1c4408c8239263601642e7423987aa002c11c8cfa84930154285830113020eec7bb853b247d08e608c811f0ae22ed2056c7330a160154180870d00d616840b3803f015a09244c083d507764984143817d0ea250d42b8867904720e7c16385e1254613fc23b84c11f4242b42879090849302b439983010a161c342d0816713020f541dd87510492173c14382890ae25024a3491148513168427f847709823b72143c30104dd09262d0800b01fa104c6f78cfa815b16842dd83db049205f40bc8571015a02ac4a2850709a2104c91980c9120509261ed87330602059c08f811913020eec7bb824914d2173c119839f1fbe5072124c0fd082614120f0c3cb057216a41a0853b0e02122c188855f1061042e406887a80ab01ac6c9810b00aa11ac18780558216078402a806b007e12840eb82890b52162c19d83e3050e092463e433b98a60a1c63b42898342078425081d70b160cec5218a3704e20a22250c10b03c2015401f8da307c716a42c58c1918ae314c124c4a11afd042e12481e100aa01ac6c9803f152e042c5eb8cbf0fbe3342124c1e1049212540eb42498152078402a803f01b2127412483e3092a2e6a1f1c5a90a761562124c495186107860358d9303c209241f1846b98be0a1c64343e380d6364c262824983c2015403585bb07c611ac124828718a62e945f5853b0f5e319a143c36113a109261f185bb00d60784253846b03ae0eb42c685a900aa31345d98c7717e6474429d806d045631f45ab84a1050e06f42df87ab0491129e0d083e38b52078402a803f1506294c52e833b0b12368c29d83df0ced07860f0805500d6364c2dd82eb07c62f5c65f846b09d233bc66784bb23de21b48f443e383c20c3e03581a105d7364c54b41e185d600fc2dd833b03c22e6c5f18bb3075a11ac18741e185d60cec25384af00da075c15c83b10b1a058c180850b0e1a16a40f0830f182633641e5822b09420d0429d87010b7e0f8c41e430f83ae0bac19d858d02c60c04285870d00d600fc2d183bb22ba02dc2058891277e13520f0c2b90b52231463e8bf3068214ec38084a108a20f2c11585bf107a20fc42087cd102e1f5c3ee876926d20c3c2af873108d21cac0f08515084619aa257c1d705d60cec2c681630602142c3868055199231dc5fc83bb1f6214ec8ae8cc7016e32e444884ce894f16ec235cd270232047c304433b80aa2a0c53785890a76169a175c1a107be16a41808055007e2a0c52985890a761c0419d85891a4e0434544883b09424b3c3e9410b83ae367c61f405580d600fc02a81d7078e042c6c9846b18120ebc3978a9718be2f5c9d7816305d511ae035803f00aa075c1e3810b1b26226c2c5849518ae35fc2538c50878f168489093ff07ea04848e88573014226ac1608985003a25143da410b80d6042c1e38d9319e10f1e02a810b1826075c285870d15462f8c66c8c6902c616341d6822b05720f2c1a087010342324c1e383e38f9a1f5c6e08da906d62e021e3c83d20e232ca085c4af007e01ac02a81d70b760f1c2358055016e042c3ff83bb09d2) (ReplayFast.packedGroup 6 0x1a04242439d865a066c550432d80060cb40eb89bd007f02644c6803e865b0cb400189fb13ca162c2d484ad1afd0dfe04086810782455a196c32d00060e742c683b313fa0eec001853b13f6279419d8843100e481c28589d906fe18fc21189c3089a0fd49d68405086619442f143b38006273a1cec00313110cb6001920483e3026400185bb11ea280c0f881aa862b162c9d7888d101e2a248388a7483e307c4040918085af06ac16b818912f906864f28b2b13b1026604c800303123e3a04cc0030132461405485bb262902660019185000602640d082d685d748844f841a18342000c04c85a705d602642d383d50ed616ec1dd830906723abc19689f101322fa43b588a50b76277c4f2853b062a203c41e886b0fa6215430a89dd096602449d692611386488408682b91b2d0cb604c89fa8623058c24542eb8a2a1dac04c88a50ed602644f88d7f13f90b5e0d581d7131d0686001809905ae06844e742d780063e3a038c22d07ae06cc03880a3014e25143bd42398c8208e215fc4bb159d0a262d48d7e80070154001832d0006015414483b9291e056c6288bf70ffe457405b8c290e1a32a44488b5f0e0237b2144c2eb0007000c02a85bb057e08b473782890772523c9ef852d0bba062458a8ae305ae2b7215fc289000616342dd854d057e0c443aa8ad907e20d9c0c4855886230a2415f800306220e7431f84bf0a9a06241d942d783122bf431f84bf0a9a16341d6834105720dfc7e18b0b160e168c26b83bf0da21cb4439887b0f8a1f7440782d70b7e03ac0b6855b118214021dfc5a30a063c7427f43b380aa523c57180030b1a16ec05b8df909d616fc42188670c2a1ad4559866506d6457c56c92e11316020456e84cb234d0e76001818916290c460c48ace857f153402a8289291e0ee41ef80030b1a16ec3ff83d52842457415f80b711361c34184875511221944052833908660c441ce84bf0c7e16fc42087690e5a1b448a784cb200642c41348fe6873b335c6338cef16fe108c32281df1fc90c4620584ba85130c440018055034206247f68c9305122cac63e431180aa16ec3ae83f3073a16ec3ae80030b1a01540d081891fda3244144863f062231341a082b906fe3f0c6438d930ef10c4618884cb0ca242da196ce6f02b50bae00181a118dd0afe4b1926081af0d74196400395420bac06b80550006523c15f82eb01ae000c2dd875515b22a8c36e93af111228a43b48bd329250bae06b80030b761d541f8836714a50afe52b8a5b1656295211cc53b0e022e4418a40d795420afc17580d700aa000c1d98239077e02dc2d6948f0b76290c52e8a8906821a4404d857306d6132c82843b380aa000c11c8a82857f0bac1d980550006035ca478a5322b60d9c1c582bf1aa508e6040914f0d02526411c82ef25c10bae00180d705d6015411685dd07723ddca4783bf0a8a08b41e983b91eee4db49ef948f0b4609343328745002e01c446980e70146029c4a285028a8b16b45488a5d14521b842a293c1274e524a175d3df14a5035e550805500060bac164858904722a0c50a805500060b2411c83bf1f5216ec6838a43151215cc048926101ae047c08c891e8ae71a4446488551e5628a211cc7330102453c2d28681293217740db80b725c208bc1b592f51a1e1944069800d001235ac24480b90ae61ffc11c8fdd1e951626a47885714290f0e352902885d70a2450a42c187524e4a001c00314dd09c603b822d0abe2fec47c910281af132c06b40039a7229bc55080551cde09c4144800305d62a0c5ad888f0fd60d241608a290623048489342eb80aa39bc05b8003077e0a242dd83c30eba0c4432a82eb00aa3ea473787891bb2290a188c5891f52367402a8fa91cde0a2441e831110aa4ffc0488a891192290a32ac31128062a5a243c4871769000e5378d3908b6000a28cc5430a310b6e1d682da857f0afc475464f9fb22892171c39305c513be2c884ee8c1316449cb43158b120c521e2c3a3078917f60538d348be70e8c32a45a793b623b22c3cde9193d157e03e87748a2b026436941ab859235d2073c0e70d9902660a2809880eb0c84882407382d237aa001c0551cde05c404083c30e7202ec11d81450b761d6c05b851514d606ac5318a390f261a443b98f3900ea000c039451595420f0c39c85bb0eb6015473780b714863764544446b94861a4454443c388d6068463b81a10786324a235ca8315460f0ea098054862321243f582c194de0e8c5218a5d052e0f12144ce6f03ad06568b7852a822b108c3ed4055822a01540ca81891585065608a8a3682cb019424e80da822b0c440c48115150e0c4208ac1950b760b0463682c1032a0dac188828900aa00fc2dd83bb0b460c249d690dd078614540dd888108d6161c0c48165149e319c54a8115147d05960b2855f14a5161e26b8161145e13fa2afc3ab1506290c52e867104560a341a082b91b061ea2160c311031228a4144803f03a600fc2c382c10ca2157a160ca4f14a2286c522829f097e0b022c3c19506220a2401f83bb0b464efc0c48a530ca228a42afd1791541156656e8b1715661b7440c8645069e3d52188c31100aa44ba298c9271df50dfe2a684bf0b524ea405643118622015458a431186fe06542dd8c6d06fe0c4402a85308a73220445387d10df64b5a298cb1712d22aca296c75526a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8e67783a300e233e2139cc6904e6339a24dc187162d0e8e00181ab00e233d4550914911122094507888f0fd6220c0b1872f0a9e194c2698dbd04cb1f341a583a31806316ca3f91ed0e02099223eca911b7629720d5c071189230fc0018c4300e2294c22686531b7a06aa1bfc4c9072d01c6001811109de01c4529837f089b061c56e437f988e30fc68e86531cde10cc386834998322f9c05b8c2b186a1c04348935480e314ec1a4837d00060444326853b0a9e0dfc5448a15150616bc1fd8a4300e2297424d8a7487f717cc6a6858e86ff0dfc03881870e1a2b8c3808b0125a64d3457a437f8aae17cc3f38867030e2c041fd8af4869314ec2a7834906fb2a5c0c38b0a869311342ad837d142a2a441e485350dc2133c52e847d14520d244d188d086fb0dfc1a5818702c62c1c5808afd141e164c413845110420df49dd455b9486155e0c38ace889b17cc3f187e71046219c2268a8907f629d2226ca0f0899153e58a8187154114ee00181111a3a194c737870d0866073429d8cd11952302429ec3fb1a6217ca29dc0b70a762fac5fb935717fd14ee14b85f30fce1f9443387690a7631441fd8c568a771c040568d23208d07366778cb118ce4d5c66b41b3836629745218a91052e07320d9c1b30be62fac1398c0283671f8c3f288230ed2283c62d80ad194901c60d980a7098e01c228ccb03030e2a32277c003022213bc68e865308662f245eb870d17723f5c9a644ef9586061c51b44c189822b4c36d8ada89831b7455644ad895a476c41b90630e3a43aa256c6d1108e20dc866872320c912563388ae4835b000c34681ac8917000c6564485890a2db436e8b3c890b1b6c3708b42878b030471543ad816e3bba19dcfa702e63d82196c5e302b50c56001944d02610c36001904a85af16dc41741cd839a268c1e24289800633da11cc00316f507c60018b1083af000c5ee41ab987636ec60c41a98a6a47dc27741a78006310a0d2c00318c5068614c8c90833f000ca26419b8a7e36b20c9c0032605063e337866d174d06260018c0e8263000c4b7410ba66251da04eccd712ce130c64e409985720d049e9406b8006334a02ac003191900fe63c80038006483c01f4003807e06a40018b46807f00fc0cd8055013201ac0c48055026200fa035c055007e066c16b81a100d5026659080558132015404e93df1a7600fc0cf8003166225b4035810b1275026604c81d7013a01541dc92d1007e067c0018b3112da01ac085c49512850266085803e80d700fc0358aff0336026409881899b3e0cb44f84099807e01ac57f81310312026401f806b15fe066c19682d7075a26c44fd89e513e2481c4d68be90b56500c414822b051a270c048848a8133066c19681ab013216ec04083b9284248b412e822f13e20ee48a2942517e9062601f819b00d6273a098c19b257901ae01f805500d6062404e8d87238a4db469d93df026106260cf80030312075c489406b807e0154164806b013a361c8e2936d1a7604c619c8055045a16ec3aa9431033e000c598896d20de246c4a189610472259a035c03f013a01540858d070772000c0cf897520de246c03584c10c82067c0018b3112da14ec2d4858d0b7e20fc42188411046219c3b48a0f0d7a2344186896a8217067c0018189122502760018980807f00fc04e81311642042c6cf87390b761d5445e8eea826326240c78b21062a075c0f8410ba582262204ec03f14de042c9ef80030e722cc401a85a90b160274529410b94de015401f81310772000c39c8b31006a075c08592d10e1a09bc14480cd1d3d02766bf8003013904c665a810b8006240a01fcaa3007e064c0d280bb130241bc4c4809d142a01543ff8d07152e28a415586410a7604c4340914f0da22a240858a5d292621e443d8867101e1aec19d86912262290c116824c82171ffc54b853b0b5201546838a291a764ffc52181d701221a4408588d0826302ec4c081a51312064c50a87ff152e14ec2d480551a0e28a40988a830b7e20f442088550ed2069c52e826f0f75069e0d2898900aa02ec4c08d3b119500fe0d38a5d007e240c551800314de262454b8aa1031e520c6cf8829090a290c04880a1079625ec0018989151212b43488fa90132153c40687b910d6219430a8a3714521a04a12403f9206000c2d481a714ba2624550818f0a7a520c544803f14a6157419d85570a32205c438855a807f000c01f81aa8abb2a8452988410ed2156e0568a74834f15742ad9489154602640018a6f13122a841dd818f275a520c5148a89034e3c6c1bf80a90ca2294c5579179146d1576481800313122a5c0c794032905156e4818aa30132000c537898915420eec29e93ad14520d5c3208a89095a0cec421884110ce1da439686d1229e37748d58a36837308b41de8d490372095a2acc081230515365bf85458d222da2296c09b012623f2144c58b051114568a490f1110512fe1b883f0897718b419944b384de2a5a245c2b90796206c2b085630ab912161ea932c889b061c583440b870651ea202cf951f26082c7cc43f58e0231320bcc433267a012c0bc43f388660e7602580d2834f02dc1ce81a7065a066c29e83f507e62a8a1fac50b0e1a290c348826f21b10fce05b839d065a066c29e83f525e21a4453783bb275a142c2198651212e43242118641143d069e0d3832c8767) (ReplayFast.packedGroup 6 0x4b22253d1a521a1115e22b852f0ce2129a297d277198d149e516866f15010ace5608abb0cde2bea122d36115f1074651a86e714fd027e0b58169002e199404f80b1126a007402481d1028206dc1228921112a04c2122c3d3073209f47f481b7002e19942c0856f09124c9499341d1873205ac0b48245013e02c449a801d008e005c332838728ea09640e3810323ca091404f80b1126a05a40b5801d28ea01240258047002e19941cc838704b20f4c13e91c5275a087400b86650aee15f40b382b3112a23848b688630a5e00d49108de70d5e366a058c09f048a05a41c38167266a029c00793ad0056280492691e50ef1027e1228169070e059c1e9809f266a029c00783e9005600bc500877923ca340c92683590646109c2f8856f0afa140204fc38707a60fa400b8665048a0e640b4838707a6027c3bb81b704b2020c89684350076011c02480b103a20bb48f987b723ca059c40540b1836e020c00b866507320e1c12c81690afa4b8c08184271446340c2f8899a813f05ac0b380b128ea027a213c8b70f72002421a42458f760dac1b0839902ce0f4c122827d1a42012428484270c5a003c01780d502b509161c380170cca09143dd836b06c20d9c1cc816725b24ca40ad865103d203546c592e31ad209646b682430b4909161cc816707a6056c3e994b302ce056c3e487bb06d60e1c3288367073215dc2b780d525c61f5400480a70b8e171429382fb103a005c12b853f0282091448a47d58f760dac328816702b603540b4816b003a00bc00747d38f760dac328836102d205ac3e947c98f760dac328836102d205ac3e487d38092142400e800f005e03523e4c7bb06d60d9c32888bb01aa4b8c45b47bb87a60e1c1f447b9916e4f1c3dbcd291a1a082c688452782d215dc2be816b003a2fec02585268f6b3d5439d47b38db616ea0a7cead029e39023d8c1110ea90d5632a835500a91ebe088875e8b1f163c2d282a30b111d3e2ad8693030e1d3a3d5c953203e1aac35990e28f5346f46a78e6a8f47247c00e825b1be200da3c9c38322690ea600183a927211e2621892a92895154e22487ed1066154a0fac3d70e0e07d2001c0031a891e1e00194168f03000c7fd474980061d223bdc003250d044600181108ef3000c47641e9800607a23bac00319bd1dce0018f248edf000c5df476b8006269a3b3c00315911d860018c0c8e9f000c54d47378006252a2a9c0030aa51cd60018c168e63000c627472980063182388c00313d11b7e0018ce08daf000c67546d380062b7a35dc00315ad1ae60018aea8d6b000c58646938006322a340c00318e919f60018c888cf3000c5ca4677800626e2339c003186d19ae0018c408cab000c4fb464d800627ca30ac00313e917ce00189d48bbb000c49245bf80062e7a2ddc00317b516c60018abc8b5b000c5d745ab80062f2a2d4c0031341169e0018b3e8b4b000c591459380062d222c7c00316a516360018b788b17000c526458980062dda2b9c00318a9158e0018bee8ac3000c54c455d800630ca2adc003161d155e0018cf48a7b43247d184ea8a77212c8b745179f66447a277c0ff0dde140a257d16d02524ac224dc00311da06640c187bf15ca128c576446994d60634508444d94de063450343c9a42e0f22214c913142a067457743c9929e063448943c78006066447643c5992606340cc8a12874b08b4a1d91568747108c254908c822b12a408a437f8e6a1cdc2f6437d85260a3c4a6434b9b5619421a4c05f09f50c361c092de860b0f1474e42739a0e09be1fd818503e10996038805483674cf421981ada8ba056208dc59d1cc102b636b90fc80e3000c03880ad0236044461e8a9319d20d2c8a48883111e1f343f581871a3e2c246028da31a4e31740c99442823702b408d84d3187e30246778ca90a7a334208dc37d015b000c056811100e21d6423e81a70236368c0c9870d1e09046e001834b08fa04440d9811b035a0c341b183048367000c0c9870d0852413208dc0030696044411d83c719ee303c28b8cc4815b046c269865300e21c3413983490366134c329947f184a1f943b487e710ce0a8c2db8397093a132413780ad0ce209946b98c9c815b314c0568c9884df0d2c13788cf14e90d263298d1d08660732139c11b0ca61c342698d1d188e10cc1a441ab8dba16646d9411b80e2153c0d5811b030e0a8c580826515fa132457a853f09524072132c2a3074a165c251806d0ce2114423488110fd61ec4257411b85460d2c50a83c9184a1f843f387e50f661f3443387691a5e297408d8a910dc2066c53a411b82362a244098a4304ca132487e42659506128c3388d7314e906ae2268a5280e3000c1328ceb04ca01c467881ab074609941be84d30ca6231c2db82730b32224c14b8c0884e728f414b834b112622bc2ca8a8b06fe29ea132c00300e2099467b8265035601c424d86530b6e2a8c3ab8af304e5126e1328071093609940388aa284cb000c1d181ab04ca11f41fd9149111e1fac2f98bdd1cde303a23ec0031b9d0fee0018a9c84cb1cbc1d181ab00e21d5c1fd81632292220c444888f104a1fac50785f3030e11f432984d30562099223ecacf16022bd4969853f1b690fee038875707f6194c158847c87f701c41d18757035628542d8923d09922a245418a7507f614fc2118a4325a6426a267c2971485)) (q (ReplayFast.packedGroup 6 0x38fc1038e328fbb19b445c8e4a8fb7183c31047d99e523adc21c8ec68fab1e1c9de47d3a1e643a435690c28f9b46845f947c988e6493a3e2c39913ad02fe86290ed017e42222b5c56b24b11eee7bd924482bb03fc0ae478189ae04e4924919900e614042eb841a8ec3311c0788a8c8eb716d46e345ad8b1e0aa42b7c29f0b590fd62b783d507ea367c0bc80a90222023c06c80d3099611e43aa920a8e7b349c05483d502221c9e3aa830919560fba1fac1110eaa0fd22e7c693052e1d822b7c11f07f619540cc805489e341240eb828d0546158a1a1d0a30d5e427a08fc3430222047c3ff86690eb60fd63c08265816e3c0208fc343023e04443aa826485270a4c14685a484cb2b64a2c83f11b5e07a41fa411f868609941a181110eb6023c47384f10ade0584891815f01ba03ec08f933d0b9e11cc500920b2482492c450456f868604443ad88e709e2023c26594a9267a057a278c36903d21c341fac1930ca243ba1a1c08f025a0d0c08a82970ca6134c0d5870d07ea13a41e5853f25d90fd62698a3087971a4462b43a7a94a3a521a1c12d0356194c096811509a6468405b870d067b3bfc0b8c3f5190d043e25484b518e1023e0b8848b14ea0e9c19e8c51022a023c09688d90fc21f34087819913b1043e6288343021a134c091807119521c3405b8c290e0241ac087836916bd0cf624581710ca627640cc8a7482e3122c0968c6e811f122c096811502e2122c2db89b7011e3a6a188c5cb1ec617120d5d40309a634749fe81231ee6497c0508e5d09be007476a815f00620db411092fb0a7614aa0b8c29718dd04b608a88a31a6602442788171062218fc0968d07035504b626983110c7e05c41ea84f1220e34cc999812d1ab20f2c34680b718522bdc19e43cba666228c0528171025a04fc07183110c7e0f5405080911a6604542db81670b36032c0d582f907724d9c4d941ab94ea32746598bb926023142096c4d3016e0c4431f83d509e2441c6998115025a06ac57b868d020e15bc19ec1f31f190c460b883d509e2441c45180911a66045419e8311183230d4624930114a50c4608a833d051a134c05b81710622315c3488e9a86230cf41d5811504560a3426980b70622228c0488d3307960ae43938aa31f0a058c6ca932a8e4f0eac08a822b051a0f5427891071a661cbc36e873d0356220c3468d9921e10cf618887ff067a05c41ea84f1220e34cc51b8ba517362f8c4d681ab0682225c5e84311867a05c41ea84f1220e34cc1888a37174a2e6c5f18fd706821b744dd9148862304546999333021a0f54278910702e20cf418888a301221c9c6788a972602317a393c4f109a605c405b81151a664ccc08683d5220e0cf41888691051a228c81b8957202e1c3482384230a6f1c04628431199a2315c66c8a89186a2f2438083410e5e0c4219ec17107aa13c445180a5266616dc0b383b91a0e0fa409688c3067a166c065839f05f24d9c91c433d9a660f542789107284204b468393670ef214dc0b383b92666228c05283e91186355c05084590d1a05c438684d3016e04542db80cb073e0be42e180db24d21c9c7d8833d094642fc38a90aa8a6f334429b8cd8867b1a347c286911a460cf42a88ee68e4f3bec1e38f850d2219b465c43c7a08e1ac4860412d9a0e0f5488388a301420294999812d17ea06ac48f81c9020e1e8c06d41ab81960f1a0b8c4f106be228c0508d5b0b6e44840b8863d0c7e089c018815313b105c627893ad077216dc890940307aa441c6998171195227646598bb91856150c6db4171822a34cc1ea84f1220e16dc89093ad077215bca01817909a602dc39384a902e230fc5eb8cf1152e0a340d5472799a2279466c8c35179214fc6db456f9f0a1a446918be9186a2f242a8856e89e3045432884f10e4e1a445b482931d2d1c9e26980b70ca23bba278c63f22cd12fe30984be88cb147c6e58582874700bc06d42dd87aa0ee41f4816705ba49ba15fcaa51e2905c621183a309921de42a09096822b05c408a80cb057e0f1e2cd88a3014202942db81672806491c26b84c90b06116434d85e70bbe1c2c65142bf82e20f540bc84d31a660afc2648bff1812304c5fb84a9084618fc8458651220e2f9c88d86dd211d0afe0b88d33114602442698c1317fe30245fb85af0952108c5218bf91c9611448d14115857e1cbc0b883d5022a134c08d8779078e13c4232859117f2290c5f584511c96058ca01888327763022278cc03067e2f9c1a39107166e290c320889688cb134c60142bf82e234cc2698c1282e3045426989b102e2134c15f43c789a62ffa15fc199148505c62698bf2822b1194269817117fe0f1c28582bf0236290c5fc811517ed0f1e26984651a3a0f1c5fb8bff17f230242718653080e108c2198c0917d61c3431f870121421d3483b43c789a630245ff8d1d08662fdc2548423078d119626984651806347432984d31b2610cc3868beb17fe4d5c604446589a62fda1e3c4d31812194c5f584c90e1a47aa08ac45b078e194c269840708ca2fac40188730686151c31f81150e4e30247b98be688cb134c8868b5b1826208c3ee87c5080e12d4329859709a6167c5f58bff08ca4e3c4da866517ce51b4368816d09e117762dd81110bb91ee608e80f722310b4e16981fc8f6f193430a89690ced1606887830a8adf18fc6db452f8baa) (ReplayFast.packedGroup 6 0x27f2125c18301e6134c1e99495162d03ce05683611e36092c079837903060adc16782b501b10b3e15b80d9056e3c6c056835f06c2092c1e9949509a61274264815b091e0c5c9ac82cf24461a2429c42cf893a1a3c8d2861b059e0aca18bc7c304fe0acc347861a856f3c6c056835f06c2092c079837907a652542698339014e0f5c34782790b120c5c8b6916b0dea0adc24e84c9059e056c159848f0c350ade9238add0b320ed407686dd10324ce444682b70eda0cdc0b78f1f00ca3dfc6bb86b11f1516262698b1487af134c58a80f31e3602b41b0835f04960de418b84d307ad156681a86a3206d14e678d80ad06be0d84079824b06f2134c15a83d78ca20e567a5855102b50c5e07983d3292a02b41af8f1b072a13240688316872b3c6c2698add04960ed42cc86650e8222343b68f1b015a0d84079837901da296218bc689184e0e52167cbe523060ee4116825901a22074167831686f326f43bc84c9248e16641da89f103370ce436e873f13f622243b4819b13b107ce2cf8110815302b412580f30e720f5c0548f1b06c20d7c39c8755060e16241bc81f289233a2c75082031ce90e868b1916b03aa37121bcc1830b160b6c35a43078e7250aa16dc969092107ce3bc86770c9a1dac29c8fba81e7092c39c80ad06c23c6c083868d01e607cc16d8775060e0de433943079e361ce43ba868d06c2041c0778f9085b707cc0798f1b0e7202b4346824b06c2041c26982db060e0de60768f90860f1ce43468f9101de060c56942db89a607cc1258f1b0e72060c26041f381e63c6c056824b06c21de49f487390d1a041c3ba8677265e1c42079cf1b0e7202b4346824b06c2041c1af833907ae0f9c1838775224a22243e381f30b5219dc38882db01e6264c0de8d631aca0adc8ee876a83e702b412583071e361ce43ba912511121da4346836106be0ce40f9434d816203620f9c1070b0e1cb47c385f10c8a07ca183c0ad1e361ce4346824b06c2134c12082b509924d1c3bc818302b6130431f85512195090626983e71e361ce43468361020e166419c83d704c602ec1a68c470dba2064444888d0f8e1db44f582db132603cc7ab82b71ef235946b1839f060e0904116889713510d362698f1b0e721a341b0810706be0ce41a689ed03062c1a1a6c6db105a22243b4834d0ef216744d286410e5a14d49c485c4869b1b6c44b80ef1efe1acc7bc424b815a0d7c1b083391e362a8412589891452294c54883af2599092e78d80ad06c2294c4c483fb0496491c056835f15422a5c2a18a290dba25a44688a3710e64434a1491e30cca1564541424b815a0d841fd84c90ef24d1c15a835f06723c6c125433189f60cb2125c24b14ea1904798424b9436287c51086dd0c7e154433685950f69083e37d80da815b3c6c1078a7121ba47141dd80ad146e092c5508a5312d228a2125ca510ac22a7a056d0dd077602b467c80ad069a083c86e8385269602441eb8383066204344f183a1238a29c466b8b7f17c22c540de834f0b661b748a4888311121e2c3e393b502e902b678d820f14e2471486e83bb069a15840568b6912d22f22056cf1b041e29c48e290dd07420eec1eb838306620e144f1934b069a043404885610c9e16cc3c687b70cde20d4393888311161e2c3d6817503060de41258b65134a132405647b7965245241a788830f16060c0ba89ad06ee393499c478da38a075c78d820f14e2471486e83a107760f5c1c18331070a278c9a5834d021a02442b0864f0b6619bc41a888311161e2c3d6817506f2092c11c464f956625a4561456197c62e040de829f0f190d3686e83bb1e36312478d91c517363c6c623820f14e20cbe33788351116219c5a28c35053e4d9461542158cd619bc623420f87ae3c6c86e838307760ee4197833103d609e4557820f042a208469b85890e7a12443db858b037a0d34a508f71053e03b42b0458b8d76060c2c545898b120fd43274821988a034a10ac4c901b1083e78d83d721ba0e0c1978279077207ac55783bb0d1208544109163041d208686e83bb0772115a33ac67510422c9c5b148218cde19b458e4675998e2c9433a8b7c842b0f5c19781eb16fe0f5c19781eb16520f5c19781eb042728a45b28b810e4e2da2107c821041e3edc10a8fd0841f084c107903490433ff482f82111f8120761eb937e9037204c7a048178c3e4a9a409cc2d0066444a3b0cc4701da1d82408cefd101f1a84780480d882e2a9461747d38fa624dc35186a721c9202e95a85c6900f3b14752814d1c9d154e651832926d5139e27385528f0f24cc4aa8f0712b11cde1fa819f0e6d13c63c380b709e10bf61de82bd039e0bf412b464786b6191a3eec11105111c9e2cc806d0fb902a605487271a4d186e30d830a90070a34824424b853e092a3f0c7e116cd1f8e2758b6901362cda103ce271c32081c70b47e1a67e2ac2220c4a308823b82251c303089610fc763446988d21f8c25487be88d311a4254880089371f84503819915c9113624d84691002128c22648019412063453147f588763b2a3e6c7cd19211f9e275818d0f9a1f9a3f6c5690fe91fae3f587ec8fbf1f7c47247f78b3e4c7a3ecc8b50585111e3ec8f29088e35723f6ca6f03062bba3f5c18d033228523f4d12b16e91f9e3f18a6a8fcb11a43f1c19903062bb23f0c18d030629823efc1511c6a))) (q (q (ReplayFast.packedGroup 6 0x4b4c03784d30ef204f40e2865107360e641988146838b166c056839900f217041cd82350466132422c858309ae01bc269813d0ef24b4c38684db07a6525434482b51fd217f400e824b059e051c27d8f8300560de2056c59b00f20f4ca4a84d300de0c5c05684c90b82032c0e2877905023fa40a3859b027a444c3c088610ff64162140c779028e04f495f80a70f01071603c80cb0b82134c03783d327be053c0ac8161257e0f9c05880a7073e03a407185530285053e1b58160815b0c5c2cd807907a652541a680ad27be0e5c3f685030a0215d430786c7073e0f9c0b040ad838a02b400c800d011a036a056d24700de134c0e28317069a0f4ca4a80790b360a047f4814f07ce03644bf933501b600bc06580ad22360e7c3668506829f134c09e87790d12053c2fa835105090a0606d924700de134c0e283d328f24a944bf9335005e194405641c580de491c26981c527be04f47d590fc838b0b1418b859b00f20f4ca4a90fd0fda140c0e28d8d0dea34f4a17916d07ce0b5414042c5a1fa491c03784d3027a0c5c1e99495270a136c16283a0842b491c25982eb03062b74076821487434a646c686f4838b071494c42138306084a1bfc70d05d60d3c4c39341132d0d3e77d83c70d4a1a8c8134317862e132406c80a701b6280407080f900560f4c2cd8079292a01bc9d1856b0aea12043ce83e7069e40840e284fe869f491c386916509fa1044197865109590cbe1139265043d0c5e1978317014e034a18bc3d300de0c5c24c84d301d21944129832c862f0cbc1e9806f069e134c8cc8779292a01e43448317006600c406d82b50b8203a49b5870d04960b3c1bccfd7048e052c2ed815a862f3fa42cd832f07a6034c051800f00f2525499a80e101b61704065858308b2179c2eb86f5062d084e570834104250d3e07b80fd09410cbe1e9949509a601bc0159479011a00640519101254a3fa4081836b02be45ac8b68b850dea206a03cc06f07a64db41f883ef070a01e41b593e9065e0d3c07b80fd266a2e8c952434f87a60fc41f7807927d20cbc1b586510c260e1426991c928ba03a49d9432f87e20f4c1f7807927d20e141b584d300de0d3c95f80a701d219449d984d3065e4f2c3cf849908350d3e0ac8078865f126420b407987a60fbc1c2806f097e45d4074807909a6482c0ad40e9a36246ca056c44702b501e61e983ef00de12fc8ba80ad0706134c197834f00f216742648c97003a4ec42b880e8869f0cbc03783d3015a0fbc1c2838309a6106c20c93cb027a4e1499a916b05010cbe03780ad09a6492401780db09920c6e0a38778860f204477a40ad8b9601bc1e984bf060e184c26983ef070a0fc49b6949509920ad43bc8689015a09f410d8394815b041c2cd916b015a15c418bc25309fd0c1e03783d3097e0fbc8ba84d30c26041c9e5949510c213f48c7911b27650b3e77d81830565092e38684b3146e3bec120c6e70a4d0856571821385724ce458b421194222a549f38c66841f13040c186dd03d71b8454740ad95e6041a054c5d91b4d01be0f5806e80eb041c0a9406f87a602b403a83e9070a20748e2806f056a0854a4a84d301523c6c10782110482092c10986dd153e2c4c0c1914713f22ccc13e894506560562125c86124d90906346819b04272dfc1a78fc5037a2f82108c2b5041e491c346819b16fe0d3c7e2900104221944831419b8dba1b84671407581520f4c192819b077245c43e1914722d602c403a419b86c202b403784d3033628dc3c289a8833702b410a83ab0426092c2ce80a906360d8419280ad00de0ad410a84d307a60b6c058830704fa0e141f78aa10b3209049238f09033627ba125c21504261b741b0806f0ef2331c1258aa0842702b403783d3292a33e2037c0ad07a65254269806f059e0d8458b821313f90b3e0f580ad00de08541e994951e3647142b042b783061de2109c183154501be10a80ad09a602a437e83af0dba0adc109835f06c21de4167806f10e644348a48b8315050b3e51481831565084e15b82150dba02b41e9949501521bf478d91c507d21a2422b838523c622243b4806f04264f148b592311df1084e05691c507a652541098b28856f085436e80ad07a652540548f1b099207ac15b91c5059e451c18b42cf8b6a4e8a15bc1eb015a13242ce82150dba0ebc1e9949501523c6c19c832506c20c6c16d80b1060e362413e838507de0adc167924704822a444c492cd14510c5e16782b78c52218429782b6860f0f4c317914722d645b49d8837f07ce297a16dc27b22e609fa167d26d0e121764306864b056f1eac80f90390d4e41120f5c3d303d60d7c9d68385226e4f12125c0ed14f908569888f1b042a02b4269824b06c2263c19c83d3292a2b6c05486fd06be2aa418d8325188e0adc1f382cf156e45c43e1916b22da18bc058837f14bd0b3e32083b5135e2b4c41a866f053e22242c08769093a1cac923854315a90ade78d83d326da0fbc1c283a104f9085612583610429092e05683d3292a02a478d91c507d20e0c1c2824b056e2e6c623832f18910ade3b284af2789092e78d80ad09a62b7410acf1b030626f2056c0ad060e1f72056c0ad04721cf43ee8f1b02221d54a2c855705b6069a079c2150cf102b63d89404815302b408880a9051102b605680f307a652541b082b704962a8a15bc3d3292a) (ReplayFast.packedGroup 6 0x108c088802724320ecc0a2808f089a1544769449988460bd40f9931f02221924247808f080e48641d99401084a071c9ce82f106b6126425187452951128e3bc81f302220f0439982590f8a16d4250c13d028d12663f68110891f18e4316832c89170d8c32844818032005405c446582221d4c1f8444180fa1102231c2d501b5108e21180da888f0724220d1b903ed108e21183c103e649ec3a844238c1e036c040807d08350bd617a808e880f023c32882f4880b12d404743d7915204f42fe414d9da6053472843c7a3a61f6c20d43ab838e1944196423583e6167c11a43a58846023a1d0c2a5055616921cac0ed01de2e4a1bfc6db20190de6542896c86af12cc0ce8170869f023c64a91b70ba1092e125808e869b134c198c3f50aad0cb6223808e8653178c0474235826248ac11a920306290c5e203808e85d7017c5de41c5900e3a9c21f8ea882b71544047c2eb011e31ba09ac1350f223844a5a9448811f07140ad87ff011d0c4e1ab92cc8607135c94f42eb85d629d2167c3df1b2601c20f2c2cf21da079487c42cf859e1c4c38f90e0859f43bc38a90ce83cb1c6486f408f811e07164ec815b14ea065c167408f8606056c24586531962023c4ad81e51a0e2d7c155870d0ca207146c841e5891634cc32985b7196232cc5dc866f09161c340e28efb03ca1a22181ca7518de0bae0ad819d059f256c0478cb0858b23dc4948a4680d301a440f42898866004c00a8dcc85032ba40c18a6682734c2479e40e381c604e409191c324a60a0209cd1c30272494c1254277883625c420c4139a4a604e4191804d233a038c53a815b04ee17cc0cb8d9f026109de071815b0b7209dc3f6852484ef0c8c0268139233a056c26980e30b7229d40fe81dd021a0ce437e827706261f3c88689d9032e1a2c7f4924708c61e1a13bc323009a04e48ce815b09a629d44e08197127904e607191c30646013431c8637049604e42dc85250ad216e42e2848a827304e407285250b6a122a139c0d91201038e95482730916038c1398323009a09dc0b3808f0b9648642b6828911460f541f382c5027e230c8d49434858b0f540b38323009a04641b583671fbe46a49e842898b6e0c4213bc27302b5038e139848b04e6056c2db827306460ce490c83970b3e07146538a731942038c6574273a386092a0e2c5371951069e1dc93d9259618040e241a5834e04c4139823907724b4413b81a5034e1ffc098827302620a2439885730c8a12ac38681930ca2134485a428982620bec38684d10e023a7c0668edc84ef069c11ac26f0261085e0b98404834f04443aa81a5842e04c41dc935303120ee499d81a507720fbc1f8836706724d4ca108ad926760e341c5811107f607c40d3877b00d60a241da859905721b7462c809b0f1e1b7c36b87b91bae3cfc1c681f7046a4e0c186423580ca247c6be80eb0f0605ba10bd42104dd066e0cd8c46842b01841cf40a58b7202946e14213822204c2108c7370cf9039e73e8cb71c31038e36d853527a9018e119910100c609ec8b5916d0cbd02c601d80ad00f20f4ca4a84d300de036c06984c90b860ad42e080b10146029c34480e30ca2084410993df0ef2039c95c839481cf1de4065821501ce051a10ac13d02721194a40421381960dc410b8159046a1944344815b0bc650fc20b821522d6084c7a542158d1a1a2414f8214846b3c4c0d942178d1a194434493512392056c2f192b90a123d2c1098d7b042b121433a8ef88427151c5e8421187a64b541f48075070a058407480e7a3920cb2071c0cb0d123fa434680e300ea05840af83fd0f3e119422b853080eb01d43bc40e39fd20f4c1f3836b0ef2041c0a3813d0272466c938807280770f4ca4a83b9045a471401d80e304ae085c9b383a504f9038e06583d300de52541dc803b1fd247141b580ad020e020410880e70bb2199400b8779045a0e7c36580e3028d08468e2803b06d602043bc80ad1fd2041c11683b909a601bc1e9825917ca085c13d80b1014e0e7c8cd814681cf1de426986650d06005c2fd9271160a051a01dc0cb00764f7c1e9806f045a12648e283b9015a134c10880b1014e38c41cf80e704260564071832910ba050a109c79d23fa4c6412b4211845a4a9495f81ac80770f4c037822d09324714056949506e235542af9181020a4cd4040803b257e1de495b91e5174102b605691c5045a0ee42cd83d3292a134c03782110b6a135c9d187a50a0213fc17888610ff621fc7df905906d64662108c59b0c2e032c056822d07720f4ca4a84d300de06c4108813d042a3fa42fe84c7073e50249b382130f4a446c27f4213a6ce084a10ac2110c2e02b48e2822d077201bc1b886512302020410942118c2e02b411683b907a6457c32882110992084e3d285e28423185c1e980ad22be194412541c5a50236220d8c97f0bc902b616281c5248e0f4c056838507d208d4a4a84d300de0364048827725a6056c12586511fd21fb492383390b364b4c12581b12236140c0758210839b1c340e64211a48e0dfc3868215069e311c1098210858b071492380ad070a134c7bb92d30ca20a060ad824b8606128c2208ec4838b02b4119823507360e642cd807909a601bc26485c108b2160c26d84d7038a092c3cf80fd02b1092e04684a0838b166c056839900f217041cd82350466132422c858309ae)) (q (ReplayFast.packedGroup 6 0x178a00cc1f30222043c1e084c9101a16d4047873301aa006400a807311fe175c2ef869b0c92178a06ac1110b6a07cc2e38037080e0f043998103035605840af80d504ca049c5fd9053098e39e40694103806e044408784c907821de403a8153020a01f401882bd0e8a3fd206ac1110b6a07cc2e3810f078213244068037080e023c0d5816102be099428e810920a6178c5638650806f101c088810f011e13240f983c10e6603543a8874b0cca19ec33f85c1002e11342c18103101a042c09084dd11aa00dc0d5817102b2147409385e3123e1944069821d088e465a0b8c08f04ca04241b482ed0ca2178c21782f6806f132408581210b82023c3bc8037020e04140b8807d0abe099412b80b7071a05f428e824d074d00de04781470a3a178c32891e10c5a08c410e825101a6095c01b80471221094603b807d01a225ec13f87e682434ee40db410b81c2039417141038222043c1e081f301aa1d2c2e087510cca005c39984c90cf611342c1867f080e206c26d84d911aa04843d28505021605c412b80d1123e040c1a6837323ea0f5a0b8c2ed1f05040e05b84c90ef21e94047807d01a2247c08182df02e20c7c99e804d027a08c427487cd0a8206641368115154105c63bc808f0f920f741ad86510fb202dc29e83ad0a8213a2085c7a50512199400b808f01fe01c407e8155128a1f24085948525a61f34648863f075904860f983c101aa1d44088810f0e96170433280170e66132433d844d0b06136446a84db0cfe206c203838d045a49a412880d307e605c48e98f1d088236fc12a8779023e04840e64255816e12043e68199045f11ac5504171845a02dc117838d0726132440d85c1011e178c282865122de18b412a8dc907fa05c4a0787790fce108a12ac3a7016e03f43bc824d84621f340cc84cf154108c677287f51d7505c605b83fd02060cdc038817108ca1f34853843b1d7503562038111021e023c26481f307821ccc118825f01aa1b94377824d0b6a16dc2e0918904aa08b4934825101a60fcc22083c7241509562e085b70b6a023c26487a50a020994212825484cb00c42208cf284ab16d426487a5051217042db8577020601c400e810b24a614841f99485196e4b4c12a8c9104420992085c155011e178c32883630bfa042a144c08f002601dc21982572642178a126c23104be0354088824d0e8a2bca126c23103e6097c06a8111021e13241e087330f8a1e9428086ef080e023c126825d04b2087403b807d0bc60a242188433267a4b4c233928f0bbe005422c81030b06449c03881710f9a37ca144c2890bbe10bc039801c851346cc00a9059020612e43fd425f8222043c26481f307821ccc33f8611231209642e087c481ab07cc088810f0782132440680d50b6a16dc0db940105e20c6c04785e30ca20da432384a10ef106de04786490862178a06ac1f30222043c26482310e661f1406a85830b8e044408784c907821d1412e825900ee0bbc985845881ab044408784c903e61ccc3e283c1101a023c1c784c7036e005c332825922fe44b410e94010df2035421886c3264508c6088810f09921ccc2b885790afa08c427c83f88463097c118811103e60f0423a86c50ae2101c04785e30ca24c7c8b791e1043a274c37c8ca304b2096c26d807d1b920a241b18071067b1f3419e42898222101c08784c90fd61de212fc231021e04440f983c108ea1b1420384c90e66494c1ba86f926160a2412f437589ae13dc18dd33d05c7056418d428983e64c7c60a425fa4a61b142be857106da0dd41719337071a097c144933d09ee056212fc57d0af24a0c28e83368463043c08881f3078211d4362857d0ae2101c04784c90e661bbc12f82e105e20bbc376825904b60e34116822f046203445cc8fb5091e19442f18289085e01cc3d1448f816e0da43bc87e70903390c0a88ee488eb15c408881f308d31d142e34465816e1f340b890d8889b11d422c805f01a5101e088810f099207cc1e082b5007634cc3a9889508ca52541c687a5080e01f40688255089a1d6c1b58daf04cb194404785e325524cf413284e90a221aa424887e31ecd1136a4a83d1004e1d4c699808f0ef2171c2da813d028e0bc40818425802a10cc90544239dca052c72c44078782043c088802708ca52541c683d1007634cc264825701a60bbc24081f725ea0dac3bc8103249a051a1d9c63f011d0eae550819919210bde48f9196838b50048d9410f822207cc211842525ce04443f6842303e6101c0e28425011e0eac24783b309fe1bbc17b836b00e2043a17bc42307661de40f9842509fe0444047848f24320bdc44a846885ef04443a285ca838b108c1d982f702be1de4226842503e60bd498f849923960bd424f84ff10a218ac0e2808e893f3e0c1974499838e0cba226c2f7091e04440f9921908460ecc19c846502be11343bc448f884a07cc21182f5263e044424782f7093245bc7df449988460bd47698eb3011e521432c42f787560bdc0aa84d487571094923811085ef109408881f32432108c1e08f1f081a04f402786f70dde0aec1d582f7080d123e21281f308464b9c088442583e6108c17a931f24fa07cc21182f5263e04441d9808f080e45bc324848f0932009c2518779248a109406c807108c60d8c0b884af021f043c663849f18f512be04790ad0cb241e2251c1f30932) (q (ReplayFast.packedGroup 6 0x3872153c2a70e3a1c547a742a79ede1c8c7a8408986d608941b5828b0542057c02680ab02c203740a18031002202ec1538d87038e489c0448108854f0dac150815f009a05840188a2f095a212c9138fe903b50a861b58226853b13040cd8185054a28da044c5b5248e0934266406381fa166c1e985b51b72491426b8583128a022402f8062852b444ca309386852347fc084428b815609ba143c43906e60ecc0c28a2683e707cc0c884868383016c0e042339d9a0df476d4211887606441084085846608b40424211830a298a0d0c0c71c1906762cd84d726d60bac2c140ab8156067444381a117e506c605d829500e90676055819d051630441528b8c833b02ac683819d166e0aac608419d85220a645bf40ab8156155c15282ad042206943ff9203146e0e8421f86791eee0e0c1dd85bd0b7616fc38086dd06820efc9ea40ab87b64fe405d80ab033a341c46d822d03620b5c2db817d1a5a194c38680c703920c4423584cd02aa020c1439424839f066c1568c1c839b1c0463341a7834e0a9c155829d1761069e0d382a5055a2c6a0d3c2a116a902ae05583db27f20b5c32980bb22b6525401a80c7033a08b40d381b10e1a092c266808308a1067616b81cd0cd210fc17281cf0866167490c83bf018e3834762802d08f60e947348ee3048628dc0ce8ba8839b19a421f82e50866194c0638475039a0a941558b28891f3b3c774838d1d7d11d63348d2d0ca60dac386846b85aa11467068e090a1a385221fc0bb11b60bec56c8852839f02ec04584cd019106e67908f23071a3cb2055c475017601d406680c7018210fc10882e51a5a19a405582d711b611ac2488b5514d631ec14e85af176208b40dc83bd039e020c12c8cc70cca165c228848f0949124605d866911b60b5c69680ab05ca033406380c1054a0aac5a78a1d163616bc11681b9077a073c0418259169a19942cb8a0508a2123e4048855074a125a235c43f0422194c24782ab143a2ce41b680bb00ea19a446d82111a5a02ac17280c708d5123e05d8075087e19a446d82110ca634b405582e5018e311c535836d08d736048c5846a88eb0ab4153819d144d10fe21f8475055a121e0ce8a1088eb10fc0f982ab155511ae23582ad054e2daa235cc7f05562d420f3c3690ca1070623884588037397c00d86510402086c235846907ba39dc7488e9f08561c547478ea11d3a18149829325223e380c74d85df03823a6423b929c8383189402281af0bf2070432b87950d3a1fc437f81e688d711a472f81af0c5244cc73b8e911d320114312838d0bf23a3c98293251c063a6c0e086570f2a1a743f881e70d7e0c0438544699d260e9c748401b8ca218ac72f8201043639dc94a8e8f005217fc97d8e1b0c92175c30086031d323a7400d920d1d35006e0d7861f05da195c3d087a700364b6a118c231121911962da91ba889732dc06c41a981de06a2224c1972399111e3468e12835306a45db4445876625ca221cf7b1fd511062208373088623cc0c88a1c888706140c3891888830dcc4828aab033a27fa210c59b084110fe0c8818503e60aac50e443d83220614537443b95ce0674504443986e60ecc5584427a01640541c6902a85df40241d6900680eb109c03a891905de24ba03ac07505322cb2213cb5500ea25ca212c1a50cf2452451b408f8c86023a204c449011d101e25b808e87c712a404743dd8a8e023a1ebc4c3011d0f1e204808e8783150404743bf8a7e023a1d7c533011d0eb6221808e874f10fc047439b887a023a1c6c43b011d0df621c808e86eb112c04743738c8a023a19bc39b0f890afe98782be865f0804213431b87be01c2179c5a309dd0bbe148837c85db00f440b42df8a3e1b22096c12d07e9045608a83f4858b161408842c3846a51b215ec07d20a50ace1d790d285470054660428f811e0e9c3a6943e85131114047414d829a3a9a132cabf07c62b1212fc2a905460a5c58c425596aa19b45a642518a92023a11ec2fb11b608f401a424d89ae4164928811d090d09164818187129d08c64a3818711f907ce535818515d9078607f836702c106de11683b907a60e7a081c10312e5025e33085828127024c04b8aa68127024c04a8b2e835716d440541718956023a09bc2b30489043e3d5901f0ab2407c35386ad207d0416676815280d301a41624075854e01d2081c9670d2224c203ac2ab05222fc201bc28f0552300200cc111003200dc20380750f12494ca428cb7267a4804927815f058501d60f983c10222043c264803701c23c7403a8019080e023c2f1931f22de19443248499065e18b431381c90462040c3bc86f71a7e0ccc09b8ea8820703dc03887cd01ab4cd413f4075803200dc088810f011e13240f983c1101a03542db85c123121d2c33f80e104ca040c2f1810503c201d2082c2f3065e1942081c433267a057c97540d583e6044408783c10992203400c873301aa1d44332867b0cfe005c22685830216048206ac0370222043c26480d501c305840a9877881ab03543a2811103e6043c1e084c9101a006401b873301c2057c2bd87c504be09640db82f32801038606a8745021e044401b84c903e60f04399807502060bcc07087c504b103560f985c70221006608885b5006e043c26481f307821ccc00c84d7077e1f1412f86ef0f4a01cc89c8469266d01ce047852522de) (ReplayFast.packedGroup 6 0xb0c1b78ce5185a01c419e40a98aae408c05d821b0c0e181430086030c7a08042708efd109602a46168c011976046c0da40a9839a02a48268fd51fee09a413040c38aae0ad41af870d039a3b7204ec557062e181c30286010c06175404e80c325f646d421892ff002a002461687c91606125422e8f9702e63cea24acf4302e63e7222ec0090aae00543e48b03048611745e6806728c606b222ec1831519030e2ab86050c0617548da843125fe00540048c2d02b6019c1b4810902b102762ab83170c0a180430185d525f646d421892ff1c52029461684971cad008e30286010baa127404e8023198e101c4b980c308ba125224bc1731605030e30280c31d620e9c75a40cd8c0e087a061c5d5013a008c663840712e6127490440238c0a030c747809d004603344b940c3813a008c4b980cd06fa027401189730baa3a4417f80c31c35008e04e849d08b6181c2ea82010176125c904849f06fa17bc7488e65048600a439082610f32098c3e5902300463b2a24fc6050c0e0274300849d2932125c2ea92090aae167424e85d51d1e398c7588243178e12342538eba892f180430285d5093d027624b809c893f127424ad20909291266a359106813b0f8c04e4497893a181430085d522d6482424a86b10d463a6a24acec906fa3ae2140c3870c410636140818d03322832248c25309f61754120801323650e5624d8671146e06640c18394890f2d540c68ab0815343a487b80a922dd11ee99e815888eb0ca48e98410837b06f45d68b1b08d70efc47241bd88ca11ac1b981bd1cd511ae5aa867116991196623867118351146768837d1d81111e99e8328887f19c42e9443b9be2109e3a2904e83d707ac52844119dda3b241d68ee287fb16d42848663109d02666428aed18f6312c5f88099188d0cf6386833c879f3b8c75c84091dd90e868e48382872b2ae424a8aec842b08542c143839d923b8c1c68eb886a703848e482f48697033c841430b9cce00a4759423384663af209bc30b026d01ce425851f0a4601ca185c18703a107360e68cee8483175c208845883a307441208a36831f324c0c78bb10cde131466342eb951e03b4077cc3901de294212bc395146d07d60fa80b8846b095c2cd859d046a105c9878a790baa034c17f82d6846b0bac12b859d05ba1de478d823528060f1424d815b05ea170c3f290cf2066420433686a90736435486d88ab21350bbe3df880085d70bac1ad865085d7095c2ce82dd0ef2166c2b3856902a64bac8da884f0a4a1c1c195834a85cb4c3c06d42dd82520d740af425787f6095c098818505b9095e12b83fb261a239c0f8818700a90b5e2b3856905ad095e12b82351e361d6212bc3eb280623d206bc3eb05ca155c32881e920ce40f41aa874901ae163c12b856e85cb0d641ae88f485bb500c0f842d7a436149212bc5570ebe0cd41548352807f04443498e4b11062154415803e823703448b440cf88120e3484e40b3877e0ecc81540ad865612b203dc46d09f5019e03c88ef00ce487c4e7407980f2266432a811b0ef101e69d080678caa019c4d68079136201ec4fe875313f602dc95d880280f727ec03c89b113ca02cc4cc809b079e019c4d68885131101e603389e50caa1de412b89fb00f6266406788ef099201e405682c513da495c4fe852f0db60f8c1d99273216501ee32a8d3300f5095e32a889513fa019c4d689e50ef2095c47784c9015a27ec4f6866f07c61b6c1d990bb0a2e42ba12bc655112a473c03dc9fd00ce26b44f28989069a27ec47784b10cde0a941d9858080cf19543bc825705ba460c03d808305ae2664999897b00cd0b5e16b82dd8ef219549b380b30b91095e3bc86551c6e27f433289fb04ae4aec4f2898907c60ecc30d425784ae0b5c4cc4257845a0ee43bc80671a96020c16e825685af19544c4803b030a23ba14cc22b051a21a2067c1851311019e059829900ce195405983d50b6e44fc9998167238a230c06581b680cf195469989fd13120c2c445877d13f604b447788a313ca12c404889ad00ce0a9406742998caa34cc4fe89fb07aa16dc89f933302ce199433789ad238a2f9446181b6816719544fd812d11de262469989fd076a16641ea85b7227e228c4d8829913ca4aec6a880b309621554888805d135a19941dc825c85ab0e3474742ad884e0a76177839b0812404a11ec3812519080e06080cd1c45022677a84091d81021675d84091ddd018e7038e09071a3832024c0ab0182018c04280491afa02ac05d902500c6031c101404980c6031c05580bb0092022481282038ca20a1c707408980c6030405580858ca20a1c713404980c60304145801500120124042810906ce0fc43a986511eca4a147934085819a031c060828b0176166c67f8dfb1c4615fc680808708e211ec23283bf0479012603180c7051602ac05d8049008e012c0af836728ba02140d08e011bfa38242878089264237fc101949f16e9022670483ad1c1d02160258049001248cc04383b9016a3624042916b23e607648a1824a80c7018c156828b06d617ac1f880c70156057c0b0821f05aa011c01880dd002206840648e0507fa050c2e085c300be160c28f871d1c29018e156808905160dac1f887530bd6031c05580bb0092057c0b082d5243a037467e8d871fd2050c031829d088d0ab6044836b018214ec2bf8e2d0e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x116c00286070c0a180430185d50bde080417f803d013a02a40148ea900e23a043818e691d8a3a5477281af059a090c390865707fe1e5436a87f0815302743028eb4813b180c30285d505fe02a4002809d005102a62ea82ff0176133422d80050c0e181430185ef040201060208028813b1c8c7514041871a139473292fd1d4900a60148ee6807b017c02b848880733b441c68ec080533af41c68ecc804f001430381dd043d009600280cc8043228c0bf86210ead006e1e983e922f64542003c19900cd001610086030c02181c10d801b004a00f401c800525fe08ec77185d90bde39b47428e571df200a4272840f0fde1a7417681e300823bdc18088631df5001601c803d004a006c10d86030bde080406081bf00521c843ca879b0efe1fcc010948525fe08ec285840f09ca09447448e5b022e099c0028006804300f400d8201037e1c843ca869d0486027405480270b8600e406080cb004a086c2eb85ef290a4bfc11d802103963e6c6b38f0b1166070431192831f49072e1008d251d02383402081c125063ba20dfc027007200f401286070c0a180c73492fb1ce21394a4292ff185a391c927817382e62c1a013c0a9003600e4060803d004a027410d86070c0a180c2f7820102620444013875f07be0dac1b281bf1ce2073c8da41bf82620444014872104861e643cd87c10fe60abc207826709c6161c3ba8fee815300f404e801b0c0e180c2f782011cea3c0c77580290e4213943cd87f30152103a01cc03d004a4bec00d821b0c0e180430185d50bde080470c8e171c5238ac01487210f2a1e6c34e87f3236608ec01c840f107213940e5823c807b009497d801b0436181c30286010bae08047318e7b1d72387c121803d0182144c9068eba804b009430282d11d61009630186010c0a181c00d82d1061617bc1008e631d7a3ae412183bd07860f1c3d08797004a06fc71c82c9020d0f1e02288ad1072098c8118eba8787181416886031d7a0d8c4258eb50e2a3afa1dec6030c0a0ef461682d11d6a3af42ec85d50e2a1c2475f43bd8036180430282d11d72155c352917b1d750c2e10d8e7a85a3006c30386010c0617bc10082d11cca3b3476480290e421e6c3f98ec509ca08ec20742d184360e3418582d11d010c2e3ca801b0c0e18041008e690e423b8a168c201003601141c6869d115a20e415bc263047b408c772423b813a02a622d80270999027630380230c0a0c2c733801b0c02180c2f7820104063acc76d8ed71da61dc4272879b0fe6103c013809d0aae04c43528ed9265202a2101ceb31d860e34769401b8c0e006a0e7c4d102221d7c1b583650eea0a8c28241cba5f6086c8bd827e8037006c74a40c38eae40ca054c2031d250276013845b0436008c3038201099a399c04e823b163e1e5434e80c31d26072c8bd80a883974914a4240c38046009c04e87f708b613342cd8e9308b6009c26686030c0a17548b48087236608cc10086070046399c11d8b1f0f2a1a7410d86010152408c0e583bd047a24e464081ce81533b0c73f92e91db1027622d84cd0c023b5c230845b099a022c7054027862e008c30286010c06009c04e82c306b602a406182d107860adc76b43c38c02008c1de81cb2046430c1e18ed685a302741b286030c020b0c3ab42b78ce219b422d85d50bb22f3c4cf8c2d087e1c3c3808edc818702a404e83650c0618041618027056e1d5c30086070c060b0c1b2866d043645ac16886d922d20ef40e580d1036a3ed456680c314810b4622d8456856f02741b286030c020b0c3ab86011df902a604e83650196180c30082c3004e116c01186070ebe132c22d90bd1baa40a4336876f0b9e1b645dd409d8c02008c01380a9013a0fd4088845b1dae19b42ad83fb030e1a4c1b582b6813b181c01180a91cce027401383170c0a180430185b5185a0f1c76b823308c219b43388e0b08ba0b440158107021205548ef445d987200645c942d185a238ea1e3c0a90baa4822054c09d062e116c30286010c06175405492fb078e132c61691b325fe005400487c9160e38a40b98e568857170c7c043c788b602a41e392fb013a009c18b86050c02180c2ea866d0ce2132c6168bcf23664bfc8fc945d151e2c1c0c181590ef10f1e97d85d500322e8c8d940a9813a009c18b845b043618143008603015219c41e38111003222543108c2d17560e041c2916b051e0a5c13e8b88878f009c22d809d015219c433683170c0e18143008603099630b45e786d922d201f403b8a8f24222c1c0c1877906d6030e0c38c9281531804038409d804e086c30085d5040202742188070813b17542ec8709062e19c4333809d0c0e1754218916b01521a9400d9030815343641c690a6813b180c30385d5013a1a9405480c3086245ac7e6838d1f91030e31185d50bde06bc58f87950ec61b04218916b21ae10ac85240a9a2d63a1a04ece5f035e2c7c3ca8e770bde188c3b186c11d3901c6764838d1dc5009e01186050c06155c04e8071056a009c1b28233033630b40614071815201c20dcc15b0dba4c1a054c3630756019a038c09d0436008c30286010baa176403880a90e1e073476e8efb08c245ac13f80d10371046e1b4831a8153155c18b86050c0602a2038c557062e0f1c01186050c0601c44258edd039a02a66168ce480e3116c05490230aae181430086030eae) (ReplayFast.packedGroup 6 0x3c3c1058f3481833e241058f7480d709bc0cf83fb032e195414580bb0ffe0f5446b80cd0e1a064c060806a8187087c112803127d902fe1938ca2814f0d843ab408f81860afc81e84092021021e202802512e500f60f98972806f069c4958f6d12e5001600280cd007a08f411d83d106110086242808f03350016002803d014e170c065812902be12e41ae8651010e00dc01084cc806f05642da884f065215e4474830e8043029c01e812902b2057c1ae8361000a021ca2e80bf097219442e185b50ca6032c01091b30baa1c1c3ab91fd27ea453c187944f1b0a110401b4087825200f4053815f06c200141ae80bf02b212e42da802109ae3efca4f8813185a1c1c36791b3010e11b43ab82810855021e00980cb010e081c0a0832f1235001601e85b502524e8c0028fbf03c6527a002c5b5274604a40ac91c90252001401e85b5274600840af815906520d741b080bf28ba035a01bc0b7006e09942759036806f02dc7d1833b0f9a0f745b780372379035e8d987070eae248c31080190bed00f609481bf000a00f42da93cb27463fac2218159239208d4383945d021d00f60948005007a035a002c0050ca1035e2ab83b3037e0444065940300421f54876941101ae1dd201ec0a7037e044426594590196008409484d7038e526c20985a1224e11dc3288f1703d2526401e903c837f06fc26b82492796516448041bf825206fc7f5844302b2057c16b82dd0e0e51748d941bfa8b20c5205fc3251add02260448eea814f06fc2e58267037e008409480cd042e240406d80d900ae155c05f9155128a12e475080a70e9102fe06d80d900ae033413981cf2412012c31581f50eea02fa139d27b005e498c20e916b0fa5085e10b8267837e516211ec361043508ee3d78900800b0d8c00280a9097619220dfc129037e057c1b082d7248a086a119c3a705123ac210dc759042f044418a41bf8252494c0df833306c21eec3ae4207a392106c12084fa837f146c1248707236604a40df82ff02be0d8413941bf8252491c0ac82dd28b902a6328800522dd00860df80a90eae0084094815909722474328924b28ba5004087d1b30651008608780a9004216d42cf85c5099a1d1409484d71f7e4dac37286eb0e0e52d492985ed02be114c43b832105b602da010c10f0b6a02a409493a300423efc9b581e3837e1c1ca5a81dda366034c0aec757003251e2010c10f015205743468753021e16d49d183f902ba1a342cf80a90e8e04a48938019277e500488f930b0d2e1d14329832924a60bfc13f802103ba1f848de8d4f042e279a0eec32924a6081c5bf40218652494c1e78f4b004226542a2808480430774596802122f22e1a0eec25f237a2cda0aec1291239043e054810f022204a42768758821f077408780cd025224041b092d125120eec205925302b907760668f1b1201043e054868d261650043a2855709a2447c34b810e815302a493f8361062a49fc1b1835d015204449cd81e91de9073e2288ede838f0334a0780d682bb1c14098828b02ba48bc9a482ac81534f2c93f835d038e1a32036c779039e01b44b983b5128625ac1a386090626246c054893a839f40143bc406d92e62584725888d0eda0ed42cb892b00da40140b741cb8306244a0dcc3510371071e2cf8fea837f04a4276409b9282026c49641af8c2248c20bfc563030e1d9a0b9d01b073640420a4c22d1c6209ea08bc34f24a64632067ce5302923aa2066c0cd0aae0fd418a40cd8aae0fd409883fb032e019c1b083d9061103060bc83a5203100e601c8eea812f085404b40a9876e0d9488381c728d60b2c66a409d822a2dfa031c075055225ca020c651000a192201ec5ad0aad00a601480cf06960eb483a4029a0fa431c1cd9094804b0f5c2038cc680473d7438b8f5a804311945c74005800a008c30386050c02180c0108e67005200949298e9304663b5c75382cd22f63b643528c47058651ac88387568053008c76f80218c0a180401292530706008401e81310c02181c2659499000a181430180291d463af408880050c0e181430180410b76018c166824301e63a8424c875e80c71d547e340418aae001430386030cde1b7436d85ab0cf236c41aa875507d900a6010803d0262180430384cb2932116c088802524a6001430286030bde080402080291d2a39a412187b300c501c636e85dc80c7461c390403d8c02180c01e84e10c0a00949298029000a181c1f8949700c6116c070828f074201c43368c9300720f8482e407188b6066c23f8cbb062e01c412184c507c23ef2038c6db17bd018e01292530042001430386050c02180c2f7820122f602749a78972807b00949298021000a181c30286010c0617bc10085c300e2018c4b984cd08b600f4381809d804e010475d8e8f0d4a3ae2031c6050c0e180426480d122d202741238eb51dc6227c03140718c0a00949298021000a181c300820100e202760028605013a3a8c1c68ea4813b180c3028723005101c69298ea91d2a3b147128eb51cd23b8c1f082430e421e543cc885b0f821a5415b82ae804f3a5477186a51dc9008603880211d420304717402180e2009c05d84cd08b6134400286070c0a180430185ef0042080404e8e810152521497f8c2d1cf63a2470c8e4909ca05ca054c0411cf5027610092530b9a01044bc4071804e02ec26884cd0b3a)) (q (ReplayFast.packedGroup 6 0x92c05684750822002c474802f0066043c6f8860b1132034c0b093170d0e179c32e80c106da073c18f827d0431030698b835d12ba1e7c385811f154207340608b7e815b0ca402980190496199403b815902c202b497283f9058502b619491b706da0014191831b037901de0a787332392492c78e803309ea0a4c1c38157040e160c02f805b01a5014e19491b700a603840af91c904a6492c7be91230baa104403b8675183e02b4169407782be096c36c82bd102a458418d82d31926480412a4053865246dc12582a1057e067c0298157022601dc00b8475082223a407e8415005e4a7c95b90b9262e1a0c069912905fa135c32e8381063609f40fb811f192101de15f819f038646dc332825b109a01dc30782410552056427a84fb066e0e1c3d242a98cca096c0aa881512ee0db2089c24b00a6055c19482a1057e067c0e191b706c2071c01d83e7023e02dc3d2839924720cdc27d84d702b21e7c089847523a60a667a582990cda02dc1df83b316e613a481b8d4f1fa50a661df8cbe80a70a840298329057e08ac2b8819f08ea104407e802f209e0bf4613405386520a8415f822b0ae246dc125866504b61b64068884d005e01dc307916b05120a648c9815500a64ab40f242a18d12115c208429ba52e2e14069407f93ce061c03f829b146d0a7e88e84ac85332514144425f84be2c6c1468b2c80ff061c03f8a18800710ac001429587fa000a149c4e100050a2ea4f8002851310840014281a58e000a0cec19d000509ee14a800284ef4e1c00141ab8356000a01dc03b000509d613b800284e7206c00140b18162000a137cd330005099e3ad800284cb1f24001424f8fda000a124c311000508fe7f58002847b12f4001423b9b8e000a11cc621000508d67df800284572bcc00142298ffa000a10dcca30005085e68580028427346c001420b9a5a000a104cc2d000508161cb800283f3444c00141f5a666000a0f9d495000507c6451800283db0ac400141e9a48a000a0f1c8950005077e9e5800283af4d6c00141d1a47a000a0e7c6530005071e15a8002837f493c00141bba48e000a0d3d219000506962da8002833f166c00141898b6e000a0bfc753000505d6264800282df172c001416d8b8e000a0b2c5c50005058e2e1800282af1704001414f8b3e000a0a0c59d000502fe00184c9065211d46f88f7d24f600340a380e101a6103405f924c82633a542048e8e821f17dc00c90b881e7196c22640eb8c7a02167a583cf0d420212074c34d016d035e001859b1e2d03362ea841c818b012448d408783a2065c4904079a36a1ef2038cae50cda2bb2012c025010e2582037c0030b6a0672035c63100cb0e748d9400387f60504035807900d6084c087949107f603343b9810f00d604c40d2821300e201bc1e980030b7616c48d685bf0cf21cbc1da84250dba0f3415c834111064e2c3eb878b01d608a45e2814f02b204349f792be8007043c03883d300d604c403783fb034a000c2ab8213018a19ac07988351116219c03285a7053e19049f986b7206a1274347852f0fa2036469082751af50196035813100de1cd406686bb042619ac1fd8557106a220c44587ad0e5e0f340d280f307620f4c3b9800306d6035c7bb81ed044e07bc1c281bb1102157403287d70766155c41a888b10ce000c035813101d20f8c19686bd0c3608fc34793eb1c1d0196035813100060dec127806501a60bfc19440c587f60ec4087807100d604c403780cd034a000c2ab8213018a1b4c3948599106a25a436e8883111222342c9878b0f8e1db41b58227037615cc2d9816302de0b64032837701a602441d98175021a055c5178ef082c703ac0a740c587f6043c001855705720d0406285990cde1b7415981bb0542155c4b48238818b043c03583fb034a000c2ab8213018a2cec2c640c5821e0d04001836b1d560ecc2ab407187f6043c035821302ca31b40358213031206940018557052603142df85a50cf2077c32080711fb640e443081f8818b01ac1098189034a155c14980030456058c32080c5167619aa0b1c06b0426169c2c981630b1905960878361033d035e8ca8003800601563168040807f0f4488592d08007194400192f9034e06fc01f835f06ca0fec02a833902da0694033405580d6084c06b403f87f6062431e806b0426015401f80c501af1634066806b0426156c1b581830c2903162ab806b026219bc14c81650b0100fe066803f0b4901562ab80cd05260a3401fc36b0b62060c3b54003837e155c10d84f1019a01ac109874f034e06fc19c92f9000619941fd80550b32155c06683a9052e05fa001c339019a01ac09880032932087419a400387f6155c066803f000603140bf829701ad00fe1fd8557019a01ac09885630d7200fc34041bf834e06fc328821d038e274c1dc810e838f03340358213038e1d3c066806b0426071c2ad8651034e0dac30a818307f5071e0eb81bf0aae19bc77e806b04261d520dfc60100d6084c0df91770d0a19749eb810e837f01ac109942b021d069e087819f80d6084c9f24193833e397c0c98e8c833f08246e8419b9d2a0b547484193840a39da0b6c3fb0b3203340c1858b20f61b4a0b1c3b502c61cbc28a4141830603340f8411188d23a52087c055019a11f206bc5950582155a03cc079026103360358331026103062b280c102da) (q (ReplayFast.packedGroup 6 0xac00b802f02ea05b4085832924a601f404680eb08064cf423382e30166057c27b89230472029a075c02f0652494c0ba84d70a3a0014171815f0026014c1b6408d805e0ca492981750216465404684d70a3a0b8c0af805326310236017832902ea10cc99e80b3291e51e203ec5d909b21374090403b9da23bd41cd8ec0805705d404e816c802f3e0400b86651f0205b41c3838f02d6059c01780d102ea00ec00c81f3047251e4046802b05c61404070807d0082194406b940106b61e7a03ec435017e0ca492992b91b0a08846bc8d4704be2cd201dc16b02ea01f40468757070e0e6412c802f007617ac0e380b701d617a400b80bf0d4a378203ec01702ea01f422b402f909a05d49879305042207bc033802f08ea04f42ea85d70382081c35781c7075504f60ba930504224c3c42685d7038207bc0338ec71dc234a46958151029638fc72a84fb01ba06240d28157027a04ec0ae83eb0545084642685d70382175493d91b7261e46cc7a381a503be135c001838707320964a3c42079d2e067c6898e951a220eb474891b31e8e013c0d2928324a1080e34781bd0d423a5a0f7c175003d07960ba86a50d520634982802f08e906360ba818d013a0e0a0c6c1751dfa043c9398ef482bb06341d282ee8267066448141318366073c02f409d826605740bf90b900820bd426681e502ba05fc85c80410d124824098809c83cb05740bf90b9008204cc19441c5876643220aec133038a01040ae862b0385071609982f5038a13320eec251062e3f84134907e838b0714087813306520bfc0ee41338cca46dc5528f7d23a6182c93d81e505c60034004820703de080c04e81c5021e088400b91b3064604cc00f92ae840f05fc1f391290d11080e26681ef954a067c0e8824f084d07967be80e083b70efc866403d876600f20aec1c5099904ce0b181571be210ec94f413185fe494c9bb80d2813b055c3328651013a1334087801f002e03cc8d984310006013c1ce84d7009a057c1b3815c817f04c474b409d817e04cc05f87790ca2243c7be80e105c61334087834d262e1f7c91a809d0a9a1202099c6510652133408782ff086246cc09981be817f13343bc865102ae199408780f3017e005c00184310a3646cc28e905925d60b8a0ecc297122d07268de8d4f1ce5071608780408387080c11982031d6a0df476241b5879221ba0d9c35706f105260c284ea813725cc05a80b70206246c32090611ec20d1404d890880bf052402f41af842208c20d6c1a517f6147c07b418f8376077c26b84cd08da08f20b8c3430d521a9484e414f8b221cea0a4c43d085104de1438444823b502c11b4023854e008c7a4411787c605c44b940f7828205ac8a940f58e8a1a243bb8071834a01c206bc1a5008202a48f340d589ae0a02047c4d7034a035c3318b7080ef0104054905480e3067c181405f848a10a2028c5230959013609381ac805b0134016801f034a00148d985df021e014408e81230a3a01c49bd819f03be01dc02f80d316c207040b5800280bf22ec10c805f000501de6c280a311761a6c001402d803e001492991b30baa043c00981d903aa00b401880d3061a3b5403b40718246047400f8437009e01c492991b30baa043c00981d903aa00b4069830d00ef05240fb4071838a069492991b304421754087841726f601c41b684ac80e30f3c11d845680a301c400f801302b2057c04c91b30c6a01440158cf306da07d405881f680e3049c0ac809928b9014e1e7815500e2007c47c836722960ba407d80f505e23dcc06582c300ee096c36c910305ee03441cc842f04e21a643ab808f022e06d45538053166902ce04c801f02b2057c23380b306ce0bc4161875703c902cea2e84328133007c009815902be01c404c850901fe02b4219843125a64a3c1f994790baa47f400c83cf06da0a640e340ad846a45041044099a392094c7a3884b046901c600f80d901b60bd40258057128a0b92009c07100260562038c01f02ee0554038824f05ea0e8c14482e480e3007c0bb8155086e013c1b583690196494c8d9933d044217540d2811d024614748db8435079e0a04a00807103b6002c34d8583029e01de09b818e80e310d40e4891f003a034c02f800303c9004e00f815f06d20dac00985e10baa18c431a863904a608841e7803103b6006437a805101ee082413280d5196e0c6c649809900e219b402980b318e501460d98109034a042c2944013803e004c8d9404d83760b9417a401382be0da400f8013002a00241ce8051044246dc218804d0211014e1e780eb0d4a0cea026c1a5033e135c5b0820924a200640d7401f84960ca48db8053044e08841b4836306d6032c0568411003e4724129815500ee03dc145831b031e096c48f85fd20460cf200fc24b065246dc0298221044e0d8c1b580cb015a0da40ac804d003e0d3408f919d192217541678416803f0ca48db8221009a08040608275001600bc069869f04c607bc00f40c18f3e050c20c810b0511007e0268411065246dc05d8275003e00bc06992d901820a3c1fc81bd188e09840e186e107ba3f3a0e1c51918fd06f620886af02271a9477740c184f61fec10d40ad8cca474c0878df11efa03cc00b800d001223a48ce834d04f6050c0d284f880a70ca40298019015a09bc16283f703c6099c14d8f7d02b102b602983290032) (ReplayFast.packedGroup 6 0x9d4005800923661a6c2ea841709f209ca00cc4912391005e06682fe80273b3c1d68ef2801f3b741ba8ef28003001406c8005001e036c00b8165034a004c12581a724f6015c04880bb22f60104328862d0402006410e80290432098c0158469003e000401383a71d96399476486ab04c1009e0028027008a39fa015c005001e036c00b80130496194410080410c5a45ec7728ed3000a036c00783a3002e004c125929b010249ec05d81111dc61aac734824304c200040154029800a003c06d80170026092c3288201008218b48bd83a3253602040b281a524f602ec021801f1dca00a40888ee30056090c734402b8d562f1c289848d1fc500a60028ed2803f001405d8469003e399c76c8e7f12163b5a013c0051d85007e1d380e71d9639944858ec88033003c00280db002e004c2318067020a201c0a683a7019d005e0cf8141261d003e002800f009a070a00ac37f03d5004e0028165034a112a007c00505e9001e0038e94801b135c06b4005800a005c0ba80d3002a0034007819b00720274016400f8032005c0ba802b07e622ec2ef87f90025003600a8005001a1754302860b0056003a006c015002e034c00c800502ea094c20d800b001200343fc869b26fa177ca37911f001f06f40038f4a801b005c0ba841b0012003c0068253003200140098f4701c20b8c00f8027023e122c060402782ea094c00c801708360024007800d00260b8c8db8015033e0014033813b03120d3409681151f0205b4279809d1bbe009c74d8297051a2eca013c4e90d220f041238bc8803f05d417180150032067c00281ef00ce04ec0c4816d013a12041018410802b005c069801902ea00544df801f0ca207bc033802722d6094c20d8009001e004c05b834d081a051a013c015003e1944194401fa2f6005400b80d302ea007c13c8221236e0ca200fc015002e034c0ba9023065246dc20d94ad001200bc0fb4019803245ec00f8175021e010400c401f8032007c0ba8027082e0014014802d87061a94059402982ea009c20b819a803f005c97d80d2803305d40138417017e006401d805302ea009c20b8005002a044c1e74019807605d40138417000a00a400f8067005a03a402e80a700320e5202ec017016202da01dc175021e00ac0ba8027082e027401d405382ea009c20b800500a60274087805d005605cc354806480bb05d495b801924f1014e02983cf000a1abc00a829c80a702140024027800a45ac013805300ba175403590e51be200ac01d406b800a45ac013805300ba175403586a9208637c4015817280d700148b5802700a601742ea90f31be200ac032d087073642a202ec80f21d21a9481e40538baa0102013d16b0baa00140ba809d0056009c020802d9e9600a415686a50d5e05c41c69084804f1d340de828e800b00140168053069a45ec0134053816e0012016c005002b005c03540079d220eb474b400582ea00b48db8005000e071c01581ef00ce0054029834d1922066401781fb144e264451f4053800e00140158026805f0624110822703fe467200ac1ef00ce071c00b87e5001200549bc402d800a00ac00383288057005c032402782ea007c03e8066800b0014929800702ea18dc2ea8027082e0ca2013d25302ea007c10d832904a6106c17194bd01c10016003802b04c60014033802702ce01f2013c1750bbe005c06987f9000e00ac13180050baa009c31d8329082e094c20d801305c60384193899c804f05d42ef801701a61fe4003802b04c6001403385d5198e0fcc0098417017e07746724013834a067c26b8f80800b05d408785d5038e005c00f83f3085e034c002802d00263dcc0fb80b90836017405f88fb00fe009a015c175000e071c00b802b003e0fcc217802d1ee600bc5f88acb030e28fa017c1750bbe005c06987f9003e0fcc217800f005a06942ea80a316b20b8c28e800303be105c044402b80ce00ac1a6807c8057071c5f88199147d001e02081750c5218ac2ea8007035600e420b82530836067c17180e1001205b40c480c109161032003c16302ae071c020801701a605d4314862b0bbe175401581671922028422c8f81005e105c129821b01c21944550811b000d00be00b80d302ea042c23981c71922010431585d50bc22a840cc8779005e048c0ca402f82ea042c00b84030636448c68289ca8057071c2a78c90804f071c6484017802e00bc0d28027290a055c01c4027802e055c0134017802e058c017802b0072013631580408057058c013c02f0111005e00b81c10bbe00bc01380410651009e0e085df0bae05d420080f300b600bc068869b24a610c4027827f27ea0294171916f079e02fc013808d0ef2001404c80130099009e01780bf24a6057c0bb920100ce28cc35281c7090d005e00b80d100a6010431686270ca20804315863d005600bc0c680270166195c07580b3033609fc0908e1f1cf6124c30e4121a0e63d4c1ee812081d700bc0598175198e066c068827f062e03ac7628e2102430efc1358c0709ae3002075c27f071a09b4712849317f902ce7658ebb071a3b92013c02f033607947658ebb071a009a053c17509361f9433683c480fb071c3f2405380fa019c0158017005e03441e780bf0652014c99e928f25a606fc046c4230d4a071c3f34053805e0ca40ba810b09ae14748ec82e2809b014c026802c80fb)))) (q (q (ReplayFast.packedGroup 6 0x11b407083e505c2025a022c001006a49240808167031e0352020c0cb09ae06941db819f06b20f4415d8041025e464408080e0808305ac10a403f8002253a00bc001252250d40ce8016807b0fac49d4025817e06c40008973004a076403a402f831200ba01dc15b1dd500ce0028066803f112400f4031890634a2013c2ab1a11009610081b100c50086002819304020dc49a38d42803700540138197025a24e2009c107090a17c4722400f813e08b41dc81b7063a1b2c68a4009803a115426640078766076a002c001000a006c0039195004200cc018800f25c6002402491bd007a2aca002c01b000e465401080330062003c971870d03ea07c408c8005001201248de87e91d3d002638683790392246a002c005074611ca003c0090066001a007c36700a5002600d80090496001401980210e1a004a004c03300421c340c485770aea00c400d800f000a055c00492d3251e11dc0128307039a43da007c03300760dac284803106ce4b8c0108189003605bc01f804b01b20bec969928f004a1c342358ee50fd2003a01fc021086500ee0c48033003600840b0815f07e203740ab8143009e092a019c01b00420d840af83f10066055c1258437255200fa019c03106c2058478d803302be037408484f5024a00749688389000203dc2668204800f006c01080012552017400380490089004e003801300920de2018c01b06520084954803106c24a2421b803e8063006c194802125a60084386801b06524aa48ca82f5000a02dc01880bf0092040c77f4031816e1fa40e6837900ca0aac8be40298066059c0f88349042d008e2f39432803700c400d836100aa00fa00dc65100420dac0008161006201048bd862d0036008c0618d07004a00a402483791dfd00c6010870d0c5200841b092d102c2057c1dc832b25163c6c06140218042194401880210ca20dac06b80410c5a137c006821f10b20582018cfe90045008601d8061000a25cc018836706d60084971836104ce246c320805b09ae0a543d4405b8d1a016a030c03b00620d9c1b5802125c60d8413381a5040a093c3468295000224e4035403b80620d840248e9700620dac3ff8286804300ec010803104ce0ca41b0836b06ce02b4030406b8c66246a01dc2f5000a0084018836100d60564133832906ce02b466587ff00760c12035c03106520d841b38021015a0bd400282670ffe130449c818500290086018836106d60ca41b382670a16055429180d500c20124346814500d600847bc8ee709ce403a035d03920761c5481540618d1a0bd400289731272246c3208ef080b724e477840518a560ca4425926a8063032c0d2816102be049c0188035076e2d64028814101ee08fc28e805b06520e2c09c4051800200c401a806a807b061451440318062057c0b082670d1a0374084803300a20ca2018c06102be058406e80010196099c3ff81a5006203f401e40318d1a042401980310652494c111820d090a04dc778406b899a0d4a02dc16102be049c5ac80fb076e04a4065806b00b606b414f406b82d6069419482f50a3a148c0b184ad01be0852030c15f0252058402d83290a4612b406f851d024e032c0d2819f01fe03f48c5816b00d608541dc80610506089a030c1df02be049c8c5812902c2016c1948523095a032c0d2819f02d61474035800101ea04742c187f91eca018413380ff10c21ffc0fe92bf2402024c04d406b82be016c19480010a4604a446f8ff924020894062405b82be04a40b080010196099c0d2842d006612b45fd851f00d605ac0cf80ff00e213ec08e87f900b6212c7938f19017a023c03c83d3244901e68af8d1680d700cc425841e80a74b54011c0012406009400080530dfa008a029c3670002480c05a83f102fe3c6c05b803500a64a1488b8f4d1ed61c8c7ac405386ce0fc40bf80b7006a436483587250e46439c28b90f480531c348178fff0e3a411a012c22f0292040a011c367004a00a402987ff016a445c1338367006a145c0114053804a3c6c0324025816e3c6c90180b5004a0de402491171e8900961b383f1016e00940b181a500d60edc8ad838b11e20e4490180b502fe17ac01a815f024e01e42c184dd0de6014a012c1e902820094828871d215501ae03580b706ce418438e90c880d702dc1b3863d00521c6c38c90568053040c03587ff016a13ac8df81850a5a00a2035c065039e02d488b91be80cb13a438081cd07962faa01ac03500d6019497282f308ee093a01ac0ff02c20d9c3ab8034807b06b4126403580fe000407f819f047e07b4422803522460d9c23d803c80ff079c891403d800200f40d783a5077e424a03ec75702d901ae07f80d502c205641b48651088d019600084cd0002075c04e92e503c2074202ec8db047600d2029d117004500ae26b80d7005501163868a850027004c77440438262426201dd44f052100e60c4805e806f0e9422f402f82f605f41ed9290805b03bc16480f105d500ae17a802d01aa00ac26b819f034a3e0423784710546035410482f50652494c00291b30c6a218411a81e30dee00c40da813506de088c12d8037017d00ae10486e909ae067c07c86f12322069406b832900563e04016cd291a4a102468c402b88a611542f6842f003900a604a8a3a804f1304107818314961b6c528401f8396240a00cc005099900267a381a50032) (ReplayFast.packedGroup 6 0x9c247400f800a000c000800b0196050492f812300b2010c3348ed50af200bc03b802506d20202005c0050006050401c400982ce00160028003010900060008066800f3a5c0208e0e800700cc000c0010006051c0088015028a059c0f883d500c2001c0a0803502b6032c71e8e95011611c423c805700aa023402f801d0a3a004c0418329005a00c2003c01500da0024003800b076e0ee4025801a8017032c00a806d0006051c00c800f001600540f881670022051412e807d072601aa007c0150032005c1ea83ef02c6032c0f8816700da000c0a38153002205143448b4121722f648a68055001e01ac1c9879305ce0b1a007c00f1b110066065801507aa07c40b3806d0006054c008804b00ba01ec0db807d168242e45ec82c70d96363a00bc01507aa07c40368003028e054c03180e3009601748b88bd900f9002600a81f102ce01b4001814702a6067c01b80cb07ce00240098277002e0122009c19f002a0f5400881450af2135c02f40098196067c00a83d500c2059c00881450012267402f8bc31e662e5a008c003002a0f4400883b902a6051c06583190026059c0f8812b003d004e0028003002200548e0815302b64d1c21c8ee08023005478d8011002a004c1af81d3000600541af81470646056c9a391591dc201141d98a268027000c0a940118006054c0088015000209bc00c940307a201840fa835f0646004c97181d5268617548c783288023006400a800104de500c1e8806103ea04ac0f88167028a0ee48e083e90646230c0098011003f0e7c466807300e9004e3468015028a008400940199e360052001c0030001002e344808700c9000e00a81f501ba07c402383d502ce00ec0a2815b004600ac8eb8181001600a401683290a3a0bd400c8ee1000601fc7f4801e805b0f543288fe900b500a600a8145005100ae011801503ea03740f88047028a0024014cf1b027d008e065801507aa0514083819f005200d4011802b0031008e00a8145020e056c109808b07aa032c01481f1196e066a00fc3b306e60114513401b988e0054137868d0d120a14034801b1e6d005e01187f8802b011401e8a6e800b00b401f804f00ce00145374007802a001a006c00d002d0006000801e80530034014402f800200ba047c001036502360068f80810f00040434003801a000a045c1a1000d0226055800680d300040344085800210a2040c00d061d01fe0008d4080fb0004640407b800250b203cc001286901d60068dc880e7000494840718002236a036c00d047501ae00080ae80cb217c00340638192001a030c00d227d017e00682f880bb00040068d5080b700040068cfa80ab003489e405380024852027c18b000d012e000808a809300342c14045832e001a020c0c7000d00fe0c88006807b068c0034037801a05b201ac00d02c900b60c28006804f003402440078002240c000802d006a05fc4ba802712761b7400389610b2a25cc336874311121da43e380050ef2060c0768805122629f44a19403125625b48e0854311a2246a013c00d000200dc003896112e600b401a817f12ea19b478d89031c96222c433803d123619044838205093a1af4933861b004e24c434783d3238a08b469090b9174100f6000802d000e00143bc910707aa007a01bc001005a00d40bf8975000a001c01b8f1b00da240a01bc001005a00d40bf8975000e25844b9866d12d61b6c0a788890ed200143bc854b12761a341a8833f11a2250c020891a806b0004016803512ea09bc4898007000a1de40c18902806b00340008007006a240c39c802d000a08ac0364035800225cc00389610b2a00b40028779076606e401e402d8002253c00683df04920064003c001008a00dc01a802d07be001c1df815b11b601640334007800201144b38037006a25cc01f8067039e01641bc870d12da001c1d2804d2131012665b933d02f50116006802d07be050403e40438246057a01cc757045100d6000803712d600d401c8067007f0004099802c807300044b986690246040c05b807707ba071201bc001005a0f7c02f4035805a00d4000891300020f7c1224035806a000405b810312da25ac4b38931075e0e9484b92a9196e09b201ac00107b605e401b8967001a00044b683a5022e25ac1d7802d07be032c0b381410c32082c0868091033200d4033844f0b060b7c02140378002240a016c001005a253c0068001006e08ec4ba4037800225cc00280670766240c2cc81b91e3624ea016c001007e00144a18067068e01140f881f504de0f540238975120600dc4b68379133a2f0c09f8543005a4f5410b80e512d61b4413b403780020114137897502ce00140338943068e00dc01c896a808b0004002801f00cd00e6000800500ce25cc1d98897120500de000818f005500d61d78036805b0ed40d4401585920014083868d007200b40228197002a00d2022c039032e2a3a01cc19700722a42020c35f23821a2483440398dc603c4164868d000a041c01ac54b1f0d00c6000825711c60a943b0400d800200340198189003d00360008038801306ec0658041008a0124006800109ae067c0d2858301ba00c482c800880630694425807300f6106a006c049008200d40b38c65001a00c2024c041008a06ec0d281df09ae03540fc804902d605a400e9059009e1fec31480308093032c1db819f0b06)) (q (ReplayFast.packedGroup 2 0x2002c011005e0012009c00f00f2000c000866900090046001800102460012007c00300024ff40024007801a001c38f8e9c801b0004044800480170014004800b019600040e7800f00064ff409180590cd23b5403b800d00a1000e0008005000601c41df80891d29003e00180050002073c007808f0e1a) (q (ReplayFast.packedGroup 1 0xe008852b00050006002800100222472002c01500260014004810880170014007800b00a50026009800f019600440018009000a01ba00ac01102b2) (ReplayFast.packedGroup 0 0x400280028003013400040058152000600280010016001a002c00d1d29)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32187 : (runProg 6 (evenMask 217) (s32187,get4 s32187 0) p32187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h16 h60 h63 h64 h68 h78 h80 h88 h100 h103 h108 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R Z7640 u88 88),(R u1 Z3 1)⟩,⟨Z989,(R Z5058 u78 78),Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5568 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6718 u4 4) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z289,Z3868,(R (R Z7753 u64 64) u108 108),Z289⟩,⟨(R Z1198 u88 88),(R Z5163 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,Z5736,Z1971,Z1971⟩,⟨Z2780,(R (R (R Z6811 u4 4) u68 68) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z505,(R Z4763 u78 78),Z505,Z505⟩,⟨Z1360,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1360,Z1360⟩,⟨(R Z2184 u108 108),(R (R Z5960 u4 4) u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3009 60),(R (R (R Z6880 u4 4) u64 64) u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z776,(R (R Z4911 u78 78) u100 100),Z776,Z776⟩,⟨(R u93 Z1484 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z7272 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7662 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z5079 u78 78),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1765,(R (R Z5607 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z6739 u4 4) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z328,(R Z4215 u100 100),Z7785,Z328⟩,⟨Z1215,(R (R (R (R Z5189 u63 63) u78 78) u120 120) u127 127),Z1215,Z1215⟩,⟨Z2032,(R (R Z5770 u100 100) u120 120),Z2032,Z2032⟩,⟨Z2841,(R (R (R (R Z6828 u4 4) u64 64) u68 68) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z544,Z4804,Z544,Z544⟩,⟨Z1393,Z5321,Z1393,Z1393⟩,⟨Z2232,(R (R Z5998 u4 4) u68 68),Z2232,Z2232⟩,⟨(R u60 Z3067 60),Z6999,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z793 16),Z4947,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1500,(R Z5450 u120 120),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6504,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3500,Z7375,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R Z7679 u88 88),(R u1 Z102 1)⟩,⟨Z1107,(R Z5113 u78 78),Z1107,Z1107⟩,⟨Z1824,Z5645,Z1824,Z1824⟩,⟨(R u60 Z2646 60),(R (R Z6759 u4 4) u68 68),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4511 u63 63) u127 127),Z7813,(R u16 Z361 16)⟩,⟨(R u93 Z1292 93),Z5220,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,(R Z5807 u120 120),Z2048,Z2048⟩,⟨(R u49 Z2895 49),(R (R (R Z6847 u4 4) u64 64) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z563,(R Z4841 u103 103),Z563,Z563⟩,⟨(R u60 Z1417 60),(R Z5348 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2251,Z6030,Z2251,Z2251⟩,⟨(R Z3182 u64 64),(R Z7107 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z906,(R Z4992 u100 100),Z906,Z906⟩,⟨(R u93 Z1535 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2469,(R Z6567 u64 64),Z2469,Z2469⟩,⟨Z3547,Z7517,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3826,Z7719,(R u65 Z239 65)⟩,⟨(R Z1147 u88 88),(R Z5139 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z6795 u4 4) u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4735,(R (R Z7832 u64 64) u108 108),(R u65 Z441 65)⟩,⟨Z1337,(R Z5254 u120 120),Z1337,Z1337⟩,⟨Z2133,(R (R Z5846 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u60 Z2962 60),(R (R (R Z6863 u4 4) u68 68) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z4875 u63 63) u127 127),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1445,(R Z5386 u120 120),Z1445,Z1445⟩,⟨(R u45 Z2309 45),Z6220,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩,⟨⟨Z954,(R Z5030 u103 103),Z954,Z954⟩,⟨(R u16 Z1623 16),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R Z7590 u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R (R Z7645 u88 88) u108 108),(R u65 Z19 65)⟩,⟨Z994,(R (R Z5065 u78 78) u103 103),Z994,Z994⟩,⟨Z1725,(R (R Z5576 u63 63) u127 127),Z1725,Z1725⟩,⟨(R u113 Z2553 113),(R (R Z6722 u4 4) u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z296,Z3876,(R Z7767 u64 64),Z296⟩,⟨Z1203,(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),Z1203,Z1203⟩,⟨Z1975,(R Z5743 u120 120),Z1975,Z1975⟩,⟨(R Z2784 u120 120),(R (R Z6815 u4 4) u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4772,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1369,Z5298,Z1369,Z1369⟩,⟨(R Z2188 u108 108),(R (R Z5974 u4 4) u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6914,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R Z4920 u63 63) u78 78) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1488 93),Z5424,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R (R Z6468 u88 88) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,Z7281,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R (R Z7666 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z1042,(R (R (R Z5087 u63 63) u78 78) u127 127),Z1042,Z1042⟩,⟨Z1782,(R Z5615 u100 100),Z1782,Z1782⟩,⟨(R u113 Z2603 113),(R (R Z6743 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,(R (R Z4310 u63 63) u127 127),(R Z7793 u64 64),Z334⟩,⟨Z1219,Z5195,Z1219,Z1219⟩,⟨Z2036,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2036,Z2036⟩,⟨Z2847,(R (R (R Z6832 u4 4) u68 68) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z548,Z4811,Z548,Z548⟩,⟨Z1402,(R (R Z5326 u63 63) u127 127),Z1402,Z1402⟩,⟨(R Z2238 u108 108),(R (R Z6006 u4 4) u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7017 u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4962 u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1504 29),(R Z5456 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z6527,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3527,Z7393,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R (R Z7684 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1116,(R (R Z5119 u78 78) u103 103),Z1116,Z1116⟩,⟨Z1832,(R (R Z5652 u63 63) u127 127),Z1832,Z1832⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z6766 u4 4) u68 68),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7819 u108 108),(R u16 Z368 16)⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨Z2071,(R (R Z5816 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u113 Z2933 113),(R (R Z6851 u4 4) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z571 16),Z4852,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1424,Z5358,Z1424,Z1424⟩,⟨Z2257,(R Z6056 u88 88),Z2257,Z2257⟩,⟨Z3198,(R Z7121 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z921,Z5006,Z921,Z921⟩,⟨(R u29 Z1556 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),Z6595,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3569,Z7535,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z262,Z3830,Z7724,Z262⟩,⟨Z1155,(R Z5143 u78 78),Z1155,Z1155⟩,⟨Z1948,(R (R Z5707 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2742,(R (R (R Z6799 u4 4) u68 68) u108 108),Z2742,Z2742⟩⟩,⟨⟨Z455,Z4744,(R Z7839 u64 64),Z455⟩,⟨Z1345,Z5262,Z1345,Z1345⟩,⟨Z2156,Z5855,Z2156,Z2156⟩,⟨Z2982,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4887,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1453,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1453,Z1453⟩,⟨(R u109 Z2314 109),Z6350,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,Z7164,Z3333,Z3333⟩⟩,⟨⟨Z962,Z5037,Z962,Z962⟩,⟨(R (R Z1653 u80 80) u88 88),Z5526,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6668,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,(R Z7612 u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R (R Z7651 u64 64) u88 88),(R u65 Z23 65)⟩,⟨Z1002,(R (R Z5069 u78 78) u120 120),Z1002,Z1002⟩,⟨Z1755,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R Z6726 u4 4) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3881,Z7774,Z300⟩,⟨Z1207,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1207,Z1207⟩,⟨Z1987,(R (R (R Z5749 u63 63) u120 120) u127 127),Z1987,Z1987⟩,⟨Z2797,(R (R (R Z6820 u4 4) u68 68) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z522,Z4779,Z522,Z522⟩,⟨Z1383,(R (R Z5306 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2199,(R (R (R Z5982 u4 4) u68 68) u88 88),Z2199,Z2199⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6975 u88 88) u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z785 16),Z4926,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1492 93),Z5434,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z6476 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,(R Z7291 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R (R Z7671 u88 88) u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z5096 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5624 u63 63) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z6748 u4 4) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4334,Z7804,(R Z348 u103 103)⟩,⟨Z1224,(R Z5204 u120 120),Z1224,Z1224⟩,⟨Z2040,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z2040,Z2040⟩,⟨Z2856,(R (R Z6839 u4 4) u68 68),Z2856,Z2856⟩⟩,⟨⟨Z555,(R (R Z4825 u63 63) u127 127),Z555,Z555⟩,⟨Z1409,Z5333,Z1409,Z1409⟩,⟨Z2243,(R (R Z6014 u4 4) u68 68),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7022,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4978 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5460 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R Z6542 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3534,(R Z7501 u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z7708,(R u65 Z130 65)⟩,⟨Z1128,(R Z5125 u78 78),Z1128,Z1128⟩,⟨(R u45 Z1873 45),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z6771 u4 4) u68 68),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z383,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7823 u108 108),Z383⟩,⟨Z1327,(R Z5239 u103 103),Z1327,Z1327⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z5827 u63 63) u103 103) u127 127),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2946,(R (R (R Z6855 u4 4) u64 64) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z578 16),(R Z4859 u100 100),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u60 Z1429 60),Z5366,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2262 60),Z6118,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3209,Z7126,Z3209,Z3209⟩⟩,⟨⟨Z927,(R Z5014 u100 100),Z927,Z927⟩,⟨(R u93 Z1580 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z6620,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3575,Z7552,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z270,Z3858,(R Z7731 u64 64),Z270⟩,⟨Z1170,(R (R Z5150 u78 78) u100 100),Z1170,Z1170⟩,⟨Z1954,(R Z5717 u103 103),Z1954,Z1954⟩,⟨Z2750,(R (R Z6803 u4 4) u68 68),Z2750,Z2750⟩⟩,⟨⟨Z475,(R Z4751 u78 78),Z7843,Z475⟩,⟨Z1349,(R (R Z5269 u100 100) u103 103),Z1349,Z1349⟩,⟨Z2162,(R (R Z5862 u63 63) u127 127),Z2162,Z2162⟩,⟨Z2992,(R (R Z6871 u4 4) u68 68),Z2992,Z2992⟩⟩,⟨⟨Z724,(R Z4899 u120 120),Z724,Z724⟩,⟨(R Z1463 u124 124),(R Z5404 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2318 109),Z6395,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,Z7204,Z3341,Z3341⟩⟩,⟨⟨Z972,(R (R Z5046 u63 63) u127 127),Z972,Z972⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5538 u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6692,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,Z7619,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7658 u88 88),(R u65 Z28 65)⟩,⟨Z1019,(R Z5074 u78 78),Z1019,Z1019⟩,⟨(R Z1760 u100 100),(R (R Z5597 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2578 49),(R (R Z6735 u4 4) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z316,(R Z4132 u78 78),(R Z7780 u108 108),Z316⟩,⟨Z1211,(R (R Z5183 u78 78) u120 120),Z1211,Z1211⟩,⟨Z2001,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2001,Z2001⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R (R Z6824 u4 4) u68 68) u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z539,Z4788,Z539,Z539⟩,⟨Z1389,Z5313,Z1389,Z1389⟩,⟨Z2212,(R (R Z5990 u4 4) u68 68),Z2212,Z2212⟩,⟨(R u60 Z3060 60),(R Z6985 u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4936 u63 63) u127 127),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1496 93),Z5441,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),(R Z6481 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3491,Z7314,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7675 u88 88),Z88⟩,⟨Z1091,(R Z5104 u78 78),Z1091,Z1091⟩,⟨Z1819,Z5636,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R (R Z6754 u4 4) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4354 u120 120),Z7808,(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z5211,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2044,Z2044⟩,⟨(R Z2864 u64 64),(R (R Z6843 u4 4) u68 68),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z559,Z4836,Z559,Z559⟩,⟨Z1413,Z5341,Z1413,Z1413⟩,⟨Z2247,(R (R Z6022 u4 4) u68 68),Z2247,Z2247⟩,⟨Z3158,(R Z7033 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4986,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z6552,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3542,(R Z7508 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3817,(R Z7715 u108 108),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),(R (R Z5134 u78 78) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5689 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z6775 u4 4) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z7828 u108 108),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1332,(R Z5243 u120 120),Z1332,Z1332⟩,⟨(R u109 Z2115 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2952,(R (R Z6859 u4 4) u68 68),Z2952,Z2952⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4866 u100 100),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1440,(R Z5377 u100 100),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6155,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7154 u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z933,(R (R (R Z5020 u63 63) u100 100) u127 127),Z933,Z933⟩,⟨(R u93 Z1591 93),(R Z5499 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),(R Z6632 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,(R (R Z7571 u88 88) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z277,Z3862,Z7746,Z277⟩,⟨Z1193,(R Z5158 u78 78),Z1193,Z1193⟩,⟨Z1963,(R Z5727 u103 103),Z1963,Z1963⟩,⟨Z2768,(R (R Z6807 u4 4) u68 68),Z2768,Z2768⟩⟩,⟨⟨Z495,(R Z4757 u78 78),(R Z7852 u64 64),Z495⟩,⟨Z1356,(R Z5281 u120 120),Z1356,Z1356⟩,⟨Z2179,(R (R (R Z5871 u63 63) u120 120) u127 127),Z2179,Z2179⟩,⟨(R Z2996 u124 124),(R (R Z6875 u4 4) u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4905 u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1474 29),Z5410,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3384,(R Z7235 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z984,(R Z5052 u120 120),Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5558 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6699 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3644,(R (R Z7636 u88 88) u108 108),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R Z7641 u88 88),(R u1 Z4 1)⟩,⟨Z990,(R Z5060 u78 78),Z990,Z990⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5571 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R (R (R Z6719 u4 4) u68 68) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3873,Z7754,Z292⟩,⟨(R Z1199 u88 88),(R (R (R Z5164 u63 63) u78 78) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,(R (R Z5737 u63 63) u127 127),Z1972,Z1972⟩,⟨(R Z2781 u120 120),(R (R Z6812 u4 4) u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4767 u63 63) u78 78) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,(R Z5294 u120 120),Z1362,Z1362⟩,⟨(R Z2185 u108 108),(R (R Z5962 u4 4) u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3015,(R (R (R Z6882 u4 4) u64 64) u68 68),Z3015,Z3015⟩⟩,⟨⟨(R u16 Z778 16),(R Z4912 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1485 93),Z5418,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R Z6451 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,(R Z7273 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z7663 u88 88),(R u1 Z42 1)⟩,⟨(R Z1039 u68 68),(R Z5081 u78 78),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1770,(R Z5608 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2590 49),(R (R Z6740 u4 4) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,Z4234,Z7787,Z329⟩,⟨Z1216,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1216,Z1216⟩,⟨Z2033,(R Z5772 u100 100),Z2033,Z2033⟩,⟨Z2843,(R (R Z6829 u4 4) u68 68),Z2843,Z2843⟩⟩,⟨⟨Z545,(R Z4805 u103 103),Z545,Z545⟩,⟨Z1394,Z5322,Z1394,Z1394⟩,⟨Z2235,(R (R Z6000 u4 4) u68 68),Z2235,Z2235⟩,⟨(R u60 Z3068 60),Z7007,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4948 u120 120),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1501 29),Z5452,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R Z6508 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3501,(R Z7377 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R (R Z7681 u64 64) u88 88),(R u1 Z103 1)⟩,⟨Z1108,(R (R (R Z5114 u63 63) u78 78) u127 127),Z1108,Z1108⟩,⟨Z1826,(R (R Z5646 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2647,(R (R Z6760 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u16 Z362 16),Z4534,(R Z7814 u64 64),(R u16 Z362 16)⟩,⟨(R u93 Z1293 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2049,Z5809,Z2049,Z2049⟩,⟨(R u113 Z2921 113),(R (R Z6848 u4 4) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z564,(R (R Z4848 u63 63) u127 127),Z564,Z564⟩,⟨(R u60 Z1420 60),Z5350,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2252 60),Z6046,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3183,(R (R Z7111 u88 88) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z907,(R (R Z5001 u63 63) u127 127),Z907,Z907⟩,⟨Z1553,(R Z5482 u103 103),Z1553,Z1553⟩,⟨Z2475,(R Z6574 u108 108),Z2475,Z2475⟩,⟨Z3551,Z7518,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z244,Z3827,Z7720,Z244⟩,⟨Z1148,(R (R Z5140 u78 78) u103 103),Z1148,Z1148⟩,⟨Z1945,(R (R Z5701 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2731,(R (R Z6796 u4 4) u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z4738,Z7833,(R u65 Z446 65)⟩,⟨Z1342,(R (R Z5257 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2136,(R Z5848 u120 120),Z2136,Z2136⟩,⟨Z2965,(R (R (R Z6864 u4 4) u68 68) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4879 u103 103) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,⟨(R u45 Z2310 45),Z6222,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3318,Z7160,Z3318,Z3318⟩⟩,⟨⟨Z957,(R (R Z5032 u103 103) u120 120),Z957,Z957⟩,⟨(R Z1628 u64 64),(R (R Z5508 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),Z6660,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,(R Z7598 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7646 u88 88),(R u65 Z20 65)⟩,⟨Z996,(R Z5066 u78 78),Z996,Z996⟩,⟨Z1735,(R Z5577 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R (R Z6723 u4 4) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3877,Z7770,(R Z297 u78 78)⟩,⟨Z1204,(R Z5172 u78 78),Z1204,Z1204⟩,⟨Z1976,Z5745,Z1976,Z1976⟩,⟨Z2785,(R (R (R Z6817 u4 4) u64 64) u68 68),Z2785,Z2785⟩⟩,⟨⟨(R Z511 u78 78),Z4773,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1380,(R (R Z5302 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2189,(R (R Z5976 u4 4) u68 68),Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6925 u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z782 16),Z4921,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1489 93),(R Z5427 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z6470 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7284,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R (R Z7667 u88 88) u108 108),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z5089 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2604 113),(R (R Z6745 u4 4) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z4314,(R Z7799 u108 108),Z340⟩,⟨Z1220,Z5197,Z1220,Z1220⟩,⟨Z2037,(R (R Z5779 u100 100) u120 120),Z2037,Z2037⟩,⟨Z2850,(R (R Z6833 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨Z550,(R (R Z4812 u63 63) u127 127),Z550,Z550⟩,⟨Z1406,Z5328,Z1406,Z1406⟩,⟨(R Z2239 u108 108),(R (R Z6008 u4 4) u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7019 u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z798 16),Z4964,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u29 Z1505 29),Z5457,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),(R Z6532 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3528,Z7490,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R (R Z7686 u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z1117,(R Z5120 u78 78),Z1117,Z1117⟩,⟨Z1835,(R Z5659 u120 120),Z1835,Z1835⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6768 u4 4) u68 68),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z369,(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7820 u108 108),Z369⟩,⟨Z1321,(R Z5231 u120 120),Z1321,Z1321⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5819 u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),(R (R Z6852 u4 4) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z572 16),Z4854,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1426 60),(R (R Z5362 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2258 60),Z6082,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3205,Z7122,Z3205,Z3205⟩⟩,⟨⟨Z922,Z5007,Z922,Z922⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6599 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3570,(R Z7547 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z263,Z3831,Z7728,Z263⟩,⟨Z1158,(R (R Z5144 u78 78) u120 120),Z1158,Z1158⟩,⟨Z1950,(R Z5710 u100 100),Z1950,Z1950⟩,⟨Z2744,(R (R Z6800 u4 4) u68 68),Z2744,Z2744⟩⟩,⟨⟨Z459,Z4746,Z7840,Z459⟩,⟨Z1346,Z5263,Z1346,Z1346⟩,⟨Z2157,(R (R Z5856 u63 63) u127 127),Z2157,Z2157⟩,⟨Z2989,(R (R (R (R Z6868 u4 4) u64 64) u68 68) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4888 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1456,(R Z5399 u120 120),Z1456,Z1456⟩,⟨(R u109 Z2315 109),(R Z6354 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7167,Z3335,Z3335⟩⟩,⟨⟨Z967,(R Z5038 u120 120),Z967,Z967⟩,⟨(R Z1654 u88 88),(R (R Z5531 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),(R Z6671 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,(R Z7613 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R (R Z7653 u88 88) u108 108),(R u65 Z24 65)⟩,⟨Z1004,(R Z5071 u78 78),Z1004,Z1004⟩,⟨Z1756,(R (R Z5586 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z6728 u4 4) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,(R (R Z4047 u63 63) u127 127),(R Z7776 u108 108),Z308⟩,⟨Z1208,(R Z5178 u78 78),Z1208,Z1208⟩,⟨Z1996,(R (R Z5752 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2803,(R (R (R Z6821 u4 4) u68 68) u88 88),Z2803,Z2803⟩⟩,⟨⟨Z524,(R (R Z4783 u63 63) u127 127),Z524,Z524⟩,⟨Z1384,(R Z5308 u120 120),Z1384,Z1384⟩,⟨Z2209,(R (R (R Z5984 u4 4) u68 68) u88 88),Z2209,Z2209⟩,⟨(R u60 Z3054 60),(R Z6976 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4929 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1493 93),Z5436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R Z6478 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3470,Z7307,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R (R (R Z7672 u64 64) u88 88) u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R Z5097 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5627 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6750 u4 4) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4336,Z7805,(R Z349 u103 103)⟩,⟨Z1225,(R (R Z5207 u63 63) u127 127),Z1225,Z1225⟩,⟨Z2041,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2041,Z2041⟩,⟨Z2859,(R (R Z6840 u4 4) u68 68),Z2859,Z2859⟩⟩,⟨⟨Z556,(R Z4828 u100 100),Z556,Z556⟩,⟨Z1410,Z5335,Z1410,Z1410⟩,⟨Z2244,(R (R Z6016 u4 4) u68 68),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7024,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4979,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2397 45),(R Z6544 u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3536,(R (R Z7505 u88 88) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3811,(R Z7712 u108 108),(R Z139 u68 68)⟩,⟨Z1131,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R (R Z5679 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z6772 u4 4) u68 68) u108 108),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4671 u63 63) u127 127),(R Z7824 u108 108),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1328,Z5240,Z1328,Z1328⟩,⟨Z2083,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2083,Z2083⟩,⟨(R u60 Z2947 60),(R (R (R Z6856 u4 4) u68 68) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4860 u100 100) u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u60 Z1431 60),Z5368,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2264,(R Z6122 u88 88),Z2264,Z2264⟩,⟨Z3306,Z7128,Z3306,Z3306⟩⟩,⟨⟨Z930,(R Z5015 u100 100),Z930,Z930⟩,⟨(R u93 Z1581 93),(R Z5495 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6624,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3578,Z7553,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z271,Z3859,(R Z7734 u108 108),Z271⟩,⟨Z1172,(R (R (R Z5153 u78 78) u100 100) u120 120),Z1172,Z1172⟩,⟨Z1956,Z5719,Z1956,Z1956⟩,⟨Z2753,(R (R Z6804 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨Z478,(R Z4752 u78 78),(R Z7845 u64 64),Z478⟩,⟨Z1353,(R (R Z5273 u100 100) u120 120),Z1353,Z1353⟩,⟨Z2170,(R Z5864 u120 120),Z2170,Z2170⟩,⟨(R Z2993 u124 124),(R (R Z6872 u4 4) u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4900 u63 63) u120 120) u127 127),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1464 u124 124),Z5406,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2319 109),(R Z6402 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,Z7223,Z3373,Z3373⟩⟩,⟨⟨Z979,(R Z5047 u120 120),Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5541 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6694,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,Z7628,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R (R Z7659 u64 64) u88 88),(R u65 Z32 65)⟩,⟨Z1024,(R Z5075 u78 78),Z1024,Z1024⟩,⟨(R Z1761 u100 100),Z5599,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2579 49),(R (R (R Z6736 u4 4) u68 68) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,(R Z4170 u78 78),(R (R Z7781 u64 64) u108 108),Z320⟩,⟨Z1212,(R Z5185 u78 78),Z1212,Z1212⟩,⟨Z2003,(R (R (R Z5764 u100 100) u103 103) u120 120),Z2003,Z2003⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z6825 u4 4) u68 68) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z541,(R (R Z4798 u63 63) u127 127),Z541,Z541⟩,⟨Z1390,Z5316,Z1390,Z1390⟩,⟨Z2229,(R (R Z5992 u4 4) u68 68),Z2229,Z2229⟩,⟨(R u60 Z3061 60),Z6986,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z790 16),Z4939,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1497 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z6486 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,(R Z7325 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R Z7676 u88 88),(R u1 Z99 1)⟩,⟨Z1095,(R (R Z5107 u78 78) u103 103),Z1095,Z1095⟩,⟨Z1820,(R (R Z5637 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2626,(R (R Z6756 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z353,(R Z4356 u120 120),Z7809,Z353⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,(R Z5798 u120 120),Z2045,Z2045⟩,⟨(R Z2865 u64 64),(R (R Z6844 u4 4) u68 68),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z560,(R (R Z4837 u63 63) u127 127),Z560,Z560⟩,⟨Z1414,(R Z5342 u100 100),Z1414,Z1414⟩,⟨(R u60 Z2248 60),(R (R Z6024 u4 4) u68 68),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3179 u64 64),(R Z7088 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z883,(R Z4987 u120 120),Z883,Z883⟩,⟨(R u93 Z1530 93),(R Z5473 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6554,Z2435,Z2435⟩,⟨Z3543,(R (R Z7511 u64 64) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3818,(R Z7716 u108 108),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),(R Z5136 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R (R Z5692 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2713 113),(R (R Z6776 u4 4) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R (R Z4731 u63 63) u127 127),(R (R Z7829 u64 64) u108 108),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1333,Z5245,Z1333,Z1333⟩,⟨(R u109 Z2116 109),(R Z5839 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),(R (R Z6860 u4 4) u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4867 u63 63) u100 100) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1441,(R (R Z5378 u100 100) u120 120),Z1441,Z1441⟩,⟨(R u45 Z2303 45),Z6156,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7155 u108 108),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z934,(R Z5021 u103 103),Z934,Z934⟩,⟨(R u93 Z1593 93),Z5501,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R Z6640 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3593,(R Z7572 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z283,Z3863,(R Z7748 u108 108),Z283⟩,⟨(R Z1195 u88 88),(R Z5159 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1966,(R (R Z5728 u103 103) u120 120),Z1966,Z1966⟩,⟨Z2769,(R (R Z6808 u4 4) u68 68),Z2769,Z2769⟩⟩,⟨⟨Z499,(R (R Z4758 u78 78) u100 100),Z499,Z499⟩,⟨Z1357,Z5283,Z1357,Z1357⟩,⟨Z2180,(R (R Z5954 u4 4) u68 68),Z2180,Z2180⟩,⟨(R Z2998 u124 124),(R (R Z6876 u4 4) u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4906 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5411 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,(R Z7236 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z985,(R (R (R Z5053 u63 63) u120 120) u127 127),Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6713 u4 4) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,(R Z7637 u88 88),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3654,(R (R Z7642 u64 64) u88 88),(R u1 Z12 1)⟩,⟨Z991,(R Z5062 u78 78),Z991,Z991⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R (R Z6720 u4 4) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3874,Z7755,(R Z294 u78 78)⟩,⟨Z1200,(R (R Z5165 u78 78) u103 103),Z1200,Z1200⟩,⟨Z1973,(R Z5739 u120 120),Z1973,Z1973⟩,⟨(R Z2782 u120 120),(R (R Z6813 u4 4) u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4768,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1363,Z5296,Z1363,Z1363⟩,⟨(R Z2186 u108 108),(R (R Z5966 u4 4) u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3041,(R (R (R Z6883 u4 4) u64 64) u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z779 16),(R Z4916 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1486 93),Z5419,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z6454 u88 88),Z2329,Z2329⟩,⟨Z3455,(R Z7274 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R Z7664 u88 88),(R u1 Z43 1)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z5083 u78 78),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1771,(R Z5610 u100 100),Z1771,Z1771⟩,⟨(R u49 Z2591 49),(R (R (R Z6741 u4 4) u68 68) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,(R (R Z4251 u63 63) u127 127),Z7791,Z331⟩,⟨Z1217,Z5193,Z1217,Z1217⟩,⟨Z2034,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2034,Z2034⟩,⟨Z2844,(R (R Z6830 u4 4) u68 68),Z2844,Z2844⟩⟩,⟨⟨Z546,Z4808,Z546,Z546⟩,⟨Z1395,(R Z5323 u120 120),Z1395,Z1395⟩,⟨(R Z2236 u108 108),(R (R (R Z6002 u4 4) u68 68) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3072 60),(R Z7015 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4951 u63 63) u127 127),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1502 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6512,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3505,(R Z7381 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7682 u88 88),(R u1 Z104 1)⟩,⟨Z1111,(R (R Z5117 u78 78) u100 100),Z1111,Z1111⟩,⟨Z1829,(R Z5648 u120 120),Z1829,Z1829⟩,⟨(R u60 Z2648 60),(R (R Z6761 u4 4) u68 68),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z363,(R (R Z4549 u63 63) u127 127),(R Z7816 u64 64),Z363⟩,⟨(R u93 Z1299 93),Z5224,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2050,(R (R Z5810 u63 63) u127 127),Z2050,Z2050⟩,⟨(R u113 Z2927 113),(R (R (R Z6849 u4 4) u68 68) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,(R Z4849 u100 100),Z565,Z565⟩,⟨(R u60 Z1422 60),(R (R Z5351 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2254 60),Z6050,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3195,(R Z7114 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z908,(R Z5002 u100 100),Z908,Z908⟩,⟨(R u29 Z1554 29),(R Z5483 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6578,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3564,Z7519,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z247,Z3828,Z7721,Z247⟩,⟨Z1149,(R Z5141 u78 78),Z1149,Z1149⟩,⟨Z1946,(R Z5703 u120 120),Z1946,Z1946⟩,⟨Z2734,(R (R Z6797 u4 4) u68 68),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z4740,(R Z7836 u64 64),(R u65 Z447 65)⟩,⟨Z1343,Z5259,Z1343,Z1343⟩,⟨Z2150,(R (R (R Z5849 u63 63) u120 120) u127 127),Z2150,Z2150⟩,⟨Z2978,(R (R (R Z6865 u4 4) u68 68) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4881 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,(R (R Z5389 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u45 Z2312 45),Z6224,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,Z7161,Z3328,Z3328⟩⟩,⟨⟨Z959,(R (R (R Z5035 u63 63) u103 103) u127 127),Z959,Z959⟩,⟨Z1639,Z5514,Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3616,Z7599,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7648 u88 88),(R u65 Z21 65)⟩,⟨Z998,(R Z5067 u78 78),Z998,Z998⟩,⟨Z1736,Z5579,Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R (R (R Z6724 u4 4) u68 68) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3878,Z7772,(R Z298 u78 78)⟩,⟨Z1205,(R (R Z5174 u78 78) u120 120),Z1205,Z1205⟩,⟨Z1983,(R (R Z5746 u63 63) u127 127),Z1983,Z1983⟩,⟨(R Z2786 u120 120),(R (R (R Z6818 u4 4) u68 68) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z512,(R Z4776 u103 103),Z512,Z512⟩,⟨Z1381,(R Z5303 u120 120),Z1381,Z1381⟩,⟨Z2197,(R (R Z5978 u4 4) u68 68),Z2197,Z2197⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6952 u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z783 16),Z4922,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1490 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R Z6472 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,Z7287,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R (R Z7668 u88 88) u108 108),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R Z5093 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,(R Z5621 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R (R Z6746 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z4316,(R Z7801 u108 108),Z343⟩,⟨Z1221,(R Z5200 u103 103),Z1221,Z1221⟩,⟨Z2038,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2038,Z2038⟩,⟨Z2852,(R (R Z6834 u4 4) u68 68),Z2852,Z2852⟩⟩,⟨⟨Z551,Z4814,Z551,Z551⟩,⟨Z1407,Z5329,Z1407,Z1407⟩,⟨(R Z2240 u108 108),(R (R Z6010 u4 4) u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7020 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z802 16),(R (R Z4965 u63 63) u127 127),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 Z1506 29),Z5458,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6534,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3531,Z7495,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R (R Z7687 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1119,(R Z5122 u78 78),Z1119,Z1119⟩,⟨Z1839,(R (R Z5662 u63 63) u127 127),Z1839,Z1839⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z6769 u4 4) u68 68),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4619 u63 63) u127 127),(R Z7821 u108 108),(R u16 Z373 16)⟩,⟨Z1322,Z5233,Z1322,Z1322⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z5822 u63 63) u103 103) u127 127),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2939 113),(R (R Z6853 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z575,(R Z4855 u120 120),Z575,Z575⟩,⟨Z1427,Z5364,Z1427,Z1427⟩,⟨(R u60 Z2259 60),Z6086,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3207,Z7124,Z3207,Z3207⟩⟩,⟨⟨Z923,(R Z5008 u120 120),Z923,Z923⟩,⟨(R u29 Z1565 29),(R Z5490 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6604 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3572,(R Z7548 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z267,Z3832,(R Z7729 u64 64),Z267⟩,⟨Z1167,(R Z5146 u78 78),Z1167,Z1167⟩,⟨Z1951,(R Z5711 u100 100),Z1951,Z1951⟩,⟨Z2748,(R (R Z6801 u4 4) u68 68),Z2748,Z2748⟩⟩,⟨⟨Z471,(R Z4747 u120 120),(R Z7841 u64 64),Z471⟩,⟨Z1347,(R Z5264 u120 120),Z1347,Z1347⟩,⟨Z2158,(R Z5858 u120 120),Z2158,Z2158⟩,⟨Z2990,(R (R Z6869 u4 4) u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4893 u63 63) u127 127),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1461 u124 124),Z5401,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2316 109),Z6378,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,(R Z7169 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z968,(R (R Z5041 u63 63) u127 127),Z968,Z968⟩,⟨(R Z1655 u80 80),Z5536,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z6676,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3620,(R Z7614 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R Z7654 u88 88),(R u65 Z25 65)⟩,⟨Z1007,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1007,Z1007⟩,⟨Z1758,Z5587,Z1758,Z1758⟩,⟨Z2575,(R (R Z6729 u4 4) u68 68),Z2575,Z2575⟩⟩,⟨⟨Z309,Z4102,(R Z7777 u108 108),Z309⟩,⟨Z1209,(R (R Z5179 u78 78) u120 120),Z1209,Z1209⟩,⟨Z1998,(R (R Z5753 u100 100) u103 103),Z1998,Z1998⟩,⟨Z2810,(R (R (R (R Z6822 u4 4) u68 68) u88 88) u108 108),Z2810,Z2810⟩⟩,⟨⟨Z531,Z4784,Z531,Z531⟩,⟨Z1385,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1385,Z1385⟩,⟨Z2210,(R (R Z5986 u4 4) u68 68),Z2210,Z2210⟩,⟨(R u60 Z3055 60),(R Z6979 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4932,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1494 93),Z5438,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),(R Z6479 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3488,(R Z7308 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7673 u88 88),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z5098 u78 78) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5631 u63 63) u103 103) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z6751 u4 4) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4338 u103 103),Z7806,(R Z350 u103 103)⟩,⟨Z1226,Z5208,Z1226,Z1226⟩,⟨Z2042,(R Z5790 u103 103),Z2042,Z2042⟩,⟨(R Z2861 u64 64),(R (R (R Z6841 u4 4) u68 68) u108 108),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z557,Z4829,Z557,Z557⟩,⟨Z1411,(R Z5336 u120 120),Z1411,Z1411⟩,⟨(R u60 Z2245 60),(R (R Z6018 u4 4) u68 68),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7025,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4980,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5464 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),Z6546,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3538,(R Z7506 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3813,(R Z7713 u108 108),(R u1 Z195 1)⟩,⟨Z1140,(R (R Z5128 u78 78) u100 100),Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R Z5682 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R (R Z6773 u4 4) u68 68),Z2681,Z2681⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4691 u63 63) u127 127),(R (R Z7826 u64 64) u108 108),(R (R Z402 u68 68) u88 88)⟩,⟨Z1329,Z5241,Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R (R Z5833 u103 103) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2949 60),(R (R Z6857 u4 4) u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z594,(R Z4861 u100 100),Z594,Z594⟩,⟨(R u60 Z1432 60),(R Z5369 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2297 45),Z6130,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7152 u108 108),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z931,(R Z5016 u100 100),Z931,Z931⟩,⟨(R u93 Z1582 93),Z5497,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),(R Z6626 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3579,(R Z7566 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z273,Z3860,Z7736,Z273⟩,⟨Z1186,(R (R (R (R Z5156 u63 63) u78 78) u100 100) u127 127),Z1186,Z1186⟩,⟨Z1960,Z5720,Z1960,Z1960⟩,⟨Z2754,(R (R (R Z6805 u4 4) u64 64) u68 68),Z2754,Z2754⟩⟩,⟨⟨Z488,(R Z4754 u78 78),Z7849,Z488⟩,⟨Z1354,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1354,Z1354⟩,⟨Z2171,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2171,Z2171⟩,⟨(R Z2994 u124 124),(R (R (R Z6873 u4 4) u64 64) u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z750,(R (R Z4903 u63 63) u127 127),Z750,Z750⟩,⟨(R Z1465 u124 124),(R (R Z5407 u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2320 109),(R Z6403 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,Z7225,Z3375,Z3375⟩⟩,⟨⟨Z980,Z5049,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5543 u100 100) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6695,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,(R Z7629 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3689,(R (R Z7660 u88 88) u108 108),(R u65 Z34 65)⟩,⟨Z1030,(R Z5077 u78 78),Z1030,Z1030⟩,⟨(R Z1762 u100 100),Z5601,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2587 49),(R (R Z6737 u4 4) u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z321,(R (R (R Z4187 u63 63) u78 78) u127 127),Z7782,Z321⟩,⟨Z1213,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1213,Z1213⟩,⟨Z2030,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2030,Z2030⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z6826 u4 4) u68 68) u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z542,Z4800,Z542,Z542⟩,⟨Z1391,Z5318,Z1391,Z1391⟩,⟨Z2230,(R (R Z5994 u4 4) u68 68),Z2230,Z2230⟩,⟨(R u60 Z3062 60),Z6987,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z791 16),Z4941,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1498 93),Z5443,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z6488 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3496,(R (R Z7336 u88 88) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R (R Z7677 u64 64) u88 88),(R u1 Z100 1)⟩,⟨Z1096,(R Z5109 u78 78),Z1096,Z1096⟩,⟨Z1821,Z5638,Z1821,Z1821⟩,⟨Z2628,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z355 16),(R Z4392 u103 103),(R Z7811 u64 64),(R u16 Z355 16)⟩,⟨(R u93 Z1286 93),Z5217,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2046,(R (R Z5801 u63 63) u127 127),Z2046,Z2046⟩,⟨(R Z2866 u64 64),(R (R Z6845 u4 4) u68 68),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z561,(R Z4839 u100 100),Z561,Z561⟩,⟨Z1415,Z5345,Z1415,Z1415⟩,⟨Z2249,(R (R (R Z6026 u4 4) u64 64) u68 68),Z2249,Z2249⟩,⟨(R Z3180 u64 64),(R Z7100 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z894,(R (R Z4990 u63 63) u127 127),Z894,Z894⟩,⟨(R u93 Z1531 93),Z5475,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2453 16),Z6560,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3545,Z7512,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3824,(R (R Z7717 u64 64) u108 108),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5137 u63 63) u78 78) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R (R Z6793 u4 4) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4733 u78 78),(R Z7830 u108 108),(R u65 Z434 65)⟩,⟨Z1335,(R (R Z5246 u63 63) u127 127),Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),(R (R Z6861 u4 4) u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4872 u120 120),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1442,(R Z5380 u100 100),Z1442,Z1442⟩,⟨(R u45 Z2305 45),(R Z6208 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7156 u108 108),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z936,(R Z5025 u120 120),Z936,Z936⟩,⟨(R Z1604 u127 127),(R (R Z5502 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2510 113),(R Z6644 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3594,(R Z7574 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z285,Z3864,(R Z7749 u108 108),Z285⟩,⟨(R Z1196 u88 88),(R Z5160 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1967,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1967,Z1967⟩,⟨Z2777,(R (R Z6809 u4 4) u68 68),Z2777,Z2777⟩⟩,⟨⟨Z500,(R (R Z4760 u78 78) u103 103),Z500,Z500⟩,⟨Z1358,(R (R Z5284 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2182,(R (R Z5956 u4 4) u68 68),Z2182,Z2182⟩,⟨Z2999,(R (R (R Z6877 u4 4) u64 64) u68 68),Z2999,Z2999⟩⟩,⟨⟨(R Z773 u80 80),(R Z4908 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1479 29),(R Z5413 u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R Z7250 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z986,(R (R Z5056 u63 63) u127 127),Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5562 u103 103) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6715 u4 4) u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,(R Z7638 u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R Z7643 u88 88),(R u1 Z18 1)⟩,⟨Z993,(R Z5064 u78 78),Z993,Z993⟩,⟨Z1723,(R Z5573 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R (R Z6721 u4 4) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3875,(R Z7765 u64 64),(R Z295 u78 78)⟩,⟨Z1202,(R (R (R Z5168 u78 78) u103 103) u120 120),Z1202,Z1202⟩,⟨Z1974,(R (R Z5742 u63 63) u127 127),Z1974,Z1974⟩,⟨(R Z2783 u120 120),(R (R Z6814 u4 4) u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z508 u78 78),Z4770,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1368,(R (R Z5297 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2187,(R (R Z5968 u4 4) u68 68),Z2187,Z2187⟩,⟨Z3045,(R Z6910 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4917 u78 78) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1487 93),Z5420,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R Z6460 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R Z7275 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R Z7665 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z5084 u78 78) u120 120),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1772,(R (R Z5613 u100 100) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R (R Z6742 u4 4) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z4294,Z7792,Z332⟩,⟨Z1218,Z5194,Z1218,Z1218⟩,⟨Z2035,(R (R Z5775 u100 100) u120 120),Z2035,Z2035⟩,⟨Z2846,(R (R Z6831 u4 4) u68 68),Z2846,Z2846⟩⟩,⟨⟨Z547,(R Z4809 u120 120),Z547,Z547⟩,⟨Z1396,Z5325,Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R (R (R Z6004 u4 4) u68 68) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7016 u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z796 16),Z4961,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1503 29),Z5455,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨Z3506,Z7384,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R Z7683 u88 88),(R u65 Z125 65)⟩,⟨Z1114,(R Z5118 u78 78),Z1114,Z1114⟩,⟨Z1830,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1830,Z1830⟩,⟨Z2651,(R (R Z6765 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4551 u63 63) u127 127),(R Z7818 u108 108),(R u16 Z367 16)⟩,⟨Z1304,Z5229,Z1304,Z1304⟩,⟨Z2053,(R (R (R Z5813 u63 63) u120 120) u127 127),Z2053,Z2053⟩,⟨(R u113 Z2928 113),(R (R Z6850 u4 4) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4851 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1423 60),(R Z5353 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2256 60),(R Z6054 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3197,(R (R Z7117 u64 64) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z920,(R Z5004 u103 103),Z920,Z920⟩,⟨(R u29 Z1555 29),(R (R Z5484 u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6587,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3566,(R Z7530 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z261,Z3829,(R Z7722 u64 64),Z261⟩,⟨Z1154,(R Z5142 u78 78),Z1154,Z1154⟩,⟨Z1947,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1947,Z1947⟩,⟨Z2737,(R (R Z6798 u4 4) u68 68),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z452 65),(R Z4741 u100 100),Z7838,(R u65 Z452 65)⟩,⟨Z1344,(R Z5260 u103 103),Z1344,Z1344⟩,⟨Z2151,(R (R Z5852 u63 63) u127 127),Z2151,Z2151⟩,⟨Z2979,(R (R (R Z6866 u4 4) u68 68) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4882 u63 63) u103 103) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,(R (R Z5393 u103 103) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R Z6266 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R Z7162 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z960,Z5036,Z960,Z960⟩,⟨Z1645,(R (R Z5520 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u113 Z2515 113),Z6666,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,Z7606,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z7649 u88 88),(R u65 Z22 65)⟩,⟨Z1000,(R Z5068 u78 78),Z1000,Z1000⟩,⟨Z1737,(R (R Z5580 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R (R Z6725 u4 4) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3879,Z7773,(R Z299 u78 78)⟩,⟨Z1206,(R Z5176 u78 78),Z1206,Z1206⟩,⟨Z1984,(R Z5748 u120 120),Z1984,Z1984⟩,⟨Z2787,(R (R (R Z6819 u4 4) u68 68) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z519,Z4778,Z519,Z519⟩,⟨Z1382,Z5305,Z1382,Z1382⟩,⟨Z2198,(R (R Z5980 u4 4) u68 68),Z2198,Z2198⟩,⟨(R Z3049 u124 124),Z6969,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4924,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z6474 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,Z7288,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R (R Z7669 u88 88) u108 108),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z5094 u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1811,Z5623,Z1811,Z1811⟩,⟨(R u113 Z2612 113),(R (R (R Z6747 u4 4) u64 64) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,Z4328,Z7803,Z347⟩,⟨Z1222,Z5203,Z1222,Z1222⟩,⟨Z2039,(R (R Z5784 u100 100) u120 120),Z2039,Z2039⟩,⟨Z2853,(R (R Z6835 u4 4) u68 68),Z2853,Z2853⟩⟩,⟨⟨Z554,Z4815,Z554,Z554⟩,⟨Z1408,(R Z5332 u103 103),Z1408,Z1408⟩,⟨Z2241,(R (R Z6012 u4 4) u68 68),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7021 u64 64) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4975 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),Z5459,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),Z6536,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3533,Z7497,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,Z7699,(R u65 Z129 65)⟩,⟨Z1120,(R (R Z5123 u78 78) u120 120),Z1120,Z1120⟩,⟨Z1871,(R Z5667 u100 100),Z1871,Z1871⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6770 u4 4) u68 68),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R Z376 u4 4),(R Z4627 u103 103),(R (R Z7822 u64 64) u108 108),(R Z376 u4 4)⟩,⟨Z1323,(R (R Z5234 u63 63) u127 127),Z1323,Z1323⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5824 u103 103) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2942,(R (R Z6854 u4 4) u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4858 u63 63) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1428 60),(R Z5365 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2261 60),Z6088,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3208,Z7125,Z3208,Z3208⟩⟩,⟨⟨Z926,(R (R Z5011 u63 63) u127 127),Z926,Z926⟩,⟨(R u29 Z1567 29),Z5492,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),Z6608,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3574,(R Z7549 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z269,Z3854,Z7730,Z269⟩,⟨Z1169,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1169,Z1169⟩,⟨Z1953,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1953,Z1953⟩,⟨Z2749,(R (R Z6802 u4 4) u68 68),Z2749,Z2749⟩⟩,⟨⟨Z472,(R (R Z4750 u63 63) u127 127),(R Z7842 u64 64),Z472⟩,⟨Z1348,(R (R Z5267 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2159,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2159,Z2159⟩,⟨Z2991,(R (R Z6870 u4 4) u68 68),Z2991,Z2991⟩⟩,⟨⟨Z696,(R (R Z4897 u63 63) u127 127),Z696,Z696⟩,⟨(R Z1462 u124 124),(R (R Z5402 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7170,Z3339,Z3339⟩⟩,⟨⟨Z969,(R Z5043 u120 120),Z969,Z969⟩,⟨(R (R Z1656 u80 80) u88 88),Z5537,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z6680,Z2522,Z2522⟩,⟨Z3632,(R Z7615 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7656 u88 88),(R u65 Z27 65)⟩,⟨Z1017,(R Z5073 u78 78),Z1017,Z1017⟩,⟨(R Z1759 u100 100),Z5593,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2576 49),(R (R Z6734 u4 4) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z310,(R (R Z4119 u63 63) u127 127),(R Z7778 u108 108),Z310⟩,⟨Z1210,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1210,Z1210⟩,⟨Z1999,(R (R Z5757 u100 100) u120 120),Z1999,Z1999⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z6823 u4 4) u68 68) u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z534,Z4785,Z534,Z534⟩,⟨Z1388,(R (R Z5312 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2211,(R (R Z5988 u4 4) u68 68),Z2211,Z2211⟩,⟨(R u60 Z3056 60),(R Z6980 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z788 16),(R Z4933 u120 120),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1495 93),(R Z5439 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R Z6480 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3489,(R Z7313 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3735,(R Z7674 u88 88),(R Z87 u68 68)⟩,⟨(R u93 Z1088 93),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1817 u103 103),Z5633,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6753 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4340 u103 103),(R Z7807 u64 64),(R Z351 u103 103)⟩,⟨Z1254,Z5209,Z1254,Z1254⟩,⟨Z2043,(R (R Z5792 u103 103) u120 120),Z2043,Z2043⟩,⟨(R Z2862 u64 64),(R (R Z6842 u4 4) u68 68),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z558,Z4831,Z558,Z558⟩,⟨Z1412,(R (R Z5339 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2246,(R (R Z6020 u4 4) u68 68),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7028,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4981 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5469 u100 100) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),Z6548,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3540,(R Z7507 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3816,(R Z7714 u108 108),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R (R Z5130 u78 78) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R (R Z6774 u4 4) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4707 u63 63) u127 127),(R Z7827 u108 108),(R (R Z403 u80 80) u88 88)⟩,⟨Z1330,Z5242,Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2950 60),(R (R Z6858 u4 4) u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4864 u100 100) u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u60 Z1433 60),(R (R Z5372 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2298 45),Z6154,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7153 u108 108),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z932,(R (R Z5017 u100 100) u120 120),Z932,Z932⟩,⟨(R u93 Z1590 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z6630 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R Z7567 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z276,Z3861,Z7739,Z276⟩,⟨Z1190,(R (R Z5157 u78 78) u103 103),Z1190,Z1190⟩,⟨Z1962,(R (R Z5724 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2757,(R (R (R Z6806 u4 4) u68 68) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z489,(R Z4755 u78 78),(R Z7851 u64 64),Z489⟩,⟨Z1355,Z5280,Z1355,Z1355⟩,⟨Z2172,(R (R Z5868 u63 63) u127 127),Z2172,Z2172⟩,⟨(R Z2995 u124 124),(R (R Z6874 u4 4) u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z767,(R Z4904 u78 78),Z767,Z767⟩,⟨(R u29 Z1473 29),(R Z5408 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z6424 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,(R Z7232 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z983,(R (R Z5050 u63 63) u127 127),Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6696,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3642,(R Z7632 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3690,(R Z7661 u88 88),Z35⟩,⟨(R (R Z1036 u68 68) u88 88),(R (R Z5078 u78 78) u100 100),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1763,Z5606,Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R (R Z6738 u4 4) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z323,Z4196,Z7783,Z323⟩,⟨Z1214,(R (R Z5188 u78 78) u120 120),Z1214,Z1214⟩,⟨Z2031,(R Z5769 u100 100),Z2031,Z2031⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z6827 u4 4) u68 68) u88 88),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z543,Z4801,Z543,Z543⟩,⟨Z1392,(R Z5319 u103 103),Z1392,Z1392⟩,⟨Z2231,(R (R Z5996 u4 4) u68 68),Z2231,Z2231⟩,⟨(R u60 Z3066 60),Z6989,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z792 16),Z4945,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1499 93),Z5449,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z6496,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3498,(R (R Z7342 u64 64) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R Z7678 u88 88),(R u1 Z101 1)⟩,⟨Z1098,(R (R Z5111 u78 78) u120 120),Z1098,Z1098⟩,⟨Z1823,(R (R Z5642 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u60 Z2645 60),(R (R Z6758 u4 4) u68 68),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z356,(R (R Z4419 u63 63) u127 127),Z7812,Z356⟩,⟨(R u93 Z1287 93),(R Z5218 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,(R (R Z5806 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2893,(R (R Z6846 u4 4) u68 68),Z2893,Z2893⟩⟩,⟨⟨Z562,Z4840,Z562,Z562⟩,⟨Z1416,Z5347,Z1416,Z1416⟩,⟨(R u60 Z2250 60),(R (R (R Z6028 u4 4) u64 64) u68 68),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3181 u64 64),(R Z7106 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z905,Z4991,Z905,Z905⟩,⟨(R u93 Z1533 93),Z5476,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),Z6564,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3546,Z7516,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3825,Z7718,(R u65 Z233 65)⟩,⟨Z1146,(R (R Z5138 u78 78) u100 100),Z1146,Z1146⟩,⟨Z1937,(R (R Z5697 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4734,(R (R Z7831 u64 64) u108 108),(R u65 Z440 65)⟩,⟨Z1336,Z5253,Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5845,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2961 60),(R (R (R Z6862 u4 4) u64 64) u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4874,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1444,(R (R (R Z5381 u63 63) u100 100) u127 127),Z1444,Z1444⟩,⟨(R u45 Z2307 45),Z6212,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7157 u64 64) u108 108),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z941,(R (R Z5028 u63 63) u127 127),Z941,Z941⟩,⟨Z1606,(R Z5504 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6648 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R (R Z7577 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z286,Z3866,(R Z7750 u108 108),Z286⟩,⟨(R Z1197 u88 88),(R (R Z5161 u78 78) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(R Z5734 u120 120),Z1969,Z1969⟩,⟨Z2778,(R (R Z6810 u4 4) u68 68),Z2778,Z2778⟩⟩,⟨⟨Z501,(R Z4761 u78 78),Z501,Z501⟩,⟨Z1359,(R Z5286 u103 103),Z1359,Z1359⟩,⟨(R Z2183 u108 108),(R (R Z5958 u4 4) u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3003 60),(R (R Z6879 u4 4) u68 68),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4910 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z5414 u63 63) u120 120) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6440,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,Z7269,Z3422,Z3422⟩⟩,⟨⟨Z988,(R Z5057 u78 78),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6717 u4 4) u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,(R Z7639 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32187 ok32187)
