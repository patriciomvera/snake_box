import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 8707755023276515573828) (lf 57349)) (node (lf 101715094462601) (lf 86871082516496) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 7896017206044386557996) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 8559955857719852957704) (lf 876645) (lf 876645))) (node (node (lf 13356032135) (lf 878296495001272336) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 774711505085366296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 1008905279020630068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621353597059760200) (lf 134149814779916) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835717) (lf 107212987596830) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 7895981168451274506268) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 828747552983023628) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986896951) (lf 1107966880113098772) (lf 7986896951) (lf 7986896951))) (node (node (lf 46732801155093) (lf 1008911876090257472) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 7527091324072197799966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441649815) (lf 882795697320525860) (lf 119311441649815) (lf 119311441649815)) (node (lf 3375389) (lf 17181491270) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3408225) (lf 8707908145663846449220) (lf 1204363)) (node (lf 1302683) (lf 774698306382430224) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 918828887621337132) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 7305649318299359805448) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 13087408144) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707362447522) (lf 6715425574329711493144) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736542807803314182) (lf 123157516910646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315742797) (lf 6124994650483552600078) (lf 7315742797) (lf 7315742797))) (node (node (lf 96216999387271) (lf 810742501865848876) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362461229) (lf 7527091322972686172188) (lf 4362461229) (lf 4362461229)) (node (lf 1062970472097464516) (lf 891797947900542990) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 206716105818168) (lf 747680006884605974) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 810733704834072708) (lf 1008918473160097859) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 783720904437121068) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311374549144) (lf 1107976778201088038) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211559) (lf 135255768875116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 140751985492038) (lf 4630814725)) (node (lf 1302559) (lf 819734302656217104) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 100067235512366) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 8707754990291166740488) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399558) (lf 13087473688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 109961363914776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 117661166649416) (lf 44535120437257) (lf 44535120437257)) (node (lf 201218077835310) (lf 118756785913870) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 44531361898509) (lf 819750800632234030) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 117658213859356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 118757658886164) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248813248) (lf 129753378816036) (lf 17248813248) (lf 17248813248))) (node (node (lf 87421443301511) (lf 14362001475) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 98967321477172) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 118760544624710) (lf 1810525) (lf 1810525)) (node (lf 3391803) (lf 1153029267886997542) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 140753326932048) (lf 4764803079)) (node (lf 1400995) (lf 756690509505986584) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 819754093865517108) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927751) (lf 8781695088973470040072) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 963859940924637212) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234853) (lf 774711505353801756) (lf 7315234853) (lf 7315234853)) (node (lf 1044945627757707400) (lf 747682759421771784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007157) (lf 135249863294996) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1008905279020490804) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 6641611579735509680158) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 13154607172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3260681) (lf 134152767569976) (lf 3260681) (lf 3260681))) (node (node (lf 7896026202252887867526) (lf 6346382602065745772560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 13691584588) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338079) (lf 17181638683) (lf 6510338079) (lf 6510338079)) (node (lf 3211591) (lf 1153030368606601272) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 118760409792580) (lf 155655)) (node (lf 119307280490633) (lf 864783497096069136) (lf 119307280490633) (lf 119307280490633)) (node (lf 855787295240175770) (lf 7527091331768779194412) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 106994141370981130044981282) (lf 675614716265152520) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13745036271621) (lf 819744752043212816) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 864783497632940056) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 7527136373262611120182) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542568) (lf 9002749775282748817420) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7527046280383705464964) (lf 94569275613228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468943) (lf 7527055294175667142684) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 118757658820620) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880279) (lf 9003056024455457079316) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840614172431630340) (lf 918844280247222307) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 864777995511398430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 1062939682415673380) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522845) (lf 15972810832) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3514795) (lf 9003074065242245660740) (lf 1597587)) (node (lf 10478020865789331144716) (lf 7084333429808762830864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 117659287601196) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 828737103596027912) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 783715955561054232) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168335525) (lf 810731501447970840) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 7896125303430559924288) (lf 13490512007) (lf 13490512007)) (node (lf 130307900154029) (lf 107761669537806) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745239183) (lf 864785690951942188) (lf 11745239183) (lf 11745239183)) (node (lf 1369129474180087824) (lf 7527136358968959959068) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 8707854107422429315212) (lf 1062934733740933134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 208914994790460) (lf 1062931982679932950) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 30238650343447) (lf 117658683621460) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 918828893258481708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 118759605100600) (lf 761883) (lf 761883)) (node (lf 3178801) (lf 17181868148) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 1153055658313941062) (lf 13221568645)) (node (lf 10551960982613777399822) (lf 864770298930003984) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564855) (lf 8265006131814288850990) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 118756383260680) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 774708756574732316) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 117657945423896) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 117661435084876) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958119) (lf 1153055654555844622) (lf 1958119) (lf 1958119))) (node (node (lf 1140957193) (lf 1008901980485607470) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864341) (lf 819747501761806366) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791060496) (lf 10403102742) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 3219847) (lf 107763280150566) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879239) (lf 5756068777307456864272) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 900819992307105846) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 1098987171132375110) (lf 6510321693) (lf 6510321693)) (node (lf 3408193) (lf 1098969576328790054) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 1099005866923688040) (lf 2617434119)) (node (lf 10773348927599370608674) (lf 7379400274593406222360) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 864790090139303988) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1153055654153191432) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 10469531676) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 900812294920405020) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 118757658787848) (lf 7181279307) (lf 7181279307)) (node (lf 958549) (lf 7305793440084505690132) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 900819991971561526) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 783713202218582046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1269840) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 13153992772) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 7084252365015470014480) (lf 13745439023113) (lf 13745439023113)) (node (lf 499763) (lf 15033761888) (lf 499763) (lf 499763)) (node (lf 1585320401457348688) (lf 1071986464089030764) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408201) (lf 1098979471933440056) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1098986069003206724) (lf 1138821)) (node (lf 972861642219094152) (lf 1008898685172187152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575901) (lf 7527136367765052981292) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 108860778528776) (lf 1876163) (lf 1876163))) (node (node (lf 9740205138888510980100) (lf 918813493921603600) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 11275534360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878649893058) (lf 8265042165009354391606) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108407095464) (lf 118756651696140) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1171471) (lf 105564391891008) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 95667980976156) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939107644646129676) (lf 1098963530625744908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577650871) (lf 101165136543766) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091751) (lf 109961766567966) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004270018969750) (lf 882796796832153638) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3522847) (lf 15571026024) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1062958370958999622) (lf 1409359877)) (node (lf 85837127663780156267462668) (lf 95667175669776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 7527082325669036064814) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 972885280778911752) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001391241) (lf 900803493190197272) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160359) (lf 7896026202248525037592) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 12885590080) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 134149948997646) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 16040681615) (lf 698140415546802196) (lf 16040681615) (lf 16040681615)) (node (lf 17249001711) (lf 8707908120375079010326) (lf 17249001711) (lf 17249001711))) (node (node (lf 47830836371463) (lf 123158389325908) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653868811560468630) (lf 900815594260594734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955020955674) (lf 118760410406980) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375413) (lf 972885282657959972) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 134154915053648) (lf 11074183301)) (node (lf 104464276209814) (lf 109960827043856) (lf 104464276209814) (lf 104464276209814)) (node (lf 1581121) (lf 112161863598126) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1098953083654373384) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 810733699330375708) (lf 13624270987) (lf 13624270987)) (node (lf 15772000427) (lf 6715326497336932417564) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 15033172052) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990771) (lf 91269397528596) (lf 1990771) (lf 1990771))) (node (node (lf 10035389073414974177288) (lf 864790095440904244) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740197) (lf 6420241643651337650206) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 891797948437413910) (lf 5839167571) (lf 5839167571)) (node (lf 3416479) (lf 129753513033766) (lf 3416479) (lf 3416479))) (node (node (lf 118209782145171) (lf 6420151563962208682000) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 105564391243840) (lf 106115288719513) (lf 106115288719513)) (node (lf 761933) (lf 127553751547984) (lf 761933) (lf 761933)) (node (lf 3547567) (lf 882806687403638840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 734170311808974864) (lf 1108019663248212084) (lf 10134560903)) (node (lf 99517413531813) (lf 6346391613663047041048) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 7527172400960118521908) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 90169349013516) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720901) (lf 810737553727979550) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 11275567132) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1098963530357309448) (lf 13758980235) (lf 13758980235)) (node (lf 16443654372) (lf 9002893894868871446548) (lf 16443654372) (lf 16443654372))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 7084360459103108497438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 15838576667) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326223) (lf 134153572876356) (lf 3326223) (lf 3326223))) (node (node (lf 1261021641035644936) (lf 6346391609265000529936) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 417835) (lf 7527055302971760164908) (lf 417835) (lf 417835)) (node (lf 193520556802128) (lf 76974940848136) (lf 193520556802128) (lf 193520556802128)) (node (lf 3457357) (lf 1108004267937939512) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1062968272469459012) (lf 1138823)) (node (lf 1269787) (lf 6715389541134645952528) (lf 1269787) (lf 1269787)) (node (lf 499765) (lf 105564659515436) (lf 499765) (lf 499765)) (node (lf 1892547) (lf 129751499767816) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 1008885487811190800) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338443943) (lf 7084333434206809341976) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026932878448541828) (lf 112162400469046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943787) (lf 9003074034455920082956) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 13087604820) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 810733700471226396) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 738675560569667598) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986815033) (lf 129752439291926) (lf 7986815033) (lf 7986815033))) (node (node (lf 6641530511650192507012) (lf 112163272949836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 963857187447930910) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441666201) (lf 1044926383417786406) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260709) (lf 2097368) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 140750776565830) (lf 2483134469)) (node (lf 990878240020267148) (lf 8264952072126085890064) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 7527091332868290822190) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 9076680864566774104072) (lf 7852564549) (lf 7852564549))) (node (node (lf 6198790635083801870468) (lf 963853888912908312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 7896071238244798824472) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 918844280784126024) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 747675608838094862) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 11543085091) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 918820091528314908) (lf 16308936883) (lf 16308936883)) (node (lf 15973564558) (lf 828747553519894548) (lf 15973564558) (lf 15973564558)) (node (lf 17181884606) (lf 107763145932836) (lf 17181884606) (lf 17181884606))) (node (node (lf 84023517546408279848181766) (lf 1008923975214694486) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825655861) (lf 11678318638) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 1098986071620747332) (lf 1728715) (lf 1728715)) (node (lf 3359031) (lf 9002839861568947552294) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1099005860212703312) (lf 1105927)) (node (lf 352291) (lf 9664364560) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 8265105211006091182126) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 1062968268442927112) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 864776894858919964) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 711654508668895260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 698139315229851656) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880275) (lf 14496727060) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 98966985932852) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573477) (lf 7527046288075924013086) (lf 134702322573477) (lf 134702322573477)) (node (lf 1089988771729391762) (lf 11007123492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3383707) (lf 108863999754296) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145159) (lf 684626313834856464) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973658265) (lf 918844286421270600) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101304989) (lf 135250333057104) (lf 15101304989) (lf 15101304989)) (node (lf 3260741) (lf 1153029269094957112) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 92369916657680) (lf 1153055660595642472) (lf 11208351879)) (node (lf 125906229469349) (lf 7084261376612771282968) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336097181701) (lf 918833285667848244) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577781959) (lf 9395896332) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479126669) (lf 900809546275553310) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 7084324429206577840156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 698140415009931276) (lf 1679437) (lf 1679437)) (node (lf 134706416615604) (lf 118757188567060) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801122323) (lf 105558753960000) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424767508519) (lf 7896017198347805163550) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248573974) (lf 16510050422) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3277079) (lf 14497136710) (lf 3277079) (lf 3277079))) (node (node (lf 1261038683667202056) (lf 7084261372214724771856) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 140752589652184) (lf 81372987424776) (lf 140752589652184) (lf 140752589652184)) (node (lf 3342673) (lf 1153055657374416952) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 9002902928456405270596) (lf 90117)) (node (lf 119307280507017) (lf 774711504548495376) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 8264952087519248678956) (lf 1466539) (lf 1466539)) (node (lf 827427) (lf 9002677715489687502856) (lf 827427) (lf 827427))) (node (node (lf 1122313) (lf 783715955024183312) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 783718704340123672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 12080283700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608430249) (lf 135249326424076) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552966797) (lf 1008893184392585246) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 94568469331996) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 882790748511567884) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 140747421122580) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465157) (lf 12885426211) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 819741999237611550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 891802896575283236) (lf 135804250415255) (lf 135804250415255)) (node (lf 3391773) (lf 1769552) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3440993) (lf 8781695121958818873412) (lf 1335435)) (node (lf 1269907) (lf 94567664025616) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 112161729380396) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 747672310303211528) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 702645109250031640) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486285992611741450374) (lf 7084360455804573614104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 6789077437138304417806) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956871) (lf 810742495423397932) (lf 9731956871) (lf 9731956871)) (node (lf 3154485265) (lf 819740899725983772) (lf 3154485265) (lf 3154485265)) (node (lf 990904631520952460) (lf 85221681266702) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716105719864) (lf 7231952421693516349462) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 810733705035423876) (lf 1008918479804039244) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802505322663) (lf 810742502201393196) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866572952) (lf 882806692436803640) (lf 123159866572952) (lf 123159866572952)) (node (lf 3227943) (lf 17181802604) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 8707908146763358076998) (lf 9463472261)) (node (lf 10551816850382935736334) (lf 8264961079325340647440) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581247) (lf 7527136368864564609070) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 9002902895471056437256) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399556) (lf 711654507528044572) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044936279962468488) (lf 7896125281440327368728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 963882476215369804) (lf 57729259970569) (lf 57729259970569)) (node (lf 201218077802542) (lf 1071934784022380558) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 1140973577) (lf 864786796906020910) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 123155772080156) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 1044920335634071572) (lf 53331750395921) (lf 53331750395921)) (node (lf 3162371) (lf 134151425392676) (lf 3162371) (lf 3162371))) (node (node (lf 100615985504407) (lf 14362894422) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543157) (lf 1008905283852566580) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 1044943975603830854) (lf 6510321749) (lf 6510321749)) (node (lf 3522875) (lf 891803991053746214) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1099009158747635792) (lf 1543626759)) (node (lf 1466531) (lf 6641530511643681980440) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 8264961099116549947444) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927719) (lf 9076842994153359736840) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 963856087936163868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315234829) (lf 783718704608559132) (lf 7315234829) (lf 7315234829)) (node (lf 1044953874296258696) (lf 882790748243132424) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7852679253) (lf 17181081620) (lf 7852679253) (lf 7852679253))) (node (node (lf 1543675923) (lf 1008913530995081268) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 6715398556030482104350) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 13288128539) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3293449) (lf 135252279214136) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551489900678) (lf 6420169578360718196752) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495894168) (lf 123156577386580) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6376054815) (lf 1062977065811017832) (lf 6376054815) (lf 6376054815)) (node (lf 3227975) (lf 118759604486200) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3424599) (lf 1044942872669454404) (lf 548871)) (node (lf 119309428007061) (lf 900812294115098640) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 819749695819005996) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 8559964864919107715080) (lf 1892581) (lf 1892581))) (node (node (lf 40133852274697) (lf 864780748316999696) (lf 40133852274697) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 900812294651969560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342661) (lf 864791189650931766) (lf 112713432342661) (lf 112713432342661)) (node (lf 1049465172316979368) (lf 7231952416195958210572) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046286980976582794) (lf 107213927809068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96218744414351) (lf 783712102706954268) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 1044920335097200652) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880247) (lf 1153049057888632852) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657363) (lf 918844280247222339) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 7896071241543333707806) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270019068102) (lf 1071946881670430756) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3359007) (lf 16375513168) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 1153056757691367492) (lf 7158066364012550996100)) (node (lf 10478164980977407000588) (lf 7527055287578597376016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12684992669) (lf 123156845821996) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 8560117987306438590472) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 810737553325326360) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 8264952076524132401176) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503909063) (lf 112163071557696) (lf 15503909063) (lf 15503909063)) (node (lf 130307497500845) (lf 9530114062) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 900814494413422636) (lf 96217938911371) (lf 96217938911371)) (node (lf 167128854790160) (lf 864776895999770652) (lf 167128854790160) (lf 167128854790160)) (node (lf 1062970472097415308) (lf 1071941932995690510) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 208914994659388) (lf 1071939182068891670) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 47830836387863) (lf 117653516222531) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 94569274966060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 1071957876786708536) (lf 778323) (lf 778323)) (node (lf 3211569) (lf 17181884534) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 127557845188688) (lf 10000375941)) (node (lf 105014031999119) (lf 8265006115321614434320) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 105564793733166) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 1044909887320621064) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 11476770955) (lf 11476770955)) (node (lf 7181033515) (lf 123155503644696) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 123158993305676) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911023) (lf 82473304375316) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 11678277678) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 864783498035593246) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791027728) (lf 738675561106538518) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 3260675) (lf 11140726822) (lf 3260675) (lf 3260675))) (node (node (lf 118209782161559) (lf 5829855753602429288464) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974313) (lf 918834390816620598) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820749) (lf 1107994370387132486) (lf 6241820749) (lf 6241820749)) (node (lf 3440961) (lf 140748629082150) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 1108013066178445416) (lf 4764917767)) (node (lf 10773348923200854310916) (lf 702645110390882328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 7896071253637961613364) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 78074720927756) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 13087506460) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125901) (lf 918826693429919772) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996939) (lf 1044920334828765192) (lf 5167996939) (lf 5167996939)) (node (lf 958517) (lf 882786896194338836) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 100066497560630) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 7895990176750040891422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1769499) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 14497120324) (lf 3162383) (lf 3162383))) (node (node (lf 31337759301653) (lf 7379400270195359711248) (lf 31337759301653) (lf 31337759301653)) (node (lf 499739) (lf 6641611587432091074604) (lf 499739) (lf 499739)) (node (lf 193520556818524) (lf 1099008059235991579) (lf 193520556818524) (lf 193520556818524)) (node (lf 3457353) (lf 1107986671322398776) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1107993268392165444) (lf 1204357)) (node (lf 972878684850667668) (lf 11275468816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532541) (lf 864785692092792876) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 9127460872) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143286557491204) (lf 918841536031588368) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 7084324427007554584600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 918844288368394372) (lf 109963377180726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449976939) (lf 1062926485121794060) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 109962438402120) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 1107970729880502284) (lf 130305886871749) (lf 130305886871749)) (node (lf 1112522164304265398) (lf 108861718052886) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015777091735) (lf 918821191039942686) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 891803996086911014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178789) (lf 15839461484) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 1071965570347958342) (lf 2483101701)) (node (lf 103914386137229) (lf 7084360451406527102992) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 810743596075876398) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 8560172030501967134728) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187435657) (lf 918817891968114712) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402121) (lf 8264961083723387158552) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 8265105220901695832128) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833036972) (lf 135249460641806) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10671480967) (lf 94568939421740) (lf 10671480967) (lf 10671480967)) (node (lf 3691421747) (lf 7527172387765978988572) (lf 3691421747) (lf 3691421747)) (node (lf 16040648847) (lf 10403086356) (lf 16040648847) (lf 16040648847)) (node (lf 17248936127) (lf 1153049058022850582) (lf 17248936127) (lf 17248936127))) (node (node (lf 47832447049751) (lf 1335380) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 95668786593838) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1044942876092203076) (lf 1810643) (lf 1810643)) (node (lf 3424565) (lf 1153055656032239652) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 135254426697808) (lf 13221666949)) (node (lf 104464276209806) (lf 918813494458548240) (lf 104464276209806) (lf 104464276209806)) (node (lf 1441187619047702584) (lf 963865983540953134) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 1107960283043332104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 819744752848519196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 7084261378811794538524) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 123159664394326) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 101165002326036) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 864790088998453300) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 6641602572536254922782) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 85222218137622) (lf 16309215443) (lf 16309215443)) (node (lf 3449251) (lf 130853024677926) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488007) (lf 6641512492847125954576) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107875993) (lf 963875884648546368) (lf 101717107875993) (lf 101717107875993)) (node (lf 6241755165) (lf 129752774836304) (lf 6241755165) (lf 6241755165)) (node (lf 3178821) (lf 8707746009480191049784) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 684626312694005776) (lf 140753864687732) (lf 11208302727)) (node (lf 95119098552453) (lf 6420178589958019465240) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 900818887158333492) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 101164465455116) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 810734798842003486) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 6420241642551826022428) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925323) (lf 1107970729612066824) (lf 1925323) (lf 1925323)) (node (lf 134706416615604) (lf 891794095449096212) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1220629) (lf 900825489529700416) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 7379508364282998194206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617996332616565440534) (lf 15838961772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3408145) (lf 135253084520516) (lf 3408145) (lf 3408145))) (node (node (lf 1261038683667218452) (lf 6420178585559972954128) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11584834534455200006170) (lf 783720898799976492) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345474265) (lf 630578719991365640) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178833) (lf 9003056044246666379320) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1071975471724216388) (lf 1204359)) (node (lf 237595) (lf 7084324422609508073488) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 7527172396562072010796) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 134149546344456) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 1008913528579162128) (lf 92918464454791) (lf 92918464454791)) (node (lf 100616656707719) (lf 783709903683698712) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 1008906378532257846) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 1153051256375050252) (lf 15772246187) (lf 15772246187))) (node (node (lf 96216999387275) (lf 1376419) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 7896017197248293535772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 747682759824424974) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852597305) (lf 134150485868566) (lf 7852597305) (lf 7852597305))) (node (node (lf 702645114753925252) (lf 963882476215304259) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 100617327796375) (lf 10603888670) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622395033) (lf 1062940781927301158) (lf 123709622395033) (lf 123709622395033)) (node (lf 3309861) (lf 135255500439656) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 1044953874094161990) (lf 4630618117)) (node (lf 990895282651873428) (lf 98965710602256) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 819750795330633774) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 1153029265873731592) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 1008913529116033048) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 105563317338136) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 112163608428616) (lf 44535120453641) (lf 44535120453641)) (node (lf 201218077835366) (lf 9076545759876487626766) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 1187857) (lf 11544059948) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 7896125283639350624284) (lf 12282388627) (lf 12282388627)) (node (lf 15973531790) (lf 882790749048438804) (lf 15973531790) (lf 15973531790)) (node (lf 17181819070) (lf 11006509092) (lf 17181819070) (lf 17181819070))) (node (node (lf 87421443301523) (lf 1008923977362178134) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558553) (lf 864790095776448564) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 1107993270875504708) (lf 1728667) (lf 1728667)) (node (lf 3424567) (lf 882796791798988838) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1108013059601662032) (lf 1006706695)) (node (lf 417827) (lf 117657408552976) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 117659421818926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1071975467697684488) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 900805692213452828) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 698140414741495816) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577880243) (lf 129752305074196) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731948684) (lf 98961684193332) (lf 9731948684) (lf 9731948684)) (node (lf 103916265447589) (lf 774706002963824670) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327672045589) (lf 11141341222) (lf 64327672045589) (lf 64327672045589)) (node (lf 3178761) (lf 12348686392) (lf 3178761) (lf 3178761))) (node (node (lf 6715326495144419672198) (lf 83572547584016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288604825) (lf 109962437754952) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832738461) (lf 17181139024) (lf 14832738461) (lf 14832738461)) (node (lf 3293509) (lf 891813886658396216) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 107213659176976) (lf 1153056760107286632) (lf 13355835527)) (node (lf 99517413499013) (lf 711652309645639704) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 7896125296833490157620) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 14496661516) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 918821190502998046) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877763674252) (lf 7379472334386467536924) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388921925) (lf 10403020812) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443539636) (lf 1044916484390387732) (lf 16443539636) (lf 16443539636))) (node (node (lf 15944596496389) (lf 963875884313002048) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424767508503) (lf 8264952079822667284510) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 2097307) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375385) (lf 127556637229126) (lf 3375385) (lf 3375385))) (node (node (lf 84122774184073) (lf 7526983229984559317008) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 17181712604) (lf 7231790284410349322248) (lf 17181712604) (lf 17181712604)) (node (lf 3375445) (lf 1153056756886061112) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 9076689904751377694788) (lf 286725)) (node (lf 119309428007063) (lf 783718703803252752) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 876647) (lf 7231799291609604079624) (lf 876647) (lf 876647))) (node (node (lf 40133315338247) (lf 810737552788455440) (lf 40133315338247) (lf 40133315338247)) (node (lf 8412526037914533249156) (lf 810740302104395800) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 117659824472116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 17181016076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6346382602072256233604) (lf 10940039198) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154436111) (lf 6641611578635998052380) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 891797947766325260) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798647) (lf 1044953870738718740) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509573) (lf 12886237248) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407855638) (lf 100066161770526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 118758262923300) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440925) (lf 15570108496) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3473761) (lf 9076843027138708570180) (lf 1597579)) (node (lf 1269899) (lf 6641611572038928285712) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 1008900880974118956) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 8560036922513145774088) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 107213659242520) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 7379508360984463310872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504384708614) (lf 109964048269376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315497005) (lf 9076473702282449567758) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938927759) (lf 819749701120606252) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362461201) (lf 8264961085922410414108) (lf 4362461201) (lf 4362461201)) (node (lf 1062962225558880396) (lf 118757658837006) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206715971502136) (lf 828744800177422358) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1237015) (lf 13690830915) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 864785697729937452) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 891813891691561016) (lf 778333) (lf 778333)) (node (lf 3309863) (lf 135255903092846) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 1153049061244076102) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 100065222246416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 864786791604420654) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 9076689871766028861448) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 92369916755996) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962452104) (lf 112160387203096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 1008918473160163404) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958123) (lf 140751985033230) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898505) (lf 918829992434565166) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 783718704742776862) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 1071941933398343700) (lf 53331750363153) (lf 53331750363153)) (node (lf 3187075) (lf 135250937036836) (lf 3187075) (lf 3187075))) (node (node (lf 118208171548823) (lf 15033172003) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 12080971828) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 1062958374113345606) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 118758396526630) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 1062977069904658536) (lf 2617368583)) (node (lf 1351717) (lf 6715317487938654404632) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 100067638165556) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1153049057083326472) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720907) (lf 1008892084880957468) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 810740302372831260) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296242312) (lf 891797947497889800) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7852679253) (lf 747678907372978196) (lf 7852679253) (lf 7852679253))) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 7084333437505344225310) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 13288824902) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326217) (lf 17181376568) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551422750854) (lf 6641530507245635469328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845361676440) (lf 1376340) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1843297) (lf 1071984265065775208) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 1044936275599687736) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 1062957271447371844) (lf 77978150488493595035746308)) (node (lf 119309428007049) (lf 918826692624613392) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 8264961094718503436332) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 101164197019656) (lf 1925349) (lf 1925349))) (node (node (lf 9739988966106397196292) (lf 864770297789153296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109418018) (lf 92369177968664) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125907571875973) (lf 7896071254737473241142) (lf 125907571875973) (lf 125907571875973)) (node (lf 1049465172316979368) (lf 828739302619283468) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046286980775231620) (lf 95668787241006) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 7895990175650529263644) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 1062934733606715404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781975) (lf 9003074038853966594068) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190675) (lf 918844288233209928) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 105563719991326) (lf 101717107957911) (lf 101717107957911)) (node (lf 972895731106496662) (lf 1098968479434702884) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3408159) (lf 16509747280) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3162467) (lf 118760544010310) (lf 1089541)) (node (lf 10478164998020038606868) (lf 783705505637187600) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864795044384964764) (lf 6715425586424339398702) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852597349) (lf 7305793433487435923464) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 864780748853870616) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 98966247473176) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430036103) (lf 963875879145603136) (lf 14430036103) (lf 14430036103)) (node (lf 130307833233612) (lf 129751902421006) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10671480971) (lf 900827139401121836) (lf 10671480971) (lf 10671480971)) (node (lf 167130062766096) (lf 7896071240443822080028) (lf 167130062766096) (lf 167130062766096)) (node (lf 16040681671) (lf 1098963530759962638) (lf 16040681671) (lf 16040681671)) (node (lf 208914457788476) (lf 1098960780235767830) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 47832447000599) (lf 123156241842260) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 11544100908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 891820488761327684) (lf 778315) (lf 778315)) (node (lf 3244337) (lf 7231952429390097743908) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 129756868477008) (lf 11074117765)) (node (lf 855771350710796430) (lf 105562780467216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564847) (lf 109962840309806) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1062924286098538504) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 878297595318222876) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 6346391615862070296604) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 1008923970718318676) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 675621313334919188) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 13087653934) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 918826693564137502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396644407632368042000) (lf 747682760361295894) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3293443) (lf 14496874534) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488019) (lf 756688309945827344) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 12215189558) (lf 101717107974297) (lf 101717107974297)) (node (lf 761941) (lf 140750777180230) (lf 761941) (lf 761941)) (node (lf 3506497) (lf 8707908129171172032550) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 140753059381352) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 7895909108658213191704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 81373255860236) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 774708756708950046) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915460010125) (lf 92369446404124) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679563) (lf 1062934733338279944) (lf 1679563) (lf 1679563)) (node (lf 7852433461) (lf 972885281584218132) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 100061195821110) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 1769627) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 127556503011396) (lf 3244303) (lf 3244303))) (node (node (lf 31337759301641) (lf 702640712344371216) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 7084333445201925619756) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 1099009161364930670) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375437) (lf 1044953873154637880) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 140750642348100) (lf 1335429)) (node (lf 972878684850667656) (lf 6420241635954756255760) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074925) (lf 7896071249239915102252) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 14496628744) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143287027277830) (lf 79170474893328) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 100617059377319) (lf 7527046284777389129752) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 7896125297933001785398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 140746884251660) (lf 16040960235) (lf 16040960235))) (node (node (lf 81604190059559036492267526) (lf 109964250382408) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855780147877691534) (lf 7379508363183486566428) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 112713566560397) (lf 698140415144149006) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913385) (lf 10066984982) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516071190661) (lf 112161125466188) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 7896125284738862252062) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 91269867634726) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195173) (lf 16376332404) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 1098987168514834502) (lf 4630585349)) (node (lf 121506572181645) (lf 7527082309176361648144) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 8707745983091911983112) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261177481) (lf 918841536568459288) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 100065759117336) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 117660629778496) (lf 57729259987013) (lf 57729259987013)) (node (lf 1067481769849749676) (lf 17181032462) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 94563637682220) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 900805693018800156) (lf 12282405043) (lf 12282405043)) (node (lf 15973564614) (lf 738675560972320788) (lf 15973564614) (lf 15973564614)) (node (lf 16577847487) (lf 1153055655092715542) (lf 16577847487) (lf 16577847487))) (node (node (lf 84023517546408279848181778) (lf 688195) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 35737953558581) (lf 963865989043896366) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1062957274601717828) (lf 1810635) (lf 1810635)) (node (lf 3506485) (lf 7231952430489609371686) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 17181638736) (lf 13221798021)) (node (lf 303139) (lf 112159850332176) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 1008901980485746734) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 140746615816200) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 819740898585133084) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 7379409283991684235292) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 698134917183275016) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443662547) (lf 108861583835156) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 918833285130903604) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025331) (lf 6715389548831227346974) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 1044920335768289302) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 134151559610406) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532423) (lf 6715299469142098378768) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703145) (lf 1008911880922333248) (lf 106115288703145) (lf 106115288703145)) (node (lf 761885) (lf 130852286480464) (lf 761885) (lf 761885)) (node (lf 3195205) (lf 8781532985775163473976) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 702640711203520528) (lf 8781713156148537688168) (lf 13355786375)) (node (lf 125905692598437) (lf 6641539518842936737816) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 8265042163909842763828) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 819744752982736926) (lf 112709673787525) (lf 112709673787525)) (node (lf 846771849111306380) (lf 6641602571436743295004) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 698136016963354636) (lf 1663115) (lf 1663115)) (node (lf 16443654324) (lf 8560181044298291658772) (lf 16443654324) (lf 16443654324))) (node (node (lf 15944596496403) (lf 918839882200670272) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 7527082316872943042590) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 15973179502) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277077) (lf 17181474884) (lf 3277077) (lf 3277077))) (node (node (lf 10330428896601853558792) (lf 6641539514444890226704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564861) (lf 7895990184446622285868) (lf 1564861) (lf 1564861)) (node (lf 140752589652184) (lf 8707493781512778776584) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211601) (lf 1153049060304551992) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1098997069488488516) (lf 1335431)) (node (lf 253979) (lf 7379472327789397770256) (lf 253979) (lf 253979)) (node (lf 499757) (lf 900814489111822380) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 135249057988616) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 10939924496) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617059360903) (lf 8264925054926368129048) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504451858498) (lf 12214501430) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1071986469458493610) (lf 81373390077966) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9731956875) (lf 783720904101576748) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 8264952078723155656732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 828747553117241358) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716105818216) (lf 135249997512726) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 810733705035423890) (lf 963882483530252364) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135801968418983) (lf 117658348077086) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 1071947981182058534) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326245) (lf 17181769832) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 1071975471858434118) (lf 2483200005)) (node (lf 990895282651873420) (lf 7084369458605781860368) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 7896026214343152943150) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 891787498379329544) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 10939990040) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 900803493995544600) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 1008916274136907848) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648378493627318318) (lf 9076626824669780443150) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9346855575561) (lf 11543273516) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 112160655638556) (lf 16308953267) (lf 16308953267)) (node (lf 130855441318030) (lf 891797948303196180) (lf 130855441318030) (lf 130855441318030)) (node (lf 16510730430) (lf 14496858148) (lf 16510730430) (lf 16510730430))) (node (node (lf 100615582834835) (lf 14362001443) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543159) (lf 900818892795478068) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 140750642962500) (lf 1663131) (lf 1663131)) (node (lf 3522871) (lf 972885282792177702) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 140753058463824) (lf 1543577607)) (node (lf 1351843) (lf 123154966773776) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 123156980039726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 140751984984072) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143965709) (lf 918820090991370268) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020251173) (lf 8264852999531353325596) (lf 3020251173) (lf 3020251173)) (node (lf 1044953874296258756) (lf 10402988040) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16309182643) (lf 130851816718356) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731948680) (lf 963869287243235380) (lf 9731948680) (lf 9731948680)) (node (lf 103916265447573) (lf 7895981169550786134046) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 12349300792) (lf 64327135043605) (lf 64327135043605)) (node (lf 3211529) (lf 14497022008) (lf 3211529) (lf 3211529))) (node (node (lf 7895918115861830975622) (lf 5829873768000938803216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992488) (lf 13423149128) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123160135041180) (lf 127557845606504) (lf 123160135041180) (lf 123160135041180)) (node (lf 3342661) (lf 8560181064089500958776) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 774708755769425936) (lf 1153056760912593012) (lf 11208417415)) (node (lf 125906229502117) (lf 7895918115857467949080) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 112162266251316) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 127552744914956) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 89620801552414) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 7527046286976412385308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162635) (lf 738675560435449868) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023543) (lf 1062930883168305172) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 963875879145463872) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258023) (lf 98966650126366) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 747687708499165220) (lf 119311441748119) (lf 119311441748119)) (node (lf 3408153) (lf 129755660517446) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462613) (lf 711647911599128592) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 17181712600) (lf 7305577260705321746440) (lf 17181712600) (lf 17181712600)) (node (lf 3391829) (lf 891820483728162884) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 1153030369411907652) (lf 90119)) (node (lf 101715094446217) (lf 810740301567524880) (lf 101715094446217) (lf 101715094446217)) (node (lf 1400987) (lf 7084369473998944649260) (lf 1400987) (lf 1400987)) (node (lf 843843) (lf 7305586267904576503816) (lf 843843) (lf 843843))) (node (node (lf 40133852209159) (lf 810727102260609040) (lf 40133852209159) (lf 40133852209159)) (node (lf 8412526040113556504708) (lf 819747501359153176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 123157382692916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542600) (lf 738667310071709708) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7526974222789667537028) (lf 10603749406) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 7084333436405832597532) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 85221547048972) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 8707908119275567382548) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 7527136360068471586846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 1044925283906158628) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490077) (lf 15838576720) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1153049061109858372) (lf 1335443)) (node (lf 1286173) (lf 6715398548333900709904) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 11543412780) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 7305739390291907379208) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 774708756306296856) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322024707295297670) (lf 7527082313574408159256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 918839882737614912) (lf 14430052551) (lf 14430052551)) (node (lf 13429720636300764741676) (lf 91268994875406) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671497359) (lf 864785697394393132) (lf 10671497359) (lf 10671497359)) (node (lf 4362444817) (lf 100066027552796) (lf 4362444817) (lf 4362444817)) (node (lf 1062970472097464460) (lf 1044920335231418382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 208914994790492) (lf 882787995705966614) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 17044108140563) (lf 13691805772) (lf 17044108140563) (lf 17044108140563)) (node (lf 7010591510958326464662) (lf 900814494748966956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 101165472284728) (lf 761939) (lf 761939)) (node (lf 3326247) (lf 135256305746036) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 9003074066341757288518) (lf 11074084997)) (node (lf 10551960982613777399830) (lf 7527136352371890192400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 7896071250339426730030) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 1153030365385375752) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 107213659275292) (lf 5033287691) (lf 5033287691)) (node (lf 1400875) (lf 10201235480) (lf 1400875) (lf 1400875)) (node (lf 12101424440460528091144) (lf 13690896460) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943791) (lf 9003074035555431710734) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957263) (lf 918841538044854318) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864357) (lf 810740302507048990) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513254010118275088) (lf 1098963531162615828) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3195139) (lf 17181212708) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834823) (lf 15033172035) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543129) (lf 864791195288076342) (lf 4362543129) (lf 4362543129)) (node (lf 794717) (lf 1071965573368102982) (lf 794717) (lf 794717)) (node (lf 3375425) (lf 1071947978161913894) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 1071984269159415912) (lf 4764852231)) (node (lf 10773132750418740527108) (lf 7084252369413516525592) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 7527136372163099492404) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1153051256106614792) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743115) (lf 10940022812) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 864783497901375516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 85221278613512) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 8707691946493453205524) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 864791194952532022) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 7527055295275178770462) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 655387) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3195149) (lf 108864805060676) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 6715317483540607893520) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 14362673238) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 140753058881640) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3342663) (lf 1062950674377605176) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1071964470836330564) (lf 1106053)) (node (lf 828746454143238280) (lf 92368641097744) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 100067101294636) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885))) (node (node (lf 79791760533807327459983364) (lf 918813493921341456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 1008898685709058072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311429) (lf 105565330604086) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108541313192) (lf 8707691942095406694412) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7527046286980976582788) (lf 98967322124340) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384971407) (lf 8264925057125391384604) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 1071941932861472780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781943) (lf 1153055654958497812) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 109956800512067) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 900806792530427934) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108004270019068054) (lf 1107975678689460260) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3440927) (lf 2097232) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3195235) (lf 1044943972181082182) (lf 872488965)) (node (lf 10478164998020038606860) (lf 8264925050528321617936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 7084360467899201519662) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 882780299124572168) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111941) (lf 900809545872900120) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 7084369463003828371480) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 1008911876090396736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307833233580) (lf 130851414065166) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222795) (lf 918828892922937388) (lf 11745222795) (lf 11745222795)) (node (lf 167130062749712) (lf 8265006121918684200988) (lf 167130062749712) (lf 167130062749712)) (node (lf 13624729743) (lf 1107970730014720014) (lf 13624729743) (lf 13624729743)) (node (lf 1711431637323710524) (lf 140747555340310) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 30238650327059) (lf 123151745450051) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 864786797241565230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679963) (lf 107762542051396) (lf 679963) (lf 679963)) (node (lf 3309873) (lf 9002839860469435924516) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 130856380121168) (lf 13221601413)) (node (lf 87421510402190) (lf 7527172381168909221904) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564831) (lf 918829987132964910) (lf 1564831) (lf 1564831)) (node (lf 16443547813) (lf 1071931485487497224) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 810737553593761820) (lf 11476787339) (lf 11476787339)) (node (lf 11611234443) (lf 6420178592157042720796) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 14362001492) (lf 128107668906183) (lf 128107668906183)) (node (lf 1958063) (lf 90169885884436) (lf 1958063) (lf 1958063))) (node (node (lf 5435957257) (lf 819754099167117364) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025198314593337364) (lf 11275583518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 882790749182656534) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 127554489745446) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532435) (lf 6346364587667236257808) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719529) (lf 918839888374759488) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820701) (lf 14496784464) (lf 6241820701) (lf 6241820701)) (node (lf 3522881) (lf 1153055656166457382) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 1099008065946943596) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 85772107743256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 105565196386356) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 8707538819708075819020) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 774706001822973982) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884133) (lf 1008898685977493532) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1071941932593037320) (lf 15772262603) (lf 15772262603)) (node (lf 7852433461) (lf 8560172037099036901396) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 95668115193886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 15570526312) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293455) (lf 129755526299716) (lf 3293455) (lf 3293455))) (node (node (lf 31337759285257) (lf 85771570872336) (lf 31337759285257) (lf 31337759285257)) (node (lf 516123) (lf 7379481350381815316524) (lf 516123) (lf 516123)) (node (lf 193520556818512) (lf 1108016360619688046) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391821) (lf 1098997068683182136) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1044953873959944260) (lf 1597573)) (node (lf 972878684850651272) (lf 6641602564839673528336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074909) (lf 8265006130714777223212) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887))) (node (node (lf 9740205143287027277828) (lf 107212048072720) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 96218610196615) (lf 94568200896536) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026930679425286276) (lf 8265060179407863906358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 140751985016844) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448974183116652550) (lf 112163273637964) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071961176664260774) (lf 7527082315773431414812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871693) (lf 10403037198) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913337) (lf 14496743446) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516339626117) (lf 112155823800387) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 112160789856286) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509721) (lf 118758397141030) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227941) (lf 16510550134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1107994367903793222) (lf 1409392645)) (node (lf 846763051944411276) (lf 810727103401459728) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 9002893888271801679880) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261243017) (lf 83568521404440) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 864774696976515096) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 123158187999296) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307430383788) (lf 6789149494732342476814) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11745353871) (lf 1008900880973979692) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 109961632350236) (lf 12148170899) (lf 12148170899)) (node (lf 13557612686) (lf 747682760227078164) (lf 13557612686) (lf 13557612686)) (node (lf 17181884654) (lf 101166076067876) (lf 17181884654) (lf 17181884654))) (node (node (lf 84023517546404981246148614) (lf 1597524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 1008901985317683246) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 1071964473856475204) (lf 1810587) (lf 1810587)) (node (lf 3522869) (lf 828753596270444582) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 1062977062656868432) (lf 7231862348606289805445)) (node (lf 319523) (lf 1008885487811330064) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 11677630510) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449944167) (lf 1044953869933412360) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 864780749122306076) (lf 24740957888523) (lf 24740957888523)) (node (lf 15771984011) (lf 7526983236581629083676) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 698136016694919176) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443662515) (lf 9932767252) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 918841538447507508) (lf 79724123619464) (lf 79724123619464)) (node (lf 99517816152213) (lf 7084324430306089467934) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309182611) (lf 1071941933532561430) (lf 16309182611) (lf 16309182611)) (node (lf 3547567) (lf 135251071254566) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 7084234350616960499728) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 12886278208) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 134150821412944) (lf 15101305037) (lf 15101305037)) (node (lf 3227973) (lf 9002893914660080746552) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 711647910458277904) (lf 9003074085033454960744) (lf 10134610055)) (node (lf 99517145063557) (lf 6715326495137909162008) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 109963242962996) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 108861046964236) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 864780749256523806) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674276) (lf 6715389547731715719196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 698139315498287116) (lf 15772246155) (lf 15772246155)) (node (lf 134706416615604) (lf 9002902902068126203924) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46731190509587) (lf 105564055699520) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772698647) (lf 810734799982854174) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 16375832692) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 13288210502) (lf 3162391) (lf 3162391))) (node (node (lf 1261038683667218440) (lf 6715326490739862650896) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548467) (lf 8264925065921484406828) (lf 1548467) (lf 1548467)) (node (lf 15101296856) (lf 78074452492296) (lf 15101296856) (lf 15101296856)) (node (lf 3244369) (lf 9003074058645175894072) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 140751985475652) (lf 1597575)) (node (lf 1286299) (lf 7527046280379342618640) (lf 1286299) (lf 1286299)) (node (lf 499741) (lf 109962706092076) (lf 499741) (lf 499741)) (node (lf 1925315) (lf 17180983304) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 9664225296) (lf 92919001325703) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 95667712540696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027664485213765386246) (lf 117659958689846) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941613) (lf 9002677718788222386190) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 878297596391964716) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 98966515908636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 882790748645785614) (lf 130306960629901) (lf 130306960629901)) (node (lf 1693418338862825528) (lf 17181098006) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 810731505810817156) (lf 1008918477656555596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968418967) (lf 123155906297886) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687640) (lf 1098969578946330662) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162407) (lf 134156257230956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 1098997069622706246) (lf 4630683653)) (node (lf 8117414155484147122316) (lf 7527091316375616405520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 8264961095818015064110) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 972886380290555912) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793297612932) (lf 10201096216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962468516) (lf 8265042148516679974936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 13422461000) (lf 57729796874309) (lf 57729796874309)) (node (lf 1648378493627318318) (lf 1153029266276384782) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1140973581) (lf 810743601377476654) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 10469670940) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 85222083919892) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248821441) (lf 127554355527716) (lf 17248821441) (lf 17248821441))) (node (node (lf 118207768879251) (lf 14362632278) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655833) (lf 918833291304992820) (lf 3825655833) (lf 3825655833)) (node (lf 120960373571738) (lf 108862053679174) (lf 120960373571738) (lf 120960373571738)) (node (lf 3359035) (lf 8560172046994641551398) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 1099008059235991632) (lf 2617319431)) (node (lf 1368227) (lf 5829873772398985314328) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 7084369478396991160372) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 8707908112678497615880) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217707533) (lf 85767544659996) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020201997) (lf 86871887822876) (lf 3020201997) (lf 3020201997)) (node (lf 972888033719779464) (lf 738675560167014408) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108019665060905138) (lf 134150351650836) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 9731932296) (lf 1008905283517022260) (lf 9731932296) (lf 9731932296)) (node (lf 134702859493557) (lf 94568603549726) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262509879364) (lf 13153894427) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3227913) (lf 129754720993336) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551489900690) (lf 756690508969115664) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 112161461010508) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338135) (lf 130856380489838) (lf 6510338135) (lf 6510338135)) (node (lf 3162439) (lf 9002902921859335503928) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 774698305241579536) (lf 13355901063) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 86871619387416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904130) (lf 963869282075836468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 86867056287774) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062952877763625100) (lf 774704903452196892) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388921869) (lf 747682759690207244) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986896983) (lf 1098959680724140052) (lf 7986896983) (lf 7986896983))) (node (node (lf 46731190542357) (lf 1008911880586788928) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 7084369466302363254814) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 828752501791981604) (lf 135804250415303) (lf 135804250415303)) (node (lf 3424537) (lf 135253218738246) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507029) (lf 8264852992934283558928) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 810742496564248620) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 666607517010395144) (lf 843877) (lf 843877)) (node (lf 3424597) (lf 972886384317087812) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p37906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21743d4519f829a3a028ced18f0fe5466e23384a1233302448cbc7df10ba1d6a8cac2cd0629464e0378536a323157c8bfc8670fff215c3ff517d88da135c7a7c049092d3cfe7c687151f153b3e31386d90b7d35762f287408dab099417a43558c8e1ab41aa851d0d5e1cc48be86d50df51cce26a86868dab101c1fd82f5218a0d8c2308d791aba1c646b744618cd61a221acc3c7077e323a1aac6470d5a1b548c387330e620d5435782db0d3e0d6413083f9059a0ba4276846090c7095487c826e8ea3218c3a88e7d904217aa73bc41108a5215643387210ea71d4c42a47498b8e1c9a230d1870dc2148c2d985c10bae1d0437d86f108a211641e4834306ca423c86c861707660a84344859f0b4615a425884a709c2164c04181a50e92118439388630ea21df40fb448388ca120a24ec46709391d2673e874922fe3b3a3a4c2550c6209a43ca87490f5620dc340832f0cb639da73ece7d1ef63d3c79f8f6d1f36119c12b8667007218f4137849d0f26463e42e87dea30f16dc2de852286b31b5439986470d5a1abc1ac9186a317001c07146d784aa09aa1acc64705de102436b83590de5461e17a8423226e1d0273bcf77029a39da8bdc07101751b561aa86470d5a1abc84480fb02020bc428b80ef0a3e0bac179917b0e661cc411186f10c2e188c312802b23161a2436a918180de01d429b46d58daa463c8c0918700ee14da8c3c5bb080a0ec42c99186a30301ec18a9180a31f12a4270518b8e661cc436a918b013e0af416083d907b643942cd8740a317185c2dd840504461bec0cd908f06d21d041e5918f05821a1c26785952315463e0388075014646362c985a08dab01e436a472988321ca28c5c2230442077c6bc8d331a92356c66e8d6506fe07a42b78ab0a31319ac3435187844235a46b08d6f1a9212fc6608b910366324a8c0cd691ab6345c0a3830514611b56040853686ab35b439986470d5e1ab48c085170a3e0bac17985f70b7e10243a086d508b20d5437951818e66191c35686af211244d42eb87410df6108c22c908f21b20d948c0518588ca18bc25f8482a3071da43cb51819db22bc48bfcbe502fe2a428bec6470a2614648bdc6f122f31b542df5177868a18c401e826ca2eb0b340678138a2e745cc0a6813f1d5545ce73581471cf145c60b2819a821f113c39d410b8216004408750a3888e428a8b7c7110e7145b610e84390352091a8b5c41d0d4a1cb28b4c82710521f328b3c22104a145962e185e6a2c71cfc8b0c4430e752a062ba81a3a1fe1e3a0cec19d0026068a231c25d008e193c1b182b5050911865408a61085608da061c46307ea1182060c0c3001e03028afc0710181457602984928e8f00343a487468eff215c3bf515b889a1cf28acc6430921455e12f839505620a928aac63104d5454e2bf84aea2a3033c1858138a29f1904344514d867a10228a5c33507514526029819ea28f00840ee514582ca07828a1c46d04ba015401551418c921464248513f8c92146424c484390ba210a695cd2b0b7d44f6328805509291f6e40e87daa277217c3ca51398da61c4a880c34307bd1e760b384088e9f1d3c3ce40d3844a034a3c5d1010f1544de2eb913589da148a899c27300551d5e3c885ed0eae20aa898c02103c94496892878aa25f0a9c33b867b0e7944b612f82a6a25705ac0ed512982ca076a3c3c5d90f0d449e367813706354496437881ea2470b3418d51218a663dda88fd1050bd94476110813704a543f610f90fca2371b3c39d511984be19f41535117884a117a88ac42308b91da64278768a227332c39f8caaa1f7087c87d51118fb21dd64238774907f213c41f510f8da61bc2886c5d70a451ede3ab87b6a217217c3ea51098cfa0a92005c00b000218d43538483107e213c3eb480790de201a883c7831041441684b8820a207201c880c86f10c12036414880ca1ff1d4c40550fd8bb643ee212823ca1f31f6c40e879aa1ef108c86950898bb6422287ac7b310ae1e12879c7d510be20da878c6eb08321caa877c6950d5d43b63d9885710cd43ae1668316a1d319b434350e7859a1aac13a82f6a1cb190437986170d0d1a467c8871b1eb91a3e347860b0d210cc617a840904ca0cc41a650e38eaa21aa870c0d50d3e434a86fd097219943762118458a19b105c86650db87b6116286cc3d721190c7e201831ea1af03fc11e50d584c2098c20450d3859a0bea868ca51064e307a867c7151f211d663ac87b9070943362ea86eb0e55432e21890a8a19342c422950c78f921e0e4328782a18b09c421382f4826304c412950c382da0942860c47108e616fa85fc5510ac542f62a88574a1770d4485b50b9866a42de1668427081142d610d85d5045942ce0b981f2a163425c3e450af8852064c11d50ad8eb2201c2ba50ab847a08e4214819ea1530ccc1c250a787a60852852c5d50e55428e11081c304a142863268496a13f1e4c84ec85d0f3d1f3e3ab87ce905b1d144168608a137059401550998442094a84bc86510c542563e3909390de1e2a848c0d505f5423e1ea908d88421162845c42705ed422610f81030f0f10ac11e47558eaa1e1a3b9c78310ca1dca843c61d0c2a088412881c503861c4a11dc21f0475421610d85c9082208b2841c21d0bc210d412345f189de14822f7c5f10b4a17ba840c69d080e16fa83fc4f30a69) (ReplayFast.packedGroup 6 0x323a1c74300191d363a6800ca443191c91052bf8c3a1aba1d1c06707454af62ec85f6a40b01fc902523380da48ca1d7c46f075d47d612e91f4a35f097c8d7426b8c6e09aa2bec4730af941c60369070a2bb11b48ae52bb887e43728a0c46d228144fe236913ea2b311b48ac515180f245423c3c21f0f0d05c6111817085b3098416c42a384be0a8a150c25f054108de10f82368473087c11c423f843e08fa143c25d050d0a1612e828485030974140428384ba0a0a14fc25f053d124e2368492893311b424c44af88de12ba1a0c26306811566239855884ff097413f424f8442093a126c2210499429620f90a4892b11b424a527f8cf249fa8abc07d22ad45be224916ea233020488c513d88da44f295cc40307fe0ea295bc1bb00554ad608c802a8c03180435f42ff855e442217cc2f907f20bfa959c5b50a714ac63268f4ea55f0bcc20452ad80420412955c4d108de15fc1d7524d8b6a14da85cc64924990c4622290b8854b0abc039825f235e19dc186831105494aa61a1819e8f4f1f143d342a5854a4a9e1c58408a54b13b429351a584ae0c1c8d251a3a3461a02951c04909ae484a950c69520fd4a7e9128680a53b13b429a46b78bb61ada91ec25f24791ff643287fca27319ec1cb9138890b1194242429184ae0a4292dc2570cba496a94dc13d01210a9e03e825f074a0a9a94cc647221d4a5e32d84a0a52b1804340510984be4422949c12f0055488e12b9222901715c42d8880b10ae2052884c39522114a4632e922ea51f03342df528d8c5e195c340528b82920242921c6d30c9a490a91ec67b24794a2634a86ac90771d9441d8680a50f20ec3b252858d9e456a941c5d724f949d61039274a50346cc046520380fe480a93fc46f00fe1624257483d90be20f293ec4ed0b7d1dae42e876a908b213c422527b85c618d42859254a4f31e7c195435d840a0d7293bc20924eb011405f484b8d7e1e9c3e2884aa463190c918449788da013c24b4847825203023dfc86f0f7e0fca3bcc1e70b411d863bc88470ec148fe337923ea4e7109c1b8522f84ae48ba938c63f0d2a1ac21a4c3490aba0622937c5ff0941127e233849ea4db0ddc919526b841249a602280baa4cf110c847526584be4422931c42305e949863208460a4bf11b424b524189421db608b876d0fc5468633686888fab1f5442f806d24811e7e8d0879ea43b19a4036921ca4bb10f41d383f708b1491633882b309b249123bbc85d0eed496e1bb8290a4b316e42c5524d88da013c926435d8b060e640ef435386ba0d4c204525789da14e204bc257012d495634986a6a4a7058c0db52038cde11bc2679202a4a3186430d802aa42f119c1bf92172466489e91387e4a49f11bc31f804f0996493628e8494a497146c28a85bea47f190c91f515388de19b4267915287471984250439d873a0e8c20452498bfe466a417c85f105e1822923c25f05494916321868ca4870d9437b52418fc241c28e2c0210219025e33391c4812b02540008096a47f132c343523d872e0a928a2c465006a12120fec1fd228948c62369230a47719a48cd52398f061e328d3d1a70fa948de11981a0a46b095c333837f052148c60299230a467095c3348290a2af19c48ab523189aa125a8dac25703da0ddc8da8094a45f0c14147522d809645c2915c44f22cd48a688587e0a43b48743d35227903a1e92912d18f1069488e183828ea4431abc90fc61d0de148763e287e709413d3e23784cd1e9d486e2d184a70b3d4866326917ca14311b4850437386fe0dca743c033005e3a1a90bc6650ade128a90ac0930ec720743b152138406484603880be875f19e403a84ae875b0eb41fe83aea41f010c0a991e2a41b1904346517784aa45da1b9c25706e5482e22190d8a41307840ef8013024e02ea903c7a30edb213c3b652058c46185c901c581095d4806009800f03b547fe00781dc86e71974034829086df0dcc1fb836ea3fb129c2c551098102442288dc44d22352fee209841d17f547ee224873883c73d740f78ed883bf078c00d81dea3f33ea47a3834b1dc547de12e804d04fd1bee27685368deb1bec30786f48d6f008407690aa8d671adc30686b281a314ec29a80d1027147d63288286a3e70324082425387f60fd412951f1825a00aa8f7c6b90a6947b622283a6a3d7189401551e982ca077241dc7c510750b963a2883484d7095401c82e504d509461108441211e09448f3c165033d47960648138a3c7032408451e18da61bda861c221218616fa8efc46d0c92147424c51dd84be0a9e33d82a6a3b7175c2fb51d9887e448a8ebc5f723ab16d429a51d388da175c24c47c387e61f443e147bb90ae1eea8e8c46d0c9a12628e7c2f705fe0b3c083511d8896447211ec21f047947360648106a397089410f8106a3930984167802aa33701848cd51c7a11e0f6c0cc51c586f20a428e1c43f08b11f7e091815c8e8b1d143ef84a0a0e319a4250c4670941124623684909fe341c438d8ff0a383119c03684a2a37f11b40248498a37b0cd4204515f8406457a7f6c7171fd946ee1fd840705e946e6029819aa36f097c33b8626a36b0a448d9d09d0eb515f60b6857d0ab146c626c8686a35f0abc33b8073054546b60379174a3571bac3748a36a35302443cac795234f217c3ae47ad909e1eb28d2c681051e468e84e8834a343)) (q (ReplayFast.packedGroup 6 0x4b82a03c05b02860232a02c1ef26f61e5404a509b80ee426aa01c14f01295006334828ea7ff4df40a491a8a7fb17fc14753fb82ce0d029fcc287020606729fbc07926794fd6019814923524f3a9f9c14901294fc632e93ef8c621a029f6c6450d114fae0af8a0ca7d301340af52958aba4a52897c079225d4f9e30e86f6a7cb06bc3a353e3809a0a0a9f0c7a509621d8c04853df8c760d2c046879504d94ea602893a8a55318f495453dd82ba042a91bc04b246d4f6e328805526a54f6603e8395248d4f5e028864f06ce0a12405c5df0aa2202a9eac8090ae14f4e0278492a7a3132424953cf8c624df29e6c65100aa12629e5c43d21b116c62a885b0a7931eb419553c78cb612f401993c58c6220ea34cc69905b14f0e01a8092a78318c432b936526f94a6e017805b253544261549108a77f16042648feca77b00bc32b814b107720ec04853bb8ca2015492f53b98af616fa3ccc79904d94a7e32b929ea76f18f424186d709f20b6c8f153b580a64282409c50f0fe2204a9d9c2df06554ec627c9158a75f18ec9be5355855a4d529d6c52f0b7d488e3319222a757151c3fb875ea7530adc32293a786c20a129d0c34727411b0e32086868d831b0430286c2a74b13e49d1c63d09054e8631d826c977b0d145de52d58c7a4b529cfc661005e052c8cd539d89de1a729cdc33507551e663cc8188a733013c96e53978cde133c34653958ce21a329c9c07d26a94e461c983e2a71f132c24a538d8cfa0a8a9adc35b26b54e2e03980bea71312e434053878fee151a9c2c20322f54e0e2838bd8a703120c8798680a6ff01bc0a9820301754df601c82df0dad4dee01f834504d9484e26d80470572484a9bcc06906ee0a429bbc64f05094dd619a844507554dce32284d326e319bc346536f81f614929b6c1bf02e14dae0388201017d4da615c804700e64d529b3c64505054d9689d88370d014d8e3218f4ea6c31f743a7826ca6bf0aec05f535da6021e4a9adc2ed04fd4d6602382f8a6af18f436b90f909094d56338864526a7491c151828506220a0a9a8c6510509069e0d38742a69f1944141534d8092124a9a5d13b077209b29a4c07509a602f23ccc7750f314d1e02484d901794d160c984290bb608ea9a1c0410c621a0441b910b2276120c36b84f905b6483a954c041255209b2982c65d26094cee1ca911926764992295c74108aa1cf2292c5250b6a14aa9a0c66900da0c1c3d3533f8cfa04a4151533d862619dc89652b582ca4ad48f4512f862644ba99dc295026e077a967d2cf25854ce61e88458a66f0bac34b80caa66b13e43565333887a116a937c03b0a0e49ba998c5eb0e962082937c5470fea1fcc885918f24dd1db603383a306121db2997c33506d14cb633d82a2a65716e429c53298b7a14da914d22907454c9e30a86aca64b1a64065c0cb05b14c8e961850726254c8627d8810a63f4c0c964531d8882117a98dc44121314c663359310a62f14148c25315a30a4c4e9728546a62318fc344530f88921022986d24d0be94c2e3c19084a613192424c438d871a078292dc06924b54c1e398853aa60b18bc3408835213a4a4294fd29f09414c0e41a9301a31e41c297fc5d70a414b0e01d92c2a52b18e424246bf851e1e8c84e8845106a4a5435f52fd856602fa3b8c771022d4bee02492f98c8612528aac33506d51fe618291548ee315243b887f8a5ef02c434752f5884a08ea979c53909da4bc60668106a5df29140d98a5aa5db097c01552eb867605c2974c5db04714b9e2ff8482a5cb1fdc3eb52e38c924a92962c04900ea4b12970c07510dd4b7e02492dd8c86497a96dc44704994b6627880d2a5af360c2df52d58a0e120a937d26f09054b4e31f868aa5a301c486552cfa1e64b22966d2c90c5e00fc41b910b09094a460329290a597197414752c98c5e1a02963c675095d4b16257860b24bd467632d84a1233a152a913d22724654b0e2839184a583019c90347a78f4e41c2936c6490929485e2dc8536a41303940155207a0e219a418287a6a34b176411c5155822e481c14747a78fce1e9c147512f8cee0a8a86bc44f213100363ba800ca19707740f08447213142ae31f86869fdb19f4257486f8cde12ba432c5c90bd5217e03b920890bb087c85548578cba4692427c62b0d010d5634a8354909b097c89746918d223e52419c05b252120c602f922e905301b490b482780da49b240ec7151fd9206e12a91548e67190c399422d843608b2121c21d0485092610e82489033176c86b426984aa09a2137c25504dd099e12a826684db0954136422f843608ba118c21b046108a610d82288457086c115447f88ca11fa240c4650901121e23284868fa30ed48654247843a091a122c21d04890a4e12b82928517095c14544a388ce128a147c257051d0a3612b828c8263112c09844a588ce12923dec7d10f791e463e887908f131f443c447c190521f02401c829104d1f1641488028ee31f143b847658f8a1d923a6c81d0e991f9640e87e48edf20743b747f1909a1fc23f5c84d0fd51ece42b87b28e9721943a543f390ca0fca3f7c8650fdd204643788108f7321bc3dc47f7909e1fda3b3c85f0ecd1d0e42e87428c1320cc3044817906218222d8c81b0b61205640a85b09027205c2d84811902216c23e0c8190b611d2e40985b087e71f041f9400d8e96) (q (ReplayFast.packedGroup 6 0x101c17d85bd044610042db82252a3a374ca9883152a5209748a1952d005614a4237953319fe33d46818d0500ca481c25a84b71a160ae466a553385c654dc48f552988020fec20382fb2a3a54c418a8dd30b7a088c2db82252a660b8ca94891f005611b42949537925e142ca9acd91060a347aa99ccff19ea33f418282e1123d54a66e982e307f6101c17d8dd32a62547448486130b7a16dc2938537125e54a4a91552d84460894a9655319ba60fec20382fb2a3a16f42db85270a66088c112953105c624bca91850908da450c6ca8dbf00563cec334806d0c2609ac24a87930e8b12c43a2553184460894a988cfd05c224bca91846d127600aaa98c223044a09748a1802b2a46269aa97d1b3012154b6141825d0c2200aa498c43508a524be1118225125e24c40155523aa4614242828d02aa47341c2858dae9ba70fec20382fb2a3a088c1128d0d1b36374c015825d0c26362416f89092a4636d4a948dc50cd2343412e8d8905be242410f88c90072184ca95892f092a0374258887d233602d4676552b8b7a16dc29355298b7a16dca9285270929549626684cb0581548e1fd840705f609746c48d0d05be16f42db84750a52547c4974dd387f6101c17d951d1a1a16f42db846d0a5236d46e995231b11374e6cd846f1b8a19a42368db5007618441418dd31bc60ae46768149096e466a6e9cd9b08de3714036866908da36d425a862f1ba61f942504dd38cd220e49c48dd2aa3b16f411185b7044a097c015846d08de1844294951d1a1a36d46e2803b2a4a362414182ab055a33b46f181490986549e32d919aaa4b11b46da952385be24c4a8fc5071ba524b62368db50c7a0b7c01d846f1b8a242c1598ced096e547a440c88108de37142368db5096a206c496890b0f3602d43b18ced00c20242a8ec5b70b7a11b4294951d2a3554869b2881aaa3b16dc2de846d0a520b84498951d1a061414683551d88da5472a8fc06127fd546e308846f08da546c17189312a3b142c2848daeaa37088c10f8d031a0a33f431a828305520aac1568d0119aa342c01a84c300c2196c34088390ec6024c0f381ef033633da48fc223044a247c48e802aaa330b8467e5517835609129edc67d01024f6aa8ac0e1045d544e14a83d305851eee3dd87caaa231724a26550f839e0754015550d8b461642a77c36729dd542e23684710a411b8e38086e30e41542622381d722cd541e22381c3049954160e2824eaa0707148b35501888e074c12654ff8b92402aa7ec5c9201653ee88385eaa9f3172480591070bd94496124902fa24a17aa805c41b01b608ba725d00b1c9612dc81754f78222056aa7ac09b02b953ce9dc8536a9e3174428794aaa9df193c14354ed895a14f218ec6cf06330c741ff8318a98710a4a61516b8b8a447c8b554eb852a0eb2a63c711298d4ae614a92b9062d53a63228286a9cf113439d542ba8565292a72d0972885538e2ec90aea9c303e411c54df8dd652ac43088670f7e1ecc16e54cd88861cfca6654dd8cf60a82a6dc0d5046d53662e390f0a9af4fdc0ae54d58aaa05c2a69c43f21b5534625686faa99f16cc2c754778bb2109411d84430e7e51dc22e54cd88420f5c22e54cb80f20a7aa64d2650a75528ea518866a98f072c1d554c589ea034aa61c193046d53063258282a8af05cca2b54bf887e4362a5ec41b286e1bbc3c4886d29554f9e9f386b0a977059c0cf54b98db215629fdc6db27f552de210845ca96b215485254b38e7e17eaa58c5d90bf508c6a5590e3046152be1fc83f507ee0a5418b8731075152b619983b906991f16212845c8f6b03e487e45af869e1ec43da87bf0f8a16bc2b154ab8d4a174439754a98ba245aa1f8c4ed0a410b761f882dd06990a5e14b802aa94f02c41ec8216a94b1ba439054a38ffe158aa46c4f52919528614e91eca67310f499c549f90da510aa4ec6eb28e9526e1e78458a93309c419b8368a8cb10ac07b82370316064404c80b123925192a4bc07f0429523e079948ea92b0b3409486cf089a0c6aa49c27106d152463388686a91f039c015548d823a034aa45c2710579522619a836ca90f13ec2af54858c92497a3dbc7b71009520e14d83a6a9030ccca3fc6ef28c151f62e6872128561caaa3dc0fb02bd51e62ec87870476012c075818b005551de10585f8a8eb0ccca30547385120e0aa30c41928c151c63dd878ea8df19dc15054678856519aa36c789100951ae3e7885aa8d3425c39554678bb25092a32c0f7046e0bec17a819128c7192c1425461869e1ecc433872aa8bf107c2ea869f0e5951760c9836ca8b709c41b554598956189aa2bc6e106d951562cb85f8a8a7165c2fb54518dd21bac639544f8b9a43c2a19c44b28651b5606a86d4a89b05f4116544ba12e43c2a24c37108060bdaa23c4430e7e117aa22c5cd0dd21caaa21c6e9214951063ff855ea87f10fc22f543d8bb24bd2a1dc1ad070950e619987bea86f10542e580e1286b061c1185433824a4262a18c3db018550be39f942d8886445aa15c75310cd50a643387530e49509e374906e8a1f21a43f8850ea84b03dc11e54238f061df2a10c649283f0bd4a0ec2d10d59506e30e86aca83310f41e4908ca82f2d7c0708adea82b0a5418a54138bb243eaa08c5d90479503e21e83d108b9503631e937ca81707ec8f454098c8a011c14152e189a6) (ReplayFast.packedGroup 6 0x191413b82b70a52343469c850b1b46364469d81ef00be02343ad909d012e47846dd4d39843e2bf45fe8d39030e308269ccbfd0802101469c86f307721b4c1d48c089a1b16dc2de8529043e548c5fe8afd18421bbc0c38d4699db0b8c1fd840705f636d42de85b70a4e308a5f8c4831747469c048494d85c6343232fc00b11020fec20382fb129a197c5d1864508c12e8e33582a30602491c1d9814905c60fec2028bf10ebe49843d6836b06520f0c5d1465f929a002c0a482e3010622041fd840705f60ab432f814927ee2fc43af85330fee3cec6c185090976151a4a6c94d055a0ac46bf494d801619ac0a482e327da44bc041865f87f6101c17d85bd0b6e149c0ac8f3b0a12287a135cd1106e215741a58bfe8017101c32f8301110200b41fd82fb001609ac4a68dd305c218dc36b8797107e33b467780491b6d33b66e9863705c21a4c3538dc50092548a4a6c3fb080e0bec180826b0b7a16dc23a8529129a33b46e2ccd5029a339a676c0471ab1253631a802d043e0b8436b87970f3620fc3ed8ced1a1e33bc285804515fa2ea44a6848699db18d423a869319d909ae0168dc504d6335402480471a06481c67e863506561b5c41ed13b0f5509ae171832b0f5620f489d927b04d6374e6e980550092337a6e9cce3008e36026e2c5bd0b6e343c67782e3009214a46db850b1752029c50f400b880e100432f831706022204016800b240e371431b86d70f2e1eb43d7832a8017101c200865f062e22041fd82fb0b7a088c2db8225228614a400587af829e0524683400b80a208941119143060200b4110800b1ba637a46f182e306561eac3d7883d0ec649ec0468d3b03ce07a40f78d4f1b4642061ca92009bd3089411191431bd202426e9cd0f1b6e0b8c2858ba904ee0a541548bfd18120ee46d5400b844a088c8a18dd3001602546f4c75d0ebe442c3d6832b05c6340c31a95230905002e02e8061044a088c8a1822103ce37a400581dd03b642041ca8d3d03de3692840c05d00164424840858103de3502005c69319f2002c6a750818d2634046d1800b85c6142c0054de980ba01846a28dc71aae07bc8848daa9ba7001c6e98de39a0613046834dd385c60cac3d587672a46038a6e2c02d240e33f46c5814906561eac3d7883d0ece1d8c93d8d8100a634d4420808d000e038c6dac5091e752106111822103ce07bc0f48d7f1a960e540ed465f9082197c6ac4bf1829200b42de85b70b762fc4048806100ba4b5c6a592031b092fc60a49207005a16f42db85bb09622fc4046806100ba4b5c6a58fed0396149c79d850915292fc60f781ed1a6a36146a580532406360425b8d828cbf2fc466e865f108235d434992070c6e09ac3cb883f0d4e14243d6879b02920cac1838d5b2a46052412a9207110200b41fd840705f616f410f80531a7e14d488c8b0301b236d425884cb278237426dac93d043e2c0c3b18c1f1fda36d454b8175010e1d326dac1e70396023402e8d529b371784892465f97e20fec20382fb110221046ba92070b6e16f42dd9081005a33f466a86370dae1e4c84e8d0d0cbe33fc368c05f2445197e3498cfd0c6e00b436b8797107e1a9c89d88370f261ddc6cd8d0b0ce20ac489695231a0233f412a8015002e0fec20280530c8633dc1b48627068a1b44491882d0cbe1c2c6894d9b8cae1a0425884c3097a340c6828d0900a64efc7f6911919ee33e42b4837500ba07a49294d0d87f6101c17d8bac97e333ec2db85bd1102012429483fb080e0bec4208d750d26481c5f8863704d61e5c41f8cedaa461a9a66cc309027e0caa5f8c049044a08846c0850b17e22ea418480a7027234624a6c0ab1a8a23360bf8a94908321046ba484b8ce20a8a420c5b70b7a089411191430a52220402383fb080e0bec3498841119a340c66a8635109633fc151867d0ce2341468584b700c24a7a466c2e3119a251e2858c22919b0b8c67188cd1b220a8c33e86711b5a36cc03084bd0c564ef46d748cd860e2e82420c051008e08941119143005a09dc46682e31082338c69d8149128e36443cfc3070cc6017c195879f051d251e112822322860aa41568da31b6607bc32b892d109e4a1c9f9492d898a36ba420c2e3043e142c31a927b17e22bf45fe8841060e1f6c2418487030e34dc66c82ad0986350a466c693008e08941119143005a340c66a884b19fe0ab468584c30cae213c683883722164c5a425c3070cc6017c425828e91030fec20382fb0b7a088c20085b7044a374c440825d04ca450ca96802b0a5224b446682e32a36343c67f8317060e2532466c46f0b6e16f42948407043e10046868de91b6a371467683171b360c1c4a380e1119933b6330803b05560ab46768de3029212dc6c4c0611a53024494392c8925b35cc1fd840705f616dc2de8225044622048a18529125e097401582651ba61004a8d831725da5462440cdd307f6101c17d822308020894a959207125e220418b825f005611b4a91846d1a1a547c6da4881a40e24bc11182250442247ca8c92ed1bd2362418383090072366c694825f027200ac09d8881125a378a976c91f125e16f411182250a12375429a830708de4bb46ca5519923e088c1128d0d1a1e0c1c67f825f005611b4a915207a40e5464686520785be0b8c6c44d2b9a560c241828d9c9a5716f42db85bb1a360c1c6954dd387f6)))) (q (q (ReplayFast.packedGroup 6 0x36446be93b1a81a43e496a5251805e017c048875d0eb644ec84e92231b1650346db4cd7a47e20c606c840704460fec1128d0b19d637446cc8149276237944188db322860bd46c382c105be49445014831a762379402f8149005e141c26080910eba1d6c885909d090617fc4188cd6a763017c0a4802f0446089418392230f461e943d687630656024416f84c11b0e450c6d9524182aa28128f5c223043e01441b0820b0331478667f8d9d1b26494c68d5183805e00d46814e87946229346abc3211445352e330919a9a4b18543434ce5a306038a66cc033005e33f266bc5331a4d202e02894ee8433031492041a78962069c25b91891b85069e25891891b650366005880b043212c41118225125a19248a181a719aa337c67382df00724f3c25c879719ca1da42998cd701b213e424841a787f6101c1128223043224b48a182f5101612c411084c5097a1ebc6e78d071d0e3cec6df825505be4f3c29992c70f261e6c0ac8d230b021d8c43f89f1018a016c6a981a7280d202e10c8223044a202c8a1892d99b2130c4964cd999ce12fc671480b84320894110880b19aa33bc66f8ce705be4f3c0a687970f5a33641958cd706022f660af81389017088c11284c3098a12f43d78daf1b9e341c7438dd51e7636fc23682df279e1e5c3cd87ad0ec60cac1838d9504be4efc0158d5300a614a469f44fb9bbe4a346d8421999ba002c10c87af17b2342468393b1278e126c67e8631006647843ae875f0ec6442c3fb88390d02195c32c8d0f23d615fc96384c90a66340c2a5854702b212142e184fb1016296a5ecccdd1a4a2f642de85b7044a088c69291430a46002c32592890b7a16dc11282231a4a450c2918cdd0f5e19fc6ab8d4b1b6213942838cba9a9733743d78d25044a088c12e846f005601442de85b72286148c132800b27da34ec6db8d4b0cae1a043168db9277a057c50953bd8c9609dc13993e6a67b37146a74d57844a088c8a18dcf27da36ba692ccdd0f5e4ef499e8d591aae3492a8ec3131af94cf633f85bd0b6e16ec96b93f52782017c02d805d1b8e364c6908d51225e4cf49f9c395058936266d693951b012f6601787af0cfe16f411185b7044a450c29184e117b2549c6d64bd9805e2f646df865b1b112f6612e8223043e08949618507259e1f744c68bd91666196c3b2802b04ee4fcc0288c7102fa34f2692d3f52782016c6ef85331a49546e1b186f49a9700bc41b883922161d8c9f9852903ce37146a553ed88de00bca8d88371072442c3b193ed25864fcc29481e71b8a354aa8dd28d26463752a8cc4c9095d4fb6111822504ba450c01580511a7e4b0c69d4d4b844608946a58d5322864b0c6a74d57a79e4fd49e0879b00b601743b193f303ce37146ab85331a2947868f0809103ce01749f653c7a76211bc111822504ba192c8a1802b1a0600b40288cf7278e478429481e727db371467c53c78eba1d8c8858839252a4a349648d111a1e196432e86951a2633fc36991b6a763088c1128d052762196c03091431a0600d469453bd805e549a9d8ccfd1a0a4e5603093c6a62702440308d64a5db16f429a527b80da215a929c0c5027e1db2928c53302b1481e0339240a27315fc89c51eb9a26363c9fa93c100c2016c6f78dcb0a6634ba8f0c09527e6053c6834dcd9b961cc46e644a380c2128a6f4c223043e01440cd4de38d2a46da6ebcdcb253237226e9c223043e066a6e2c223044216040ee4dc184f60bd26dac223044a188c8f54d7f8962497a6a3c223044a494269cc66b0a6934362de866b19db19bc29a4c21a4661e943f284a4928f088c2008405044207740f282050751233632184d5272922060a68507143d002e0058d728a5301740f4808c84d70fec10f840515fa30845d4818704d62ff41ec836884d7233457e40d9818a04fc071400b87f6101c17d88810016036466e826b009235842db85bd009214a41718946952b2ea432fc0a7143e05346b4426b805a16f41fd85b7080a33540248047008a14a4681920719fa197c685866b04d6548c68484db241a02ac15d8a951a020da41e28bfc84d733dc67e8d0307f61014135465f90361e6c3ed93171a0d05d6989848281b333ec06c814905c6020c0058881005a0fec20382fb0b7a16dc29381750cbe1424a918dd11b7e015479d8255279e1e4c3cd87630a660564691805b1a72501a32fc5bd0b6e149c0a482e301060fec20382fb0cbd253626285331b8505d62de85b70a4e03640a482e3010622041fd840705f605d432fc15f143d05d603081490a12548c6e88055278e3cea06cc14905c6002c440802d07f6101c17d85bd043e16dc202865f04ca095431b937d0f261e6c3b18ced0a4e2534233806127fe023425b84bb1b5e375c02983711a7e0d2c57a8bfd01b205d43a1494d8b7a16dc2938ced0c6e4df43cd87630f2e1da43c982550cd605241718083005a0fec20382fb129a023469c81590a66343269cc02d043e287c4f0887f0a12548c06c80530e8605d469f494d800e016c07185091299343631b937d0f361f6c0168dc91b821ccc6d6850b0dd2121a676c63726fa1e5c3b4814905c600b467680e3000e4ffc2588641231133b631b802d0a12548c9d884b109964ffc0308dbe929b348c2998dbe8cbf05241718881005a0fec20382fb0b7a088c2db82250cbe2534676914300a2) (q (ReplayFast.packedGroup 6 0x53410f892b141a27ac05393831ac127ae52789eb01c22872506c0af0152277c50680e1140524ae0a68223044a24ac015492f829a088c1128049005624bc495c92b1ab20b7c0bb80b510f924ae495898d85be3562497c4b12909245e00583fb080e180c17a80d90c7e343493891b1230d1ac624d85bd19fe33f43589187122e342c26c880b0a69245e25c890ba6064fc2358c223044a242c6818649009200ac31086b0921712cc33493411a1e49c498f8d0a8f5f187c1fd84070c060bd400586110b7a16dc23692508ecf0b7c6c046039ad2089411191430b7a16dc291825d01b2011c015860119f60894111825d008e00ac8a18d61029a141c2598893131a02d448b460188de3592240c25d008e00aa0d3c4070802089411081390a660c5a0bbc223044a2424485802a81c7126c97640d982ee339c3008dbf00c21d9c3d78d0701b212042de85350a6e069c91d8d9501c62f6479d41a78c020364240800b0962202a0bbc00b01b21804240863f0b7a101c11183fb044a05dc27c86030f5e1d9c29a853724e20bd48a181a701c624bc2838dad166748ec6c8492f9a0a48ec67f47678446089466c91432305180e0bb84f901b21804240800b0b7a101c11183fb044a33542838ce322860bd430141778016036430084810c7e16f411185b7044a05dc4978cdf2286148c94492ec81c70ab48974007896600ec2a3926f0fea001c3b380e295f70f6415e492f8c0216f429a83fb080e099417a800b01b21804240863f21dd202e31f918882ef002c06c8601090218fc0bb84b10976202c8c48dc6901716f48f741778f5e18040bb8d0500c2088c112880b19fa450c8c18d03106302443ae910b2492120a405c061006609ae9d5809082ef03643008481001616f420383fb0b6e00bc405826510620bd40bb85231b5a49c49cf8db682ef05dc40583fb080e099417a87af0c022bec497805304d62ccc69e4afb88da0fec203826505ea1ebc111822515f600ac0af887c95f70fec203826505ea00bc3d78601043e014c2458afb183a2ccc69e817f030e02543ca8266966700bc0308bd8901703643008481001616f420383fb0b6e16ec40582f525ae018401787af0c7e4e7c0488d8b0eb649c48c78bee901705dc01787af0016036430084810b7a088c2db82252286148c4058dad16660ab415b8d931b4a017c048875d0eb6442c84e8483012e18e46eb4b33844a088c12e821f17522bac48b802b00a209ec69e8bbf030e2f7a405c02f0f5e01848cc880a931336dc4c48d1e901701841128223228600bc3d780d90c021204048875d22162ccc156880a966716f42db85230c0228340ac85bd20e212842ff8535090626268978d90901741c425092e71b2105de4c4875b231e42743ae82df05b600bc00580d90c02120431f8b3302ee4e7c4058d8b24e22fbe8c38bef20e235f25f7c46d0cd6088c112825f0056122c343480b85b616f411185b7044a450c2918603a4e214d20bbd10b05be0b6c2de8223043e16dc1128d832286148c6d6927108ca120c6e386030c72488c6e48d9310160ab469e8aeb01ae05da599c7af01b2180424085bd044616dc112806100be364c6c19143055a148c9f5498985be0b6c3d780d90c0212044c4806100be01746c98d831aa20ab4a96915700a2369469e81ef0129262601787af012112062de8223043e16dc1128d0b19d637446e1802f0f5e12ec233806117de306c16f8d8704ba450c29184e11b662ccc4c4898d01ae00ac0288d4302ee1d740484177a2161d1c0bb84809837342c6758dd11b861ebc5f78061097600bc2de8223043e16dc1128cd71b0e09748a1852309c236cc5998c1b131a00ac028827b1a8631c40be8187011e469c2404cd780c212ec0178bd897df018425d802f044608942838db32286361c5ecd24927fd180606c86011add20c626093b08f570ac498c468b9b6213046e746018b7a16dc3458523001618fc300867d080e0fec34482ad05ea1aca3d4c12914151a2e0058601099618fc33e86868c03101c1118401044a20c45ec8cd519ce33840a6868b062e33bc183866317de450c66f803905be0cac3d587a92276210c30086d697df33846738cd50b7a10042db84050a46338c2838ce922a6480c67983b119b60dfc61c468b97de12c4418866f08de1a2c66b918697df2f64418866f08de16f411185b7044a2fbc9de91430a461a2c2678ce8a77b002c4188bef0d2a18fc2de840707f616dc17a923f24a3148c3584bef97b2338466a8831080e088c1fd8401044a0c5c677830724a2450c26582f519be0b7c5f7525199ce33542de85b70a46338c2838c5097b31ebc418800b0c7e11bc2de840704460fec2db822517b233fc02f925119ae148c8c180910eb6427491193bd1a1d4f9e04891b3244549465ec8d070982335c6814bd9a4a211bc418866f19ae12c42de8407080216dc11282210a461a2c18b8bd90a714ece9d98d80a78f36542608d90a503017c94092228d17002c31f840704460fec11286950d621a2c17a827304ba00aa928c7af1062002c31f846f0b7a101c11183fb0b6e089466b852324a24ef634a86b105ea0974015827326314946017925100be02443ad875f213a1fdc9118dd51b6e141c2a35251a4a20894111846f04ba00ac028802f1b2a364469b8507275614a46a692031b2d494601792511b2a) (ReplayFast.packedGroup 6 0x192c1788282952b054c0054a4f801e010c00540d98446089406c4a1d80de4ca2506c5bd2302002a3ccc63b06961e624f5c02f253603144e7c1150eb5263615b939693130c140f68377280e46cc145494d942e038451a492ba13e1b5a48cc40707f6087c11281070216013417b47d58faa4e8a3b5c223044a097c040802a8e8718f40208607a3521b5a290c5bd043e16dc112810b020a013c290448183da025212bc66f0d1106be11182250901045612b876b213a0a3c14581150c0e06bc3a14917860a28aa48ac4bb1299231e4968d291b5d22960a58cfa912737549118d949103175420f872c90f74254229484f81024e323fcc4b923391ebe2de85388ecf4f3c358c83d0655197e943884e8c0712ec9cf4503860e49e4911400d801a062210cc503102105de0058cfb027e052468b806f19b9045e020863d0f5e503206cc6110c2600aa06bc0650ff1002e06c800b01ae1ac408b81771ba20acc98c417781b2035c12f8a1d022e36bc68386b10446089410c912f1a4604fc0bb8047005611bc6df84b5043e231c43d89150166229448c817f1bd234fa0bbc1171a0e035c3588219225e348c09f80d904be28746d785bd0b6e148c20383fb043e0bd43018177175228345d384771755086606c80d704be287408b8daf0c5e341c2de85b70a46101c11183fb044a0abc15582f50c063cec9be913b106e0864015846f1b7e12d432d92c884333cec6d383fb043e101402280a71a7e0da432f834515ea037450b41178b7a16dc06c80d704be2874291840704460fec10f8405044a33ec0a6821905660abc15582f50ece11bc0158045014e02bc055836913d6220425f81171a7627844e7817d142d22066d98d8705be22023b3c7671b66361c6e1850700760b7c31e86d709661ebe87c84828ecf16f42db85bb0d721d9c96192cf0fba196c3a793cf25ad1d9e6d68d810cb64f3c31893648433036406b825f143a1d9c3d782190d7312e425f8dac84331ebc3b380d70d6219dc151830119f6053435c80d904be287414488931b5a262432d80670431224e112822301ae097c48b802b0d6244bc67d814d0b7a16dc06c8a1d0a46141c0ad8892922f1d9c06b85bd0b6e036412f8a1d0a4633ec0a6840707f6011c17a9323122d1ebe3b380d70b7a16dc06c825f143a148c67d814d080e088c1fd822508de00ac02382f50f5e245c96187dd0e9e4f3c6ac4917808e087c08b8a0d174d1ebe25f811717591d9e00580d70b7a16dc06c825f143a148c3589319225e33ec203822307f608946d98507265211bc015804705ea361c16f8a948d63036406b825f143a088c10f86b10ece0abc15587af122e33f46858d0f1a0634040208631097e4a3441b913b04da45dc1a18cf7008a068248bc0d901ae097c50e86b10ece0abc15587af07f6101c17a85bd0b6e148c29a814d0556097c50e85bd0446087c112822108de00ac05380af13d614e409c8301149e220425f89168f5f341c6d78dd51ba2369c79d93c1096a373c6df92ab0e3237623b3c6b10b7a16dc06c80d704be2874291840704460fec10f82250f5e1d9c6838dd125da11bc9c6802b0602011c17a8f3b279e2b845d4879701ba4f223b3c0d901ae097c2de8223044a1d9c023892a8ecf036406b86b10f5e16f42db825f143a148c20383fb08020bd44c6802d008a4bb49c6830106361d9c0a68a4f02522202527cdb31b024ecc41e93ce8ecf342c68184bf0ecd26362de8223044a24ae015846f0a691ebe16d892b0f5e180a495c0472a591ebe12f8a1d022e1ebc25f8d0b122f0b7c6c347af84be287408b8223044a038c495846f005600b40228767029a0b7c28393151b0d1d9e10f8cfd1a16343c67b863d0cae4b3494688371a1244ec268826d030e2ba2358c5bd01b2035c005863f056619c448b85348c07341c16f8f3a822f1d9c68140078a0e001a06bc0d9080e0fec20082250442180c17a80d70f5e045c18b86b10271245e269868c8d6304ec358898d19f51ac65d8891e822f035c06c8d690c060fec20382f50d62245c08b492b8b7a16dc2dd8d0505be4b5a3d7c0d70d620fec203860305ea35a406c892b122e1eba495c1170f5f356c1838d74822f16f42db85bb0a66341496b8dc305be4f3c3cd87db258636b449d8a1c81af0fec203860305ea35a400587af01ae34ac08b86010ede4f3c3cd87db12564b0ca9a492b8c9243ba3b7cd27060a3662300cd7d060a346208bc5bd24e2461c91f853681af35a43d7814d0802101c18a86b107f6180c17a821f0c02247446582df01c2035c6c18d7d1a3225140329187022e1dbc3d2923f1afa4a446c346019ad21ebc0a68401080e0c5435883fb0c060bd406c800b0b7a088c2db8225143a148c49586010056293c5d882df1b0212fc6c34bb1942a029c5d04a4f8b7a24ba50ec223044a11b4024802a925735a43d7814d0802101c18a86b107f6180c17a80d90b7a088c10f85b7044a148c300892b005524be9388538925728344f580a717611ebe20386b107f6180c17a8d6901b2002c2de82230b6e08946828cff19ea11bc29c892b005601242918d030f5e49c49828d0a925735a42008407062a33fc67a8147060a056c44147af8b7a16dc2918d0324e212fc68546b18f5e126c1fd84070c060bd46b480d9001616f42db86b125da245c4978523125612e42598db29257))) (q (ReplayFast.packedGroup 6 0x13ee0a18d2286e70b94237876b022a012c026862f10820cb40418d73043e0dcc3ae910b22762fbc1d285331e76206c16d93dc86e711bc3b5804b009a18bc420809106e614cc1d2d28d1ba90dce02d8d22865b0b9408a83730d7e003c027804b009a27ac0a783a50a6630743178841251a4b246c58d450cb250146f78dab072e477418084fb0fae1f743d687650e9e0cb404a826d08a2079c88044fba51a4a546f6913909f5210600788371072442c89d8763090a024404a805d03ce21046988dc51a81210666a8840983b08846c08d3b0c6236dc32b8681106e20e489d876322ee02542948da303ce42046a743a5809e053c026804b08de35cc1d28d811a76347c318805b01221d743b1913b107209b4340834b0cb2195c6dc8dbb183a36da1d2c14f009a012c23780831ae6087c1d2918509f2057408582db19ae1d743b1913b1072206c94692c91a6a196494a8c7099af024402d8d16874b08843ee910b0eca20dc04880952592016c02e81e70cb2345469783a5240133560c0826c98e3362c6c78d8d183b1a543698647236d27ae0a786bf001e0dcc17289eb0122025402f805d03ce35346e28d9693d7045435f804d0096013c00a837305ca1d8c41c89eb183a1d8c41c875d221611bc6b98d910ede34dc34a8675252a4b246cf86590c8e36843698626983b1d8c41c93f093d736046be862f0cba1a0235fc37305ca11bc08a8d73044608943b586bf09f214740a78c1d18e202443ae875b221642748c28d811b220974419802b00f627aa638c223044a016402f802b04ba35f260ec11506e61afc0a782e508de1dac60e8d730a3a13e43ae8763221620e48c293f11b211afe172846f0ed60dcc08a821f044a04348e582db02761afc40d879b0ec630760488c1b80be356a35fd1cb027635cc112821f021a0bc416d846f0ed635f402f865d0a0602446c5875b0ec6427441c883325921afa1b9c2e508de04540418d73005a00d401980310ed6477c1b946bf8a6627aa1b9cd811a76192c57082f1050e0d8416142e5822a35cc1728373005a00d401986bf122b14746b046bf843e089408682f1261236021b9cd73043e089435f8915183604ec083810517de0b6c17887dd06e63cea60dc9152a4e36fa5f7c4f917b21db248ac6bf029e24543ae9312922b053c6b985bd043e16dc2dd8225221644ec48a8d61230a13e408682db05e2206ca9392d6922b477c6b946f78a3a126235fcd73001e013c02689150d7e13e407a86f722162f646d6876d1b022f7e0a79394922b013400782db01e61bdc89d881b1ab11bde37b87e1252e359237bc2250442018402f805b1b26348418981388d7f0134025804f043e0884085813b0d7e1d74048809500c2017c02e81e71b5a34f46c18d931aa218bca0290811b491afe6c4913b221635cc31784852a4e34f46c1929504da37241a181810c8e025437b87630da620e46e5865925910dce3a7881a85cb04541b9813b029e36fc6ea865b1ae6087c172876d2396042c016804f009a0b6c6c086312a410b9632d806105ca4a321b9c1150446087c11086bf04be0dcca938dc70cae245494688390ec6024404a805900ba079c6a881db072a36940f7922d1a7924566b98223044a36b4236804f0056245402c93c497630b6c086476d8a3a36ba1b9c25f1ae6088c1128001005a000c01a803300622ec448a876d13d601e4015846d1b1234ec17894ef06e636e248ac5bd043e16dc2dd822525ae24546d64bb1843e08946db89151b1527ae10f82251a3e346448ac51d05e2043235fc9151aea197402f83070d7d245608a80831ae6364c6ce8061272a35f43258ae105e20134161828706c6367c1b9c62d253d0456005811513d601e41b98bb1122a33fc6c98d9d273e365248ac00b13d601e41b981151762245403b805902ee19745f79183005e00c46828cf917be343c67b927b236a18b468092431a212fbe005805902ee02443ad909d25960c1c32e81772336371a48ac00b00b205dc6858d991bca00bc9f34373801627ac03c811502ee24541b98dc31a163664017923a86e704544f5891500160164007817706e61e943b18091012a00bc01881e71ba633da1b9c11513d624546b98695001601640bb83730cb6466c2509183005e1f8c3248d070fee4cd42a34373822a27ac005807700f2364c6a883731b99245648a8dd1097a36fa5efcd0b19f233fc68984bd10512f66317848297632ec425e84bb1ba12ec66e184c51b7d0e8e68c83a31b1527ae994811582ee002c041808100f60454160815914251dbe6cc8d9d251a364208ac083001602045d882c300f601fc02c800f02ee27ac08a8d27098a348a08ac4b1010635cc08a9485125904566858d551b321dbc01780c5022a37743ad91eb0a52350a4f5c07b00fe020402c8bd91a1635546938d990ede27aa5ecc07b0b7a2f7c29c49cf9a46354c6838d9517b200bc0628305139d2f7e00e8d730d2a192c00f86750c4e01ec03f808100b22f7c68d8d1519ea197401780910eb61d8c84e883906e61a04697862d0da634b25efc08117b21d6c84e92911ab52f6694d8cfa9763002c03d808102ee020c5d8876f17b201ec254815914152f662628bbf9b2a0c146914bb18802002c03d840701020c540bb808324812b860268ae097571c441d84ba98c9212425d3c1cb04252ba60fd80b895c3) (q (ReplayFast.packedGroup 6 0x13ee1898225044201b49608d27152a196409c431380e601bc6cc92c11a4d06de0db84fb062509ae10f822504d513ee04e84fb00150c4e6b9821f044a2834135c2f1020906de50684b10b7a13ec8c981a7843e089408384f9020a0b6c2de82230b6e16ec11081b7005609ac317860125ae3cec32d9389106a22840d391e52602547429a426b8b7a08846d68d810cb618c434088a1106a09ac98091e51b220c4c29a41b78442097c99491e506021a2c31886011b5a06dc6c8468b8b7a16dc2dd92d71afa06de03681b68c0301043b744fb8b7a0e8a254d29506964d821d1c1530a6d0a2e02c828b09b63372145cd7310164bb2135cdaf028e347a0d3cf3b028e346208ac05919b90216020863d0dad01666b9811500b212c4405808525d9038e03d81a6810b01642588d73022a19bc855405980b2038c6b2405980b2021408a8d7308de1dac92784a904d6069c09d8c1b1ac211bc3b58225044600ac12e828b006a02443ad909d244614cc37b428b87463642135c46f010a1dac135805f00b6346a135c46f010a1dac27d8225044612a4015825d1b6a016408a8d73249e09ac1458d1f1b22360401980910eb636f484e8731245e199c6dd428b84ba04546b9924f08de02143b5803501221d743ad910b213a0e8c14584f92746120c30093fc85170214237876b022a35cc927825d074600d4048875b213a19bc31f821f044a043416d86870e86129c300828f0516199c1ba87131b1d0e8e10f82251afa0e8c3458742895304546b9866f0c7e12a4343426b89f61bdc1358daf112600d4a9746f7843e08946c58db700661d0c04882db0eba043488593a484d7087c112826b05b6043427c83a324464e1c3d143a39afa36440198ba3274509ae2818d7d0e86364202cc0e3010a35cc08a85bd001605dc1d1826b00b201ec37b91bb125d016604280e3001605dc1d1826b00b235cc08a863f1a0a00bc048875b213a4ca403c8d9324464a246e346f7810a038c0058177074609ac02c801f1ae6045431f8083080e10043b5807f00f64e3c18a8159230602443ae87af0dee33fc67c8cf51312340237bc40508020e9c11086f71b22353468d84650a0e031444789fb27ca28fa37bc7ab0dee353c3b68d148f5f35cc15b93190f5d1eae6d18d1d0edb141c48b46f7880210141d9837713120e9c68f8507147d0e8e02c801f1b7e1dac03f807b139d09ae8c384f9022a48fc005805902ee038c682802f04d5038e08a80e3005e00c41d1918319ee48c468443a39ae6045404280e3006600d431f83a30dee36021d1cd73010a038c01a821f044a0bc448a810c81c70e8c07145ff855a2b821d1c3a3093635cc08a863f0d2a1ab435784f90a3a0b6c17880fb0bfe1bec3d387ab029e36543ea876c8f5701843a18b328f4f0894110831300f204e227dc14f09f517fe0308f3b1b02053c41843a3801635cc08a849b0fba0e8c99480790c7e1a540bb86ad2476461c26a8d96874701840bb80910eb6463c84e8d73022a18fc3d387ab0ce2466c2ff86611a1e4ffc1d182ad0d111f7608a8d731016038a3d5c49b23c234aca0047a780c205dc048875b213a002c03c8d752446356a3b7c48321f21b5a345c4f91761196618081b6874b1dbc0f792150f350216042800f001635cc08a865925d906de33487a6810b003c00581151ae619bc04281b7009e36c4027868b00be01340168d73074a1d743ad910b213a488c6e7814f0f56120c6c28ddf09f21d0c16d92708f5701346b9863d0cb2362a1d2c3a50121196631f869505cb1ab408086ae810b04546b982e5010a0e960a78dce810b35cc08a800f001601340428d5b05ca013c1d286591b6236146d487778c7a50123b7c63d26f51afe35f89d302fe279235fc1870302272232cc00f1ae6101c10f840105621eac932884f06364cfc50789df02fe061c4e683cd140d0e96007800b009634ca172c66f036f133c8554085822a003c005804d0096013c1728085278e0454007800b009a012c027802d1ae618fc260868b1a7e3cec90183a50c7a354c6d385290f2a4dea042c4c11ae618fc6ca8d3f010a022c26084b110de15a43458f3b22a6480c31e8dd91aa6058c1d28da726f60dec3c98777036d0e96158939685cb003c005804b009e34ec6c883a505ca053c6d743a5874a36c2172c00f001601340278d81009634ec08a84b1005a1a2c43785690cde454c9018dbb1a9e0174294816327be1d6c6dc8777241a06dc158837b1b4504560418d73022a0b9425890b9125a35ba1d2c1e703d24cf21b9c25d009a00aa172c2e51add0cb6324804f0ded0b9608a8d73043e089419682e5005a00d4019876d021a0bc479d42e5865a0b9408a8373074a20cc2378658874b0454172832d06e611bc1d286598ed6013c6d743a585ca0cb41b986bf044608941d291431e7637546ca86310cb10e966c883a500be347c0a180911a561dba35fc05901021f721b9c32d05ca0dcc35f80590fbb01ec3ee8d948d7f0dcc19682e50d7e20ce6ca805f0a661f7669181432a5e20ca35fc3730c5e11d419682e5074a34ac35f805b0ede1f5e0a180908edf1d6c3b1909d10724b2c3b746bf9a36375432cc05f10ad0e9604181a71baa04ec32b8d9500be231a1b9c32d05ca04541b98659027611bc3b5804d1ae6087c1d28837221644ec5f7810b05b6206c79d46598a66) (ReplayFast.packedGroup 6 0x109c6da92b6a59b37dc0a78eaaa597010c05d52b788b232da954c41f216a1e24a4f529f80de02f494dc01102714a5633687130c1e1a226d2d1671b4a4262949c42704f6065c1b4527b80e2078293cc6cf21d549be02182f4a4a3110c22e524f80ee45d23bec7fd0ef9492600981e0a48701cc9235241811606ba91ec04506dd36d62288db4a46f074ca414d258c7e3494356522f81fa0bd2916c1d7075548562e885090e5947d608191f18bb64a928f7d2170b1947b621883bb08a5366685a90a502e636626d8c44f1b6147ae2018370a3c3104c39551df8e221cf28e2c27105f146ee365915a9b4b06ec09942d585aa36928dbc4a71b2b36542c651b589e61b1434e51b1894e137a8d4d2851b2619ec18b51a384ee0da28cec27706dd466637e9284a327104437b5185840a459a8c1c4a70a7546061318da2925f071449751438a163f4289cd0e30f5d43e63678da6a1df0b4420450bb8d3e1f72840c1c1256d3fc603780bc9fdb04cc84c4d9d820636726f7c6e119e904ce09991f09bdb17543964de59b6a32da6efc43b0491377684b872c9bb304d49494dd784460cdc85b4dd58baa107c6e5822c9ba71d044184dd18dd251f26e6c113087634ba6e5d0e32149325e59286f7192d372613d91cc9b8f479400791e29b8b1bc41b54dc399ea0da4138827d0de2185c38583a9075601f41514dbfa1c61f526dec6f106d936ee0c7819700551b6610f84ed0bb61b6429a4db988060c5a6dbc435078e21ec4474db591f236b26d9d50f22cd0d5e213840306ae0bd26d8c84d00f242626d6c32518b936ae20183f906d536a60c6802a9b4f113409b91229b4b13cc34e4da3866e00aa6d0c41d0baa20bc871872c9b3b176c11f4d998dc20dc269ec70f1a79365e0c7802a9b2b16e429a4d93862e362418d44ef89de13c416c46d9a2b616fc33c86d90b0a1c4a290c5b70b7a14842934d91809e13926c7c04d26cd363602691f29b1701e491e4d8980f2491a6c3c23d0476012c8f14d8587c6360e13882c09b0311348914d7d867210226bac1b304853596307860b0e250bf617e83709ab7102486a82d10c4d353e2138d4e9aaf09f417c4d5590861aea6a8c02103c12ede1928bb69a9b32dc6a68d510d3e104c1d9832517d231741e5844d1942355c21880d508a61f243c190970f5e1cb42e88d549aaf0b34213805921760bd26aacccb02062d0a6a6cd4d1aa1354e06782d89aa30c9c6154d4f85ee0d461a884089a9b109c1928be918ba09c468c4d45889e1cf26a1c36105f1350636586269a7b1c2c3134d3b85a24e7269bc431219134d63e784529a630c9461a4d2f8bc60922695c435049134a60d482429a4f111c2044d23878e114a690c1b30bc6091a68fc279058920be2ea900a85fb100c17e46e58dca20ba68ec4290475346e13882c49a330b3417b4d17894e164268ac04b27f1344e48994649a2300f49ef4d0f896649ba4c4c05f13111fe60a387f89a1b170c2b142dd882a0b72685c4b9253d342632d93889a0f0ab49c94d05897e4b3a681c4bf26091ade00886b6922f13b448b4d018bbe42f267fc3251aad33f622494c699f30484a7a4cf78bc6545a294c0310a5133d6214945c99e7105ca264cef884e516a040c081267d33ae01c92d499d301049ab438d82d60e32670c065245d27ae20d89ea8f5f107c3d74cdf8bae4a9266dc04127453366036940099af01fc6e24c71807e4a5260ec0712815306e20e94aa97df10aca124bbf809a4d6a5d8c07f277d1a2e33083090d152e8e7f887150e323fba40cc21f103104c61108130850f192c143476b88de1daa599c055269d2a5615c94089503136497d4a4f81023fb250ec05523e928362209502940f1134365829921d527ae2e99514939f172420b85eb220e54424e4c41f0baa1e0c84b822d28ae42924b4c5cd02fe107c1164947852a47b237bc5d30ded24be2258137049924b633c8585095d245e9718522922b10aca3c491381ee530a47cc7412235231e2ef8864915f075c96d48a19502091a449c3ff07ea0bda006c0c5006e0032447c5e30356091a420c127213120ce22294149063113c39c480b8386111c1d347dd88060fdc13882f68fab104ca2247af8baa08ba3d5c07923b91af635e85388f4f014ca42476f8bb608f23b6c75704911bde06e822e8d7b479403d85348d7317142f64519989a32941928a50850f013417882868713144c28c85be870f0e241f683868d171a4c35e4659809608cc8e292368c03017c96544fba2764aa2254c07102ca07ec0f04373844608941b9440580fe16044a3428fa3460a3a189c3db057906de0378a9480b301646b641af8c7a180208ac63d008212a202cc05908de0454527807509a21dac06c8d47035e06dc34381a6836f045402c807509a211bc527876b044a088c01581af001635cc85c8d47095e1604955840508020ec40db85bd02a614e44058d6e851703ec35641b78016293c33f81a702a635846b48221036e02c425f88f912d222bc135c1a91a9106de2008407062a244c48684bf177d069e05d80bd041a0afa02cc05919ba0a2c0db8d73149e287400590b909f60c4c0058d730b7a14dc094826b034d13ee11085bd044a14dc54a813886271ae46df84b51b5d0a2e1458d6e836f0a2c2de84b1022a135c52781b71b860c4c27d8d990a6e16f454a87a70a69))))) (q (q (q (ReplayFast.packedGroup 6 0xc0e181838097c704cc9c4802a97871bd47d44b2f830242fa592c5d121e12c76212931c8e5f10643974b0f8c16192c9e3434f876e0d3a577d45718550a5e10f90d50bb6206427690c31fd906d614b874103692b76367954c8f770ccc21894ab0f760e0a54ec2732aa906d688d81b490170a541e9880a951f105ca954a0782da16fa417cdad196d1ec60c38ede891f123c29241b5852e06d45878325165d06d63d88d4d1a621ec419281b48f630a5c6a68cae8e53008c00e81388dab1c1c3904331888654d214bc82f0daa110c54e829724f220bc36a8a9d052e2bbc2ea8d4d1786110c54742978886108c6a68be3052e2c745928add0dd60ccc1dc8439140e10643d88861069a42d439442979a9a321c5f1844308460b3414b8330940f1ee494286cf0dfa51cc8754331882e1bac866886b0eaa325c3d780d502ee0ee41984297a1ce281c1668d4d219a21ac3aa87af01aa05dc86982f521aa102435482732a920a5c3134be3888654e254ec82f21f21b5636a8be315dd1b5641795590daa2d0a198c41906620bec3d9869f10ce1ca236ad517083e2a7410d842321da2db461f86eb219a0ccc21c83b910c2219c43587bf0f661d5416386d4a1db550c20f821b0886108ca7387af01aa05dc37590cd10c2219c3d98c9b086e0ccc1dc87bf058e0cc2559c69f05f12aae21b9438953b108c86d8d4d153a54f45554a9d8846436caae85d515662a74a9190f519e52ace21184430442549c87682c7082e086ca738ab3086e0ccc3e194c8a1db105c37590cd21da0cc2aaec0d52ab7539c3d75523aa4e105c54e9523187d55662219539105d32063748c80aaaf189c69e86c90e79555608082f4aaa743843e455518dba15541a046d58f5e1b541a6554f876a52aa1d4c33d0751553614a844521d5155e2ab86de852f0a5caa5c33f0811552631180290681551e0108106a9371bbc2e6818128c142d634f82651a312ace20b90b5156506e621e949a836b550c62a4009837200240da5545894e138a657cc6d195e550ea6390e3289d55061e090c719e551f612e825f057d2a3eaa083d128fa2a3aaa0d0dd105d54fe0ce817f1da554f69d58c80aa77010c08350db8882436aa9cc423293554de19d83aaa16b05f485a55358846117aa99c5d528f954c63889284aa5f06ac0f951df8892477aa96c43d079e116aa75c1870dda0d3a186c29510660c64201830c905f20bc5a14db9aa5a20ca612c245034a53ac4a387311b7120be4178d4d180643344358755298e3092a96c403128d4fae9f58784aa57437c3e495298786114a34cc33b128d0c3e1878698905f20bc3c4886d219a545aa93c3c507722acaa91c3330dd605f41a74be39a9a2f0c866886b0eaa531c5f1551f853a0c52a8ec04d0c8a0a12a8bcd4d190d545632282f8a9df1a7c29254e78f12532643690cca8fb51f486654c7882e173c0c3822ca8ff17540c3947ea98b1f24a55c43108a5438620f85d50f06425c8705279859a49e2690c4391a4152863758dcaa4f3364c93c50e18f5e438439654718f0608b29a8c05526a10e160d985e3070a51c4123549f8c821bcaa41c43f08b551f6435875519e551e6009801b017151962ea9460a627175420f93130f5d4dde0269376a8bb01340258368a24f112c8935249a8b24924084545b801e066aa2cc019001e0422973c42925cd502ea05804706d14f8e2588cdaa5cf064c9f194c29a9b353497394591a9b1d0488d8d4ca2f748048bd54599a9a4236226908c8db31b3c36c54578d4a332aa26c137287713b43678538a84b1914320836ea847129c8f75415a9920c6230ac61d0c2a1c4a3dec7bd10b519ee33d8712861b1cc4186540b86d24f7c14142979bb20c54a628296861b0c341d44d418d8e3502a04c6150d5d50160e981cd00551b36366940180fa0c529ffc04b009a0dba366c6cd06351a660678698a7fb1e0c80553f98e0e50ea9f8c5550b7d468e214819723453fb68608feca7db1e3c9f5c77f03e5365e214821f0bb64d1440c86b71b2e34724d1c5390a7613cca2c499f933e268c01553e3a7be4f8c1b453e790c251129f2c59f1e2d4f7e1b4864f06d948de22392369a4f0cd469353dd883a51129e4c5cd0e4d4f1e15f82c500e644b29e2c6a51f454e7e022819a9a9b35349cf8c5ca33b06548ce53c180ee076a9dfc67122594ef602791f2a76742c4852522d866a48b29d8c50519b507c63c2877f03e14eae0bf92a8a74b110c22c53a38e0e15440d98574a73f0c8c6154dcb9b9620ba9cec44121b14c4e3c49312a5af19ac96b50c7a18e114a9cbc70727271544450c5e311414e3ea1181f8a6fb173c9be538da3ca003c8e653898382093a9c3c4a70b194e0e2e7841126fb05fc11646cd8d9a491c18a4bd5838e52825dbcbb717a94dee0bf90bea6cb109c13d922ea6c3109c13d926ea6b7110422e53578e761ce43628d3ca69f03ac069533f883e1bda99ec3bf1e2135366a684431bc94cd6280855e9d6f107c85a4ea19d6e0dec75053298e82539a6c9c6cf250a19ec6c95315896a38f2976c5330b2136d619a83a69a9b4bb46a68db49b33107c6cc531390da1cba984d16700ee4262982c427032e03f411b52fb81724b8c0228236a5db36d4973c3d517d14b8e02180b8a5b704cc12652d78cda1cf296ad17523ca0bea967c4a70a694ade20182f49b6b) (ReplayFast.packedGroup 6 0x3ec9e652278cba053c913562b841a02fa574c07115d118061838600ac53019c94b562180765882b13c061006207bc04953a780a24e9ab12c14f0a8d4a1e3f29296a28b18bc2619144a44f1a0494395faa383489c8e0562389924eea0a5c02f02960242b10c50b0905587e25893baa787130c9e1561d8ca23d3a42fc4d10b02080c42f561b80e60abc05e561985c21b5ab0bc065060a0a3ab0ac073008e0aac05e56138f124cfab08c6a514a9583e2128236ac1b19ac33b82c0ac1712cc282863509420004241428f8cba0a3ab04c17f27d64df2b03c5d70bf50d6e222835aac0b0ef4a55560382fe3adc88388c690c718f4431537786c64ddab00c7952741462e8c5808cabff01bc05d528b805e4a2aafec033012157ee02f8090a38319a48e055f9868e4042afbc04104dd57d661386a5198d32ee65d8a510a7e295265dc5450a8632ea22dc4212b7a116a431c863090d57ce03982a2a8b7006ca2d55f197ba2a440458a129b6711046d955ef835210e4ac542fd884e09c417e54ef90421e0c84b87af11020354a7755eda3c21c5c229516590aa4782280c6e90ba215442ef9165103e20843fe90970abe1cac39383eb0a022042af5c4232671216622991690bdd20364068858abd31b2429a5529881a54a2af3c5df0bd5528ea2786ef2945544603c884aa747178c9d147f980ce1fe235bc21f0d6d35d621c8d748d330f4c34c519d87b2467298ec42326391b1e20b95108aaf0cfc2ab42d58d8e0b52af2c40700b21a7c1fd82faabc700cc79d54df883a537a9dbc041276d4ad603b92b4abc310a46dd918106e1577e90d95deab9b1044ae6554b8446552aaefc4e10b455776093815cabb71604ae155d9aba60432aebce31097e395aaeac41d0e55574e010819aaba3106c11755cf8032003c08655cda18e08ba19bc18d066d572e0899572a1c7438ca5455c9886a223aae3c07d23d142464e487af0806424273bc4351ced5716a548a1a9bbf044c6ef55c380fe12baaccc019001e0412966c5e10f021e0c84988210492051c2f64a0994120f1c4e6469dab324b3216bc2d70d39570630584aeab7f106c11655bd87fa0fd41b541098042004c08455bb8a1639e2adcc169033556a612e95a89b93109c17b8dc905f556de270846d0912189aadad3cd09c156ce04581f6ab63130c8044d278442349aad7cdbb047556b64e48820ab57104411755a984c20bda964c69f00b143ce96490f317b10cde2aa8336ab4f569c57c832515e5569e1938323160d3a4e17082df1d25487e89e849122ba19341b746b58c8e487c35a4a1f943e291aad2c41d220a1caaac1c0552b05568e1938910ab4317242e189ec82eb141431a817486db10a48c0836d06d609746dd42a7854e162aacfc1a52b15567621d958aab230974ac8559b81ba2b32441c9430646249a43ed59b11060c8443e559b864e0c9448e536d81ea00aa19bc33726d909162f0902f048956660a181471c250046008800f0271565e6a2844f24fe459a6adc4271ab556560b992a8aacb0fd439e5143a2863f9aab1d5652ac536a60258da8ab271f54627559184be0af2ac7d02d209612f47245449884e5122ac6c3fd07ea0dc21d4c4490e160ea26fbc5e1223d37c66fb8df11cf204f47094df1828205146f84e6b80ea011c05e4df79d5639ac0a58df6ab1717848178246ab13037c06d8ad686b734f439e435186b60d42987c335261d561e54383bd151156160ca818d0265560e213804f00a60bf2ac0cf851eb61c6c7c5557faafe39e40a48e12aaff05340a78df0aafb12bc30b8558aaf30cdcabc45858b0a4eb2abcc18d02e136d603b80791b69287e5158321143d55be2e391e09ea710a410f8da3a1aa368c2044ba186120c147a94a0394062e825d7c4352af12e865d7956f1749280e5d08a02aaf7185c30586f09b8b09741318dc495f709c457d476f81f21dba6e2c6250c263712abcc41308a555c65ad95712aef1f5420990c893e7425ca5449f193e62d4419289f093e70c8419389f28edb178421a876caaeb10a410f861d1aa635f21c1c431070555ce21d8d9aaae30ef45aa556f86462822892c5e1086a449229ec5b90a7955b61b686d31b792a0e1928a82aad7200c2f74a03940628125d0c327064a2e829efc3bd13a936f69ef8dbcaad3177c2b85567877e28f25f6c41d17d9354600c8d50a9e31a9420e94f0aacb10745d24a038642280aab1d44517a134068818d00aac302c40ae555f824e435aaaec3f50e71556617d805128c555561f080c2aa9301f42c64ded887a117a559c41f0f06425c3d78ded01aa2acaa9ec1ab27da223aa9cc1b514b951963759464a85b1104420482fa7f610220dac1b5223650b44175535877e07da6d6c4431b5932063758c80874b00d41d25151a2a20e72928c42524a154ae1e783d506814a6e037929b01754f069e393c0aa4f18fc15f522f84e648baa91c0fd2a2f064411b54c987be3d92a5bc39907bd51ce1009166a8af51e493d5439808e02e2a1ac599270d4f1e010801b02713b3e8608ecea71314cc26e527984c6009c00e81dd076143d615f82bd016e1a1a876c3d904ee02ac15e50b58db60d021c2c43907093fb620b85cf286908e62ed819104711a660de86989b5b0f54a5b4d9d88563672698c07d225532be22091668fa306943e8423981fe08e264bc4130e59)) (q (ReplayFast.packedGroup 6 0x5c8c05585802e56126d1c0171b453d4e00b8f529b53005c6d44dbb802e36eaa02c01728092f8e00b8be2a103005c8405557802e555a6a0c0171a81365e00b8d969347005c4d152db802e4b6a6d2c0171b494d5e00b93569bb3005c6ec4133802e04ca69ec0171a79378e00b8de2922b005c48a550f802e543aa47c017291d344e00b8d12a56b005c95a51c9802e4722313c0170c4d00ae00b802aa76313049d8534b8cba017c019967705224d2c1df8092a69718c49a5875cacef017c31880330f421e9489d876304da0f140495675828a466ab39c05126a94dfe021937eace31544a51c5cd294559be99683ab053d59b6019805d012559ae60286a518f959a631f86acaccf012492f56658c7e1abab31c073056649da0a5cceb234e052aafec05f2bf958ae157962aaa4318d402082e12a413086334806d1841598609f8766acbf011403881fb017559760b490c307ea08eab2dc4ed0d9e456c36c92570a6a1c3c3889659826a12ba966c43508221724966822eacaf0f04475422b82fe08aa3d3c5270f4e44d2899c01705f60bdc0649132aa3f0dcc17b4231802e111416683350622375c11295e528ba00ac6da951e81c3107c0708230acab100c1fc83688ecf0b7c3b3536d802e03a49b65209802e03c49044f119e2238340f48ed2950b58f454483c3150958f61e283c717752bb6576963caca7005c3258de286e7005c1b9800aa40f481c001919aa3ff004c8ff56519ede15747cf564f879a4dd2b25c4112c0959260929506a6174c2c4105643881a0f04229564188921ceaa70c43d29c156ee1e4914aaad7110c39e550b887e43aaa77c0f705e953861e4939aa7fb4ff441054938b8e447c878507b884241ec44b4751883a171c3a8872ca8c3109499c4e2d89721314716544b8b9a15440c094a2a81b082411d50c1878e573283ec3d1257541ee1fe90d8932710844c9507991361b1a142c28505ed06be17081ae9ff703540ad4ff58a0e141473f4715a0f21c5483d87171fe91c5638a871b1ff541e67fc907d0e3241e2236c3db2129005e00b821f08da43029c7c11101aa0562999c7411f1d4c562119446a6273da4add8f86a3d7106c171822ea12b109422c48ebab9242544984017802e23aa8cac4bd1c5d461e9be817f271d20963f88824a2d345a422950e38b8e579a6b0c59f1f31270ea258820937755ac43549b78b9e26c637690be934f19fc392499fa98e51b42b1499d87861bac20990f128c221b41f68d34933342c4498499387924cca4b7c44f2a05258e058820e92af176ca7049019eda3dec25b8e1691830ccc1dc870707091f763ee8cee9177104c8f648b5866a0f2421e83a69137441c2f7489786e2082c1b54863855e491a41ec821212e513a308c2df0c225032311c43f232917e62ec85f88c3f0b7c989461985c20212308c83d06510c36224830c88df0104431446d802e187c308862308da23ac4db85db0d5a269c37886e91ee23e7c2828f8a802f11b444b8f69002e225c30c846f096a3e12237c89708de3dda44bc017112e11bc236889b1ece12e47b6489b896612fc7bd4897802e186625886190c221a1a38ec4c326291a261e1893088e7109c13891eb218911c619a842729250fce87189ea803f096412d83f2802f11cc23889b1003e005c95489b10c22188c2ae86f11f1511c600b86891ad211c47c74689802e3e0a239c0170bde1a24239846d29dd1a2600f868910421e0c84b87af0a162202344c0170bdd11ce00b85ef003e2084b208998803f005c00f402982e63ada00fc46d1ed1005e4c9801f002e11cc236802913623dd46b084718be64302014c6110c461bc423686e91ee1005e23985d508de11c400b85432c8e20842f580290bc216643448901112e049c29b4689a756230200bc6891042214c00b89b68d1311b43c190972c910096210845e803f26dcb2189932c82208442980178c22188c378889b08e6107c2369445275621ac3aa87af01aa00948c380170b32230200bd2a902e61ba4aa185d508de007c00b846d00521a244b189bb09c219fc392871d07661bf4383836f12de4d54224914a8053270c2f540258052007c00b8025133e22d446385991339226e239859b2a164eac45a4689aa864eac44d80b3117511ce239846d08de137426f86190c221a2405b82bb016a0ae44ab889b2a8626c24abc2270c3e184401480170c4600940cd86f106de542c35681072c962664aa18956aa17175ca85564bac86592a44dc89b1a9a258ab25c46d2c9659362848f6eac9711b473a447388da11cc43288210f06425cb2396498f5e429444080d50d3e1494374899888e7270c239846f0b1611c496787311f31270e2ef89c2ac8f107cb22c783212e48543d756438a0e141489c56418f06425c75b855d2149375637081731ba9542e238846d2a16148cb1fc69f01aa44e689c8880a54f15742434d918086364234bc4c50c5e00d424191a72c750e461c892a68d2b1a5434b831a95db06040be8aecac7b2f04572817f150949d60399274827b04f4046563b80b605142628090ac730174b1c460780c200cc3035639806607b4049563780be4a2c8d39620a4f7080493d41178a0e045ab10c6352c41586631b9618ac6b44f407d8b32ac6718c468453db808212123b5c0550ed64f6ab18c4d52775432620f90c9110158be1838c56ac5b) (q (ReplayFast.packedGroup 6 0x21f4ac847298e52184c31286f08e5321f4465813b002a098400e826304ba008c7408d771ec23d0c082894506da1ca420482331dbe0d1467d89208e53097c7aa8447088a1ca243ec911079e5afc09d911d10fa220ab5fc9110c2618941e586f32d7e0f3c12f82612d8e097c7aa813b0e531ca4758887d060a250ab64c44921a95afe48883cb2d771bacb5d55a38dd6248267dc32712a1232649088a702fa2322488c93b1196098413195a319f60c9c488843d08121084b5cc90f0c26189437986eb1d01568e09d801500460414ad18945843e5ae2486c6eb121d232e49d96c911960c8c48648cbad9224ec06d80df01aa009c312826302ee5b344a288cb0bb613b4b5f85bf07a633f42ac56cd864624eab62c25f04c25b12b2dd65b2d97166c8ed56c984be0984b63c4452d8b1b3c18b56c3914e0f1c49356bdad7a0974b60c2e305be3d02b5fc015004e176c42e56bd8c42184c35756bb8dd22562b5cc43d084a4352344c90901b6231218dc445059a0c6c10f842b08120cec19e868901d603f401556b7852a452ab08d6111445378e18d8de306295ad600c800f020d5a8625386faa15306cc1dc8707087242a243dc87b048d569600c800f2b492f0e2e980dd2b9904be2e6874a82572f345e18c8f02563284b5096b518ca32740978b850bc25a0c41090970b865adc6208c970d3e0c848e28c0e825f04bcaaf8a44ad6b04bc52296b5156a02c4b50812f02be2912b5acbc3191e5adc6208433025e29140958ca12c861f344018c9d0b8617ac2f096b4ad6f2f0c09588f8825f2f0c6478325064e31040978c0ead5f06acac556ad824e093a126c44b024a0932b50cbc3191e5a845928bc3191e03dc60783212d4304ac5e188f918811ae62a186b8aabb15142f7413188965a7a095c1310bf204ac55a94e318ca5a8464e412b82563272121c1a5048504c664e8bc3191e1f5443387ff0dd217342ec812b156a538c2cb8c65193e5a5c85f86fd02e608ecb50955c82572f0c64787d510da1f3c20996ad148a17644b883c72aee24c4192842f07da2e141938c412132526c60781310256319421595aead5b2f0c6479467181e5ab455a96af19395ad6aaf8b84ad5f5aa45c2943306423102b56cc9d29c631942ec96a10bf55696840811f049d50fe320910e9d9f521c4084bc397863274b568b8528ee32842f085c30dd23b3c2f595a5181d2f0eb568b85178617042ec85db1942326464e85e12d06208484b94a9181e3b3e65096ad170a1784b418821212e513c632881f21261ba4a22874907ce110c34f8d9b02223b3c5228ddf1882476636791d89d9f109407b82371a8642525e1d6ad170a2f0c65085e11d9e29143da8bef1932303c9f2c5c524a35abc2f54ecfad5a2e1455a8bc31d9e327c0ef81ab27c93b3e5e18ca121f63b3c2a185451932324c2768103259e303c367832318813b3eb568b85178632842f085ef103e208484990971bbe31045e6902f1d9e3192817c43f211d3b3ea278c9c97871cfc9288ecf156a0f5c64e8c650dda2f0a767c4251d9e511c6504ecf9f1e087c4b8902f148a150c64c85db09da110c8b086c922361ce43628c411d9e0c8c48b8103181d40beb568b850bc21ed464c85c50a7e324c81796ad170a1094a1f8c4108761ed464c85c50bc209244478111193e129c9268bef0bd6303cb57c9f310415ab6b5696aead63046400b56ad993a25c49b28ca12d5a208484b944f18ca170c22086e921ae57549849167181e365c9828c990a86140464f81cf02654d9621285d928224d9411d56ad993a5ab421289712d62326440c86b71b66327cb59c5df2d055ac6a168a450a8617bab56ca0d193a327cb5685df10425a0ab57d42d14895ab684b8c9d088225c4a278c65268a530c64c909922ce52a40648c0f260a4202b49c6ed0ac5594e38687090c4d4d9665796892635448e2f08ddea1a7110414b4da7a17e5a4c4474b25864a2912344c2cd0d1120be16691230d130c54869965305e904be16686cf089a0c6c09a812f26ca113416686cf063604d409796ad0856087c6d38b8518ca20bc3448d9d212e2c9464c46898f921a22b56c40d082231945939365a6ca3d4ab55c3c72c115aa621a96a7878e55dab52c73f08861ce26c0c6cf1b015a8ea168b84ad4325c439f8c8f0b9a1bbca2783c310ce21b43ff87cf175e2e1422791672612540c0dd8c9f217e05cc0c38b27122a46946079209064e2912417c82f25095a7e84c801722cd5a7621a93eda7da091ab4dc3c7082623aab4cc411078e431c9be56978dd60f0c8b2499f8b9e061c4cf569583564e4ab49c7ff0f1d5a4636486c50c4d24ae260814a85df00cc02f892b05210ba617482ef08115a3e33484a3232e57eab46c0ad014200aab45c0350982017c5f856898192012c00b5687a1320fd411e52d38cd64b4a032c06524454f6e01e910b227633549ed47d780b61f5ab36c1e92cd904f602d802f02795a167c68eb3028a3872b41c5c30bd5003675b800d0f5d5a063c088612d0159fe2ea95cd2cfe4322861c44f2185148e24580ff0a455a063d788812cff035434f8cdeacfb104ca2290b1117559ee2a885df0ae559e60de81c726d913ce27986c50a7159de9878712a13712eca014017802e426a1adc01706b536ce00b8db2ab5f005cad7436d802e0db2af0c0172bc1356e00b8d5aa303) (ReplayFast.packedGroup 6 0x1b7a405c54517b91ec68b396b121ad0a2e8b485ea84c724ec14584232b521a7c02c826104c6110c204428b9276098412e828b2b520be4845842b0f620354aad88e68517202c49d88ab0516252c192889c85170974130896b0516239c20584270f62252c21985d5135255044d688bc92870ecc69a48ab927622ac34f86210c26250c35648ab9276098412e82f5127610ac46b842712a2550c4bb480b901622ac4c2494381aa040c89c88d69157250c49d480b92761884309826104ba202c45588e7085626ccad448ab937e0ecc79b88aa937f26fcb6283f5085e56a434f90c8937f18843098d7711cd26ce17a81030d59202e405893a935b246c4b883d3137d202e131825d1ce6239c2088ab30f9226fc1d989111eaa246c405897093531044774499587b237124b5c42b29dd0a2e310861304c2097417a828b2b51259601c8ce50dad257e5d08eaf060e3a9a442c61b0c26097c12e80b10b3622124aec5d32b99256630d861328fa564405a8686929f11342044943887e4b2247ec5951a2d23c62ca85f691570f1c1e188aa91db259c21b89428f6306844a846f99e6e367c210892683431bc447384112d7606844af89590b9255bc435886d10061f3caf396832c0a25742f0894f11da23c20d0c027002a068437888e70df2550c4d646f9ad76184c31286f90f620f0c2e48411219a2664484886b11fa10c4401896b2bce23b44d44933a5da3512470c0d5226d1bc637888e7117a4eac4d946f192ca26fc4738f41079a23841d985970822184c31286f121aa175422987c90f0608b40b98e8912660fcc8ed8994a1ab239c4b289bf1e820ecc1e6957711c310bca8188e09e830eccb5d84111e82242421784352a0623f27a0c4111212550c21784352a0623c24b2c9651e82435421a8431120a428c4b850d5aaee26ca7a0c3b3137d3cde2138d9e937f246c30d861304be097487a4965917a239c4df88712a663cdc21389649e6f239c4df84512abe117a4dfc9bf078e22f24dfc411117a26fc47589049d13098c12e92729ce315444cf4dd587965ada6cfc26304ba35661b58d2d9baa0da25d5c17328e126e62e686e922c926662e3894188260f0c4cc90f0927f171cab78925a20a579a490d6c1121e39fa48fc25d1e6e0b84310947d2cca3d7a487c2e3121d1a26218843311c21a244a0490f85c239c2441c88307da526a486c333293524269d9845290e3088443848f583664e5a476c44704be098c0eb8baa91c310d421888f491a71784467c5c70bd523264dc895d0b8e1bac8f048c583525822344c25f04c2112c34448a791a61c1c47048858d0e0b02438c44f21a9187e229946b0e45117e4c28cfb11390c4e4a5893b064226120ccc4430c261894189845f0c3e1084212845710e21bcc0cc96bb117a3c3c4b2817d11cd21c622f83db1235187e438861f04c2098c204825d10f30b846ac487188be098400e802704c621c41eb94190842229c4928409044223b40ed826a90e3117c189861304be0054130801d0c4a098c4388409001653143798153062a247cad18d9f060a34b2438c6130c4a109437995a3033224241ed88848333005401382070331117e49d84590626187c309862504ba102c210842510f2231448785d50de62434866887108bd21e6312947d293e186c309801504ba008cb5d868708be02d4082445f85c60b8474443138c3e21e422f80c3084a1084189890d0c26189412e86f312120b847d943138c260054013862504ba0c4c8e386f31192568c1708f46919309747d988c91e1d117e43c845e91930b8446448798c3e09841318879081221e422c825d043e184c00a80270c4a35641708909211e0c4c8e395a30de622164648ede90f31094b5c84572b221094210840b118a243c43c85d502be4334438c0d510d61d541174689824a0c5230fc05921aa1a2430f472f897e4e0230fc4250842184c312825d0e5e21c4462890f12121bcc375861e90e310942108613002a009c312888508ae471c43886f3119d2216310825f002a0984312825d004651f4b4e949f2cca04140a98f5f1e823d447cf83151d5a0d1c182893e90e310942108015004e115c8e3887112425af489c461f8c3e3d0a438c6130c4a1bcc12e91f88e5f1094210861304be0054013862504ba1cbc15e831308ae471c37988cf22725afc44296c310e1233e12e91f9119d5b0e310861302fa1abc76d472f884a10842058879118a243c2ea96c30f1221b4375872ead87175411796bf81aa057a344c05921aa1a2421296b9802a008c09d81052afd0c4e12f825d06251a26b5f8688ad3b1884b4e4689884a108400a80230276041434496b8ad7f109400a802302760414b5f947d08ae3a140a68f8ead7f109400a802302760414210862105765a76b32862504ba39fc7af8f412d82527c49083471f3d531600a801d0046087c082800aa593098413184232b524b242044f5592622412774c3b5122139ce31086131aef422421586ad2b5133ee193893a928b02c4ac8491195665312465c43108662502441d44f2162590a43ec5e303565a72394c72910fa3bcc2608ee890fb12dc25d8eea8e5337f46fd84b31bfd0e9e09d86210c26097c00a801d04c6097401188cb10fa1ca4370888308920e9c488836b06da0dbc210810503f639c473986af1cfe0b84b61491192ca1bac39448839222)))) (q (q (ReplayFast.packedGroup 6 0x3d8c85584bd0cb6197cb13467780aa3d1401b8eb3068a3e6c33b8fa5225e0aa47b1876b8e363eac397c3551f4d19de1a28f9b0a533b8401880551e8a3e34262814f1a963dfcb118f96854700c4262814f1a9614a404a8f7f1e3a07bc8848f6280ab00dc75983451f363b8401e80550cee3e84151883722764f3c1968e8285473e6c3978e1d1f360cac29982a28cef38741468f571f3600f413296190f3644ec3b1883706564fbcb3686571e3a3e9489793f327ed0cae2628f8c80ab3e6c31880550f2e44ec41f883706563e8417086770e5f3dfc358d6331f1919de7d080490a6613347d2925509f2124a195c6310c923e346848f4f1efd01569e7881b2c323a0c16d8fa10a3a483a01bc3451f3600dc7a2863100aa0cac70e84cd1efe3e3467292251a110cae02a84b1006e3d141a28f9b00b6050c9fa832b0c6f1cbc74142a39f4a195c9f74055806e3d141468f57068a3e6c770803d00aa0c041848fa505463e8431b8e1d02860caa31bc3451f3646bc31b8f6286570d147cd80371e8a3b8401e96190f361d8c1468f570a524e5478e8f7f17623e5a151c0371e8a0a347ab83451f363b8401e805506123e9433b83010c62192485c8e83027e03149e782df12ca1e6c27c8763092a003c02482a3225a38741628529072a3c7202ac0551c3a050c14f8fa121725984741429fac320b843584055851a3d5c02496611d0642e402a8fa11efe5864170879725621eb47d3832b0276586c1d24055a1723e84b0c8793231e1e8a01bc3451f363b8414f8001006e00c47418e1d119a194402a81111af20aac039876b15c24d4c7bf8fa10cee3e943458d55109212c4943429f8ca2015408883451f3635e414f8e1d12160aac039876b26a63dfc33b80671f4a3554258929724a61f8c741884515c21a2c7d04d5585565854b1a815a92170a7c70e83451f3623367ab92910f4a1f94b0e8f7f0f4733947c6429f8ca201541a28f9b1dc2050c3b381ef03d23d8c78e829f1eae4a443d287631afe57ea14fc3950552442403e829f248e3dfc1808655097a481a3b3d3bb0ece3dfc3b4c4c91f2d1d9e9dd84b1280e1d6c8c7805b252d198e25d9674868b0d147a296311f2d0d167c68ee1051a3d5c01e86431f2e13549228e1d029e23341588f630cc60d14248925f09f2013c74182df04ce1e5c3cd87690ec6462a397c32d1f411b960b187988cc707bc7cb92311dc118de7cb92190a2f1c6c7d3428d8c6e3dfc3728e1d051a3dcc9b18f9b0a2e3acc2998fa5060e198c09d81530ece3a0a331c28d1ee61b9470e86371efe4d8c02484cd00ea099414481a71f2d145e3728e1d0c6e3dfc1468f7326c63e6c7c684cd060a4a44b3081470f463a0c3d690b906560b847d0428d9f1a242c75986371efe217c4858eb30dca387431b8f7f0cc60a3408b8e830086054c6aa428d851a242c75986371efe1b9470e8d79096212fc7cd8f970cde4b84aed857b1e3a4eb4034850305b60b8416f8fa11d06147c907428d92163acc31e80410dca387431b8f7f1af204ec7c6814d1d06010c1469619010a3e8416d91e309f2147c28b914d1f4a198c3978f9b1f2e4ee4970514d92163acc31b90ab8a663dfa146c90b1d6618dc7bf8793213a0a3442fc5331f490a364858eb30dca387431b8f7f0cc60c1c911828d00d20dd47cb885f1e39242e48581471f19242e1828f8d1a063e6c48586b10109242e31b8f7f0dca3874269866f05c242ac7d046e592163dcc79b914d1f36242c7b9863d00be3e340a786e52d161d0c7d284f90a0a0b6c9388fa0a29b242c7b9863d0066130c7aa490b80be18dc7bf914d1f361974485922325223e948b2c5331d65242e01987a1213a44ec48593cf2c3212c474190b91f41453631b923f1efd3cde2608f8c8c6f18dc79b8e1d09763e3279bc6371e6e43567b984b31f193cde31b84b125be3cda31bd0d50c6e387286acf8d00663d060a7923a9e6f3e6c3188f371e8238740198f55a44e3e327a0cf370c6f18dc7c64f379f3612e47c6490b8c6220d434046378c6e242c7cd47d3a606342231bd2c11d6601bc79b8e8300864c040a987930fa64edc7b984d921724d1c7d082bb0c6e58641708f63007a09a47708347276a3e9a79bd3411f4a045c7b984d926ba19ac9d786c31f4d3ba69c28f969aab4d0c7cd934905763d8c5f88f1d26f21e84885913b276d2fc69018f968dcb053cafe91b30da111fe32b814f098a352c41d86811efe017441c8f1d0ec602540f3933b0b023e5a032c2ab05e23d5c90780651d650e9638d8f62800b14143498657097e18bc23283a52c164c5c66d847f0fc2001401f8f450dca3b849eb8fa6874b1a4c6aa87d28297052c1d28e832d123b8231ac4d509b63dcc70e85050c6a00d4030814f17e13abe2e386eb10aa43c2753c013001e0782744c04727150e2e1ca838b02e13716111948f2bc920be8a6882e8f7710343dd487990f20162291c5db0a4523d621c88f49b3f1034b2b422b8b9e08aa070c5d301c126de0c389b69b2700fc953471d897e1c726bbc05f25152ba60228ae89a7710f4add4d3589b6598a68bc2af24e9339625c9628964f18f4afb4b0f82562c9a4dfc6a91a751eee1da87ba9367354492449ad889a364a4d4c4292b5d261612f927892971124aab493b8c7e2c3a45ec3bf27f122ae2249356913b594c39c433d867a) (q (ReplayFast.packedGroup 6 0xa347a28047000e3e6c32e80371ee618bc3408837106a442c84e96211d0601547bf8081056a3d8c948925b1d663c740a98ee88103001c7cd80371ee639ac0a98f8d1a063aca02ac0371ee6001c7cd865d263d001e0038f570c0a020404780551c3a00dc7b98645008e4dcc7bf8f9709b605047708093041a118c05f868d1f4e01bc3358c711d6648a47d2409380aa38747cb92131e3a136c040808f000e024c7ab414180aa38747cb92131e3a136c040808f000e3d5c9d480939ec60eb41bb8bc881030204047c0551c3a001c1958f56810312c40408f450c8a023c9b88f7e811f00dc86a4055800e3d5c01b8f7300aa3d8c04784b71efe3e5c1468f450c8a2632047c0071eae18140478f1d00aa3d8c0038f5700be00dc7b9803527520adc77081e901261d743ad910b213a31c43688fa71f4a4ddc98c8e832c6e3e82047c0551ec63e5c0038f5724063dfc04780811e8a191415b86d11f4a19ac98c868d1f4218d47c6408f9f2e480c7bf8007243a3d5a02ac0071eae017c01b8f73006a050402a87a50ec61f940498f9703da3c74901808e828300dc79b8f7280ab001c7ab80371ee600d40a08eb300aa262478e405580aa07fa0a0c0551efe001c7ab85330da23e9202ac0811e8a09740038f5700be00dc7b98035104e33649198f1d06020dd40a087e70eca015404980911dc2079c09d805102ca050c09993c08287050c7594141800e0d12047d0711efd02062948007806e3dcc00382b31c3a3cdc01b8f73000e0acc70e803505623d8c1568f4501021d7489d9619010a4e847d082db24423e9a040c0811dc200dc7b980070566387401a82b11ec60ab47a2825f0fae58e47598f1d2d123e3408b8e82810300dc7b98007056638741588f63055a3d147c6814b09821dda02ac4b72c4d001e0a080071c3a00dc7b980811dc200fc6bc8f8d0982052c0478f630eee3d142408079225e54449aa8fa500aa01346a5815f1efe2734267821689033e34003814b011e3d8c70e80811dc200dc7b984c10eee3d140a08d791d66057402d8a0b139a085c10784cf1a0e3dfc0268d0f1d05052e7c6814f1c39023e0038e1d22ae3c7402e80371ee613040a080811dc200fc338808f0eba442c6388fa7241a052c74193771e8a4ec47d08f972632133c7d28d4b1efd052e01b8f7319d6546c7a24141800e38740408ee103de07a47b191571e39001e6bc93691e8a052c0038eb31d063e340a080371ee6141c062863d05be2592003c14b1d0635e49b48f4500e6212c338924301023b847c682df006e3dcc01f814d000e3dfc97084d3108e079c0e58f1d02c648347d3855d0f31052e0218f8d0902052c7bf84d30d1d052e0398f9709b658ac05f8d7926d23d140408ee10ce2084c0a584db241a3e9a240c0730902080c7cb4481808602fc26d8f96829700dc7b984b3022902060408e1d1a6a3e5a040cf8d006e3dcc6bc8083006a13040a58f1d00ba02047a293a92ce64f5c7b180791f4e07b4b428639011e1d7488584830a0a141c7d085ff1d0502067c6814b1e3a12047b1805d006e3dcc26080350ce235e44958e83009613ec759912f2a2236241858fa50722053c6a582330e863dfc16d808123e513ee01b8f73098200d4338814501221d7488593b10a2d120601b8f730c7a130401a862b2c723e9c3ae910b22764ec436b8fa105b648820a5c14b03ff2fc47bf414b9af201f4b398f4522ae3d8c0b280371ee63e3426080350106097c24d80611256052c7418eb32d0a012c240809109be1d740ff84fa8c575804b1c4517a6223e82240cf8d028a044401b8f730982020c0ae8a0a80ab00dc7b984c1029e1ea201bc03700aa1202195c2b90c09015602a832b1c3a135c7cb432b806e0cac240cf9b24623e5a195c32b1f1a18dc9e68f448657145c7ab832b1efe01542588083006e12247c686371e8a18b4315807900fa3d8c75996851e3a33948cb84808c6f0cac5ef8f7e8a2f015431b84f90a2e1d7c3fb84b12c4a3e3231bd3cd0c09145e28b8605851a3d1228bc51700aa12c401b865106c235dc74193cd1a2a3e340f394028a2f01542588f630cfe020c01b86051d06145c017805509620cac7bf806127ea3d14316807900fa3acc78e81ed0ecd181602a84b1006e18dc19586048c6f19fc0418f630a2f3d5c161934b1e8a4f5c28b46059efe3d8c302862d00fa18da302cf7f0c0a3e9432d867f01063d141628033225e3acc3318f8c8c5b0cac7bf865b04be015425880370ca218ac7b1862d1d0600bc0a4919a8c5b3dfc31686379e3a07b432d805509620cb47c68fa10cbe426a316c03700a605940158f9703fe1e8c9e6462b85524e9a302c0611f1a342c301862b0c6d0cae3b48055806e4ed47d3871b00aa3d8c01b93b51f4e18b4029867706560a347ab82af1c3a00cc8ae948509f23e84b0c82e10f2e44ec41f88370d4e181434047a38d6e45c2195c6770a520abc1958e1c8cef19dc70e832b006e4ed47d386e917b519de01b8d170a530a347ab4055a7763d1201bc0551e8a194401b917d1f2d0d168388f56806f01547a280371d660d147708e1d006214a433b8f7f2c3e38747ab805f1f363e340a780910eb64274300885e8cef38742948f57068a3e6c7708031097a3d047c64529868a3e6c33b85291f4919de33b8fa1068a3e6c02a8f45006e3acc770912f0552) (ReplayFast.packedGroup 6 0x151e00a968c8a530054b3c4517802a5a4227dc0152ca504c600a813089470054b4f431b802a0c6a241c01526c908c600a823089030054899447f802a4822231c01526d9005e00a801686b700541ad445f802a36ca216c01513510e9e00a95e0874b0054adb4363802a56121a2c0151b510cae00a8dba862f0054a024315802a2f8a189c01521010ba600a894a85bf00546a042ad802a365a152c01513450a8e00a92da851b00546d24263802a22aa130c0151bb104ce00a813284bf005469e425d802a543a11ac015291d07fe00a89148343005495a414b802a189a015c015005501561748282807b01a491a4027846e008e1fa9166803b00f43724015802a557c0ff826305b6117a00ac0551236052c00a826104ba08d44b581a0802b098412e823512d607fc30d861304be005400e80230bb20c4c22683171ea60c544ac83df004e0b0434385fb11e20a32013c5d9002a009c0a9885c851b1cc44c2423583fe39cc22f41a183fe188430986af0e82068202ac91b029601540ff8e730e82176422f88850bed015602a96bb0c2618943798fa8834309747d18f4705c2098a0ccc5d928a5052e0ff88e70296066412e87411e8e08d413141998de222b446b93ab12ed052e0a586f111ae246c20f819901aa1ebc3c4886d288a25da0ccc25d03320f6437c8945121e368444541998c26189412e89510de61bac7a18e8105be098a0a5c14b1236066446b897f11ee17840d083b307a60f644b38951066651fc4bb41a192fe097c12e82bd128a02dc44589730a8a53e42f78927156620820ccc91b0c36184c12f825d21ea0f640d0414b8296246c30d861304be189412e90f507660f4c1ec819912de1c4c0008971114e104422987c9212e1c1c46441998c3618944b3896f033225ea11ac2df05c244e20ccc7130e0e00020a5c91b02960a340cc84310d1233ec444419983320a8c4b38439046a23da151c8cb11d90a360cc825d051a249c43c96c903320e9c4458959079610b2146c435120a10cc43890a3046a247445483c7033210b41e5891e846b0664a19845e83ff06640a5c2db04c5050e214876e82833fd473a411781f2176c0939686812703e48f8408fa6263fd4b2640818b8e447ca274065884e4c3a02dc59b0bed01562148994807746acab7403784f64602003d153000b1c5c000c0071f3600dc7b98001097e3e32000c0011c3a00dc7b98035007620e43b187d71d6620dc88580051eae097c02a80071f3618bc7c684e1029e4b0c2998091012a3a0c7d2805d08fe3c747b19689012500ee01d8fa11f2e001c7cd80371ee64a347d280011c3a00d431786810cb63dfc7c6814f00b602443ae875f22161fdc9618e830a961794aef876b1ec6082c7708c711f4e01940478f4480b7016c8b2403b800e3e6c01b8f73251a3e940008e1d0c5e1a0432d8f7f1f1a141434b9164800b00dc7b980011c3a00d40038f9b0c5e3d52000cf8d00023e840028f57051a3d14023825d000e3e6c32e80371ee634140408d031d063dfc759815301920a1c1788075241e47cc28f89a88003001c7cd80051eae197401b8f730c5e1a04b0b8837106a3acc88593011efe3e3498b800110ae217a002c055000e3e6c002865b022d00160028055006e3dcc0038f9b0c5e1a049c0883509f2463c7c685051a0a3e847418f9709a23dfc6728eb32686483c1788f44800b001c7cd80371ee600ec01f80411d063b847a282ab27ae2b847d38fa1074a01546bc8bbf054a3e9400281179efe13447cb40059f1a001c7cd8037000a3dca049c1ef1dc101961b1828680ab015470e80371ee6001c7cd803500ca442c5ec8f8d0a0e3a0c98b8fa101263dfc27c91450c5e045c7d286570d0220d441c909d0ec658ec759807b019205047a2825d050e0134178810d1b76180477082a31ead050689d80371ee6001c7cd862f04da1bb40478fa6822f01540498f7f0a665a140ae8a508127001c7cd80371ee6015470e862f1f2e024c32d8061106a20e48c7876309464f0c2b4877880cb20dc3ae80371ee6015470e8035000e3e6c317928d0fae3e94759853301263dfa02ac0371ee6001c7cd862f00ca3dfc02a8837012734247c64055806e3dcc7cb80551eae01cc04992771dc2001c7cd862f221644ec6388fa7022e3d8c106846315164f6c7a2411780e6001c7cd8d7922ee3d14023864f2af64d4a049c0551eae01947bf80071f36196c01b8f7305563d14a908fa1055e3d8c38d8fa7011e20dc358408fa21644ec66d808509f20b6c35a406580aa3d5c5278f970b02023c932884f00ca3d1402396151d125254b27827e80cb3e5c02a8f5700e6023c93b8ee1109e4994527858100ca3a0c021962b1ec64dd45de408f9f2e01547ab8a4f000e3e6c01b8f731af20aac1578f451ec601947418f8d011e3e94299852d1d664ee40a380930fea151c282871b1f561cbc7d04093806e3dcc02080071f3618bc89d917704da3b841a18209046a0672047c0071f3600dc7b98657251a4d0c41a8eb310860c243604065806e3dcc08b8f8c80ab019402a8f7e8103001c7cd80371ee618bc3e94065851a3d140038f9b0cba00dc7b9808f1d6601940408092811f00dc7b980071f36340c7c64065851a3d140478fa1000e3e6c32e80371ee618bc2998fa510ae4a3400088352702427427c806501273a0c6828f8c811f))) (q (ReplayFast.packedGroup 6 0x20fe10e883e906f20dc44a93451002221a41bc847106e23fc8448239126a0c9c4248978906f20dc4239089268a08e4425880112a62124479484b8b8e1f9c1938922909311041464847908a20da407c46b08ce203a422c21d0bbe20fe234846b0b8e4cc241bc4c7268a20964b089af100317343f347f18bb6131c2f1890321ae13b411c90c302651ac6232846b08d2173437786b08fd70c4c91545f98bf222fa3f1c11f2a011d962358469043a4cc21f7c46b08d217ac1f7881f07d620422fcc765035606942fc922b11fd1dae2e3892521e10fbe235846905160fbc99847678bce209428645118d4a14423b2c76508ce11ac2ef857321fe208c46747658bf2131c4d746a782e6255a2fcc6a7098e1d942fc89028ecb17342b484c708d611a43f3859f0eca35ac2ef93308ecb131c4b084c71a9a557c44c45f98bbe17e4b4146f9898e1ad44c045f9908e20822b8c1a5245515960c08564898f20fc26385710ed617e4a3b85a08bf323a43b287a50bf225e2372c46b08ce1f8a2fcd6a50dfa17e446f85d50886086c37294cd12b6131c4d5846b08ce1bd437586f911fe178c3f146f98ae2119c40a90a3207e25b48c283b91fbd1b9639f8571098e16842fe45f9898e15c439f94770b4217e2263c83f0dca50b426346e58dca23fc3b58597116e20fc23396a50e7e45bc2c1857f12da06a478946e58eca1be2263c6f90ece174c263876b0b2e119423588950dca21ca3b3c6f90ed61d9cb0389970b9e119423585970dca22ca3b3c73f107d1be63d287670fd6237437c96068fd750bc41f47e98bae52ca3b3c4c7113e20fc47485d925ea519c0b989b508ca11ac2e585610ffe219ca54893c898f1dac2cb884510961d9c2638997109222ca263c767109620fc3b5859708ca11a43f588b7098e1fa43f787f111be504c06a85d10a191fc6232846901ba174c28647eb8b961fac40086d68fd71d9c425883f0ed6165c23284690fd61fc4263850d01aa0374a0988a28ecf212c422883f0ed6165c2b8846508d2262c458898f0b961d9c36b88db100220dca09484b908a15c44c88541134921164da87651089212626387e9108f1ff436bc46508d61b5a422c8e9107e175c97a81732112119423585cd0ac21ffc43393dd127920fe3d289868ed720e42fb87a50bb21dac46c48398e7e17f241bc7f101aa14323ccc46b08ce1e622b2c6ed0ac9209e96b8686902b435c2999596901f06cc69081a30ae5201602790a08fef4b1c37d47f588561e1c075823b01fa04c23f3c46508d6513c3f2c6ef23211f8e33b93d4898f1194233808b098d1f5e2498491001e57023e9c04900ea02ea251c5d908561e1c075823b01fa113c25147c58e0e3faa3d8c6ed133d1ea61f488bc8ae315c43d2c6b513691e8e19a83cd19f91de61de95768eef16cc2c645778b664e1a2b8c5770ae21de43b288948ae315c4a1687768f3319dc40485728ae31de42b8876511fd1de62b887770aee1194234877910ee230c2ec946721f61ed447780d511f617443c8d4a90d4a21a43f885108ef31ddc2bb84830882210443a47778aee1194235888d12f21dac46c94671252173420e86e9232251123b5c76512f115de2bb89868ecf1754232846b0dc915de2b8846508d6119c39f96a50dfa1d9ca5985fd0b82176446f85951186238c65781a50aee201c37487fb0abd1da6a36937c8ecf5a9437e873f0ae252cc2fe85d70b2a1da40d2922b11fe23ec3b3961310091da623584670ed21d9c4cb89ab0aee20243c1933e8ed311ac23387fb100a201c3c48577267e266a3b3c5d508ca11ac374855e8dcb1ba437289688ecb1754232846b28861d7e37491908d4f178c10e846b08d204bc353474ba362190c2714743878e2eba397d3ab13691a9e40486a68de720449f346f18166057a360d2cf0e6247f22b8c5710d82119c37886b51356129c7bc46f18de21bcc397873f12f11cbe232846b0dd217342af87ff10ce429447885d90df31cfc46c46f38e7e25f2378c6c10bf91b96a2087848d6b119423586e90b9a46443ea45718bc60874235846708d21b943a588090ae21bf410e846908d61f04435874b0f921ad43788413086a57b2378d6a512f11b962e085f70d8308742ca859b0d8222e445b85e30d6b173435a46c18b2a1b043fe86e50bc61a9c40787912b921bc42e086f3296625e2379c21d08d611a409746f18bc6087433b46e588ca11ac4d586d78dd217342af46c18b2a202436085a50d4e17344d546c190a61654232846b0d82178c4d586e90abe1ffc43387d512fa5a9439f84430dfa5294a2183b30f8a238a360c809043a1a9c4d586b588ca11ac23486e90d63510440a46a788d6119c0d585728acf10848de45658aca169c2b342ef86fe0bba34bc2e706a11a261e188828cef11a4235874a8cc7111495c4229a18e08a232fd44f294621ac2d588032d05196e1de83bf07722a8a32bc4131a6e47820a0c07b10dd023e04781408c9f062c23f46378092136496e419b8096551c0cd4635862e459a317c3430dd61bd47b0462d89da176c099821f2cba16fa315c42521a5189e44d89688c4b3a9c9b54621885608f218fc3fd063d186e30d862114d2061c55e462182fa060459a461b962a2a940bf8c728c27054c97142ab85563a2200ac0151b89181600a889c8c0300543d845ff802a5a222a5c0152b49) (q (ReplayFast.packedGroup 6 0x9ae4238885112222c4a26826b0d9e456c4df870f06b61aac2eb929d24ae17dc09a951907e109ae84482cd03be221c5ce826b193d221e20988869163221445888b3112122de0b8802a9167296c4598cc916822e742e880dd086a4302459c44d059a087c21584090d9e4a1436d8d8121d6454433d48b1a23a2242443cb41110e2f9c1e3806504e2244464f47f58bb21fd2013c25f10610036013800c902f009c40b4609804e1822416c02710591d36013874c8e8f009c3a3489191222212456c43508662daa453c42b0c69221656488a7110922ae95681dc9153337ca429136811f023c9894773a756330a0a8c77302a1229e65a942f108d228e9e9915d2349227e37a8f8a913b10a431a489ba29244da44cc5d519e522562188c3c911b0c9c6144847911a211c47c889194b60c9462d488d908e32d2445c4f5269d07866eb831103c122261908c5a908f211c52d8ccd0b3e1ba46a688778dea3e52423c8471592110452d8885084a167c43b8f82910f54cc642488596824eac667488387aa346a43fc3c51d5d21e66be967690ef150c14b8cc890eb150c6644869990a1b1c5a0484794b621a44238cb3064a23e462c484790d223e442348738fda32b2423c87314b621d420983250bc2211a43ac5c72b96311a439ca5b17160c945b5476da59a04fc0a6876c90d3334c4348b9d1592296c2e388732bde327c4048be690e7178443984230b8e2d048708e7c90e7178461494fd168121c68788b1a90d3296c42fc85f173921961918c2890bf316c42ec5c72b95211e3f68c52908b55b4a70483f852a0c340888c24906f171c4e188d2904b5384ae38d3a8c6b1764a08823b0096111c31a80c92131204698294c301920c4a407d305215e530c0c985b301d60c4c8b383fd02e20c52404c43d079e4252400c1812d251fee2138271066a35623f8c423261e0f2412f827d1b551fbe1e3828a8fdb511488296828f4b4acc2fd4677903e233a286c73f223511a62ea878110c247ac44043efab5a234a1bdc47f2a2d009e28680270bbe11a43d2897d06f60fba013c0270cee14323f3c41123d91cbe3c0881f10c21ebc90a85ec88d71124388857288d31cbc013850d0b92086c23584692662177c1f78a0d13810fbe1f789068e5f22fc39780268f331c44a704159816205621f7c3ef0a1919de2e4821b0cee208443247918c86145a3b3c69f25491c2e20881b30bc621ea37cc4490e161cf2372c4352b991b5e21a95768d6b129c94e45238bb6087c27696a10a4616fc08e81230aaa00aa358c0ab0d32027c01546019266093a2fcc0ed01fe00aa263c44f0c0111961da8656804f23a4013846488cf1c448ef852d0b2511964e0850d07de143426389072abe171c23284692456435c23380d50192097407f80fd11221e4443f4467a1ae48ac0e7950912de04cc2e384672c1e08dc21483df0bf222dc4ad83c50c5d17e635a87e712a5119e232846702e6014c0cb86f50bf21ba480e8581200517e645b896d12b60f14a4e44c78a1a241c2fc89b486f70dec263874086f7119c1bd45f988ce1b5c3fe88210bf20dee1bd922a8bf3131c3a085ef0a8618ac4d245a9889e1c4491645738e821ce2286c4c7138d0fbe2f0883e87d7104cb02437b9062160c2c49040804f131c23584670bf2009c47285df0a1a0dec46c85a91186110491581a50ae60fbc40483eb212e1cac37590d911a116a6013837b11b2110c10e850d098e23942ef85f908d611a41f781a5036623541e886e510221bf4430939b21e223421f7c0270a1a131c47285df0f310dee01384c711ca177c1bd880f11aa1434224843508d6119cac585eb07de069440f83b3100e55a437e85a886f7009c46180270a1a131c472844f0bbe11ac23383ef0bd60ecc40f88072ad215cc37e81a506f623542d4d39b07862342286c027098e23942e188de804f17e43f880270ece1ac437c889f0bbe16a423284690fda25d42a185e722d6208449487ef0856536c28647ed8bbe11ac23388cf07de207c4108807212e55a438b956e8df31ac426386f9135d1ac626389c70ece227c2d489a50bbe1ac4b0747678326131c41281910b521194235846708d2177c9988d6b1abe4f446b146b18a86119423480d50ecd16a626385c70ba22682288c1bd038e11fa013c5f90fe2144401385c10b4a16a42e390af0d61009e013818b032205cc232846b0fda15843fd88070326131c41b880112c120de0c9818b032205cc233967b034a211c425824e8fdb23fc3b2c84b21ad009e263846b08ce1d944d788ff132e177c3f68237004e10ac0d289350ae6440ca544765898e20dc4d0890310ba03c407288450eca260242ec4c708ca11aca61823712c210ac37789370abe45fc60d4845898e03c407280f7062624dc1268321129120de2ef846b08ce1fb4a618237085620dc4048573034a009c40088f2906f119423587fd212e157c37789552952248a3f6c0d501e2039407b87ed06265ab23f6c46508d223bc3c888fa8ecb0c4c65745118fe217e42f1821d098e11942358469106e42bca6189130b82035440887ed0eca24dc28889a0906f178c10e883f0d63131c4d786b112c11fc62fc84c70bb620dc07c90af12ae08e40c58857108a240c3f889af12c20874358484582e621144234857ad0e212e08f81190055211e23588ff294623ca41bc8370bf1) (ReplayFast.packedGroup 6 0x15cc39b83fd07fe1b244838f47112e422c36189111f3a45e4318851f1d0a03144b24907866e09f413d8517120e154c25681c90b2525ce2f285a312e65a84088912480d725844be87350eda25842f28d5d131212c490d8f8100d61f8489d89b522de268a4dac34305b609c47a38269010a18c47ba84d51f3926be2188433144d26ae900917093470f8c5048f6493430c945dc476d8eda24f62f288f88edb268c4d085c90eda104439a8427127a0c945b4960516c62d1419a83cb04e233bc1b486e102e642143c287830ffe208468685ab8b565a0a49ec9a3134217243b6893d0f9126a64888d569347268c4d2c5e5091f435c096848f02020974915448fa1ae48ac096825d089e1d042b9810f0e1a1c2428b8911091d268e4d084112a12268c410882b0f061f3c8c989a4934754244d08411134617bc2a189a5ac0a32624d1c9a10f921e0c2e495ab029a17ba4d0c0a10bca23e44cd499f8b463e0a4cdc3251621265e4dd9442932b1c441d649918b92170c595498f87721c824c6c6450d0d262e1928c5692f317944bc4987833a24cc771497b96e22e2432f8a788f233ddc7c284b5097a3da40248e128c37067476c8f830a8a186a39ac0a1130e568439a879112f625c62f085ea8e6b261c05095a112e224bc39a87c9147628c452684332a5114b629693b8931332ec7c7498792e225846ae86f51f521664a2885451f1d25f62cc897c930b4eec17c498184464fc24bfc4ed0a6a245c28b497d997635747c7495394fe2b7c24ed3ab173501ae2b4849d093e1994035895292f3168c0ce897892f727744fa954313f925e64998ed8920f241c077802a92e317944b8494fa5e214da499c6bf13da27640be8a368143028422487110bca15ca493c4e309be190c24c491d859a253a479c4352a511e462e388210e6b425c48e91ab23c1028649389790b321cd449993870b6616e42a988f301421d2e25392cf23621e44271473592f2087c215892712de166449993870aaa129c2c890b5270e154c25385912846365439a8517081246b43a549798bca422465d93329267249c4b789330bca06942e388f912f227f44fc89f70dd20ef432b4979ab1610d421d8a2892cf46ac7b0492792ce17944bc89610b4612c490d89330b8e15a43a08a011e3e249c7c0806b093e1f8489d897b0e1225f427d851720fd25f61a182db0c5209f47a3826f164e00cc7ba84d71c3d25ee2f2821f0ae6164c21785b30b72366c08894f292f3259c9154977a7be275a4bac3c72acd25ce4fe89cb2cfa27da4b8c741124d25b6844895a92cf24cc0d285e50b8e1d044b085830ae620c4217958b140125862f287411f31256e65d8f82929745749e98236867f0cfca6a474f864a2a7a151c74f0545249e8b7894b0cb7196c4934959864a2dba49ed097064a254249bd0f116e124ce2f28741126e422447c8f8f0a8624f232dc65b126525560ec81d10055254e00085831e3d25463ea8b68929745bca6449498dea179449289458e823ea249ec32518a124de84485e50e8224d64918f8e92670f1c1e18aa092570ef455a4929a25e0ec2493c65b155e0f1462f49258dd61ba463449238a8632aa48fc3bf178d2476524944f1465245637a891491e710ac0c9833711e5246e4fe87d513f124568d5907287630cd41d849118d561aa40a54907920e00aa487c2cd05e9243637485629217392c38e91951ff9241607589048cbf060432f4907a3924b62482c0fd04b9240e2da80d291f70b3447d46df8aa61b7a47fd3ad0b2523ee215922e8a7b14f42c648f7881a553a472c1c911c923ce11f887581d621d2310c42b0b661554310823b01fa067a477c3ff26124722476c6ef172523a6a3794dd2ad5239e256859091cb06fc01548e385ea0be431f941c91170edc486474f8266075412e91c9111518263a7860891bf0a6416048dd8036003c0cf413f9d2204fc76048dba77a0fc241ac82d1069236600d84ae90eb03f40154865830207ca36dc221079609c419a930f2caa48dc94982cf031e00aa135ca5b04d61b6c432887517ce235e1ed88c98e7e030a43ac8db1851219636d931510ca1b6c1358be7223a32d45ce8875168210d446486cf2cfe55341de8c9e91932d0421a8a5b059a332406e8bc322720f0c34f8d811b92321243ac5d929c610ac844823b190a23240b9899c90e30ef4488486591b2296a42fc333077251fa36dc8dd14b609ac36d885f087e2f9c1ed90951682333c37488d690bf219462d46db99a61b6c46e826b14b6217c88e94bf084621c40a68b412ab6321242fc8dd04d6296c42f88cb17cd1b6e36d8cd29093108c43a46db84d62374442884928c2108c36d8875a9a6205e16688168db7296c84488c910ea2e742f085ed103e424c6ef8c5a8cf717543b6439d873a1b6c33d48dd94b623e446c48db864e32d246ccc5b064a32d235cd1232126207c2f086b891af372c61448d58c1e4afa468c3f318512336199947e9197108c86d48c98b9a174466148c38dd61ba463f489588662252146c44f051a22fe21595228bf317e487e48bd8bc22e7245cc5e1111922ce2769285297216fa438c87121c220842f748718b8e2b6c6fb8870902f1b3c4d6950a8e9b1d3440b48b18f064242448d23929fd223620e87ec8eaf17843ab9122910f064c1094885832203f4b07426b959209ac442888d14b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2841ed84810032108c308845f0a5601e415486128a570f6c1ea93c112ca129c2588455084614ac15b86850d06186c3b68593154a1cc49c689331dba37e476a86031cd9186e7098f771e96578c91d46118c362efc30846219d3a3b549608ed08c370284211801909020f6c1ea80af0c22129c2589183242e1cc40008a6923ce186c4998df91daa39b4332802f0d7d184605083db08bd0bbe33382ee815f0284240801908a200441398621015e0abc021804919763d2c73c8f691e763aac18286108c4302841ed8481240200445df80a107b61204900827300220b6c65d895b1c263c5479d8abd223212ac2bf82c11e961a1c00086670c520bba240d50901421104211848108b117761398db1109a0af2240c9c7014211042ee80a10846271c2209167039e4c243108481003215a40168273164e0bd40278441044236c4487840905821a14a0d952a8d7f06744998df923363b52310c0a10882459c0e788ef04e6283420182d107aa006416d8db10c4202bc02182bb2cbe012465d88152c1e1e4479d8ed71ed21afc674462184e600b405084410032108c2b482c125ae238c027890f0d0a13ec310490f997620547098f4b1ed23ddc25b968e9017395479781e91e051c2672e81491d2d191e47294348c47191c1b84613a2ea479417a452b89c24f34160449f8cd21292230c4430c090cc62f0912322da30e218dc4231bd9006600c833101410a6616690e7153a0a644ec82608033006418d80a120fa118218dc0a100322124230429d8c460a7418d417780b205dc247c69f123111860508019087e0b34211953123b24a1436788170e121c34a8592bb205e0aa468c890f0d3e244402c84092a564fec00991cd047616d4967845f8bca168c4ad43558dd22dda151c35105e903465309443151902e631f95148113100c0b891c880330a8c5ec80190142022405c806f0846283405691ad23ca4b5417a920b28c502e65ec808900de0a8c05084230bca184c05c94390022011417c82f50882202c20182d108b20dc432384fb06aa14aa044c0a105462f6406880190962129c088957f019202242538a0d0b32004427191b111ca1182044d57f0ad202242478bb921120404578845f0b9255cc5a74089aafe0b6c6b48f771c263d2c030849f23821f841ba913b15220efc0448f5b08aa0f8434b834317bd0346a65950901a12f7e1338f3a97b3006425382a3120e166434e8bbf00e24b8c8b94bbf894e2af2230c4d50c8611848db480b88822834a8483e108b10346427912f00f2034200cc0a1054600645ec82a310160a8c0508e130b8e2efc50695f097b72bc499f8be08033028421182a30d3a03048b98043017a006403880750df649348f7940d2a752f6694f8a0d01812f2638c8000977f2d3c3ab8bb8977b02845d8c42327492cd605d807515792c9e139926e8547028421182a327492c6eb2a90c4909b010c0078273109a0be4a9389b4962b43c45824abd8a76485c4b64aa1894e49324c6c4df09c6013c3428498920f14ec29b873124b11cce49d92888dbf0b0c4c682bc891b43c463c42a3954202841ed85e5091a168c22a842305460b9605180af056a17748f291ad05e90a8e05083db0bca12342d184a715420a8c22a83d5079e108cabf82e527824e348f286b500f21cc42c985b30b76241c17582e707e2583439982c085cb55fc1ed85e50b46129c22a84230442459c0e785dd0b0609cc02784e10d061a1436f82f7081254ac30e82e48dbf0f5420182d10c43052c37a86de85470f541ed862108aa0f3c2538aa522ce0a8c48280af2afd2a969e089650b264bd439891d4954302841ed85e5091a168c1ea842322e61a7405784d115425a8429b84f52a752a863108a698a76493411d91e712db1cc42c9461ba4025ad453445dda2ce073c099448d81420f6c1ea896d0c3611541e7848d0bba4f0425391b70e6216422eec0a107aa0f3c211869d014602bc2ee85bb0aaa472448345dd8d3a02bc8b985e52d42177408391cb251d1236211931b22ce073c24680af056a23bc12e80c905e9123698d84232afe032422f91b104e6040424642a3a2ce073c151496d81420f3c22a83d507b61884552896d21120ecc8fe86fd0e622a842a18eaf18f92a867c48aa11e952a9642691192a912a8625884a726823dda534d54703b5294632389b4944f12ac69c476d8b761db2505c04923a127de20c8b1e93b3552c0a549cd91022b7a0f1c1e31c29271e98d80a0891b013c24689b49387182c99349c18b76241a34ac43f059a108c87b89610d2a1ab23cec2230f3926d6a0f82f8934b09c46d590c4934745cc4cbd6b5259525f6a42913492e7160492648e7a3ca01dc4734965a78e00440cf496185f6192c17a4907aaa210223b6c5532aa243bc0a5451f8a863142247c54317c10d3e199817d069d028649e80a1091e2932050cd5d091e02847cc89070eda147c5988cb10b324eac55d476d8bde207c849876d22462c1c4cb8c44926b312c8918b8c920f26946ae848f1269225e5988cb112d22aea3b6cad3132e2e2239ad683220e25a228fc5451949123e6ae911b00d503164c0826080d717946ae806b01421db4ad0916f091e26bc0628111224a27f43bc89f6818b01ac4b080c50afe1bea062cd5d1d6a25843b680a12b4201ac2f28d7b22de1cd424789730b3213b427c842705b6) (ReplayFast.packedGroup 6 0x129c1f9841d0592218443589ef100610944b88a0108824c6c6c391672a1235c48ea812b27ee3e4c21b8f510b061efc1be80008a1f11f403594a910d6200ca1685c5088625c453f8b9b0cbe2df48478b4e88fb07642a1847d0032288a23ec5c500d611f454f942d16de234c36d8821212e5364a0c8c3688fb0764035942d0a7e143c3408c1f152e2d7c21d847c8d0350b42e280f72c1e056c088811d02460cacab98a7f0ccb2e6c32f8b7c8a1f254c2f0843b0a1e11f4537841f0cbb1fb4563447d8bc217142f5847d2bde20848b79647161d143e29f8665166d0e0606f85c50a1d07664dd838103b200645fc438180d60764528832314a2006454685c50bde207c41088230f72425c3bf8753154a11048b39509034a24e454b8c27025651143748437077e0fa439387252b661b8c1c086a30d42197441a8680954b17143ab8b5e951b17bc4108783267e2c0a528c0192c2229444ddc9bb2951294600c85ef1042425c3a486e9144127dea548a2292db479c11b491181be566a313d4a916bd0766035942d00d6189c0ec85ef0886425441090970b8a52a45cd8b5f29b21ba407b8b7d0e4e583c34f8d428c4f0764035942d0bde208484b862714f6510c52f462795be189c5cd4537986e1b1c58841d993ee0764122c5c504821b6c54f41d993ee17142f085ed1042425c488806b094e25b40d281d903a20914088853709ea00ac054815c92db45bc38891df29c225b454685b30aaa109411e92f511ba11fa4fbc5c50876244423e8f8e8e17107c4fb43098e160c241838eb8934b09c411a91c514a2269254ed4a9152d2a362e28a9f162a41e461b499f961e27ac60749118bca267a3a1cb5f13d62b7a385cfc7060a3b0a36dcb6f2bde31021f5c54313b501ae3a183eb00d6259436d85c7078e104c229828b0f92178484b9445172501ae3a1955f00d60fac48846db87d62b120f5c1eb2615192e21386da8c4b10e4385437b80260dea310c2010c4901563258054869300fc1a443eb89f20faa27bc4f7027618821a7c417069d119e2dc8466910f0f5c4434a77884e5262534c63104d9159e21e856687370e6c698405b8bb2016a530c01904d5287e26692c48fa713343e94a15859a20ca4ecc4451ba918e631c8d9282ef04ec0bb49d185724dca151d2bb059a10fcaf284230545271e1e194de92131044484487b886a21ea4d7c3bf0da926260f38aec8463109c1184987886610c461c4965886610d45b349118c42287a487c5e111610fae3a183eb1222243c4ad85e512ca11ac1e3895b0b8a2c3caf78979aaee2e6a4b2c3c70b8a573428490c892b710cc21a8b6e92230fac2a1955f00323a1a487c3eb0e8614fc2e2890f153e29fc560843312222ad448ac3bd2aee2b1a488c47d22dd243e1f585432abe276a458c5c71161240e1e3843500af171c02b48ef886a1fba458c4130fdd21662e4841105151db6b2387c88e871db43a185e508d62aec2e3884d971a57bc09548178fda329a3b6c3eb2abe00644918e868e9b4eac653474395762cc439cd3ab19611996469841f2c8a208223ed58b1b3606940888bbe88f711f423d874c87d7171c40b866507d617842f6882b0f9e1d0a1f5c8170cca17842f6882b0f9e17943a0916f0e720fac09546658cca2dbc40b86650eda10cc2f2846b14ee0ef4abb8a7a8edb10cc3b6482986422d7a40bc5e508d620a440b4849a952301a414c5c70bc217b440f9093157645b464748178cca2e322d6c427156616b417246658bca11ac424955f003220a433289af102d2126aaf801919fe20a22d6c27107c5143e8b594a90d4a16b42874829aabe19945264817942a2744207873a902b0c8454b4791884e0b923b6c4130e770f1c42c4739956a592c53746bf82fe31a212ec25d22cd16be37783b7066606042d741978852065c11b4665803213dc00c862089ef312c1918c1887ff42641ff89032d0d0b5e27b82d68c4333fc1938bf8856b10645fd40a1856a194a02bc413051500660508057003241f4050805710920062247c059091e579230dd08d0792184e1ea88168033015c1668019224e54c42e38460854f4464153858c85cb425c1724611a9b227d2303c66f0b15164e02385928c072e8c8344593808a59549b0452b8dea46ac7ca44818bc21fb2230c9db148a57bc500405780ae006450942e5a8be22c2057d0f11475015e02b80a1286202ba0e7c05d03d23442057c0a100ae02bc00c8dad130d02be0e780a100ae2c749e3821f1b5a108ca96801908861ce439d86c50f5642d427d840904ea46b41608685015d0a9e88c82a6839f028402b80c300ae073c0508dad094e12c400c82db08861cec36284610c5209d437a91ab1f663b248248607258239a41578fce839f015c0508019018650c41ea852b00ae2622057c5e50b46245202bc0a1084606e42c986030142108c5d8845505ca02bc05086030b264224258801908aa0f6c1ea805700224f1c9e086b5094e471c9fb87310901015e05083d507b642248b381cf02660404139848b033a015a301c0af2d42164e5de80af014200641ed83d50a5742244bc40af8142108c0dc80ae890324cc0008ed51d9620a476840af977a120405084230a560ad4057806f0c2502be29582af015e02841ea83db0902164c5df80a30142006489484a709622a8497a89330c41164e8bd8b348a57)) (q (ReplayFast.packedGroup 6 0x9142308443084e284c1ea82710bba473c49d86ad0e660a7630a8d44848b50b4a4a829d0b8a177c2f58821212e09145c281ad10461dfc2958b4f077e09c421381f302e60da485d89cc8a570f545a7429da85a01ac115c29d1739059e05785c500d6059c11586950bbe17ac411877f0a5628f451981ad10ca2922295c52b292a199234ac22b14b613fc295c0f7085648ac753896c89ff32342e295ef171508ae2e28bbd0bbe17ac410878317bd059e057852b0456059c87c84618b8a1182115c22b17c650cc2e285df0bd620843c1881f212613fcb5795ef19ee0f9c088869501aa08bc587422b80d608aa295c0af00d61b1c5ec86e30bca167c29546e38b8a177c2f588230efe108c2219095163a03dc1d9823702e654bc37146c780d602bc5ec8be300d62f64122942d09ff17142ef85eb10421e0c5d842458b8a2acc122429d8bc21cba057c5e5015e0a741888d7b151a1d0214ec0af0b8a01ac14e86c7196a177c2f58821149a17145bb80f70e8615442ef806b0bca167c3a08de11d2e04bc27f90548d8f0a7403586c71969086610c8a488e872e245598c448d8f17142ef85eb10421e0c44b4611a12e1e0c6cc443f84e2109c69382cf08920cd411090ef04fa09ec12f83171a8a24a4127438f960e2acc569436d8892109c19a821f08120b3c87783c925261fc41b694e100fa452a14ed419015f171403580af071e0a7421f85df0bd6207c41090930ffa18445978a328c231d0c088812519ee25ea21fc06b18d6197c656429d957a0a7452d81110bbe17ac40f88212126425c67b90f90c210e3e057806b071e08ac2e285df0bd620843c182db0d8e2bdc589438f815e108ca4a848f123a4aec1c792848457525452d40af80d602bc115893708920ecc84a422b815e10fc58a85c50bbe17ac4108783078a207c3fe822a977f0c5c9154b158766112486e443f80d62efc21f40af80d62c540578936965f2cbc5244bf18b8a2e345598c4a926f1794492859f10ed19962e285df0bd6208484b893715661dac61740af80d62f6433285c50bbe17ac4109097015d19962e285df0bd6208c3bf80f72c1e05cca9781f3034a48ac3324bd98bca167c37a88c31f292c560358b15177e2f645f1c76b14752f7e63786c78d8e2cc25eccb150b8a177c2f5881f104250b43fe878317b208ae5898c690433086c2a8822b02fe08625ecc5c50bbe17ac41087fd0f061b1c5958b2f8dda2cba5dfca5b285a2ef6596953318d52c5621f85c50bbe17ac4108783162a2ec656f8cf316f92c562e296af07ce2acc2e285df0bd6208484b8783162a33cc9be8c32887f2ec445e843e97632084434c78310d109ce169827296ef03dc2159305046e1f8c0c791c91a4d0a6e07b83cb04e24314b2a82cf0656026c14d948a96cf10cc3f74b0197ea0fcc58647e786422c022b0cc3d0fce2c3210cc2190ac12cd651d944b14b12c7622080f72c1e42549848afd83fa459a57bcc6f1832109c87041e1a8020782397cc9f22da424c3978b4091a323445a046cd824a1b3412645ed824617b2576d4a929b23002559c43b2d5d2a962188435170120ce169883294a3171caf78c8883d710442e485e1086a17ac14581eb2b1501ae0ec8ac500d644740ec8b9703b201ac2e395ef2a6232624fdcb3d14aa53f461149f793f645b451f496ba7fa17ba23ec47d15f921961db8864905f09dc16241d980d644740ec43eb816a057a0ecc3eb03b229fa2f6c09d02b90fae0ec882f0b8a0fac2f085ed1042425c00c8a9c905f07644b585e1154a20ba4b5c06b0a7e25ac560482f8b8a17b44109097153914f61ea948287031a945af41d9905e14f40ec80190a860e045af482f8a7a0764500453d8a7a076400c806b0b8a17842a185ed2a62267a29ec1d90bc200642e283838bd6208484b89f684e711148de41d980d620bc0ec8a510bdd076641587cf103e1ee413981d90a7a01ac09492850dfa04ac18e83bb29560a241f4838284e709cc4178b8c93771e740cf482f8b8a17842f5853d03b2178440f909322da04aa3a1c445043e10ac16680f7105d14f61398aa503b214f43a187830f922b7c5c6964b170914f62e285e10a7a17aa4b5c6cf156514f62f0899e887f17142f542d5808602fa139c9bb03b201ac21f90950bca09cc1ea8129250a1b3c18e870d156649949ec85a30a7909ce03589bb03b210fc0b386b3212a0f8437a8129250a1b3c18e82d509f62acc15482b1055e194c9e9815483b354c40354167884a087c16680f7054624744b581d92c1e059c139819e957b506440482cd03b12ace0949182854703dc151499f903e2084849878322da267a552d49500d51cbe20f85c50e5d2a361e4908c937701aca4a89bb0bde234c528c53f02521b3c8c18b909377207c41090930f06425ca5494d913762b3457a85e122da506457b49bb8f5e2204a0b966b0bc245b4a0c899e927303541514835a85243c2393c6eb29e11b8e5c28b7d11162e6a22bc45708111b6e29f85e68d03150c518450f814e0b020ecc42501ee25acaac960e80d7076462881d900d6006452a8323184511f66798bfc80d7076462885c708fa0764035942d172d11f623e81d9158911f603581d90bc217acaf7959d104232640d290970e225384a6c8c7c86fb30c46798b0883b301ac2e281d90a8611f416d850f1976584451886b313ee) (q (ReplayFast.packedGroup 6 0x1dfc40f88070f72177c0f981f7006226bc38385790e460e1c373872e82f702bc0cb85c702f601ac2468cc90dc6579c41090970f06177c6448b21192e0f1c42c898723d6078460446e38bbe0df42098aa50fdd05eea1685c700d602bc0cb86132bce208c3a9877f1042425c3c1881f100e1ee42ef813b0c221b8caf78ad7083e3adc3958707077e05ec37383870af21c8c0fb872f8cd201b425e883a8dc7171caf38821212e1e0c5c08b2111022acc3d7869f1872035487b82e31811184e64a95ef0c251b1eaf78b4c8d2b1c1c757429d889e0884212960f08120b64992829c8c2306b40d58b8086fb29445c341978d8e0df4308848d0b8e01ac34a819704d6579c4109097015e179447c9593064a1f5452946c78d2a02bc6554197a4561f8c86b81cd08fe065c425451f8a3e28aa34ac61106fa087c86b8425091a0cd41e48567019e2efca2e8196891b01ac2f2859f015e171c37a8f951186579c41090970dd21232308c0af172e178430880af00d61a542e396af07ce10d440b4695920632a2308c37d0c2219ce22483c92129184603580af0c22171c2b096af07ce19ca27fc3cf09fd19ce2ef87ed0ed631e2308cb95106e31ea2b0c76b16e911f623e8b1703022ce223ec17d02fe31e21bec0af167a171c03580af0ac2579c339837d1042425c3c1888107de47ac61143ef866a10fc213861086fb171c03580af07de1584af388210f0633cc84b8c67192e104c33985df0fde10cc8f5837d21f211f2339c5c700d602bc1f78561083e179447c95e7103e424c2ef8673170e25943f74673ab922acc62145618ee62cea1f7c5c7015e01ac1f795e71042158419a83c9167a10844e445618b8e01ac05783ef2bce20843c185c70ac233cc63e43ef84d62cec30985e1139e31ec21083c9066a0fba332c4390e0e2282309d42d1729098e13187808bbb28fc06d8c088ac31dac58b427d80965762131c807217908660be93ea815f02bc22885612abe179410c8741223614da10cc0af08a215842f285c500d60864aaf826b0bbe17ac41587cf103e1ee487c874104c609f4340859f20a909f613e8b248ac302bc2b085c50bbe17ac40f90932b92208484b84510bca1d0488d852b12a11586057845100d617942b0874122362224614456184d60f1ca4a88ad116255dc2f08b988a6f13dc743427d88660c94b218a130c9628ea0d0c42b01ee0682115c3211851086611580af0826171403582190a6e15842ef85eb1042425c5b3911d04f9158622885e50fce23e4586453788a2179429b85df118e20843c189eb0ac223e45fc4561882617145b3453788a21794209853711f22c0229bc3c70866114c3b6873a8433104c2e285370ac2177c2f5881f1042424c84b95c90431158656d85e111dd14de29b84510bca07ac2b088c710421e0c4f588f916a115860f583f316b914de20985c5086614dc3f385df0fdd14de21981eb06422d742ef88b084fb52a4579426388621ea4b0241e1889e08840f0422b815e171411585df0bd6207c410882b21261f3cae48263084e22ec22885e50e82446c2958b6f1622310421f83350c21098e2e285df0bd6208440f90932b921e0c5d890f90a5614da115c06b015e08ac1358127049e113ca4a85dd084e11442f2857304c609f42b08bb503a607341cc89a484fb10cc30942638f921f344018b412c8e17ba115c26b292a17742f288ad04560cd421384510e82098c13e86130f9218445a046138826348a2eec8690f92316c2199643190914ae21988b0815f02bc2a1806b0bca14aa2d6c083058514ae2cf8f8288c3108c21f83c9265d0e3e211843f079245521b4d4870f81059ea258b9a815f02bc0358167071e059c057806b06d217142ef85eb1042425ca548c1882cf02bc0b3806b0bca1acc2cf8f93285a5842137c30f0539059e0b380af04de17142ef85eb1042425c313806b0bca06ac23044ff888620fca4144618b3e3c5ca0c81de84df09bc0b343838bca3582137c44300d6423c5f34167815e01ac0b3826f07060e3e1c785c50bbe17ac41090972abe57121c7d55f14b50e0e1c180af02ce09bc2f288f917e10e0e057816704de01ac1b4cb8b05423052151c12904890a862f093e484df01ac2f2826f0d66167c7c9955f2c2109be035826f14b617142ef838284df10942e2826f0bbe17ac41090970542470c3678129250a0c641cb899f0c4d0a862e285df0bd6208484b862715661dac61b426f80d622f42e285eb1042425c5764245852a0c720b3c0af0b8a01ac46885df0bd6208484b878302ce33ccb358880843352a45664167a12e536458f40af8b8a01ac0578167048a0864137826b147a177c2f5881f100e06b438390bd149109be213806b01ee09bc0d0d22b21ae3a9c0d0823684df17144264219815e059c12285c500d609bc13589e90bbe231c40f88210f061ff410c41e1859a04940f0824e84df09bc03585c50bca1d04418810f0c2a3594339814b0d5a049c369824f034a32d42ef85eb1042208c3bf82a104e21f74a2483b321650a862d68ae684df01aca4a85c509fe177c1c785eb0b5a2082122c443048a00e48478a12807b184c84640398886109c1a182db00d617941518b1d01ee42540ef908f046e167c1b083651cf63cf47ca8f17136a00e431d860b1aca09bc15080010f263d3484e803c848b091423090f900d6) (ReplayFast.packedGroup 6 0x1d4c37086d5150d0ab61568421071e113c14b8106855b2984227908f261248ac00c82db0bca041c27c82ad07de10fc23081cd0b3e2ba48dc8e151e7a49047b543ef8b8e48ac2f294570b3e3854af3882110461e0c3a981490f5e22821c7d5a114c2579c41087fd110211841c781730dc242fc1f789ec91032984ad095e71042425c3c1881f100e177c45e8eb70f5e4294440817301aa1b8434f82fd112d22f64f389ed117715442ba48b78bbe171c2f588210ffa272485f8a6a8aeb06b4383857491432cfc58786e9135d09be1c188a113b609bc4f793ab14b122861c1826f116e0e0c450826fa1ae04b422793090842192c1958837079209ba45bca6f158e1ba46e58a9691430c8c58193ab184d225e4ef9603141d22264f7873514b10e0e29b80190bca0e0a424c849191120de22090948c97434c03543ff8a8614021bdd55f0c950c561de88368383049c42096ad07ea06ec0e0847f06f60ffc18a4869aac22b92432cc852c06320a426c7ed161509be227930924563a9c8c090d7085255d41378dbc8b53029c0af43b186422c0a0ebc44f115e477c2d4871103ae0ec41e5912e829726a40a5424fa15e530c07880e5049d205e3f68c328c97192c40b8a610bbe104c41dc7ed18ad20de38389b88c97192c19284130642285c53085df10631fb451b481788a214da40ac5431589192e40a8451064a10cc67f8a61101e177c458805714120ef432589d4902b0c9420995a1086633fc53084270bbe1fb4af3882100ae0ecc17289ec87071d041c1480d85ca2082137c221071a09bc20447f5869a09943f8c9a705891ef685487bd0da91fbe0528207116d1f9e0de95368fc752340abc72f02ad148e2ed85228f9b01e429d41e58026003c0f247c1abae39223dbc07f03b91ea6054809d00551e9e6408ff88ef705948dc42df82520b7c18c47738cde14ea3b6c213041e02cc2ce4345838e06f411a424f862616cc8b3824f07fa047c425834502e107ce10780b12815065e4c0846282f705f40f9817b032d1d6605890a682f705ec3bd43e987d21d62225c9b70f6e112a3a1c12928751cee0d289628e670f1c43e452381f213b429187a6870b36dc1f4838483474e8c0d18d748673100c19c8de28dcf0f343734125859a0492397c12300551c8e4c6815e8de704a4ab046cd82520562225c41729d50b467f6946d136d093616891b4824b0934b24844b024a06ec0e086cd046a0562373c33525cd06360c6819500551b8e1e98db88d8f09c41ec8b1a859f0b3ca464625877a189212dc5510f61096612c825b0f7d188e4db946d286d184e25391d511e1184620c841f14c517762a8890c8b5b1544379427b84f600aa2bcc23526b2057a22fc8f10b2a16cc2da86c10bf90da610e85e30aa20da21bec81515750cc621a821d0666271a186c12329e90bae0a08538847b554c5d7418f885234740c7847f04790b6619a8370853b049c0ad42198b2a46c20f0ca67156e061c551417795962b140bb93150d661cfc9e28a96834326d4201862282ef2b2c0bb8ac4801b058c0064177957605dc0d0821903c20b64a198a7e83c3519ca4a8a9f14fe29bc21981e1151e2ab20f0c433066a0fbc3e481e0843305dc10c86b3053a0b6640a8a9e853b10d42e88413152e2a744a086a507e621b45568a6f0f9e0cd42ec84291a3a114c5488fa328220ecc18685ff128d086621a85d10826519c5378941155a0cd40f087c9212e511456341e1884e104c22983b3152233bc1388d2c83432aec0d08ab482ef05dc56241af843e10ac48e417793b60c9c54b81a1156a11240bb8a7f0e9e08843fa831114de2ab4a73919282ef0c9c54b85d112822ab419a8177216e1d3a0d0c4311229065e10c8cf282f7169c8564107815e065c2f2806b0072211c0bd81070256171caf3882310561f3c45d8753135e1ba46534107815e00e40bd85e500d6211c24681970b8e579c40f88211056424c3c190970f9e068486b922b1aa23a9c00b8107035e177c45d8a47165253f444090a5179e304434f86e105f906be2e38c891642325cab787af0d3e1b845e582fd0bb905ee2468421088617940358039032e02bc0bd81e121ae48ac22f93090b3e3544753801709623d4c8c0960f13660b9c17583711e7a3e4c8e881af1ed507862f2806b0072211c0578197091a07840d685c72bce208c3a9877f103e1ee414e8707077e1c8c575838703ee19fc1ea82890b590a76057848d0072179403588470b8e579c4109097214a1b84440869f0f063adc0b987af01aa177c14e82fd13f50a762e395e710421e0c5ed8a5483c3171caf38821212e1e0c2ef8b21147e53f43d78eb71102429460480d502e61a7c37082fd179505ee2f2806b0072211c0cb80af03c2089c58785c70bbe57bc0bd41e1815e065c2f2806b0072211c30881df0bbe12342e395e7103e2084849878313ee078436383d5267907865908b8129fa1ebc1988939181106861be8611210622ec5c0417b8c222e045c98707077e42f440694a4807312340cb80af00d605ec01c81e1053a113c0d0922b21ae50cc9848d511d4e3d4c137c26f05b10a762e386e283c33254654967d198500e60bd8227091a065c057806b0bca00e42e3859f0c262c3c0d68f1703be354475390d72866131c425816b053905ee09d80af00d633240bd83bf035a171caf388230ea6)))) (q (q (ReplayFast.packedGroup 6 0xa6eac595cb0366276c095829b152110fe844810687ff028c01c80d107fe0df4057c5c71565028e01c80d100ae028c21f920b015e2e742b885c714c203ec21d94f71b3510fe02b80a3087e482c057c4f9015e2b2221fc0d10072015c0518b9d091a332421d85e10a2e09ac2e38c29168210fc2f5448d81a2015c051848d1739145e3da826a891b15c424685e115921cd4667448d84d61ed45a041d9a9f627aa051c057014613e490581d886a70d4c4f6443f90421e0c40f90930836574411680d509190e9619b819329860394078847f11ca026410740a380ae482c0514353911a2782051c5630146015c01c843b00d61ed42e385e10bd6562c41081a5212e1e641a98ac7288629ba1a9c5e12bde2c3c39a8c9c8147015c01c806b0886006421d84210b8e0e9410f85db21fa10fc051823b11d211641a993251742366a1d2c5c70bc2572c44489da814701ac2768443004a179410f85db0d6e16fc2168553095a028cac58d9b034a0444a86873129d9028e25686b501461b2436285170d0a0e922b1c0572416158a361c5ff0429158e02b80d10ac601ac3da89528ac7254c00c8b5f003201ac21f85db043e13b42df854f0b8e107453f8a0117362e14a2286e9077e219c4358dd10ffe1d4c40187050abe158c392955d007e43ca340c7ed173515c60838ac280c7107c2f08d9b00c6562a2b3ca1b111a2922172c42708262084415894305c90dee42c83b306f5024e2ed809301f225f21c7c0c9005508ae2e485c315b107aeabd86c280af0e3c01c80d1045615c42f0843b00ae1a045a089bd0b9207ac20885668d031784596841f10e5015e01c857101a20e3c11580570d011c262f084130fda2cfa02bc43b0bc2015c2e491250bd6044436ec8210f063fecad5405780ae22c41de8a6f0f462c3a340c5e11662107c3f68cb08bd317242e18b3e8ae303445ce80d1007217943a08b8d086645bc5c283bd12f108ae11585710286244c230c107159108ae2f48461045632d2230c5e10d02118419b81932986171c07880e508fe239404c85eb041e20ac1d987cf175d1a062f08461066e064ca6185c701e2039423f88e5013217ac107882107b2425cab145e987fe244c5c6843314fe5a9c5cd4571922611860a1806a87ff20a45c6438f88c209aa01cc0d1052e2d842f08039160a107c40b4039852e171c0688b61071e15c41ff803908464ce4616843901ee344c0aa81111b3515c614b80d116c217843408c2e87ff0a5c2b88bea871f0a5c51285e917d629841ff8b050b92579c4109097071d0ffe14b908918660ffc61846818826205a2f4c2970ae303445b085e1083a205a28fc5450bd112360b9848c87df1a0428f437b884e203446741f3866a10a40c994c30a2207ca14bc0392416034401c83ef052e104c2f084350cee424c84182490fda171c10e803903ce17ac02b882107660ef43c19097003e0034ab786e1109a10a40c9948918750a5e068803907de17842e385eb1042425c1bd8193052e31144898d9d14c228a41ff8c4287df2d942098b6912a21fb443685df0f9e2dacb0283ee8acf19dc3f6909321060924031c00d0f062084467400d80c60034116448d87ae10841238249034a044410781f30132029420192d92301118600c853687df1e8c5b14039986e034401c8a9f08c2041c1f787b50bc2171c2f588212bde108424643ef8f6a0fba230c461020e2a7a230c46108422dbc54f85c711a657bc410848d98820cd41e489c9162111862308a611b3a177c2e381730bd6207c41090930ffa425c2468d210ace15c42ee8a9a8ae3171cb5783e70e561b841b645678bba30ea246c5dd16d1118654f8b6f0bc217942e395ef0bd6310440f9093087e211c44783e7107510fe10f856723be4c9487e4383acde22d201cc0d100720e0a1f7cacf27562da21bdcb072886311201cc37b00722a7a1bdc5e50e820fbc1bd8a731536178420987ec86f70dec5b48413078e59f43f6957716c645bc2ef88ac87df2a645b288d31042425c1f780fb188a4eac3748b070e92176c3b343ef852e2dbc54f837b886a243a14bcb650bc231145f687ec81a30dec0688297186e4e7462543a7884654b214bc0d1052e30da1c7d44318650a5e14b80d1153e041c21090d316224eac62b429781a20dec62540d1aabe0342137cc05295231f2068c26f052e03441bd8c6f11962f12137c0d104de28ea1a0c6dd06810c3e9df82bc81b7037406d8bfc852f0344556830f01a20e3c00c8296871f0e9c1c789d2874f0064135838f21122a9c40a850115510e3e844848c861f0344556830f01a20dc658f8363a756320a187c0d106f609bc4e98a330c561232137c0d104dd0ab63748b18852f219458f426f86463012068c44f10820342087d0d7089e354c18790871a890346068844f21b20a5c1bd80d112de09ac407810f13d2428c137410f92de1794213844f04421d042b9810f0d9221e420182ad2a0e0f341b1956c855b113c11084270ae6043c36488790806359488790d706c655b41b8918528e61a5c384426f947a2924383857104dd0a5e068844f21b214da068d55f01a109be680944281a30e0c13782ad13b6298415682970bbe113c84785c70bd6208484b80d0852f435c096844f211e4c24915801908420a5c982832b04d6171c41b88151ea60c5cb0785df0766179c1738823074e) (q (ReplayFast.packedGroup 6 0x19942f084350492424c33b4681aa522bd2332c5ab03822b340948321159d16ae3328c190d0219942d586950bc253f40318a3308c2292234ac66503822e32340cb310ccb199434081c1064e19ec5af46818b5619cc29b831d250a284c14486fd052a1eec522467380c628ea332c665064e2c0a332c5ab13dd186e4fa846113f917a619080388b5716ac4c881c100c617a42f085eb10421e0c30d8665298e32c2332c06318dd186e2d58b308bd32b4c5b88461171116ae30d8665086a17842d583c310b116ae2f485aa8ccb186c0e0866508c22e6a332c1c115bd186e31985e10c36018c43446338382018c5be461b8b92186a2d5c4350bc21034ac5828b034a0ed42d5461b8dba17aa2d5c1f315e21b8c587459d85820f72225c2e11fcd070622590a312de447406881c104d60d4c095456782e6528a0e0c1c10897018caaf844b223a03442ce85670b5628345958c1329ce53fa2d5d55f223a13c4068459da23a112caaf859d14420c84516459d864e0c945f94567946e292450684f18ed609aa225c44b223a0344230d4c70f0620842d587b088971184aaf8a0d08964474ad389e88897557c2308a0d223a569c2254461a23a0344aaf826b107a5aca1b5c6ed06d5112e4f0832113c50ec6a84826a86d70ee436a435387721a521a4c3330772112a0f9c3b1162106ce0f295cf22620432056c195015a085a0acc8552ba9018e1a181f30146177c0688297047e05640d983530c660d24219832113e2018cab8435395b2223456641b38b8e0d4c278834303e60a5c21d81590146177c11f85eb2b1620840d9909708c2064c4ab806310920c841b5446188c20c84598446195fe1f5457c43538b8e0d0c11f81f3052e028c2788461079a0cd40ac85df2b960d4c2b38cf50dc224fa278c4f1068608fc2e381f3052e10ec0ac80a30bbe15a42f28d9b0bd6562c0888821034a06cc3fe866502e6064c2ce8421281e538445a81b9109e4c1a2cec5dd164513c62e38343047e0f5c0f982970876056405185df0ad217946cd95cb2b1604441a981a5032642bc44384f10b3a1344926446188c2170c0a58a41064a322a230c43b2b16572c30d81b3064228f20acc34303e6028c2ef80d1052e05644638821212e118419083490c67482c11f4461a8862d6a0acc15908360d0c0f985c90146231c4108783212e47ac3964159868607cc14b8633014608fc230843b0b9205646cd4461844e0d0c0f980a30ad211844108783052e10ec2e4958b034a18cc11f85e5005219961eb876c82b3089c23088210f0604442e48c192b5603540ac8bac8c670d0c0f980a30bbe03443198665083653f43f689fc8ccb0d0c0f980d116bd18ce2e4834303e6028c2ef8297047e10ec3198335079a199433988c72b1620840d287832b7e0c840b9856708422112339c8911b9919962e4822708c2572c41094e5144118ce21d85c90c66231cac588210366425ca218a408c671724ae5461b8876572cac581b31431169e430886b21261d542d3400d8f0600322d3c247001b424c10e824904b2003208dc3d9066a0a5434c8bd521da00ac08d88328aeb06cc1de887a8ae3189c5cb456f87b210a419a869904e62f548d1802a89e3567c107436b8faa302a0f9c36b047d018e1e681f2803f17842f58821043a107c3f6801f00c5118646396b315fd0db62b385e113f10daea5f893c86932e244468b5686732e24a218ad286032444ac48b5885f70cd45ea818d04e7089413942d38c7244441a4428f80023c542b78f76847f0d0c057911b1aba08fc1a1861b015d00f611f8343015e041c14780190bca00f4188859f1ad90a3e2268dd7084e03ec14795e5123900f61a180af0bca00f447c428f884e0b3407d80d306d60bec4b0828f005500f611f8343007a02ba11fc23f020e171c16995e71042425c1b642d380d61182069c2d3023613c407480d282431ea40ae815f0242118a147c121067108fe1a180af0e860d0c057911b068602bc2f2823f205e1d0211fc343015e1b3c11f85e50aea12c435a85710b3e4a1436783010e825064a0a81df252a18546b28d8b1e2e3e44357910f1e9a3e4c7ca80690c660a3a2bac5a3018257c470a4571868602bc2f2908d0e81031606296a08ac7176c35b842c818b13b4062453da8e2208228bc4bb207512361938bac887f029c417427784ee48f21ffcee303de387a1bdc4210a790dae16684271b8108fe1a1911d015d08ae1958236815f00e4051822b015e08fc068867314fe10ec1e483350842171cac58d9b034a044445a94e12ada05cca2d88b7265a1b841b5827909e6097a1b6ca9d158908fe05780a30072034453f843b0b8e562c0d98ab4829734840d99093103e579c2d38664815f028c115803901a202bc08384210bbe171caf388210ffa0dec1ff83350792272411f8adf066a110c2108569043e3674081836d21de2094abd86d3029508fe19a8b5b159a177410f85db02e608fc98743ff8b8e579c40f88070ad217942cf810703be0ffc21f8b83035a3c5a21fc5df0aa2580c2ba8ad087ff177c2e395e7103e201c1bd908916b622ec5aa437b883a1a0211fc23f1b7a0b9630e80ca85371fb45c4422b8146177c01c80d107fe08ac55d843305360dec537429b957610cc53f85c7053508ae246843f015e10cc11595e705ca2b7a246c43f13222acc56996031711) (ReplayFast.packedGroup 6 0x231c4108783212e0fe40048343012a039c113833900120d0c04a80e70b9256ac84280d502e61b1c5a7441b81ce079caaf851f083631bc07384818b92120220dc5c90bc217ac41587cf0835147e5c6895b082a2df2240c5e10b5510761fc80388837104449884350786007a20ad529216253620abc3d9031a29da0aac3cd0461039e00481570846055400481572bd62c3c21185c70886436458f870b06660d4c37594d916822184433886b141a1ecc4018adf295a08742f0843904ca1efc16389c105ea03ec07980e7167a191c36d8b3682ab344c07b8237110a05540c581c983921cba0abc415001203dc2158237031622fc68981c902ad105659884152abe266456f44158e12002404a8ade85f70f3417d44038b9a17721cec5cd29010d062e7937a859f109432542b582465342150c03918690a5e16d8008807b079c01e40af868602ba051c343014508e60b7834083b30d0c14b41c981ce0b3a083c1e7020d0706226883e830f10642d7412588060e7204ac12501a102067498f3a8013002461380810bc200240318239180902060e08b5f0013025400482b5084a02040e080631736320c2e390f110c2424c8918be529a6315a04ac1d914b2020645c8009082a02540ec81c100c61bd43748b7d1402020413585991f2902062ef9671010205cc2a192f50bb62e5a04ac1c100c6061c5c885e1012a31da0c3c1c9030e17842a285c30bce208484b93dc830f00240c381c1088611b45a741c980c607640e08a01039228ea0c3c1c100c6061c20e84810541061e0c385c30a8a25ac0e08063083617840408b1e883715144b58ade830f07640e0806313de106c5008a3b0b86061c28f42a185422dca137c6c3042d07662e380630012076437a8443038209bc3da846d0d661714a6c886b10062d3c2f085e717c22f94352853f284e16645ee45c580c60704b358b7d0bc21d42137c41d0b8e00240ec81c10b8a0f6c05885e90dd65364433886b0f661d4c401826f12e2110c22c83f719fa2e122f4c1d9001217141ed844308b20fdc67e841d0b8e079c03186330bc22c7c00f87ed087231822e2c5c70382018c2e294d910d6200c4b881c1169d17165be88b9190515860ae85ff02bd14f61e88cfd07ee4ce228fc5e10a7a17aa1fcc43b003d09be1dc83330fe907661fc85c500120764137851f043a1784221846d22d62f942f4855117cd147e1fc81c10a3e177c5ce451f80c61bd427c86b30b8a189c5ce886110ce1a948b587ff17361ba42a88deb1d9d09be1fc85c509f207040318b7d0bc209bc642916b10ce21ac3ff8c830dd20da20ecc3f90382018c28f8561043a17840ec8b3f0b8a45ac2f48551168117a6a54886126420a2a2b0cadf297a2e6a28fcb7d163e07662f085c503b10fe600482b50f6a0fe466480090f6a018c28f8cc7001200eca30812a8a3f1ed463e43f980120ad43da81c100c6147a15ac0630b8e070415a83f90bc215842d5c5eb21be20822b0cb3f082b070403182b503920fe65cd846115bd0ad62e38b7d0bc22c7c20d85eb1042425ca228c8285432b54aa18b8e847310643f640098012018c4a441c98bc2025620a87ec80771bb41dc87bc801300ec00485aa807707045af800980c600ec00480950bc20c9c0e488f313e61f220e4c40f106102561fc800980760a8415a813b007608e42b481c103ce018c2f494a9064221ac43688030f9e23dc0e486f50bde02c40048b69170604a437140098dd2158478d8e1b012a1d8400445ef968a54c45a441c9837e072c0e48b4916c611fc36645e986422d1c37980388ac314fc2f7428b8fca52a201dc063038200ec1458b96847300ec2e3823900c60a2c2f092508517171c21a85e1081e17ac1458821212e0f0c3ea8c788aa7262c52c42398382018c2e3823916f20c842a996968473018c0e0803b0b8e177c2f58821212e08e22a9c6fd250a2daa28fc56117290db637e84490ae508e6a54956f11da2dd201dc1c1056a08e401d861b06da17a42ed821f09da49f42a9851f13021664253874b12fe03b42a3451f8b8e2e342f0851f1949186e2f4823904d65acc01d8cb08bd317a430d88230ea6207c849803b0382018c637893519624a14a9886ed0dfa263c647461b8bd208e401d82b50382186c135881f212634842ed821f126a323c459869917ad186e0e0803b171917a611c8a4d007700ec0e08b5f0b5716ac3e4909700c63014a278c268b5710d4a948063180900ee19385ab0bc208e4031803b13325a0c51b403b80c6208484b803a8b5708e41fcc1c10ced08e615a80938ede0fe44ab818b047203e4a4687e30a8e024a15ac5e90b560704031861b0bc2018c15a85c9124a51a473e461b96e2550c5c445e98b562cc2090c0b107a61a6414a81210dbe1b2c34045ab8d2a199430d85e10b56044421a824921261f1c33d85e900c654a450b46958c3619942f085ab022210d4124909308d119de1938a008c37186c0e08b5e8c3717a433281c100c60c9c30d45e98b5617a42f08111086a092484987c7025219dca949093103e1784031968317fd19de21a83212a5200e22f4c6650382018c33b85e916a611845ad45e9838217a4230832116d11a0638786628cef04a42d546658b56044403186650cee178421a824921261f1c340840f064e24c41e189e48cef07043328acd064e2772332c5ab0222))) (q (ReplayFast.packedGroup 6 0x3443158425036a0a340878aef0d66102485a87071f4106d60048323051a3032031c0092146292c52187070c560ee4031942b14ad03460048de4815f06d42ec80af0aa6114406841b5801202bc0da8b6d064a27fa0dac0af001206d40ec832518a907662e68940836b00242288a57078600ec4dc836d1485052e00484510e8254e2057c0af285e02bc29b8cb10bb210ac11d812582e659c2068d67102e608ec2158536815f00240578c4916da315401d9461187d02be0048057173e00240da81130e82110c0578425068615a410f946101a2176c87e927d25ea08e40c5840905ca1562068c00906861d0437a84250dd62bbc03186b310c2219c76390930ffe361c6e38d750b82583c64d8173217d02be844806310c2424c6ba9461014700246504063801243c4a2785d11989015e0048a5c807b25542c74039ac9627ba013c6cf089a46a200fc427079a09cc17d8335265e2f5413d401984c2007a004c009003224f200fd2850d9e0c7a004c0270012015c05780d116fa009c01c80a30012015c057801f0bc214aa00fc05715590026004803d0146009c01c8325147500260138009014603444ac8027001203445004009804e00e405184330012018c8448325003e27ba031c0390012298487180390012298403182590866034440f90931b9a3484522801f127e0f3419a8def0295018e2e381248013018c004832513a50496ae58a3a8147009c01c80d1003217940518057015e2dc45518125156657bc635846b18bd049601380190b8631a2051c0270032028c01e8c6e8147009c01c80d10032028c2ef8125083e118414d40a3804e00640518a6100122a8a092c12500322cc4013908906e1049600c802701a2171c09240ff81fe18b2092ca4d171a312c4918756820f29641938c2680d7276c1938a96804f009c00c85e510fe1bf46e983ef004f01ac0138107211208fa013c107024a07643b5806b047e03ec20c85c70032179437594d9128210541e1846510ce10bc1f687b3069a099417c87410d561aa43028a7d004e2ac20ecc01914ce550c55b412580ae041e2a1806b820e08fc2e3806b024a1a9c4ce4125a9b221843b5806b020e08fc20c800900322a4c55c8743047e00642f28125022e29e2092c21d08d60762083c009003217941a1876b04d611ac14b406b801200642f285c700d6299c3b5812514da1bac1e18dd30e22195c532406b820e4474083801906720024035829913321bac6e589ca853352844eb4107820e557c0838009068600642789509052f0f7c32d862e83b32a641648aae824b0ba453341078012006420c806b0a7e0b2a035c00914e200244cc8a928033041c19c806b020e43e403581070032108c94286cf0532542c2478125123901ae0ec806b052e10941b885c700c6041c5be85e111a657bc40f8c65212613fc5e2429780d619cc0318b7d163e0a5c60243718012018c556435ba19e0002035c06b03b34474083406b80d6041c1e281d880d7150c1ad800900d50d6e1ad81070ed609aca9886d886b70d6c1b8806b80d613c21b8c54300110d6e1ad8a7f06b617841a186110cb90d6e083800905330b34211844323b24a1436781352a1626fc14c89ad06b64544355951e82972cf44f78b110d722b7a083c14b03ce041c05785010f6a0dc4280942d082d14060a581070a02034431595330cbe2cfa280c4170072052c0f380af0b8e28ecae58b7c882f052c1f7c65f29b221ac40188d317350b3ea9989ee852f1784a7e414b829650b40a580d10a860b3a0a5c2cf07de147c00c826b029602bc14b43ef829602bc5568a6f2a862b1a0a5c2cf00ae006413585df0296422420b803907de524a20bd0890b8e015c00c826b0a8a572c5cd8b97082e14022a2d0890b8e015c00c826b0bbe17ac40f88210ffa177c5008a5514b2087428085510dd23b3a0a5c2cf029600e402b8543803213c20a5c14b0a86217456f45438296015c167801904d621742e3876b2bce2df441083d70f21052e02b82cf0a86277421d8057003209ac3b589e507ae171c21184432bce052c41089e72b161ff419a81a5075655b44f681730805150e02b82cf003209ac2a1876b13ea0f5c2e395e70f2220822a1c057059e0064135846188761dac00f42cf88c2034400480630bca150c167859f0dea1bac7ca454388c203440048a9714de5284a1689da88c3002423085450a862a7a2a2c00914fd150e0048063155a147c4ed94d90f16448a230c5430012018c2308a748a87002403186110a7f178432e451f8f6a08fa230ca5f08c229ea18fc125063d120633883ac883b566496542c985922aaa20dc07103b9105e2a18b96851711dc14542b589da0ad40cb43f984b62b1a1a9c1e10d7e0cf60be818116550ce63a1823e85d3266452f42cb94e60c8453c423f80ae041c0358ac900ae08fc08382978ed62ab212cc23f155907668cc8eae83070cf417441578042055a073c1c5042102560888ffa803f172400f400d801a1f2202bc009292a015c07385c903ce025420e80e700ae120404ac009088643640c1809516f9060e00495eb03b2039c20b80090846110c22c83b32bd6086c14b96a3066610dc37590cd1d5e519443088670e021c140c182590f7e1ecc3a982cb295a1c9440d86310c1107660ec8b6f12de316a0ecc3531881015e07385c903ce106c1a1805703b2) (q (ReplayFast.packedGroup 6 0x459c0b584088b8713ec2d7c3c70a01105e0e68764806f109c2048da3006e03cc20b45ad87b209ca26cc55529aa02241fb82f6882f0fdc95b440f84021fba0bac03502e90d8e26c966682eb13040ba419383ce089ca9f417787fe32140c9817716fa0d8c58f848318de104c64185cd062a1ba4a228c6510ce111c31a87ff24564c2421590bf039a30140b991a508fe0c9c51d43ff9906103c1ff8aad082e2c7c0ce817f0dea1ba4787441782ee2df4a84840f07fe064c24186f50cb60f7c3748ff8881f0ffc556817716fa064c39f8c6f19065424b3e8c6486c70ffc1b18aac87ff05dc5be83ff1476103c20b8c6e881f16b40bb8b7d081e31bc22085af230a030a2d7c5fd0325103e0bb8b7d07fe28ec2d78c85125e103a2d7c17716fa320c851831518c90ffe0bb955f16f905de1ff81770b5b1cfc0c9417782ee30140c98415163e581c1f98c7c82ef4c540c94009801205da2d5c009190116660048bb68ae700243fc456f8012444a2a9c009148515360048a2e8a9300244e24545801215322a1c009192114fe0048cbc8a630024669452b80122e7a28fc009194514060048cb689ff002451c44fb80122b2a278c009157d123e0048a1088db00242a4446980123172232c009199511860048cd08833002463a44158012321ca178414882f447420743ff87fe105620a841718dd0ffe6418c6f082a10d41ff8009163e31bc643957725524eac1d98173155a034c2cb8ba6882f002464384350bb22fbc6028c832aee0ef41908bc518ca0a8c61b441598de28ec1938c05178a0ffc56e840f864a30da1ffcc6f086a31941de957719050d6e1ad8f9487df262476941159f2a3cf47b581151db10fb61ff8f648753387c0f48ee2859f0b3c51d43718192054ca9d436d8bb242bc031436bad5a049c4b985fa82f70f140bd403d8e2200f21b4c70d23750d562ca91da869b173c0bf83398bc606acb4a8da70e2e4fb218fc5310e790c0e36f868e85f701d425742e9949e0b9629793b88393176468e40d381a6557c5a08c85151e10d45ce40d3818e557c0c980d3024300245a140d380120f0c866886d0f9e39dc5cf40c7aabe072406380d307860ba2069c0c705b60bec2cd82e5167e2cdc2a8805b03e62cf457880d302410bee06386eb07860b9437a8fef07a62bc2063cb1f16fa0024207813b086a178c23483f3212634ac12381b10dea320c374827b1f16031c1908770859702cc34741c9859607241e1840d1682086c866886110da1ee43e78e77173a428ca19922b193e225462d81a506660c0c55541c98596072486688670ffe26dc43087b905f6428c64e922b0e0e1f4217dc3c303920ba6866886d0f9e39dc43387ff136e2e6a172cb3f062a2c3a0e4cb0307862cfc18a89b915e22c3c37e80b108920f4c0ae815f0fce03cc0e442d7aaee0032165c2cb1909003621a85d5082239dc43d800d0f8d0b2e58f955f0baa10446028b7d19061ba4a22886710d6227c3ff8bc506d202c4a3d8c7c8473006413595050472540a164c73105ae13ea14cc6eb06a9018e03182988543180c370881d174641aa14dcdb90a6d0a660048c810dea2512145c7c10516412c260901685171314ad841ff80121bd43d341b5a2321f3489640af807650bc05741458dd21bac5e041258ba251d2083cf8b029e386a057c03b088611b4139403b8076018e2ec801928a609aa01dc0d10012052c525401980c64474004801929c6353400c94e303fe018c01d856f0dcd00ee1a181b5047d006605780192cb6018a00cc1ff015e018c00c803b1476228c37a966b0d66041c7c38c832ca23b6c0c8818b0412098470c81451d59041eb3586b31f25016e2e6828a8077016c0574019803250bc0574019815e049401d806300320c5409540198032041a01dc12500c600ec14c911d17110a6620c8063288a219c3a9836b223a2dfa01dccb1007604aa14bc6ed20e6082c7fc428d8ba22502092c28d024a02bc03190a3078600641938b5f0dae309a146c0af00c6428c5c684190bb215a410f8cb104f6139c2df8bd70d320a541e983a90ab109ee2f1821d0b9a16b2092ca4d024a47ec37e83c313722962092c0af00c6049413d8a12824b176411d812514b109ee1e994ae83ff02bc03180198ad2087c21581ff117e247400d8018815f02bc031842529a609ce0048be8821f002461540af91f2018e03180af021e538c61b410f815e50bc0878325015e018ca718c6e821f02bca7180631466104c0878321142d043e05794e300c617642159089047628d48d58a3702e61744395917f080502be0048063015e0a8412c8a2e815f018c057844f021e43640c9410f815e113c86b922b0ad2087c1398429268a530c40891e3021e15cc43c957b233a280a139c009015e018c51c828d0646300a057c009015e334212cc0091a9908fe0048a56815f018c0da823f00c602bca3082588327002464340af843e02bc2148193066a4c3c1e68dbd0c3a032ca6142598012305c1918a4a847f018c0da8009089208fc057946118d908fe2158193066a0f346e140af801202ba0dac1b5001235344ff88f5148506d60048c6311ea2dea057c3251471018e05781b500c508e61fa8d86836b120c146853680c700240318c550b9a1bbc05790a3187e0a3438383b902b22fda031c14b001202bc1a1821f214648ac22781bb00c6) (ReplayFast.packedGroup 6 0x166c5ce8b9b17221544a2286e9062a219c5c287ff0ea6096c2af872502ee12fc1e68f5a801b00340d8843500b61144090846111ea096cabb92a9014605dc1d985c302e609cc08d847108d20c84087400d8362178c05681e7012600342e78411288a218443590930eaa34ac04a95aa801b02b40f381b100b6024c2088569018e0d0c2f184350baa00342d386250766429464e8be50dc20cd408d8cef18ae0c8461340ad8362016c09d81ff082236dc0d8813b00b607fc0bc8173082202b425885690b42178c21a845100122b1c1fc85d711ea05dc2fa8ab5288a55dc43083b321262a440e0847103e70df454f40ad80b604ec05681f303ff03ac53741f380b606c421a80ad03e610440bc81ff1b6e2b1a0ffc4110bc6173c0bf944510c221ac8498755152234acad580b5271d05e62088733158e173c0bc822c83e72cdc65f834d158102b60d885e3086a016c2b481e7018e024c20880ad197e23d464983cd288a4aa4430817321262f7439d8246815b06c40f3805b012615a406385e30b3602ccb6585f70b6e170431280ad03e60694aca821083e7104421a887b048e0ecc3c68bab042d02b664e8cc7079a0fcc10a80ad184e071c0de91c900c906c6aaf805b0362070c5cd81f3062a2e120f9cadf0ad2031c208944510ce1ffc2018173169e0f3408d847110522dba0e1c05b2abe29fc5cd8adf270605fc0bcc7850ffe100a02dc1c30362070c0bc813b044e03ac0f9859b00b6557c5cd405b8aa204ec11380eb028605dca3381ff2abe2d7c5c8805b172d07fe2b3895683e7557c53f41c38276089c075809282f305e495e81b1aabe14aa0bcc13b044e03ac95e81788127024c537817b07660ef45878af1167e15a4069811b0faa219c3ff840302e611c40f9417b886a55dc59f409382f2050c0bd946702ee0f0c04986b30bb21bd40d89671062a26e40b98b0f0dfa469411d851107ee0fd41d583d3175a0c849428bb883631bac1e18cc7184e57d41988ff7161e0f4c5f2417b828605dc004895702e659c45634143a9c6050c004417988a2048427d874102ce244c0878321223611a20b3c41308a21d042a4817707861bac23081ff0dea1544b3889b90b9a1f540bc827b052e41cc37f870310ce255c10287ff08ca3cd42af84eb09d206c423d40eb80ae03acb4d852a81d7015c0758b0f02ce1c1c1dd89b91735059e38383bb070903ae02b803901d6519c2ec8167047605cc3998b5f06422dbc1518b4e82cf10a40bb8d9f02cd03aeb4d8ade81c305dc0c08b3e80af557c01cc0e1149a00e452283bd08620a6a01cc0390dd2296201cc039140248ac0e189db2a12296c02b80eb13de227459a40eb81c229341e38227296a0b3c48486fd086628c44ec8a1281c3015c39f84ff02ee1bac0bd89db078a00e4500801713de05f42ea80e128ea2912070c4ff02ee1bac0bd89db0072280400b89ef02fa110402b8caf2d4a0e6422e842314460384075417b82f613fc0bb417b807228048518a45141a296c00b89ef06922962075d60714a900e602b80eb0aa600e4aa18a5881d7293421a80eb13b600e41a18063151e27ba075c0390a42296c0d5817b149a0f04075417b8a42296c0d585e30072015ca1796a513de1bf40bd452180ae152c52685210aa750bc4f745218a42152c52680570a9b1cfc8b740eb8dd6104c5d7887b01d61f222a5c3c7086a0a6a290ca45077e107c4628a58807305dc01c84ff149900e621a817700ae00e44f794e313b60f1c14d44ff80ae123e2109446890710a4a0881c921ae17fc915429baaee296201cc039049310d454740398baa107c0bb80390f06425c3d78eb7214a1cb406a82e302e61b8434f8a2305fa284a01cc177086a114424182270f1a1f2473b8a590766123c1238249034a044401c92ef2552284c0b984710535123e2f1826b007345bc01c8a448907175420f80570e7e29344a08177091e1e343e496051cee29141d983c7066a284c4ed8cfd14b6178c0e0853709062962247d09728862962241d54302ee015c39f8a4d255210d4abb817307660ef45098471148906462a585d90c9e064442b4459804a555221bcba9130910962089608880f1044b5543e99ba20fa4428426f82a609ba1fdc62f02ed0e060b9839c8657175c46d8cde85ef56643fb42518c16502211fc5d707e1074e1c08b96839b2c0c3528b3c830f06ac0d68b84826f34cc66e81e91a9104b60058373080e0fec02c869f12320bdc29040eb8b4a51a200bc4411082005c2418056802f110400b916726122834212813b025a241411b813725f603ac1284137802e04b42209167120a55fa096c483025a0c8c087412da636120c09b846881d70114021960e802f50b41358019025a32bc6a880eb03a6109431589b3002e08da075c441084a11642209167084a110409681cd285a09ac00c908900124474241931b0bfe01dc97a80eb10ea17042a9854d0b8a08fc21b82c7030e13fc1ea848e83a704b4a16826b003211047539166839b4c242e4412d8882459ca16826b003207340e990cb285a09ac00c81cd03a617e40048483025a583c43a920f0655167e7af8e1903de3b6a195c59f03c60f242e3412d83a650b41358019090604b419585c68b932bf411b401788824c6c00b916681d703ac22080fd04ba04ec135801904b2171e2cf85ab10ed17162208425043e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e20f8c17f03e24df206fc9e501be2c5a06dc0db129909ce14b82731dd6131477742738986130477d424f842a0022115c435078e55dc65f421b877e1ba41f4872083b71c442cb81cb0235059ea33803a822b4474896410982ce0e5403e821b022a0da44318108822b01f46d882a702da076a084c24f072a01f4226821b223a48040ed80211bae04540ae810900ae04142fb957f0bae1accb088f92821300842148563021208aa08ac44d049e086c1ca807d223a076c6eb816d04460084894912b2402059c1b492470552455c9fb830b22b6368c7a9858906be0d3c139815f021a492c08a4273889a102485b842900ae476c359810b1f2655fcb08424f849e099641c8056849f086c1ca83de846f28f452489e9119a28ca10dc167072a01f410d912d23ba446492c95e8843708048ab81672a8a0e5403e828906d24a1436792470dfa16241ed83d9069e475c28f84190f76150a0b3d157072a059c17f9119149e13949428d6500ae476c88e81e50931059e8ab821b09c6059c1ca8289034a0ecc6608c930e0e0e1c3dc88511982324c38394a5197d086e1ca8201055e49ec0ef955f28f1059e8ab839509620d3c157862082430b34013410f866a10f41c140f78dc252d2051c6eb02ed025603d818d289100de00a803681270dfc7514057812a015c051809307f213ea04ac177012a140404984fb00ae028cb3e84608127024c10d80f70072024c1d9805701461404218825902ee018c206845302ce048207bc237021e03dc99482378436024a07bc6cf08d2024c13983db01ed086e1ed8272821f11a404980f781ee16b40bb40f78a02015c051809307660ccc230947f0642048407b810e8127086c0688039012604842ea823702ee086c280841300ae028c218824f2c0a4324ae687c905c61e44087424f8436140402b83bd0145024e11b8177043614040f38227074a093c29880930a5508de10d85010826015c051843106660ed4132812101ee043c233886110ce1ecc1908469286614ac10e87bf05ba1bbc23040f780ae028c07b842b046e0e0423042658a020d0c11385d501a625bc4a0852a8437015c0518443212a048420f821b007243640bb90cd0dd60ee443387b30ea652b4139826501621fc210dc443212a048410d85d5083e015c051813b21b205dc19990cd0dd6219c435886d0f661d54a56847b04ca09ac506852b0872402c3d787c3021e0354163926288f7110c84a812121b205dc02b80a30e0e1bac1dc94b488cf513c230414b89ea2554233405788f6015c0bb814b0a020f0c317447b88f613ec24e94610241127602b81772a86118202bc05704b200e427d87a30a6212740068500893b11ec9e584fa88e30f140bb414b829611c428041678f921e0ca6384608297052c24e852b08a213a427f84fb0e8245bc298816701a513fe24e852b0766104c22888eb08d614c2274c49d0a56104c22883cd0e8213ec6db916f0a61127691584510732374a02bc47b0a0203442d780570a5610d4abb846088f711ec04a817688f70f143178471879e09ca0f1c1e30011103e15d868e870b0264207434fab1e0d3c1c28e3e88cb029c9f4445d858a524415e41b98a1a06e20f1c19d03c509be2cd86f1016609bc0ae41b984e60f3c0dc94af018509fe13f91f7008e057a216d1ff017d0d4e01286a517590cf61a9833d162503860bb817d01c10e5e16082c5072e1eaa203d2cb26b10fee8ea85fa81bf037406f8b0287f3222c23042f5994e037459541a1884e0be40d082f487830f2c23843ab9e6639940f48f0a870b12e472b434f898a145a1a6c5b30bed0cc61e3891e85b3109c16c431591e2497a16bc90112161c7471642a39e320a8c70c42cf99ae04da151c1e91db50a6e1e3827a852f37ec6ff84bf1c0109ee57393ab17a109267e98fe70a0e3a3a123d3b92af908b6347828a842b3b6470a81e91e2d07fe0068cce83af003466041d5a1ae04643f541c18b6a17ea0d8c5b50bed046ea679452818f165c056cb31001a2d0204ac443211e09ca012c025012a05da012c0ad195615bc2218024812b02b46558465285e2cf404a800911321e143d980c719320d3c3778cc6818f02b408d8caa815b02b462880c7064a00e2056c413015a332404a80091b6e44745cb40ad815a326404a8009078e331c344957702ee10d40eb8b9682f3025400493ab198d031e66380950012031cb548b96818f031c04a800908ca542491590d7193206940ea8119080e2cf444585d9085a05da04ac095038205e46554095812a05dc0e081b119561e8c06341c188ca0254a668176836300e40d88cc9195607040ff8c99062a331a0ffc465012a05dca718b3d03ce428c5cb84350bc60b5a0e0c3bd19322f84193832518462b7462841b1812a05dc65587a302f33264056c431077a55dc66340958686025405640c7801a3322056c465195606c41a18179015a031a0d8d42f167905e604a8cab02ee0ee464c811b97c2046c6648809167a096c663411b8a9a1192056c09519560f441fd409582ee11940568095167a17640069453199102b623280ad21462e5c21a845106da2a3c59e40ad815a3324232845106da2cf464c8349198d031e64c885f198d02b6232845100720db459e832518a21134a818249172d02560bb822701a62a3c21784352a062e5a02dc5d5082214ac24e8a7f0b2e) (q (ReplayFast.packedGroup 6 0xc461668445062226ea181c0390e9e2aea17ad135122e45f40af41f1829e05d2090d11d024105260ce83ee824305242cc813b14060c9409088a715c604cc17a8323034b36fc4b44149824204ec1d885990276280c09088a715ce04cc17a81a502921ebc3c287ff08060c8a0d2c599024204ec50188a715ce107c223916702660bd40d281f106450bd65418a8882a32cac17a841f02a21bda14acb2b04562ca2090c48d0242140212dc0011eba1c647c8401b8036055e2cd80568037015c00d88c90276165c00c801b0266083439f85068033006413541559c7211dc72240d1a02640dc2478e52819f3e1400f8f68804f390c23b8e508037034412d802702aa0f640ab80cf027655fc34e81eb27fe03248f9801b15f601e401542619aca43a212dc02702aa0f6406881570b2e033c09d8d1b052a14da0aac13b01a2165c1358157004e033c12d826102a90a5609d957f0d3a0a546c688de852b04ecabf869d2b324ef4261426187a60a54a8983030cda19ac331425b82ee110c12d898b1961055609d80d10b2e09ac0ab813302ee05545cd88c11939055612d8b0f11822b7a0a3c2c3058a293c1bb4027819e009c02b814704c205547068e1b0d1e1c6c70b41559c3604ec2cb826b0266082c6fc848d089a0b340aa8be50aa2156c2ae8460889b1ba41914261828e009c067814f04c2082c2264507827655fc34e85fb0bae446c9c6444d891a55fc0838d691dae14045f2844d0aba0b346a7832d1ed10986013814f0d1e56020aacbd1169623d43748bc719e20194246414780ae055c2cb8177028a04ec1358be51ce22bc2013c48d0dea14041668155004d033e09d820d019e015c0ab8147091a164c05e8ff100ea45cc37d96b4828f033c09d86f5028a051c7588ff10086141a0a3c1471f15033e02b80cf0276165c0ab80ab013e45cc09c92c725e504e637d894e819f165c04f82030266033c0ab80ab04c21b3c94283af0a6a4a742dc83712af2145a067c13b23ca04e4067813b0a6e431428bc6f50146141a278d2ab09e1141e8cf8f8a86472f441928bb283770f64100413386464474280922b0376428c6d890d7026602ac87680a30dea041a280c9a117ad0c8e02b911d09fe235c5dc8323175913fe98a8056891b12345eb44fb816e0802277c4ef012113c652783ac89df1d143ad4293a13a0a4a274c57f0e79139664781a9171908a6208822887e3175c19583f109921bea271c5070a163932270d1ff2b3222aa262c4ef0196149a201c17f0805130e25782d689834c3c1e58daa896319d4ae144618ebe1f52100c20d00ae20e42588b4f040208343478f9100ae080410691db269a0e167b584b71f050806059803909820e14059820104d632c423088f5079a323a260c3b3041a015c1c28af123b610d42fb85c102f25732100c057040208342bb85f6897f2a842fb438580ae0db410385d904760fdc8d2820d01ca0d341c244b1840248aa048c4b1012112f62588544890b12c424244a18962128200fc4c3003d12ee2a0801e8973130400f44b7897e007a23cc479003d021e043801e896b12f400f44b38976007a24ec4b9003d123e25b801e88f712d400f44778966007a198c4c5003d043e1e4810e8237165c08d418384be060a0f0c33103c10b1e1ea82c688d312fc9914437a7a610da0c8c18b0321119e07985a882af04ec1b6401b8036055a229c4132192114c58487c90ba23772230ccb102ee550c5984377a7760b5a049c46101263a941bb8ebc81270de404944619d423aea22dc1770fba3062221c99b1661022e045801e885b36141ef4315a3a60c5220cc40d099210562fb8056881b175c02b406b80d62aea1ffc66f01bf0b9425740db81b6037a1fcc0a7013600aa1f9c07108590fa633e867105ad0ee610780090cb63c42145c28b09ca007a116c22d003d0ed6172957c874b2e340d58cb483ff07fc658438797ce00345eb4383971a32d41f3953c85730ae434743818a12450a1b4c08f00490d8e17285a086bf4eb40ae434fa3121dcc343433d81321f7a139c01f04e621bc39443338c9245f2198c1e7067905f60be817f17fd0c2e1b1849901f2057a17fc3312b0d0bde4ba897685c7138c1a7801e85bb092474585051d190b5e27082d7003d08ae23b801f8456007a131c26326f908be2ea841f0dd251142a8886710d61ffc3aa855f045e11d447042af8fd20022115c2af091e08aa163c27108b508ae1158b37058e13c49d5853e858f015ca6682af84621bd4a288fa884631cfc02b413589da1b3c942929d0a7204d4496422b83ae007e00f8ca483af50bc02b401f83ae007c228851883af007c02b8c4d08660c842098c1f17ba519c59b82c7055209c44388c92803f075c00f82db21a1075e11880250456015c2eb81d728a62b02115c231045610d41e387432aee32e2118c01f17ba33e42e8823107e62cda118c057045617640c78941082908ae88e8b90803f307c157813b223a015c228801f166e0db45c8822b1581007e88e8b91089a0abc09d8435046209ac00f82c7951e31da00fc4271bae007c870878c803f10d44478d2f1a420444649801f142a2a2a118c2c705ba1044498964b076608c216ec7c9212e1f5465f42c7858e1f2484b945121490b1e47983fe846308c464942af8072525460f42a987961fea14bc32b254a0bdc92b417981ba) (ReplayFast.packedGroup 6 0x488c7e242e589f239342718df305ca57d2092cfc91ca21b4483140e38d0a08ac00382e9024a0ac418e80e306410c7634282bb000e0ba418284f9063a066e15d80030c8a18fc3208685033637c401c419ba4060aec08596b510de0b942cb80a30336002477f8e51070307a4796431d8d0a08ac003812509f20ac400186450c7e190418e853701720b94197c0a320a10c862998141275a1614081858722b6180429b88e701710c1610f85d9007217dc081869c824b0aec1d980030c821a141ed83d5079e50bc27c8009024a022c0518e50824b46ac5208a3712660492174c68500060aec14f42e587b2066ca2442a7a062123c726429f9c26123c7bb40d7861a21ba003c2bb0c861904342800701ae0f5404d40d7876619fc06b83cb02ee1744114c6eb106905461ec80d281af035c88e868504560ecc33f8cb1193a2e6c21c8413250a1bf430f40d7800e19043218685057608ac0138cb1193a315c21880570766191431f864101460c8461394670172512459f80d502e608a204dc0a3004d001e342822b08f20aec1d980030c8a001c2858f3b02ba049c0948b9b18ae10ec02b813b05c25864613879728ce1eb459f895d065d001e31f868500ae000c6b982bb20c2026c82640038c7e1904342860b00ae130c01284bb0072000c28284b908ee35cc7be800705763964733809b8be6057418683fe800f015c25d80390a0a11dc7be822b013602c4159806b000e3fdc83783bf24064aac1d68c9c813735cc25c8e591cce1b7c2f982e902b9001e04d8f93000e3d7a002c0b10a0d000e3428643000a000c15d850680071a14321800500060acc28340038d0a130c01284bb0c8a18fc32180050006190c31f808e80073dbc7a48039057a054c7b38f391d5219a418280d700060a7a002c6850986009425d803900ae1914321863f0c820544053809b05760acc06c8f7125c23dac901857f000a3f4c7ec8fb51f5a3c8c2f982e100d214b42818fd482a31a142618025097600e402b86430c820544035815d023a05042cb84332039054634284c3004a12ec01c815d03ce1a1431f86430c8a130c0128509097600e402b81290a66050417283811f62113c170879f0bee0d347de8151054d0b9634284c3004a12ec01c815f2406015c32186850282130c01284bb0072048c28b82e50be63dd228bc0d9009604da284c4bb0072015c6718e3b02ba050471885f305c910ce02b85970866028a283ce0f09663d9a263c4b91c31130e32180570c7e08fa246c48d08ee12cc71a448da00212e47204473894a19a4711848f1f7509ee006827a87d72874a7493ad05ad0c2e26f82e30c860c2a146d55f285e17645f78cb518520a340bb844d0642316c67c8be6851b50bc65a8b9d17ce0fac146802487d703e44ab83eb23b6057c10485a0819f08540678e0f096e385a067c331019d119e700849d1bf9118624784b92065113e72d904f066212e42599067203648fc81e40cf9eda12e4067444d8bb2063a222cbd117a62b9c1688bba8867529c1ec94970319100e5738bbb17a62e945e7862317a10fbe1f78477096638ea1f7ce470972401a013c027206a39442479010876312bc33c8736870312e480c437d9e76578c0208e2e804f009c80184b31c6d009e25c8026801b00345f3435b9aa23a9c08642dd896a384a124c24907020b7214acc190d4a009210ac0cf1c2505f60be8b0283b3413481895db1e5105460a885d9033a00240ec847d042a45049e982951f250c8e836833120a908567b584b91f05076677c833109723c148ac8eec83a3407c82a84b91cb905460ec85d70f4607440a885f3042a0c8c1abd34d06ed0c8e06083cb0afe160403a926901764e6c02383f5265d08561c2835682a307642eb87a3001205448ac821483e70fd48a5415183a20544228823d06460cd434781eb0e222764677853682a307642eb8151283207cc2f98f6b22824f4c90f8f9307962f3c14acf830a1239ea0f9c15106fa07620a8d41903b2175c3d1800903e60a543a681d903e6175c0e887a3001208ac524808b0976054408888af1736044ca988c44842b12448ae934d243e193410a839906b50e167c784b91c3d0df62eb83579eea3e3c8ac934d1f3a0cc470f41d186ae07642eb81d1055e17cc1bbcf751f1e11dc7c0435783b2175c0e885f30f4600242bf858106ae4dd41d6884f06ee3c7c7b281ed1c3d0dde15782b304b90d5e1e581d103b2175c15785f30d1e09767ba8f9d096e3e3a0e8c7a303b2175c0f9825d03a20abc11e8f831ed612e423b8e151ef24e7c4e884ab24fe0c5c191c3cb0d1d0c5ea12932f0d1a0fd4159914a855f4f4c9a6815e84bb16cc388858e847b0e147c84143828608f47b684771ef508f625b849d1ecd07ce2ec81d9a83211aa0d7c08302bd050e7bb8f6908f63e12081c07b07fd03de2eb815d02be01dc23184ed0446281a035c06b055e015a035c00900d629fc07b944d060503de55d844f001244748b38a9f21ae0df42198119211203ec5488a6f08ce2a3c12e8317098e05dc5648ab508e61c1c1de80f680d72aec21a806b02062aec5478177158e0034abb8ac9077a2ad45488711055227640f9410380ae29bc0a1817703b22b1a035c23d14de002403583031522040c6ce88fb035e0d5ca5d423d80722aec21a8a8f064e05dc54b842706062a4411e82a91255))) (q (ReplayFast.packedGroup 6 0x15a197d1a500ad0ca695e80568643458c02b431da26e015a189c59700ad0c462ca8056861b17f402b430b8bea015a182c5f300ad0bde2ec80568487090c02b91db01660abc11e42f584260844058820085df476c02b42e9a7c6469c00e42b585ca01d415a419180ae13b40c882e085cb015c8ed82b3226e0ad40a992c724ad0b8602b85d711e24434293812129090b2e02b80f902be255c2eb913523b6148c15942b580ae175c89a81530df50ace02b85d7143e1bec0a982f485630ac41598e53096e398a159c01f0972416a158d0251c720cc480942a782420b5a14fccdf00ad023e292808f08f90926773824908f9018e0318056852317ec02b4277a962015a07ec0570856176407e823a84b31e1c02b40fd80ae096407e878684b3015ca3380af043e10ac18842538d1e000c343424381620b2a11cce151ef2123c7b541db93864c420e7c2c122320b8a0d6d2dd024301240904107a85e096437a85ab0106041a028c2bd05860144a7441978876090a0c8c5d70569059e32491be827b001c01c413983b614f423541318d1e0f4c001812509021a1a092c68f000643a2090c04f02bd045e41380030d1d03fe21c8d2881e306a4a9a40a1a69a0282076c15f01e20574108864f00f60c2a072c68f00064622031c4bf2712184a011c0570046005c08b80e5268a018a072c023022e42242ed801701ca2064a08823b01da04c450140e58046094c07f83f522ce10a401192e902ca226a011c0170242015c0b385d9047206448d2823b01e2039418980228243015c24181212abe002400b86f507ca58f44b34121802e048206bc48d054d0346106935e8173054c046c52506d1017e28d819680bb017c9f086d0803b00cc048401b80360074821847720ad007625b847b2061006e8109001093a4032003c4bb0049000e00380031f1d001e00380030c8a190c31f86410d0a18a402b873f039e17cc00d830d00ba029c06c8f87047e02c400482b32abe04ec79d808d05c21e4c3cb909d231e1eb400e8f770206035c296830906520f1c7ad401d801202e47db9233003a0dd40d6856903be3c9205cc0b9078a116a05cc3bb010f48cc7a5405d82ba0a7c1538087004e01743c9884301723dda00dc64500061a1400386430c7e19047c3813d093609dc00d8087004e1e4c42180b981720494398871701a102e634986610d75006e13b813d09361a14320863f0c86000c0038057039e191479d8f870e7e18a4159808d0f2642748c78843027202e42b485970e621c4400e801b05ed0236170808c82730acc09e849b039e190400380030c8a1a1405c87311aca14ec1ba806f246649ac7e4836f014502e61598277027a126c31f864300ae073c11f873f000e190434292850a6e1f7405c8043270a0eb432d836d06e204e213bc13d0936182c342863f0c86000c00386451e763e1c3078fd100ba0acc30c8fb70f2619a4036909d231e1294148856906ea1c4c3e2413d8006001c7ad863f0c86015c0e7823f0c8a000c79d85f30e7e1a1400386411ed23e2c6b48f770082480c08193a11e2a3aac3cd8763027a00240f68e13056609da09ec1e70b2e0db4970886f1c265ad409e8e78853f040c0a08533080213a213bd20325c201d42cb899524d60dbc32d41d991261cf20e7c0570c7e000c3218685047e073c82680252bea08ac80441cf8d0a190432180030c8a001c31f8057047e1cfc80490511fc6373c01280a30456109c2608cb1077a32720cdc29f1ed104960cd8e4e803704ec7e48fc31f8e0d1c3458fc51d7205dc00d82772bfd023604682692bf23f42046c041010a112c9d082e120bd021e79d837d004e4e8402ecfd11fb6123c714401d80da127a003c6850c86000c15d82b10c8a3cec003837d0c7e0a9cb0c8793213a463c1748e2f1f763ff402f923306ea11cc2b48d650e0e0342003c125010e19140018f3b05620aec321863f0c821a143149203000e40347178fbb20223bac79382e105de073c809801b0afe1682003c1250936021c32280031e7618fc32086850c160c14003905f03b2007477e400780060ac40929203060a017404386450576190c1be8f3b0c7e190434286292c320b843cd87630fb60b9404681e7000e121c2d0857f063a15741c0431d9dca3b341778f0080bb017c02e8f2085cb006c04582e500110c1609280870c8a000c15d8f3b0c7e19047268e511bfe0b841a5855d000e11ba092c64500060aec321837d1e760ac431f8685024a3922003c00700ad04960928fc5209a58643c9909d0da2413c2998ec119c2199c829873103a104968048e49091e40b2043c20b024a0c1432280031e760aec321837d0d0a18fc15396190f26463c00480870b410a9e153900c810f15a415882bb0006190c34280871c7a388c0368472810f15a434280030576190c158808708e63dda182c63f0c86082c34282e5847e168a0cdc461201d04960018685033604940018d688337082c2d185f31f1d049615d86850206057434e803881c714b42d0401d8aba07a400e4007800e1a1423c84f90006191431f86410c523cec17480e30f4244ec042826d05b602041a180d51232042ca2c85d910de0cbc9dc84e70e4d038e17480070d0a13e415d80030c8a18fc320830501c604940cd8f82824b0ac415d8533024a17cc1c24125845613e409280a307b200241728087209e) (q (ReplayFast.packedGroup 6 0xa8c09341d9830a15ec6b9846e830b1f5c6b9815482e30cc47c3416f8af611ba0aac29f08de013c92f860f0c1623642ac412780120c4c3eb41238d6600240ce80e11db5045e26b934c819b01d417240bf88ce37fa050c155097212cc802409b896a12746ff4093a08a0cc4723408f811e0bbc157408f847a0684243407380e64bf2044c08310160cc41d5401b803605740ad853b00864f44044868f00060d3a044c01b0a76057403a853902b60334021802b2656038c047810d0126002418982090162080c25781712af2022430583f70509024e29d815d00ea14e40ad80cd008600ac95581e7017e024c0ec82750b42160419f82a4812705740ad80430a7601d40f380bf255607640f382710339023e071801b0a76057403a853902b60334021802b255611340c286f502ee082493b81650aae00242d080a3054a194c05082ab075a04ac1db80931fae3ee47f48d031fe5006e091801b055e050a00dc01b02424be200dc117024a061412986710d1e0474094809b0246049c071801b039a0da406a8153021a08e40268025057a0ecc1ea829512b6257200dc117024a061408e809b0246006c00480e301ae3e840a98a95081e07ac1b7808f04921c5c786401b81c60abc0b780b10d1e0d4c00d416f855e057c16b81250d1e08e40f58185233a0432091c1170136047409183050a5e05bc9d68223036e01641b9802b042e0c4c52782eb0a1e0d4a10bc2cf001105be08b809b023a048c18280e30b7624b406f860b02de004c24a8185021a02e40af4185860a559411d416f860a16ec09183b4822f048c18281170b7216ec0b482470a69045e8ae809b060a038c05c915d023a048c0af85ff009600ac086822303164eb42d082d7024a23fa04dc11d02460c140718015046e00ac10b824f022e45740b493ad05ae094c0b7818d2af6026a0b7d15d02d20b5c092918c822f038c091824f046e085c08e802b002a0c1408b816f279a0d8c29a82d70b721a3c975817104e20adc1fe90dd077105be26c85a0822f038c1278237002a0c140f38313041e124c139816f1126045c16b93ad125a1cf20b7c16f056e1a3a0b7c15f05da0b9c1a3830505ae009452793ad02de102422a80ad03fe061411582591ed20cc47074259827638cc81192811f7d093e0a982f9279a023211bc0130af1085e0918015023a0c14071802b02da4eb410b8237024a1a3c97c823904e2076211cd0e5013508de21b82d6842f054c17c9213279a050a109d2d11096106a0e2cc1d0952011420b41b59c12381425b8e0a81c72ea407189c304a6050a0a5d2a12cd20b5a071c9c30d66094c11b814b027a038c18982fb0471038e0a5813d04a608dc18281b5043e0964215823b01be42e417880e30426293c17d869d0389084e25692690429071618c8309058228120dac14b027a094c11b83051ad206d406fc07b01bd06d609e84f30d5a192410a89a30071052e1188253093608dc182869f042e0d1c02c824f292a056c0ae804305e20bec0e292ab0af616fc296873d029610bc0da821312be114c625425b8146038477f424f8246037a11ccba9042908de5d48d25047908b617a824e842f0484936421387660afc17f4211a5c205040ae4201862609920fdc3db0401018e0e28063016e02ac18982ef0925071603180b7038a0c4c05b823c80c70c4c0fd821100c6134c7bc4211862607ec11e81c5862607120fdc2110626090c0fd82011eb10846189824303f618dc81d82ef14161c6c81f41fb809201d426680bc837712f497293e2832b06ec2538194837706540d0c66f04a5065608d8313069a0f3c2c5840d287e065431b93cd0396048402795832afe24845114195862606540d09425000606ec26f822c83430c4c1a6858b061a0cdc08d82c90342151c26f4195862606541a6858d03f6072c103c4df0471072e3218314838b068412985b9144d068612981250c0d059e218877882370c4c1e7840d023608440b3848f093d046e1e78167091e0c4c145820703f6046c94c83130d21018e189806282cf0f3c20681a10422059c18981a1038a4a6412d4167834207141898213079e10340b382110396137423d421193864c4405b82528397162415041c5879e10340b38313040213ec15d823c83430c4c1e7840d09462ea4aa284a3079e44fc0908649065a10345d493cd0626085c1d98211039607141a681990cfe132c2c586b30dfa46840d083db2afe238c11b91ab08161c7c429885b212e1f3c498891a89470c4c1e7840d0516127e31f89c323621a1a247c053227d123637880c902b9121e7b58f7908ee3e0a23dc47b20123ffc24e901688f7121c816847b2095121e23b84b72075015e2518056847f08fc02b428d851a015a226c44d00ad120e986805689031e9402b43f187e2015a07bc0f700ad08be117805686ab0d5402b4297852e015a23cd2ff00ad11ce3f480568333066402b446fa506015a137c26f00ad0fee1fd805686570cac02b411b8236015a235c54d00ad0c5618a80568383070402b434d869a015a0d8c1b100ad031e063805688c3515402b41c98392015a1b5c36b00ad086610c805688bf117c02b445b8a1a015a227c8a900ad112e47e805688735a9402b4433ad02015a213d60700ad0ffea1e805687eb538c02b43cfa8a6015a1ddd4b300ad0e06a09805686db511c02b4347a8ce) (ReplayFast.packedGroup 6 0x101407484b102ba4eb4182873681eb03a4101921100860a7410183f30b02050a074d15f05ae1604902857d149e49fc202846f027a085206fce17093a3842049c0e90126037c2598e6481d3417481c84b51ca9037e24e8092819b38a4713849d1c5502e6803849d204d02960ae815b00ea0b52034c50708ee070a02cd09f14d1009e5e981ab1695003669a82ab0ce20c5a002c1570626003410881ad004e0014347400d80d201641898157001a082405880a501724eec15790a112ae0dbc0bb8bcd17ce2f941a48af08173055c189800d019a02e40ab8313001a026406f8143258e006c24040df8626055c15a40cd819a270c17d8142819b03340a1400d82ae0c4c0af815d001a0b5c03d92c7095e19e439b873d0036100407d8251030900360ab831300b2051c0af80d527760abc09090a101f205d4006817720f62f5a034c05902ae01a43478131000602c40e381bd08ba057c0ae804d071d01a602c8069018f08c4061406980b2055c06393bb055e048485080d702be057406a80f901d214a4034820f2b7a36d40c640d782ae064a063c0590626055c063820309e2050a063c31302ae057c0ae82d7149e01ec16184af0cf20eb4294834513860d4c06b405982ae0834102815f02ba035402c82af0142031c09883cd01bd031e0ab8059055e08340ae8313018e1a3c16b807b0a66006c1d840c78142055c02c82af041a057c06a815d07b2031c06fc2d70a66006c13b8068818f055c02c820d0626039413082531386050439b40a180b208341ed805b82ae0abc0ae868f05ae14cc190405988e608340af80f501f6055c02c93bb047e53041ec828680b308340af80fb081a05740ab805b0d3e42e402c80a105ae094406f40a184a2094a02dc20d02be082c4ab80d5047e016c034c31301a607fc063817705a232d202dc157041a057c402820b12ae057408880d5040a0ecc18983cd2b1a459c0ff80c7007e173c372805a807f07fc6478cb503462e32013c1570626009c01f84b708ee3dec0ab8477004e0c4c01f81c302ae4bda01fc4b708ea0844527833d047e4b1c25786170c16009416f850504563f34b179074804f055c25b84b908ea0c4c09d869f00b2076427c840d03de057c0ae80270422293c03d92c7095e4eb471284631cc2195433c830702da0ac40da846d06fe01a414987f2804f07bc0af81d909f2055c25c847708ea079c0fa8027014237f401f86390aba1f643ba8233040a381c0b1818906860d2c1438e20846737f40ae815f09f2079c1078e2700ee0b4c0b084628143055c0f7847503ea009c25c84770416389c23a82d70c7e43a438b80a083eb07bc0ec815f01f648820f7c1d902ae11d418982b483b3055c07184b7097211d418981d91cca08441f741d982ae038c18981d903de270c17d41ef896e11dc82241d982ae038c058831304224b4c1fd414180460c140ae81ad03b219bc90181410626037c11f8009043e067409b41d9804606b40ec84770a0d07660d68507038712e470841bb87a6535a0c9d34d03220aca093c1910b41028e03a852d258d008e0b88177078a055c1888033010602d40b8802301461bd426b809d024e064c1f081bb004a07641a3819d01c2070a0ecc025087a028c37a81772bea06041189117033a070e12d85051de106ee0dc843d081a14949b784790be2118c21384c50b7a0cec22b419382763f5c7f481bb0a0a3ebc012936f04fd008e1f28a8503fe008c2e681c2804707fc01181930159070e0bb81ff0302070c65a83a503ea1df44d841c382ee06040e1887d051a064c5a041c383862e72019c157024e057c01981d9033a0d1c07c835283b300cc0af80d502ae01ac093831102ee07bc0bacaf117ca0b445f340eb8dea028c701403382be03ac093803302ae01ac18881ef01c237e2019c15700d6049c019846502d2076426a94e9068e05d20ecc157062200cc232816900d6049c0f7823303b20b5a119c15700d6049c264817581c21bd412d80a303e23bc20b4c15d033a067c0b48de905ee0d1c1f540338146057c01980eb82ae067407c834706220a34113806b024e04ec07581d7052900ce0ab806b024e00cc188815700d607bc09d86f504b63d0c0ba801d1de201842648ef683df04ec113828d07fe0d1c4ab80eb052900ce0bb80e103020d1c4ab95f4803b00ccb0c8795003907ae76b81ef1eb506ee28281ba83b356d4a3d8a1c824f055c0ec819d05ee0a440ec815711ba0674093815f08fe05a4119815d068e0bdc6b982310b7e07ac1ef84490f3a1a6c09480ca83d705c42388f5e83b305c4093815f03b207ac0938d7302ae05742cf82a301920f7ca5b807700560e4c0b68fa3060a0c7c2df41eb824e0c440ab8231285a0ffc0ae82a301ee03240ef831b02190766093831102ae57748ff82a282e3055c035412789b6135c0b884d10dea028c093417182a61bd4051813b20be41dc81484691d31049e82f904720ee15cc76340d782e2049c0ec80d682e3049c0b88e411c9a127472f417182e20cc4259904282e3415c25a9030824f049c0b884c71c9905c609384b91f0d049e6b98171024e0a7c11f804f030a4b748324185847e13b420693b902a9049e7b787d7030a05c425581eb2bb6457409391591e0e07a479841eba2b241920ecc6430922190c24b829e82e305c40c2ce351cb206142c081d922ba)))) (q (q (ReplayFast.packedGroup 6 0x27c06f400d9f1e0224053800d012a02e2006c0950112029c7c7800d014204ec8038ebf00ce11b43f9909d04a6103c0928671013240ac04b8fc0801b02247c780a7001e13e454090070b4215a42c1902b00e2026400680731f820de46104071801e022405384f91502401c2d0856900e203448ab8fc106d630841ba9200814f003c2c080c8814302249bf800f0b4207041708356813f11d418684db06ed02667f084771fb1022604c80890342097204cc3770113022404ac4272699024e1d48f1e8113025404c867f0126387c002867f003e0cc480a8ddb013e0014044409f82de168204cc0991cca109c8ac83851c7502667c78099013e12e47ba409f884e456204cc4b9012a00140ba8099011300248ae80888133025400285a11bce05bc049409583a202541918e5c812b0c2c20691588103006403540798096574c0824047829a11a2022c769068100361d98047008a001406180a701d20bfc542800d03e64cba037c1ff015a1094b04817f070501a61c980cd07c5018e00285a080b70c74264844e8017088c0058463025901261718311017d010e1b6842108461964771829105ee0064004817d08fa1a94091403f8b02077a01ed42105f100ee21188e280570014177400f800a090c04786f1001e364419480d5091a0d3400c8415081a00ec015803f0eb200f40698444807f001400c8415081a00ec121800f05164f342e0808f0de236440ea82e303860ecc06a83dd2a4a073c14481bb22b61bf40bb803f0f762e143728b0e807f00640028415081a00ec0e1817700560bd40b983b319620e74647402b8032001420a840d0076090c007828b279a023c3788d91091a0574171807b0056070c08481bd0b3900ee002808f0de2090c0ae800f05c60a2c6c88329091a04348e893cd065a0252007c0050486023c246815d0de2003c17a804b0076063403d82ef124d00ee002808f0de2003c17a804b03aa00ec0028243011e003c07680d30de2035400c803f0eb2111201fc005048605740888019007d00ee002808f03620d34360830c801f0014121808f02ba1bc400c85ff00ee003c07383cf06aa046c0df8199032a170411a86f50076249414a906e80771bd400281c30766023c37880d500760a6437281c6807700140e183b3011e1bc406a803b0dca07347cf403b800a074c837400f800a06c4007803b229e4984676403b800a070c01d83cd07ea003c04786f1048605742ff8415081a06240ed81e503665124493864504ad00ee00780050386023c378801907ba1444294834501a6100a007c0050386090c0ae811100320f4c19481512bba00fa002c157000a03940d0929d22b200ec0284005800a055c01d83130026033c3eb800f1ad20cc466e400582ae00ec1898f85000a04f46b78013001e033a01dc20300d2006401d8157062648ac02d8043022e012450f833327761bec94e8ff101de01bc9fb81a680b7055c18980e525c204940ad813d0345010e0ab814302ae0c4c034922b00c60bec03a92c7008602ac6a38079027a016a03cc157060a495c89a846f026a479202dc20d02ae0c4c02d404380ea055c1898069041a02f4021831d027a016a034c063048602cc04c831305ca01a4963801a80d302cc12180b10d1e035c0a14063a236018c12180051f1d018e148922b00f2018c186840d02ae045c034407980f2018e189806308c2126c3bb4079861a02dc03c80f506ed01e604f80b710de058a00cc019018d01a6028868f253e050c17d86750901016e7ad92e1075e2f247c2405180d206840674019887209940ab81fb07a20f6c1eb80510032080430a8d65077613fc3578281081a04f4085808080a3099405080c68033099410082f700320fd41ff838117de062c3da8209041611fc02d815d00f20142040d57f0102288a0e3c6eb0559070e137808e822b0a3413540d98aaa1682064c5a1011d01fe03f815701b101fe03f83112732032203fc32d00fd0326188805e80ff032402785a100fe193424481150bfe057208ac1df03920b6407dc10d2b9e451a064c04f0442057406480770bfe212c226816d249604348e8944880ff47fc08a403784f601aa010c15f03ce16848ff802105ae56d403e80fb050500860f385a103be47fc264807f19ae1edc22691e9004205b411f810d05ce00dc1c9835f060a0fb203ec05f0622008c03e804f022b03dc24c407d8c1609e468f82c1079601f408a81de80bf16842c082d700be4f4a0dac28700460a2cb168a1c835b00240b882ee835305144c48f091d3e3bfc2b98ef68313055c12195dc8027004c0c4419b82aa1bec94e80131f0a0b74890406980d2066a0d1c31304d6080c147415581ca4a72077c06f09da1034293829701de1ac48f240f5884e045a06fd039208a12dc803401381be12cc1988f7a801f10340aa8389290a03d4009800f048d064e20f918683133ddc16e8f84830f12e425b8e6482eb38ec198902682c73e3c7ce84b706623dd450f8e1e82b713b4175929c828f061c64f81a9173905060e083a28263111c20b9166819b11040ef40bf819a02fc7ed83311fb902fe25a84b31fc9026e05f809b1dea12cc77d40f983d6384a04dc0bf01360cc477940f58a262ea2074c0e92546057c06cc04f24be183c2be93d302ba01dc06c846e80bf14540ae807700bd03a607a82d7240a15f42c08a4f24fe) (q (ReplayFast.packedGroup 6 0x5740168027001e008c224802f082a08b44c685b7033a09f429983350df2356a017c449000600b4013800b099e13540a5802f07964e6c398907f04bd008e005801b0d0601040af80d502ba04a4118802d001e009c00485ed2abe44b4011804d009603cc15e86b307660a8c14a81cd12b62574012402380820574094800b0bda006c341912d02be0474016800f004e043401a84cf045a008c0ce4035801617b4020815d023a006c0018027093200b40af810d02521a0c896814b005e008ea4583b3006608c4016800f004e0024aaf8020803701040ae8129023a057c019802d004e002c2f680350036008c02a912d2232182c1f482a7093101560ae811d02be00b401380550796346c21f810c80ab002c013802d02be057408e801b0252003c004819d005e06d409b86b305e64cdc1c882c480470574094815f004e002c2f6955f001e077c8ff91e903ba05b407d839b07420f041c58223003a008c0f1404784620e1a020c00b016a00d611883870067117c005401b80160b04026801b036900c670f8f7503e23e8a017c0270016003c0ce8023045900b6013800b0bda0bdc1a38329031e1acc0114027881a0eec165800b05de017c1aa81ff275602b2010c14700dd007699b92ae8037360c08640159f060054709800b001a02d400d801d001e00bc7ad401d8016003405a800f04620bfa00dc00b00be02a405a801b062204c400e83b30042506421e81b924ba437401182512be5008678a83c7004d00760058311016a0e1c005800f2832008c00e819d068e1ed4359401d87fe002ca0c805f016a003c01981488037006c7ad800f0016006c00e8311038a017c05a802102a60cbc01682ff285a077a016c29b283200c2010c00f0016006c00e8311038a017c26d809d016a0084016963d089a0a6a016d419087a425437a81a880430bfc98d81de803b017c2b080f8803700547bb801b001e002c188802d00d2136c00e802102be0214a8e40218016136c8ab8e2300da19a426a8e2f1e760df40af802102e100b600584db02be002c15b84db22ae388c007806b0016136c26a837d1e7601b43348e2f004305742ff8dff00421f8425040218c7a442c89d8cd50909006e005800f0042002c7bb801b02e23cec188800f00d200b405484d70426059442081df06ea0e5401983e51ed23d2c7c2834300820164919403387920ffc018c989028a1bd477f402d802a384a00dc00b001e006c010c0b505ae057c196807c8037002c1888015003a003c034801b02be027405484d7071a0154046401b801e002c188806900350076005822504461ea4673401b80162b840119377009a1a5c1a882830c1a032c88e835d1e7e3e1200acf770016003c041801b008e0074016815d02be005401882d700420cb4110824b006601f403f8697166500c6041815d00ee057c007915700620adc02693672a3a0dcc34b8455272100c67a5866900c2002c09d95e309dd005600a8f14805b005478a8083001600b420a840d0e4500b600d808305c6081c00e8f77005a003c017c23107c500b60848375072600b4af1802f00620adc9d48e911a7e02149a8401d803a0c32016c0671f89007600d80151eee0184041800b001e04ec188807309aa00d413b842702be01ec01682b71e76578c00e80910eba3d2c89d806706ea0d6c16d931d2202099a016c08302ba3c541258f4b00ba0dd4098802d00cd0176007845907c500d6005807309aa006c00a8f77001e06bc03d808f00ba0f8c1ba80871e4e3c8401a8066810f003c1f1837507ca002c26a83931f96021c033c061001604ec0334087abc600d46d780858d2e363a02ec00b09aa0c44030800f02760adc79d95e301221d6c84e801d03be0dd4043401d801604ec048875d22763c9c790801d05d2021402e8f2909f20b6c9388f2a811f020c78a80f7008501ee00a801b00e6455c78f407380160c44023801b002a3ddc0308083001e04ec16b80731e3e077c0108375072a3a547e5802f00cd01ce0078277223a109c0ae815f0242126408f81190262182c086912d263a10b2010c00b065a00cc188807f0ca2008200dc00f0036005478a808302ba057c2ff81ea802b005402381ed1eb5019e9f09232802b005401695e30062020c0078ed706c205a202fc1710015005600a8047801e006e0d6800a802b3e0c041815f03d23ddc76b80d500160c44030813b01221d7489d910b001e012c00a8023033a067c34f832d050e04540b08d671ed23cec2b6856b0c7a0ba412a84850b961d1c2758812802b002c1a1836506c23cec534826d0c7a18ec82c84d52021002e005800d00ce00541fc8223001e023c06c846f060a011c051801a802b002c006808f060a011c112811d09ea028c29c400b808e023c007800b043e0bdc1b1815c8017011c0ae807b011e003c00a840d00160d8a00ac04702ba14cc0478073002a057c047800f060a017c0444015808e0574047801502060c1404a4015808e08440ae807b0322023c0af800f002a09f410b4095808e023c901808880e3061c0ba404780e2023c02380e523aa01ce00d829080e3055402340678d1e019a023c0470285019e0478067001a0c140318047001e050c052857b036e4eb2033c0cf008f0abc047800f024d00361868f8f001a13440a0800d09ae136c7ce8e85008e3dd2006c089014e003423a8f8f08ee) (ReplayFast.packedGroup 6 0x69420f85d505523274218802929550016002800700d600640188b310096006400480a30bc600c45988413001615d4587400b806200645988af115ba018458140098012002ca988b0e801700c400c8b31077a00c400c817b166100260188019016d001e0028007001600240f3824108b608c421c846b08be2c44044805f0b06023c762400b801200cc0d5845b08722c4437e843b27262cfa004cb31078e05ea003c007086a0f1cb4d96a7175e028c3e5877f0012022c078812b2a62013462b4009878e2ebc3e490970f8e424cb4d80a3086a5a9c10f8241094e0c4400e80250ba252a44a08c2702ee002409580ff02220102004c00f00c9001e0eb8cb10b9a1ba4005886110ce00243bf87ff0ea6028c003842b085230640bb847102b206042b28801045207e437e854f006a007a003d0931962090400e8025000e0c44006835909ca07dc39280830cfe5512006d5310e22312c225805f032d002e0eb8cb10dd2173410f821d04824f74a22944f2792306420581770d3e47d4012800d000e019400781150bc6002c2a8878d025e1ff499a400f894e0c44388858b242e01fc2c84007800e0112006c1d719621ba49e493dd18321a7c8fa80250d461a84a278177130609041ac812b09ca009c37e87050e024a144168c4b0f26017c13480ff17ae1e3c138877f1e7601540fb400b80125a6c6908cf700fa323c0888c4b0d9e03f492b8c1929520092004d69b10c2424c6908cf700fa323c0888c4b048a2f5a002c00b044e0024007800500c60bbc007400585de13b42068981000a0044028819b095a4ee403b8cdd1ad200340394011881a02cc95283330639003e1138059016a001c73c40098016089c004800f00b2004405792570d9e02a2008d63f001f117c051800f053e178c20f821d004a174c02e807b1cf239fc3c484fd0b6257d2007c8d50d66103418e841912fd0026004840d0032089c120823122c2117c18686c50146020405e86af0356245c05d8f1e80130064004802500ba10e422f86fd01460284afa913880170904008800f005a0064211800900164eaca99845b046210e422f80a3189e31e40d5807d1e3e1e340ef839f07322722005c09f0f02116c84980190012117c051800b00fa315a016c0110059003e008800f005b00b4012809f0f1221b420f94451961003e00c80090846089c007913d005e02fc01e402f8116001c709400f80a200642118007044e090403380bf0072050c03a800f00d2038c59383a7005e01bc0534039857200ea017c24100720222016c435005a00fc051805b005d00fe0168435007e016e88d80e3059a089c0128099078605dc0488d80807f013421a84510baa25040bb8c57007e5a643d180b8807f009462083bd013100b6016845f014500b601684351a5e04446c0802f805a348422885d51282030405682a902ed00b68498781012e0092008c42708e600b4120802b05de00fc00880e500b61bec01780778df60bbc02880870a3a01e40c2405b811a14cc009401185de13b494e925700ee004402d403f8d9e4a1494e92570cf215fcb2c402d89da1034120802d000a030c04e811b259e5a8401f92a50e62029204ec0a3013a0134312822f17ca315c56e8c9c81870404245831c813b178c219822f21262f4404e8d21188a2b74645402d844e117c05185e3018600b4062800b17a210cc154909322da322a062c22f156d030e2088db700d50306620804d191d02860d585e32d2a0f9c131407999ba022c035402f814200ba00ec21f06aa0072017c02f0639000e0018078802b041c00a40bf8006265a003c007002902f600183f08177000c27040b980060c0a05bc443002902d60bc80148167000c20e408b81160052058c00301b502be001832a815b268400a40ab86020052054c4f70029029e09f8014814b000c47340a3800609aa050c0030fa5027e99f8014813b377c00a40999786005204bd193002900460018010812b55fc00a409180063722047c00327810236001929a810f37c400a40858006515a03fc003249d01f66e6801480f71bdc00a407780061af2039c8a5002901be00191ac80db000c8e64069800602ea033c00301810186193801480bf044c00a405d81ba005202cc003021501560a78014809b0c9400a404b93360052022c94b0089011e0998014803b0074177404584563da200dd11d003500a632b90c92b9a1f24370869f01aa1e0c01482fc803b000c03184ed000a103423793b929e604d494d801c804f0efc01340438ad20082020c907090500fe20680c48073001401f403786224e1a01ac31123f900ce08a8b408063000c057402f800601d4965402d833a078437a89251dbd009e10d83e71ba1003e001800e804754cc1a181c70dea08c47d44021828e3c7a00ec3110335006e2808015800600e2007c40701750036027838e8017178c0d5817f0b9e0ce41f380452c121c5c1314003801e009c0058033005a000c006830d223605740af8043003647ec00a84d5279a0e5c01b4015804e000c006815f02ba006cb208533003a00c400a401d865a052a00dd55f001e009c0048033005a000c006815f00860d6401040038066011c00d804102ba04a40af8033005a009c00585ed2abe003c001802303be47fc8f481dd02da03ec224822302d60f0400e86f5049a060a011c00b00361a0c001804102be))) (q (ReplayFast.packedGroup 4 0x252006c00d000e000c1ff802302ed0036a0c80068007001c11881e700060674005800d000d000e00580070006003600a8e1e8007003400180a3000e0f240f3945b03fa32bc021400383ce001c210935b001a000ca2d91e9211a043c0104003802e0d9c003842126b600340f3945b23d2006400180108033001c1bd800b11060e9c1874017800e10849ad800d03ce0b1ca2d800323d200462138005001602ac0e986b31cde37d40f68e8e801b004400693b50116002cabd825300e23952008c00d1f32001c21081e700224d6c00b812504a619c469d89ab0111005e38a858301110046003800d07660f54007c08b15e2064c5f2400d8016079c006877b04310036005800d00a60862006c1e72b7200da005c00703ae00140058b9b000a002c9d58ade8017001c2208caf2636005c0f38231087200242c18291081a0dc4011800d010a264c1cc91150015003627f9267001708c400b84730d6659ac0588e9a80130994003c005000e00245cd800f001a2b7c005821f08525a9c030833512b624745af400f800a00245cd800d0d1205da006c00500122e32005c005171a059c5874009801244740544009800e015c0048b3f02ce006c05b8add161d002600380571661001e39c8007034a01846134007800e54cc0bb4007800e06945f24007878e) (q (ReplayFast.packedGroup 3 0x14003803114fd001e0028adf000201ac0028007014600241178b9a8013001401280970f061e243e4886d2c962e140268b6f169e1b3caa68570800f001409c802b004a2e1402e8431077a2572001c08100030034003800307fe079c0048013263632bc00083111d4e0044239806c80030024031808b000e004c65780090006002c2c0800101d6005c04d4001800e004c65780090b02160c00183ff0016038400b8001002a1c6400783d50091005e00380130882423c34740158116002c70b40138022002400580150622022c0288cdd009e072c196802f030a004a00ac00d0006002c00381e703be08c404940118016) (ReplayFast.packedGroup 0 0x804700050006000806a8007000c0028b8d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37906 : (runProg 6 (evenMask 217) (s37906,get4 s37906 0) p37906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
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
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h44 h56 h60 h62 h64 h80 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,Z7736,(R u1 Z3 1)⟩,⟨Z599,(R (R Z4780 u56 56) u120 120),Z599,Z599⟩,⟨(R u93 Z1491 93),Z5437,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),Z6758,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z931,(R Z4937 u20 20),Z931,Z931⟩,⟨Z1734,(R Z5633 u106 106),Z1734,Z1734⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6943 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z292,(R Z4228 u106 106),Z292,Z292⟩,⟨Z1148,Z5096,Z1148,Z1148⟩,⟨Z1930,Z6058,Z1930,Z1930⟩,⟨(R u60 Z3003 60),(R Z7270 u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z475,Z4535,Z475,Z475⟩,⟨Z1381,Z5249,Z1381,Z1381⟩,⟨Z2224,Z6362,Z2224,Z2224⟩,⟨Z3451,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z7754,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4806 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5474 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),Z6797,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,(R (R Z4036 u56 56) u120 120),Z176,Z176⟩,⟨Z984,Z4979,Z984,Z984⟩,⟨(R Z1788 u39 39),(R (R Z5698 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 Z2742 62),Z7055,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z332,Z4318,Z332,Z332⟩,⟨(R u24 Z1203 24),Z5129,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1971 u104 104),Z6134,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7324 u104 104),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4603,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1403,(R Z5313 u20 20),Z1403,Z1403⟩,⟨(R (R Z2292 u106 106) u124 124),Z6442,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3500,(R (R Z7481 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R (R Z7781 u44 44) u64 64),(R u1 Z45 1)⟩,⟨Z724,(R Z4842 u106 106),Z724,Z724⟩,⟨(R u93 Z1582 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z6851,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z192,(R (R Z4108 u56 56) u120 120),Z192,Z192⟩,⟨(R Z1038 u88 88),(R (R Z5017 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1831,(R (R Z5775 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R Z7145 u44 44) u104 104),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z357,Z4374,Z357,Z357⟩,⟨Z1304,(R (R Z5179 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2043,(R Z6206 u44 44),Z2043,Z2043⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7406 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z543,(R (R Z4679 u56 56) u120 120),Z543,Z543⟩,⟨Z1425,(R (R Z5345 u20 20) u106 106),Z1425,Z1425⟩,⟨Z2329,(R Z6574 u44 44),Z2329,Z2329⟩,⟨Z3591,(R Z7596 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R (R Z7811 u64 64) u104 104),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4905 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5591 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z6870,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z4166,Z267,Z267⟩,⟨(R u24 Z1108 24),(R Z5073 u20 20),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1867 u104 104),Z5978,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2946,(R (R Z7200 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z406,Z4451,Z406,Z406⟩,⟨Z1347,Z5222,Z1347,Z1347⟩,⟨(R Z2158 u44 44),(R (R Z6310 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3355,(R (R Z7441 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z562,Z4753,Z562,Z562⟩,⟨(R Z1463 u124 124),(R (R (R Z5386 u20 20) u56 56) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2386 45),(R (R Z6649 u44 44) u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3644,(R Z7704 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R (R Z7741 u44 44) u104 104),(R u1 Z9 1)⟩,⟨Z606,(R Z4788 u20 20),Z606,Z606⟩,⟨(R (R u93 Z1499 93) u125 125),Z5445,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2505 49),(R Z6771 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z152,Z4002,Z152,Z152⟩,⟨Z936,(R Z4941 u20 20),Z936,Z936⟩,⟨Z1750,Z5654,Z1750,Z1750⟩,⟨(R (R Z2676 u120 120) u124 124),Z6956,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z296,(R Z4254 u20 20),Z296,Z296⟩,⟨(R u24 Z1158 24),Z5106,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,(R Z6074 u44 44),Z1940,Z1940⟩,⟨(R u127 Z3037 127),Z7280,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z483,Z4553,Z483,Z483⟩,⟨Z1385,(R Z5261 u106 106),Z1385,Z1385⟩,⟨Z2235,Z6382,Z2235,Z2235⟩,⟨Z3458,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7760,(R u65 Z32 65)⟩,⟨(R Z692 u16 16),Z4815,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R Z6831 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z180,Z4066,Z180,Z180⟩,⟨Z1017,(R Z4984 u106 106),Z1017,Z1017⟩,⟨(R u103 Z1798 103),Z5719,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2770,(R (R Z7072 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z336 103),Z4327,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5139,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7372 u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z518,(R Z4650 u106 106),Z518,Z518⟩,⟨Z1408,(R Z5318 u20 20),Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R Z6506 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3545,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R Z7795 u64 64),(R u65 Z65 65)⟩,⟨(R Z748 u16 16),(R Z4852 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5537,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2554 113),(R (R Z6856 u44 44) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4130,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z5043 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R (R Z5803 u56 56) u120 120),Z1846,Z1846⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7171 u64 64),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4403,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1323,(R Z5196 u20 20),Z1323,Z1323⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z6234 u16 16) u80 80),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z3320,(R (R Z7413 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z547,Z4733,Z547,Z547⟩,⟨Z1440,(R Z5353 u20 20),Z1440,Z1440⟩,⟨(R u45 Z2333 45),Z6590,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3615,(R Z7609 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R Z7820 u44 44),(R u1 Z102 1)⟩,⟨(R Z905 u20 20),Z4911,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6882 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,(R (R Z4175 u56 56) u120 120),Z277,Z277⟩,⟨Z1128,(R Z5078 u20 20),Z1128,Z1128⟩,⟨(R u45 Z1879 45),(R Z6002 u44 44),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7248,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4474,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z5228 u106 106),Z1354,Z1354⟩,⟨Z2189,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2189,Z2189⟩,⟨Z3375,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z567,Z4757,Z567,Z567⟩,⟨(R u29 Z1469 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6674,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3653,(R Z7709 u104 104),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7745 u104 104),(R u65 Z20 65)⟩,⟨(R Z613 u80 80),(R Z4794 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1503 29),Z5455,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4015,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z960 u20 20),(R (R (R Z4948 u20 20) u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1759 u106 106),Z5667,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7009 u44 44) u104 104),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z300,(R Z4270 u20 20),Z300,Z300⟩,⟨Z1192,(R (R Z5111 u56 56) u120 120),Z1192,Z1192⟩,⟨Z1949,Z6090,Z1949,Z1949⟩,⟨(R u127 Z3044 127),(R (R Z7296 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z496,(R (R Z4575 u56 56) u120 120),Z496,Z496⟩,⟨Z1391,(R (R Z5273 u56 56) u120 120),Z1391,Z1391⟩,⟨(R Z2240 u111 111),Z6410,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3467,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R Z7771 u104 104),(R u1 Z37 1)⟩,⟨Z696,(R (R Z4822 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1554 29),Z5512,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R Z6841 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z184,Z4083,Z184,Z184⟩,⟨Z1024,Z4996,Z1024,Z1024⟩,⟨Z1818,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1818,Z1818⟩,⟨(R Z2783 u120 120),(R (R Z7079 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z343,Z4336,Z343,Z343⟩,⟨Z1254,(R (R Z5144 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u103 Z2019 103),Z6170,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z3242 127),Z7383,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z530,(R Z4656 u106 106),Z530,Z530⟩,⟨Z1412,(R Z5330 u20 20),Z1412,Z1412⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6542 u44 44),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3563,(R Z7524 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R (R Z7800 u44 44) u104 104),(R u65 Z69 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4864 u56 56) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1606,(R (R Z5555 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R Z6860 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4139,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z5061,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,(R (R (R Z5843 u56 56) u106 106) u120 120),Z1853,Z1853⟩,⟨Z2893,(R (R Z7189 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z375 u16 16),Z4426,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1335,Z5208,Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z6258,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3331,(R (R Z7418 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z554,Z4737,Z554,Z554⟩,⟨Z1445,(R (R Z5366 u20 20) u106 106),Z1445,Z1445⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6606 u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3620,(R Z7689 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R Z7830 u44 44),(R u65 Z116 65)⟩,⟨Z920,Z4922,Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z284,Z4202,Z284,Z284⟩,⟨Z1140,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z6018,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7254,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z455,(R (R Z4498 u56 56) u120 120),Z455,Z455⟩,⟨Z1358,Z5236,Z1358,Z1358⟩,⟨(R Z2210 u44 44),(R (R Z6329 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3390,(R (R Z7450 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4769,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1477 29),Z5422,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6716 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3675,(R Z7716 u44 44),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7749 u44 44),(R u65 Z24 65)⟩,⟨Z618,Z4801,Z618,Z618⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5460 u56 56) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2513 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z4031,Z172,Z172⟩,⟨Z969,Z4968,Z969,Z969⟩,⟨(R Z1763 u106 106),(R (R Z5676 u56 56) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2720 113),Z7028,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,(R (R Z4288 u20 20) u106 106),Z328,Z328⟩,⟨(R Z1197 u88 88),(R Z5120 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,Z6114,Z1967,Z1967⟩,⟨(R u60 Z3061 60),(R (R Z7302 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z506,(R Z4596 u106 106),Z506,Z506⟩,⟨Z1396,(R Z5292 u106 106),Z1396,Z1396⟩,⟨Z2277,Z6426,Z2277,Z2277⟩,⟨Z3493,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R (R Z7775 u64 64) u104 104),(R u1 Z41 1)⟩,⟨(R Z719 u80 80),Z4833,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),Z5523,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z6846,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z188,Z4099,Z188,Z188⟩,⟨Z1031,Z5006,Z1031,Z1031⟩,⟨Z1824,(R Z5754 u106 106),Z1824,Z1824⟩,⟨Z2787,(R Z7099 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z347,(R (R Z4353 u56 56) u120 120),Z347,Z347⟩,⟨(R u93 Z1287 93),(R Z5158 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6190,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7401 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z537,Z4674,Z537,Z537⟩,⟨(R u60 Z1417 60),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2322 109),Z6558,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3572,Z7585,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7805 u104 104),Z88⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4885 u56 56) u106 106) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5572,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z6864 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z256,Z4147,Z256,Z256⟩,⟨Z1091,(R Z5066 u106 106),Z1091,Z1091⟩,⟨Z1860,Z5962,Z1860,Z1860⟩,⟨(R u113 Z2933 113),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4442 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1342,Z5213,Z1342,Z1342⟩,⟨(R Z2133 u106 106),(R (R Z6294 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3341,(R (R Z7435 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z558,(R Z4744 u106 106),Z558,Z558⟩,⟨Z1453,(R Z5373 u20 20),Z1453,Z1453⟩,⟨(R u109 Z2359 109),(R Z6622 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3637,(R Z7696 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3986 u20 20),(R Z7841 u64 64),(R u65 Z126 65)⟩,⟨Z924,Z4926,Z924,Z924⟩,⟨Z1725,(R Z5618 u106 106),Z1725,Z1725⟩,⟨(R u113 Z2615 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z288,Z4214,Z288,Z288⟩,⟨(R Z1144 u88 88),Z5091,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7265 u44 44) u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z469,(R Z4527 u106 106),Z469,Z469⟩,⟨Z1369,Z5241,Z1369,Z1369⟩,⟨(R Z2214 u44 44),(R (R Z6342 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3427,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4773,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6749 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3696,(R Z7731 u64 64),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7738,(R u1 Z4 1)⟩,⟨Z600,(R Z4784 u20 20),Z600,Z600⟩,⟨(R u93 Z1493 93),Z5438,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2494 49),Z6761,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z141,Z3994,Z141,Z141⟩,⟨Z932,(R Z4938 u20 20),Z932,Z932⟩,⟨Z1735,(R (R (R Z5634 u56 56) u106 106) u120 120),Z1735,Z1735⟩,⟨Z2664,(R (R Z6944 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z293,Z4235,Z293,Z293⟩,⟨(R u24 Z1149 24),(R (R Z5098 u56 56) u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1931,Z6062,Z1931,Z1931⟩,⟨(R u60 Z3007 60),(R (R Z7271 u64 64) u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z476,(R (R Z4537 u56 56) u120 120),Z476,Z476⟩,⟨Z1382,(R Z5251 u106 106),Z1382,Z1382⟩,⟨Z2225,Z6366,Z2225,Z2225⟩,⟨Z3452,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,Z7755,(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4809 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),(R Z6810 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z4051,Z177,Z177⟩,⟨Z985,Z4980,Z985,Z985⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R u62 Z2751 62),Z7057,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u103 Z333 103),Z4319,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1204 24),(R Z5131 u106 106),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1972 u104 104),(R Z6138 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7343,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),Z4604,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1404,(R Z5314 u20 20),Z1404,Z1404⟩,⟨(R (R Z2294 u106 106) u124 124),Z6494,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3501,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,Z7782,(R u65 Z62 65)⟩,⟨(R Z745 u16 16),Z4844,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5533,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2551 113),Z6853,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z193,Z4123,Z193,Z193⟩,⟨(R Z1040 u88 88),Z5023,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1834,(R Z5796 u106 106),Z1834,Z1834⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R Z7148 u104 104),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4378,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1307,(R (R Z5183 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2045,Z6210,Z2045,Z2045⟩,⟨Z3317,(R (R Z7408 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z544,(R (R Z4680 u56 56) u120 120),Z544,Z544⟩,⟨(R u60 Z1426 60),(R Z5347 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),Z6578,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3596,(R Z7597 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R Z7812 u104 104),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4908,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5593,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z6872,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,Z4167,Z270,Z270⟩,⟨(R u24 Z1111 24),(R Z5074 u20 20),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1869 u104 104),Z5990,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u60 Z2949 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5223,Z1348,Z1348⟩,⟨(R Z2159 u44 44),(R (R Z6313 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3357,(R (R Z7442 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z563,Z4754,Z563,Z563⟩,⟨(R Z1464 u124 124),(R (R Z5398 u20 20) u106 106),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2395 45),Z6654,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3645,(R (R Z7705 u44 44) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R Z7742 u104 104),(R u1 Z11 1)⟩,⟨Z607,(R Z4789 u20 20),Z607,Z607⟩,⟨Z1500,(R Z5447 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6773,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z159,Z4006,Z159,Z159⟩,⟨(R Z957 u20 20),(R Z4942 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1751,(R Z5656 u106 106),Z1751,Z1751⟩,⟨(R Z2677 u120 120),Z6982,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z297,(R Z4256 u20 20),Z297,Z297⟩,⟨Z1186,(R Z5108 u106 106),Z1186,Z1186⟩,⟨Z1943,Z6078,Z1943,Z1943⟩,⟨(R u127 Z3038 127),(R Z7282 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z486,Z4555,Z486,Z486⟩,⟨Z1388,Z5262,Z1388,Z1388⟩,⟨(R Z2236 u111 111),Z6386,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3460,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R Z7768 u64 64),(R u65 Z34 65)⟩,⟨(R Z693 u16 16),Z4817,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z4070,Z181,Z181⟩,⟨Z1018,Z4986,Z1018,Z1018⟩,⟨(R u103 Z1808 103),(R (R Z5721 u56 56) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2779,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z340,Z4330,Z340,Z340⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R Z5141 u106 106),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R Z1976 u104 104),Z6154,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7373 u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,(R Z4651 u106 106),Z519,Z519⟩,⟨Z1409,(R (R Z5320 u20 20) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z6518,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3546,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R (R Z7797 u44 44) u104 104),(R u65 Z66 65)⟩,⟨Z767,Z4854,Z767,Z767⟩,⟨(R u93 Z1593 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),(R Z6857 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4134,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),(R (R Z5047 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,(R (R Z5807 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u127 Z2831 127),(R (R Z7173 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z366,(R (R Z4406 u56 56) u120 120),Z366,Z366⟩,⟨Z1327,(R Z5197 u20 20),Z1327,Z1327⟩,⟨(R (R Z2055 u39 39) u56 56),Z6238,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3323,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z548,Z4734,Z548,Z548⟩,⟨Z1441,(R Z5354 u20 20),Z1441,Z1441⟩,⟨(R u45 Z2334 45),Z6594,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3616,(R (R Z7611 u64 64) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R Z7821 u44 44),(R u1 Z103 1)⟩,⟨(R Z906 u20 20),(R Z4914 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5602,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,(R (R Z4176 u56 56) u120 120),Z281,Z281⟩,⟨Z1131,(R Z5079 u20 20),Z1131,Z1131⟩,⟨(R u45 Z1880 45),Z6006,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7249 u104 104),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4486 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨Z2204,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2204,Z2204⟩,⟨Z3382,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z568,Z4758,Z568,Z568⟩,⟨(R u29 Z1471 29),Z5418,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6677,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3656,(R Z7710 u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7746 u104 104),(R u65 Z21 65)⟩,⟨(R Z614 u80 80),(R (R (R Z4795 u20 20) u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5457 u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2510 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4016,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z962,Z4955,Z962,Z962⟩,⟨(R Z1760 u106 106),(R (R Z5668 u56 56) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2682 49),(R Z7011 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,(R Z4274 u20 20),Z308,Z308⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨Z1956,Z6094,Z1956,Z1956⟩,⟨(R Z3049 u124 124),(R (R Z7298 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z497,(R (R Z4576 u56 56) u120 120),Z497,Z497⟩,⟨Z1392,(R Z5278 u106 106),Z1392,Z1392⟩,⟨(R Z2241 u111 111),Z6414,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3488,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R Z7772 u104 104),(R u1 Z38 1)⟩,⟨Z714,Z4827,Z714,Z714⟩,⟨(R u29 Z1555 29),(R Z5514 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),Z6842,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z185,Z4087,Z185,Z185⟩,⟨Z1025,Z4997,Z1025,Z1025⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7080 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4342 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),Z5148,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2022 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z3246 127),(R Z7387 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z531,(R (R (R Z4658 u56 56) u106 106) u120 120),Z531,Z531⟩,⟨Z1413,(R (R Z5333 u20 20) u106 106),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6546,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3566,(R Z7565 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R (R Z7801 u44 44) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4869 u106 106),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5566 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2574,(R Z6861 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z244,Z4142,Z244,Z244⟩,⟨(R u93 Z1082 93),Z5062,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,(R (R Z5853 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2921 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4427,Z380,Z380⟩,⟨Z1336,Z5209,Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R Z6262 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3333,(R (R Z7419 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z555,Z4738,Z555,Z555⟩,⟨Z1447,(R Z5367 u20 20),Z1447,Z1447⟩,⟨(R u45 Z2338 45),(R Z6610 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3632,Z7692,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3975,(R (R Z7831 u44 44) u64 64),(R u65 Z117 65)⟩,⟨Z921,Z4923,Z921,Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,Z4203,Z285,Z285⟩,⟨Z1141,Z5088,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6022,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7257 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z459,Z4514,Z459,Z459⟩,⟨Z1359,Z5237,Z1359,Z1359⟩,⟨(R Z2211 u44 44),(R (R Z6330 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3393,(R (R Z7451 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4770,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5424 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2473,(R Z6723 u104 104),Z2473,Z2473⟩,⟨Z3689,Z7720,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7750 u44 44),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4802,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5464,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z173,Z4032,Z173,Z173⟩,⟨Z970,(R Z4972 u106 106),Z970,Z970⟩,⟨Z1765,(R Z5688 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2726 113),(R Z7030 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z329,(R (R (R Z4298 u20 20) u56 56) u120 120),Z329,Z329⟩,⟨(R Z1198 u88 88),Z5121,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨(R u60 Z3067 60),(R (R Z7304 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4599,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1400,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1400,Z1400⟩,⟨Z2286,Z6430,Z2286,Z2286⟩,⟨Z3495,(R (R Z7477 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R Z7776 u44 44),(R u1 Z42 1)⟩,⟨(R Z720 u80 80),(R (R Z4834 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5525 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R Z6847 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z189,Z4104,Z189,Z189⟩,⟨Z1035,(R (R Z5008 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1825,(R (R Z5757 u56 56) u120 120),Z1825,Z1825⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),Z7105,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z353,(R (R Z4354 u56 56) u120 120),Z353,Z353⟩,⟨(R u93 Z1292 93),Z5159,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6194,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z539,Z4676,Z539,Z539⟩,⟨Z1419,(R Z5341 u20 20),Z1419,Z1419⟩,⟨(R u109 Z2324 109),Z6562,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3575,(R Z7589 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R Z7806 u104 104),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4890 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),(R (R Z5573 u56 56) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2578 49),(R Z6865 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z261,Z4151,Z261,Z261⟩,⟨Z1095,Z5067,Z1095,Z1095⟩,⟨Z1864,Z5966,Z1864,Z1864⟩,⟨(R u113 Z2934 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4443 u106 106),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1344,(R Z5215 u106 106),Z1344,Z1344⟩,⟨Z2155,(R (R Z6298 u16 16) u80 80),Z2155,Z2155⟩,⟨Z3351,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z559,(R (R Z4747 u56 56) u120 120),Z559,Z559⟩,⟨Z1456,(R (R Z5375 u20 20) u106 106),Z1456,Z1456⟩,⟨(R u109 Z2364 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3639,(R Z7697 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3988 u20 20),(R Z7842 u64 64),(R u65 Z127 65)⟩,⟨Z926,(R Z4930 u106 106),Z926,Z926⟩,⟨Z1729,Z5619,Z1729,Z1729⟩,⟨(R u113 Z2616 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z4219,Z289,Z289⟩,⟨(R Z1145 u88 88),Z5092,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1925,(R (R Z6042 u16 16) u80 80),Z1925,Z1925⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7266 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z470,Z4530,Z470,Z470⟩,⟨Z1370,Z5242,Z1370,Z1370⟩,⟨Z2217,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2217,Z2217⟩,⟨Z3432,(R (R Z7455 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z593,Z4775,Z593,Z593⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6754,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3707,(R Z7732 u64 64),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,Z7739,(R u1 Z6 1)⟩,⟨Z601,(R Z4785 u20 20),Z601,Z601⟩,⟨(R u93 Z1494 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2495 49),Z6769,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z148,Z3998,Z148,Z148⟩,⟨Z933,(R Z4939 u20 20),Z933,Z933⟩,⟨Z1736,(R (R Z5639 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2670,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z294,(R (R Z4238 u56 56) u120 120),Z294,Z294⟩,⟨(R u24 Z1154 24),Z5102,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1936,Z6066,Z1936,Z1936⟩,⟨(R u60 Z3008 60),(R Z7272 u44 44),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z477,(R (R Z4538 u56 56) u120 120),Z477,Z477⟩,⟨Z1383,(R (R Z5254 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2229,(R Z6374 u44 44),Z2229,Z2229⟩,⟨Z3454,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,Z7757,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4813,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5489 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),Z6812,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,(R Z4060 u20 20),Z178,Z178⟩,⟨Z986,Z4981,Z986,Z986⟩,⟨(R Z1791 u39 39),(R (R Z5713 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u62 Z2754 62),Z7066,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z334,Z4322,Z334,Z334⟩,⟨(R u24 Z1209 24),Z5133,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1973 u104 104),(R Z6142 u44 44),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7345 u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4607 u56 56) u120 120),Z512,Z512⟩,⟨Z1406,(R Z5316 u20 20),Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6498,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3505,(R (R Z7484 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R Z7786 u64 64),(R u65 Z63 65)⟩,⟨(R Z746 u16 16),(R (R Z4845 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5535 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z6854,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4126 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1041 u88 88),(R (R Z5025 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,(R Z5797 u106 106),Z1837,Z1837⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7157 u44 44) u64 64),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z360,Z4386,Z360,Z360⟩,⟨Z1321,(R Z5194 u20 20),Z1321,Z1321⟩,⟨Z2048,Z6218,Z2048,Z2048⟩,⟨Z3318,(R (R Z7409 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z545,(R (R Z4693 u56 56) u120 120),Z545,Z545⟩,⟨(R u60 Z1429 60),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),Z6582,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3613,(R (R Z7605 u44 44) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7818 u44 44),(R u1 Z100 1)⟩,⟨Z883,Z4909,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5594 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6873 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z275,Z4171,Z275,Z275⟩,⟨Z1114,(R Z5075 u20 20),Z1114,Z1114⟩,⟨(R Z1870 u104 104),Z5994,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 Z2952 62),(R Z7219 u104 104),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4454 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5224,Z1349,Z1349⟩,⟨(R Z2160 u44 44),(R (R Z6314 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3359,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z564,Z4755,Z564,Z564⟩,⟨(R Z1465 u124 124),(R (R (R (R Z5399 u20 20) u56 56) u106 106) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2435,Z6658,Z2435,Z2435⟩,⟨Z3649,(R Z7706 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R Z7743 u104 104),(R u1 Z18 1)⟩,⟨Z611,(R Z4790 u20 20),Z611,Z611⟩,⟨(R u29 Z1501 29),Z5449,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z162 u20 20),Z4007,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z958 u20 20),(R (R Z4945 u20 20) u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1754,Z5657,Z1754,Z1754⟩,⟨(R Z2678 u124 124),(R Z6984 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z298,(R Z4258 u20 20),Z298,Z298⟩,⟨Z1187,Z5109,Z1187,Z1187⟩,⟨Z1946,Z6082,Z1946,Z1946⟩,⟨(R u127 Z3042 127),Z7284,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z488,Z4556,Z488,Z488⟩,⟨Z1389,(R (R Z5264 u56 56) u120 120),Z1389,Z1389⟩,⟨(R Z2237 u111 111),Z6390,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3462,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R (R Z7769 u44 44) u104 104),Z35⟩,⟨(R Z694 u16 16),(R Z4819 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1552 u126 126),Z5509,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2524 49),Z6839,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z4078,Z182,Z182⟩,⟨Z1019,(R (R Z4987 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u103 Z1809 103),(R Z5732 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7077 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4332,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),Z5142,(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨(R u103 Z2015 103),Z6158,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7374 u104 104),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z522,(R Z4654 u106 106),Z522,Z522⟩,⟨Z1410,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z6534,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3547,Z7512,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R (R Z7798 u44 44) u104 104),(R u65 Z67 65)⟩,⟨(R Z771 u80 80),(R (R Z4855 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5547 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2556 113),(R Z6858 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4136,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z5058,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R Z5838 u106 106),Z1848,Z1848⟩,⟨(R u103 Z2832 103),(R Z7180 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4408 u56 56) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1329,(R Z5199 u20 20),Z1329,Z1329⟩,⟨(R Z2056 u56 56),Z6242,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3325,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z550,(R Z4735 u20 20),Z550,Z550⟩,⟨Z1442,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1442,Z1442⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6598 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3618,Z7618,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R (R Z7822 u44 44) u64 64),(R u1 Z104 1)⟩,⟨(R Z907 u20 20),Z4915,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z4194,Z282,Z282⟩,⟨Z1138,(R (R Z5081 u20 20) u106 106),Z1138,Z1138⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6010,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z2962 60),(R Z7250 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4487 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨Z2207,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2207,Z2207⟩,⟨Z3385,(R (R Z7447 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z573,(R Z4761 u106 106),Z573,Z573⟩,⟨(R u29 Z1473 29),Z5420,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6690,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3671,(R Z7712 u44 44),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R (R Z7747 u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R Z616 u80 80),Z4799,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1505 29),Z5458,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4023 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z967,Z4957,Z967,Z967⟩,⟨Z1761,Z5674,Z1761,Z1761⟩,⟨(R u113 Z2708 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z321,(R Z4276 u20 20),Z321,Z321⟩,⟨(R Z1195 u88 88),Z5117,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1957,Z6106,Z1957,Z1957⟩,⟨(R u60 Z3054 60),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z499,(R Z4594 u106 106),Z499,Z499⟩,⟨Z1394,Z5279,Z1394,Z1394⟩,⟨Z2273,(R Z6418 u104 104),Z2273,Z2273⟩,⟨Z3489,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R Z7773 u104 104),(R u1 Z39 1)⟩,⟨Z715,Z4829,Z715,Z715⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),Z6843,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z186,Z4088,Z186,Z186⟩,⟨Z1029,(R (R Z4998 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1821,(R (R Z5739 u56 56) u120 120),Z1821,Z1821⟩,⟨(R Z2785 u126 126),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4343 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),(R Z5150 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6178,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u127 Z3255 127),(R Z7396 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z535,(R (R (R Z4659 u56 56) u106 106) u120 120),Z535,Z535⟩,⟨Z1414,(R Z5334 u20 20),Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6550,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3569,Z7578,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4872 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,(R Z5567 u106 106),Z1639,Z1639⟩,⟨Z2575,(R (R Z6862 u64 64) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z247,Z4143,Z247,Z247⟩,⟨(R u93 Z1083 93),Z5063,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,Z5954,Z1858,Z1858⟩,⟨(R u113 Z2927 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4435,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1337,Z5210,Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z6270,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3337,(R (R Z7420 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z556,Z4739,Z556,Z556⟩,⟨Z1450,(R Z5368 u20 20),Z1450,Z1450⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6614 u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3633,Z7693,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,Z7833,(R u65 Z118 65)⟩,⟨Z922,Z4924,Z922,Z922⟩,⟨Z1712,Z5612,Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z4206,Z286,Z286⟩,⟨(R Z1142 u88 88),Z5089,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6030,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7259,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z460,Z4519,Z460,Z460⟩,⟨Z1360,Z5238,Z1360,Z1360⟩,⟨(R Z2212 u44 44),(R (R Z6334 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3417,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z589 u44 44),Z4771,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1484 93),Z5425,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6726,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨Z3690,(R Z7722 u64 64),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7751 u44 44),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4803,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5466 u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2515 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z174,(R (R Z4034 u56 56) u120 120),Z174,Z174⟩,⟨Z979,Z4974,Z979,Z979⟩,⟨(R Z1786 u39 39),(R (R (R Z5689 u56 56) u106 106) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2731 u125 125),(R (R Z7038 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u103 Z330 103),Z4314,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1199 u88 88),Z5122,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z6126,Z1969,Z1969⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7305 u16 16) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z508 u106 106),Z4600,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1401,(R (R Z5299 u56 56) u120 120),Z1401,Z1401⟩,⟨(R (R Z2289 u106 106) u124 124),Z6434,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3496,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R Z7778 u44 44),(R u1 Z43 1)⟩,⟨(R Z721 u80 80),Z4838,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),Z5526,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6848 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z190,(R (R Z4106 u56 56) u120 120),Z190,Z190⟩,⟨(R Z1036 u88 88),(R Z5014 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,(R Z5769 u106 106),Z1828,Z1828⟩,⟨(R (R Z2809 u56 56) u63 63),Z7126,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z354,(R (R Z4355 u56 56) u120 120),Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6198,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z541,(R (R Z4677 u56 56) u120 120),Z541,Z541⟩,⟨(R u60 Z1420 60),(R Z5342 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2326 109),(R Z6566 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3579,(R Z7590 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R (R Z7807 u64 64) u104 104),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4894 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5577 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z262,Z4155,Z262,Z262⟩,⟨(R u24 Z1096 24),Z5068,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1865 u104 104),(R (R Z5970 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2939 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4446,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1345,Z5216,Z1345,Z1345⟩,⟨Z2156,(R (R Z6306 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3352,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z560,Z4751,Z560,Z560⟩,⟨(R Z1461 u124 124),(R (R (R Z5378 u20 20) u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6630 u44 44),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3641,Z7699,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R Z7852 u64 64),(R u65 Z128 65)⟩,⟨Z927,Z4931,Z927,Z927⟩,⟨Z1730,(R (R Z5621 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u113 Z2617 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,(R Z4226 u106 106),Z290,Z290⟩,⟨Z1146,Z5093,Z1146,Z1146⟩,⟨Z1927,Z6046,Z1927,Z1927⟩,⟨Z2999,(R Z7267 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z471,Z4531,Z471,Z471⟩,⟨Z1375,(R (R Z5243 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2219,Z6350,Z2219,Z2219⟩,⟨Z3433,(R (R Z7456 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z594,(R Z4777 u106 106),Z594,Z594⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6755,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3708,(R Z7733 u104 104),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R Z7740 u64 64),(R u1 Z8 1)⟩,⟨Z605,(R Z4786 u20 20),Z605,Z605⟩,⟨(R u93 Z1496 93),Z5443,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2497 49),Z6770,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z150,Z3999,Z150,Z150⟩,⟨Z934,(R Z4940 u20 20),Z934,Z934⟩,⟨Z1737,(R (R Z5643 u56 56) u120 120),Z1737,Z1737⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6951 u104 104),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z295,(R (R Z4239 u56 56) u120 120),Z295,Z295⟩,⟨(R u24 Z1155 24),Z5104,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1937,(R Z6070 u104 104),Z1937,Z1937⟩,⟨(R u60 Z3009 60),Z7278,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z478,(R (R Z4539 u56 56) u120 120),Z478,Z478⟩,⟨Z1384,Z5259,Z1384,Z1384⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨Z3456,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7758 u64 64),(R u65 Z31 65)⟩,⟨Z671,Z4814,Z671,Z671⟩,⟨(R u93 Z1531 93),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6830,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,Z4062,Z179,Z179⟩,⟨Z988,Z4982,Z988,Z988⟩,⟨(R u103 Z1796 103),(R Z5718 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2757 u56 56),(R (R Z7069 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u103 Z335 103),Z4326,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1215 24),(R (R Z5134 u56 56) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z1974 u104 104),Z6146,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7354 u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z513,(R (R Z4608 u56 56) u120 120),Z513,Z513⟩,⟨Z1407,(R Z5317 u20 20),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R Z6502 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3506,(R (R Z7486 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7788,(R u65 Z64 65)⟩,⟨(R Z747 u16 16),Z4850,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),Z5536,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),(R Z6855 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4128 u20 20),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1042,(R (R (R Z5038 u56 56) u106 106) u120 120),Z1042,Z1042⟩,⟨(R Z1840 u44 44),(R (R (R Z5798 u56 56) u106 106) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u103 Z2829 103),Z7164,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z363 24),Z4388,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1322,(R Z5195 u20 20),Z1322,Z1322⟩,⟨(R (R Z2053 u39 39) u56 56),Z6222,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3319,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z546,(R (R Z4695 u56 56) u120 120),Z546,Z546⟩,⟨(R u60 Z1432 60),(R Z5352 u20 20),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6586,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3614,(R Z7608 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R Z7819 u44 44),(R u1 Z101 1)⟩,⟨(R Z904 u20 20),Z4910,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5599,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6877 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z276,(R (R Z4174 u56 56) u120 120),Z276,Z276⟩,⟨Z1127,(R Z5077 u20 20),Z1127,Z1127⟩,⟨Z1871,(R Z5998 u104 104),Z1871,Z1871⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7243,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4470,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z5226,Z1353,Z1353⟩,⟨(R Z2162 u44 44),(R (R (R Z6317 u16 16) u80 80) u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3373,(R (R Z7444 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z565,Z4756,Z565,Z565⟩,⟨(R u29 Z1468 29),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6670 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3651,(R Z7707 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R Z7744 u104 104),(R u65 Z19 65)⟩,⟨(R Z612 u80 80),(R (R Z4792 u20 20) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z163,Z4013,Z163,Z163⟩,⟨(R Z959 u20 20),(R Z4947 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1757,(R (R Z5659 u56 56) u120 120),Z1757,Z1757⟩,⟨(R (R Z2679 u120 120) u124 124),Z6987,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z299,(R Z4262 u20 20),Z299,Z299⟩,⟨Z1190,Z5110,Z1190,Z1190⟩,⟨Z1948,Z6086,Z1948,Z1948⟩,⟨(R u127 Z3043 127),(R Z7291 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z491,(R Z4563 u106 106),Z491,Z491⟩,⟨Z1390,(R Z5270 u106 106),Z1390,Z1390⟩,⟨(R Z2238 u111 111),Z6394,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3463,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R Z7770 u104 104),(R u1 Z36 1)⟩,⟨(R Z695 u16 16),Z4821,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,Z5510,Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R Z6840 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z183,Z4082,Z183,Z183⟩,⟨Z1023,Z4991,Z1023,Z1023⟩,⟨Z1815,(R Z5733 u106 106),Z1815,Z1815⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7078 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z342 103),Z4334,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z5143,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R u103 Z2016 103),Z6162,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7376 u64 64) u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z524,(R Z4655 u106 106),Z524,Z524⟩,⟨Z1411,(R Z5329 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2308 45),(R Z6538 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3550,Z7519,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R (R Z7799 u44 44) u104 104),(R u65 Z68 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4859,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5552 u106 106),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2557 113),(R Z6859 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4138,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z5059,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,(R (R (R Z5839 u56 56) u106 106) u120 120),Z1852,Z1852⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7188 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4422,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1330,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1330,Z1330⟩,⟨Z2083,Z6254,Z2083,Z2083⟩,⟨Z3328,(R (R Z7417 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z551,Z4736,Z551,Z551⟩,⟨Z1444,(R Z5364 u20 20),Z1444,Z1444⟩,⟨(R u45 Z2336 45),(R (R Z6602 u44 44) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3619,(R Z7631 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7824 u44 44),(R u65 Z115 65)⟩,⟨Z908,(R (R Z4917 u56 56) u120 120),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5604 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z6927,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z4195,Z283,Z283⟩,⟨Z1139,(R Z5083 u20 20),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z6014,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2965 62),Z7251,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4496,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R (R Z5231 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2209,(R (R Z6326 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3388,(R (R Z7448 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z579,(R (R Z4764 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1475 29),Z5421,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6694,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3672,(R Z7715 u44 44),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7748 u44 44),(R u65 Z23 65)⟩,⟨(R Z617 u80 80),Z4800,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1506 29),Z5459,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4024 u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z968,(R (R Z4962 u56 56) u120 120),Z968,Z968⟩,⟨(R Z1762 u106 106),Z5675,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2714 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4280 u20 20),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1196 u88 88),Z5118,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1960,(R (R Z6110 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u60 Z3056 60),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z502,(R Z4595 u106 106),Z502,Z502⟩,⟨Z1395,(R (R Z5281 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2275,(R Z6422 u44 44),Z2275,Z2275⟩,⟨Z3491,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R Z7774 u104 104),(R u1 Z40 1)⟩,⟨(R Z718 u80 80),(R Z4831 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6845,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z187,(R Z4095 u106 106),Z187,Z187⟩,⟨Z1030,(R Z5005 u106 106),Z1030,Z1030⟩,⟨Z1822,(R (R Z5743 u56 56) u120 120),Z1822,Z1822⟩,⟨(R (R Z2786 u120 120) u126 126),Z7096,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4351,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6182,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7400 u16 16) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z536,(R (R (R Z4660 u56 56) u106 106) u120 120),Z536,Z536⟩,⟨Z1416,(R Z5335 u20 20),Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z6554,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3570,(R Z7580 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z87,Z3861,(R Z7803 u104 104),Z87⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4884 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,(R (R (R Z5568 u56 56) u106 106) u120 120),Z1645,Z1645⟩,⟨(R u49 Z2576 49),(R Z6863 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,Z4146,Z255,Z255⟩,⟨(R u93 Z1088 93),Z5064,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1859,Z5958,Z1859,Z1859⟩,⟨(R u113 Z2928 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4436,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1341,Z5211,Z1341,Z1341⟩,⟨(R u109 Z2128 109),Z6278,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3339,(R (R Z7421 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z557,Z4740,Z557,Z557⟩,⟨Z1451,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2357 109),(R Z6618 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3635,Z7694,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,Z7834,(R u65 Z125 65)⟩,⟨Z923,Z4925,Z923,Z923⟩,⟨Z1723,(R (R Z5613 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z287,Z4210,Z287,Z287⟩,⟨(R Z1143 u88 88),Z5090,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1917 109),Z6034,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7262,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z466,(R Z4526 u106 106),Z466,Z466⟩,⟨Z1368,(R Z5240 u106 106),Z1368,Z1368⟩,⟨(R Z2213 u44 44),(R (R Z6338 u16 16) u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4772,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z5426,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R Z6733 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3691,Z7724,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R (R Z7753 u44 44) u64 64),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4804,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5469 u56 56) u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2516 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z175,(R (R Z4035 u56 56) u120 120),Z175,Z175⟩,⟨Z983,(R (R Z4975 u56 56) u120 120),Z983,Z983⟩,⟨(R Z1787 u39 39),(R (R Z5694 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2734,Z7050,Z2734,Z2734⟩⟩,⟨⟨Z331,Z4316,Z331,Z331⟩,⟨Z1200,(R (R Z5123 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1970,Z6130,Z1970,Z1970⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4602,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1402,(R (R Z5303 u56 56) u120 120),Z1402,Z1402⟩,⟨(R (R Z2291 u106 106) u124 124),Z6438,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3498,(R (R Z7480 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R Z7779 u44 44),(R u1 Z44 1)⟩,⟨Z722,Z4840,Z722,Z722⟩,⟨(R u93 Z1581 93),Z5527,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z6849 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z191,(R (R Z4107 u56 56) u120 120),Z191,Z191⟩,⟨(R Z1037 u88 88),Z5016,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1830,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1830,Z1830⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7136 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u24 Z356 24),Z4370,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1299 93),(R (R (R Z5174 u56 56) u106 106) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,(R Z6202 u104 104),Z2041,Z2041⟩,⟨(R u127 Z3300 127),(R (R Z7405 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z542,(R (R Z4678 u56 56) u120 120),Z542,Z542⟩,⟨(R u60 Z1423 60),(R Z5343 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6570 u104 104),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3589,Z7591,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R Z7809 u104 104),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4904,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5587,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6869,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z263,(R Z4163 u106 106),Z263,Z263⟩,⟨(R u24 Z1107 24),(R (R Z5069 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1866 u104 104),Z5974,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2942 u125 125),(R (R Z7199 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4450,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1346,(R (R Z5218 u56 56) u120 120),Z1346,Z1346⟩,⟨(R Z2157 u44 44),(R (R Z6309 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3353,(R (R Z7439 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z561,(R Z4752 u20 20),Z561,Z561⟩,⟨(R Z1462 u124 124),(R (R Z5383 u20 20) u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2383 45),(R Z6638 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3642,Z7702,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3991,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z930,(R (R Z4933 u56 56) u120 120),Z930,Z930⟩,⟨Z1733,(R Z5632 u106 106),Z1733,Z1733⟩,⟨Z2628,(R (R Z6941 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z291,(R Z4227 u106 106),Z291,Z291⟩,⟨(R Z1147 u88 88),(R Z5095 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨(R u60 Z3002 60),(R Z7269 u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z472,Z4534,Z472,Z472⟩,⟨Z1380,Z5247,Z1380,Z1380⟩,⟨Z2223,Z6358,Z2223,Z2223⟩,⟨Z3434,(R (R Z7459 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z595,Z4779,Z595,Z595⟩,⟨(R u93 Z1490 93),(R Z5436 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R Z6756 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3710,(R Z7734 u44 44),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37906 ok37906)
