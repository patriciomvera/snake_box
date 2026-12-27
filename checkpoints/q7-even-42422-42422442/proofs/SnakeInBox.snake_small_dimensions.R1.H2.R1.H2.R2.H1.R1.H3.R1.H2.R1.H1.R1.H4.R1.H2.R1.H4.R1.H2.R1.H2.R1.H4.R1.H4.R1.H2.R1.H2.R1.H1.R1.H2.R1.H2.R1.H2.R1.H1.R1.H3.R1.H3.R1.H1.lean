import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s34073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135255903944894) (lf 1062977069367787624) (lf 57349)) (node (lf 7896026205551489900678) (lf 954863182198366262) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417819) (lf 963864884028997672) (lf 417819) (lf 417819)) (node (lf 119311441666201) (lf 114362497851462) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 22541666230281) (lf 3506485) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351717) (lf 954842291477217296) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 864791195690647598) (lf 125908377247941) (lf 125908377247941)) (node (lf 23623114846) (lf 936849886690082824) (lf 23623114846) (lf 23623114846))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 8264916047727113371672) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 91269867986982) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 101165136543766) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465157) (lf 918841536836894748) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936804533563976614036) (lf 864786796436111388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 11007123492) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 17181769832) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 101715094446217) (lf 123158187999299) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 109964048269352) (lf 4094009373) (lf 4094009373)) (node (lf 1007699) (lf 127557845606504) (lf 1007699) (lf 1007699))) (node (node (lf 110511187435657) (lf 3162439) (lf 110511187435657) (lf 110511187435657)) (node (lf 88858040197222780681601030) (lf 7527082309176361648144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007083520135) (lf 7527091336166825705524) (lf 127007083520135) (lf 127007083520135)) (node (lf 942181) (lf 1062968268442927112) (lf 942181) (lf 942181))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 7822239225953552613400) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 1098963530357309448) (lf 130305886871749) (lf 130305886871749)) (node (lf 860233) (lf 129753378816036) (lf 860233) (lf 860233))) (node (node (lf 117110136316053) (lf 918821190502998046) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 963875883843239964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237781) (lf 15838961772) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443416757) (lf 8781478932684030279718) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074084997) (lf 3162391) (lf 11074084997) (lf 11074084997)) (node (lf 1269899) (lf 684626310882066448) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 6641611587432091074604) (lf 12953575599) (lf 12953575599)) (node (lf 6510321693) (lf 140753998405750) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2751782921) (lf 5829873772398985314328) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614661) (lf 918839889314283574) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 1044953870201847820) (lf 1925283) (lf 1925283))) (node (node (lf 9346855575561) (lf 702645109250031640) (lf 9346855575561) (lf 9346855575561)) (node (lf 3020234769) (lf 8265105198911463276568) (lf 3020234769) (lf 3020234769)) (node (lf 8707854109071898083468) (lf 1107970729880502284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458493610) (lf 135252279214136) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47830836387863) (lf 109962102112296) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 864785697058684958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 891803996086911014) (lf 52232641372183) (lf 52232641372183)) (node (lf 1112522164304265398) (lf 1044953873154637880) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 4764852231) (lf 4764852231)) (node (lf 10551960982613777399830) (lf 702640711941718032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 8265042159511796252716) (lf 581699) (lf 581699)) (node (lf 6510338127) (lf 14496628744) (lf 6510338127) (lf 6510338127))) (node (node (lf 95117487743115) (lf 3440987) (lf 95117487743115) (lf 95117487743115)) (node (lf 7181033515) (lf 711652309242986520) (lf 7181033515) (lf 7181033515)) (node (lf 128107668971721) (lf 112163071574092) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 1071971070053826574) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 105563585576988) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229187940496) (lf 10403086356) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449960495) (lf 1769680) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615985504407) (lf 810743593928343587) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 963875883977457694) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 891820488761327684) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443613373) (lf 1153049061109858372) (lf 16443613373) (lf 16443613373))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 1071984269159415912) (lf 77978150488493595035746308)) (node (lf 31337759301653) (lf 109964250579016) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 900815587817930792) (lf 1548459) (lf 1548459)) (node (lf 123709622395033) (lf 1044943973456347206) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414891845003001860) (lf 864785696119160848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 105564793847854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345490641) (lf 972885280778911752) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046286980976582788) (lf 3162487) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 7527055291976643887128) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 698139315229851656) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 127553416003606) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840614172431630340) (lf 954870333855924252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 7895990175650529263644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509879364) (lf 12349300792) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 135256305746036) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 3260681) (lf 872488965) (lf 872488965)) (node (lf 828746454143238280) (lf 954875284275494988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 117660629778472) (lf 1581245) (lf 1581245)) (node (lf 1810635) (lf 134154915111028) (lf 1810635) (lf 1810635))) (node (node (lf 900803497552822404) (lf 3342663) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 127005875364007) (lf 7896026197850478526480) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 105565196501044) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 106994141370981130044981282) (lf 78074720927756) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365063) (lf 711647910458277904) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780147877691534) (lf 105563317452824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323589) (lf 698140415009931276) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249700) (lf 14496874534) (lf 15638249700) (lf 15638249700))) (node (node (lf 117110136283269) (lf 963857187447791646) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 7822338307344378200092) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 16509747227) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896983) (lf 8560181054193896308774) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 10478164998020038606868) (lf 6715299469142098378768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 864790096044785708) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 78074452492296) (lf 15101305045) (lf 15101305045))) (node (node (lf 42333143932939) (lf 3391829) (lf 42333143932939) (lf 42333143932939)) (node (lf 57727112241161) (lf 6641530511643681980440) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013063) (lf 1008911881861857334) (lf 119311039013063) (lf 119311039013063)) (node (lf 8929278100447367282850) (lf 108861181181966) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1224988445433233416) (lf 878296495538143256) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1369119578441187344) (lf 6641539521041959993372) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 61028197523471) (lf 10403037198) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315693645) (lf 14497120324) (lf 7315693645) (lf 7315693645))) (node (node (lf 30238650327059) (lf 13086867496) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 864786796570329118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1044926383417786406) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852597305) (lf 9076843020541638803512) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9597689991) (lf 9597689991)) (node (lf 122606218043535) (lf 6346391609265000529936) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 6125057697579801018376) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552835723) (lf 3408225) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745452171) (lf 810731499300388888) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 116561118134350) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 107762072190996) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 89620666974236) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 954848888546983964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229187940496) (lf 118757658886164) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040911023) (lf 16376266868) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 107215270035502) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565532897460) (lf 8265060166213724373022) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 118760410144836) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753327849660) (lf 1044953874094161990) (lf 140753327849660) (lf 140753327849660))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1071986468182671468) (lf 1335429)) (node (lf 1261038683667218452) (lf 12885540899) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564827) (lf 900818886352863272) (lf 1564827) (lf 1564827)) (node (lf 1008925627905540248) (lf 1107994370387132486) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79791760605869320014209030) (lf 3473723) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125906229436549) (lf 7895981161854204739600) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 918829986730311726) (lf 1630279) (lf 1630279)) (node (lf 141302345441489) (lf 1153030365385375752) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 1062952877763674252) (lf 8264925054926368129048) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249052438445024641036) (lf 882790748243132424) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911015) (lf 140751448227862) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 89620801191966) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 13288562758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564533) (lf 8560036937906308562980) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 1409392645) (lf 1409392645)) (node (lf 972878684850667656) (lf 116561319460942) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12684992669) (lf 1008916274136809512) (lf 12684992669) (lf 12684992669)) (node (lf 1826971) (lf 1071984262918291560) (lf 1826971) (lf 1826971))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 1035923583015338118) (lf 954868683783176208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 8265042163909842763828) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 13959790604) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911367) (lf 878300893047848976) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 8265042148516679974936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 747682759690207244) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638233288) (lf 17181229094) (lf 15638233288) (lf 15638233288))) (node (node (lf 7822230218758660702340) (lf 95668450738216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 8265105201110486532124) (lf 135802102669479) (lf 135802102669479)) (node (lf 8117540287063797563540) (lf 747687708499165220) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986667575) (lf 1153049059096592422) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 846763051944411276) (lf 5829873768000938803216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564831) (lf 864791195556429868) (lf 1564831) (lf 1564831)) (node (lf 14832804045) (lf 81372987424776) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 31338833158153) (lf 702645109988229144) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 8265060179407863906358) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258149) (lf 130851414065166) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697043081) (lf 105563317362712) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282405043) (lf 711654508266242076) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879339945998) (lf 882790748645785614) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130307900154029) (lf 17181474884) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836371463) (lf 878300894926897196) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825655861) (lf 8264952079822667284510) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 1107976778201088038) (lf 119311441748167) (lf 119311441748167)) (node (lf 206715971502136) (lf 1153030369411907652) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 10134610055) (lf 10134610055)) (node (lf 999903581552459918) (lf 7895918111459421437968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412161093) (lf 8265105209906579554348) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 9076536749378697986056) (lf 1827031) (lf 1827031))) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 918817891967893528) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 1008922877649223764) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 127553281785876) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004465171) (lf 810733699330375708) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718232147) (lf 738675561106538518) (lf 7718232147) (lf 7718232147)) (node (lf 909417) (lf 15839461484) (lf 909417) (lf 909417))) (node (node (lf 100615985488007) (lf 105565196288035) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532881048) (lf 8265105202209998159902) (lf 105565532881048) (lf 105565532881048)) (node (lf 9076770979996205891734) (lf 1098986071620747332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249001663) (lf 1108004268877463622) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1153052362329145452) (lf 1335431)) (node (lf 101715094462613) (lf 116561320345684) (lf 101715094462613) (lf 101715094462613)) (node (lf 855787295240175770) (lf 918834384642424872) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761931) (lf 14497218683) (lf 761931) (lf 761931))) (node (node (lf 110511187370119) (lf 3195205) (lf 110511187370119) (lf 110511187370119)) (node (lf 1026919682161262724) (lf 783705505234534416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 1008901980485697582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564942032) (lf 1071971069651173384) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603750407) (lf 3539321) (lf 25840603750407) (lf 25840603750407)) (node (lf 3154436111) (lf 8264952076524132401176) (lf 3154436111) (lf 3154436111)) (node (lf 12249124504285601103884) (lf 118757658787848) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9076870068535266164902) (lf 101166076067876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339658901) (lf 878301993499017246) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 900825489059938332) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530389) (lf 1769627) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662517) (lf 1044953871812460580) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 4630683653) (lf 4630683653)) (node (lf 253979) (lf 1008922871206674499) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 1008918473160097832) (lf 4228309039) (lf 4228309039)) (node (lf 999920077649821850) (lf 1108016360619688046) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 13624254603) (lf 3539277) (lf 13624254603) (lf 13624254603)) (node (lf 31338833174565) (lf 7896125277042280857616) (lf 31338833174565) (lf 31338833174565)) (node (lf 1477237857281687620) (lf 963869282075787316) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1892547) (lf 17181016076) (lf 1892547) (lf 1892547))) (node (node (lf 783713206245908618) (lf 107215269789712) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 385069) (lf 963853888912998424) (lf 385069) (lf 385069)) (node (lf 8117504253868195217548) (lf 118757658820620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 14497022008) (lf 15906726059) (lf 15906726059))) (node (node (lf 17044108140563) (lf 12886237224) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418967) (lf 900806791724859422) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834291348) (lf 1044925283906158628) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 972886383511781432) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 8117414155484147122316) (lf 6641530507245635469328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922748) (lf 105564659630124) (lf 140750441922748) (lf 140750441922748)) (node (lf 14832738461) (lf 101164197019656) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3490135) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046897705) (lf 6346391613663047041048) (lf 7046897705) (lf 7046897705)) (node (lf 114912455598217) (lf 109964048318536) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 6125057700878335901710) (lf 7852564517) (lf 7852564517))) (node (node (lf 114358941237388) (lf 83568118751256) (lf 114358941237388) (lf 114358941237388)) (node (lf 16308953267) (lf 774704900767809564) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 1044920335231418382) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906480301) (lf 129755660517446) (lf 15906480301) (lf 15906480301))) (node (node (lf 87421443301523) (lf 107215270019116) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638497305) (lf 900825489194156062) (lf 31339638497305) (lf 31339638497305)) (node (lf 122610110881943) (lf 1044936279022436408) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248985309) (lf 1062968272469459012) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 13355901063) (lf 13355901063)) (node (lf 1351843) (lf 105562780270608) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 810743595673223214) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818524) (lf 8560036922513145774088) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 112710479093893) (lf 3309923) (lf 112710479093893) (lf 112710479093893)) (node (lf 7315234853) (lf 6715389545532692463640) (lf 7315234853) (lf 7315234853)) (node (lf 5167996939) (lf 1008922871206674510) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 972886381095862292) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004497941) (lf 105563585798172) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 7822194192156302082076) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 1044920335768289302) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395719213236274) (lf 2097368) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6715326495144419672198) (lf 1008905279020490804) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1007677) (lf 105564659351592) (lf 1007677) (lf 1007677)) (node (lf 119311441764553) (lf 140750642249755) (lf 119311441764553) (lf 119311441764553)) (node (lf 140753999085790) (lf 1153056757825585222) (lf 140753999085790) (lf 140753999085790)))))) (node (node (node (node (node (lf 90117) (lf 2105569) (lf 1071984268622545000) (lf 90117)) (node (lf 7896026205551422750854) (lf 963877534855512118) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 1008900880973791272) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622493385) (lf 118760544624710) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 40133852274697) (lf 3522869) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140078370853) (lf 963849490866176016) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 8264961095818015064110) (lf 117111747289221) (lf 117111747289221)) (node (lf 23623114844) (lf 8560117987306438590472) (lf 23623114844) (lf 23623114844))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 6641611576436974796824) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 130852286586990) (lf 15772246155) (lf 15772246155)) (node (lf 6912794663) (lf 108861718052886) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190509573) (lf 85767142006812) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 7527055294175667142684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 11006861348) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 135255768875116) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 119307280490633) (lf 123158390112352) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 112163071557672) (lf 12953559221) (lf 12953559221)) (node (lf 104576584825608356753915930) (lf 129756868599916) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 684626317392527492) (lf 3211591) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 7896017190651223769104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 8264961099116549947444) (lf 127008023044231) (lf 127008023044231)) (node (lf 843843) (lf 140751984984072) (lf 843843) (lf 843843))) (node (node (lf 81605370723237347941498886) (lf 878285499884830736) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384971431) (lf 8264961083723387158552) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 140747891343368) (lf 112713566560397) (lf 112713566560397)) (node (lf 860201) (lf 135250937036836) (lf 860201) (lf 860201))) (node (node (lf 99516339626117) (lf 86866653634590) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 1008911880117026844) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 15838699628) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 9076626837863919976486) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (node (lf 1286173) (lf 6346364587667236257808) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 864786797509853228) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 76974940848136) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3490127) (lf 1155085) (lf 1155085)) (node (lf 7046766631) (lf 702645107438092312) (lf 7046766631) (lf 7046766631)) (node (lf 119310502125765) (lf 105565330718774) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 140751985016844) (lf 1990851) (lf 1990851))) (node (node (lf 1140973581) (lf 878287699444989976) (lf 1140973581) (lf 1140973581)) (node (lf 368681) (lf 711654505716105244) (lf 368681) (lf 368681)) (node (lf 61028197556295) (lf 140747891376140) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 17181376568) (lf 1941613) (lf 1941613))) (node (node (lf 30238247673863) (lf 109964249595944) (lf 30238247673863) (lf 30238247673863)) (node (lf 9076653869361651925158) (lf 7895981169550786134046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 114360350629926) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913385) (lf 1098997068683182136) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 2617434119) (lf 2617434119)) (node (lf 10551960982613777399822) (lf 7822122127965194256400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 918828887218683948) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 127552476479496) (lf 6510338079) (lf 6510338079))) (node (node (lf 112709673787531) (lf 3473755) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745468587) (lf 8264852997332330070040) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013001) (lf 954875284074168396) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 1098992667818098702) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 1008889885857701912) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 900805692213231644) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912656949392) (lf 882790749048438804) (lf 114912656949392) (lf 114912656949392)) (node (lf 7449927759) (lf 15570960488) (lf 7449927759) (lf 7449927759))) (node (node (lf 118208171548823) (lf 105564793585699) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 1008911880251244574) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 891820486613844036) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753864851676) (lf 1153052359644790852) (lf 140753864851676) (lf 140753864851676))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1099005866923688040) (lf 1106053)) (node (lf 31337759301641) (lf 112163071557667) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 954858784151683112) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638600) (lf 1071965573368102982) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 79791760533807327459983364) (lf 3506487) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 7379472327789397770256) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 954868685796442158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961617) (lf 1153029265873731592) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 846771849111306380) (lf 783709903281045528) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 10402988040) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 135249997512726) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657363) (lf 963856087936163868) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 8264925057125391384604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544200348022960848916) (lf 13154607172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7852679253) (lf 17181884534) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1409359877) (lf 1409359877)) (node (lf 972861642219094152) (lf 963882476215304259) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 123158187999272) (lf 12685058221) (lf 12685058221)) (node (lf 1810587) (lf 135254427000950) (lf 1810587) (lf 1810587))) (node (node (lf 900803498022609030) (lf 3375433) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 127005875298439) (lf 900825488254631952) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466154191170060422) (lf 954868686199095348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387271) (lf 89619861667856) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 954868684320047128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724033677) (lf 10403020812) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 127554489745446) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6641530511650192507012) (lf 963877533244899358) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091735) (lf 7896125283639350624284) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 16510050422) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896951) (lf 1044949473900167206) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 10478164998020038606860) (lf 864774701002719248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564855) (lf 7822230229749414133804) (lf 1564855) (lf 1564855)) (node (lf 15101305037) (lf 6051171642093026263048) (lf 15101305037) (lf 15101305037))) (node (node (lf 15944059559941) (lf 3424597) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825541157) (lf 6715317487938654404632) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035271) (lf 8265042165009354391606) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 13959806990) (lf 1876069) (lf 1876069))) (node (node (lf 79724190736521) (lf 810731500307120152) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 6715326497336932417564) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339946054) (lf 738675560569667598) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7315497005) (lf 127556503011396) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836371475) (lf 116559171977256) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 864790095105261598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 1071947981182058534) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 206716105818216) (lf 1153049060304551992) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 10134560903) (lf 10134560903)) (node (lf 855771350710796430) (lf 6641539514444890226704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 963864884029276204) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 6789140484234552836104) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720901) (lf 3440993) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 819738698689347608) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 117660629778510) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 108861583835156) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161436819) (lf 85766403588124) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593222676) (lf 963856087935942684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1044920335634071572) (lf 1728595) (lf 1728595)) (node (lf 131407344877742) (lf 16510484598) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488019) (lf 107214061289518) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 963857187447881758) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571270) (lf 1044942876092203076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134156258083004) (lf 1062968272603676742) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1108019663248212084) (lf 1597573)) (node (lf 1261038683667218440) (lf 12885540931) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466539) (lf 954862082686615592) (lf 1466539) (lf 1466539)) (node (lf 1008925627771322520) (lf 140750777180230) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 79791760605869320014209028) (lf 3350935) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 810742502000967812) (lf 864786795630805008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 7822338317239982850094) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445746397716005191888) (lf 118761215557640) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 25840603750411) (lf 3424633) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 6715425574329711493144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 891797947497889800) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577781959) (lf 1108004265656238102) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670547) (lf 86865915215902) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 864791194482688028) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509764628) (lf 1703963) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852433461) (lf 9076545771971115532324) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 2483134469) (lf 2483134469)) (node (lf 972878684850651272) (lf 117653516173379) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548461) (lf 112155421147176) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 1108013062084804712) (lf 1728715) (lf 1728715))) (node (node (lf 80396297311661228071944203) (lf 3391821) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1035927981061849222) (lf 963875883037933584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 918833285265195060) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 14496661516) (lf 1876131) (lf 1876131))) (node (node (lf 6420178585566483398790) (lf 105562780229648) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 918817892102406168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 882790748511567884) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133265261412394) (lf 107764488110136) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7822230220957683957892) (lf 107214061027368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 774706000279437342) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406036) (lf 882795697320525860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13798700558169410289718) (lf 7305793459875714990136) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1105927) (lf 3391773) (lf 1105927) (lf 1105927)) (node (lf 990878240020267148) (lf 702640709391581200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 8264961094718503436332) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810645) (lf 82472499068936) (lf 1810645) (lf 1810645))) (node (node (lf 24740957888517) (lf 3408215) (lf 24740957888517) (lf 24740957888517)) (node (lf 57728185999397) (lf 7822122132363240767512) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 1008906378532208694) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 134149948997646) (lf 7315693637) (lf 7315693637))) (node (node (lf 79724123619464) (lf 107215269855256) (lf 79724123619464) (lf 79724123619464)) (node (lf 12148170899) (lf 7822131141761518780444) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879339913230) (lf 891797947900542990) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15906676941) (lf 13960265798) (lf 15906676941) (lf 15906676941))) (node (node (lf 47832447049751) (lf 105564659351587) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772715033) (lf 864791194616905758) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804250415315) (lf 140748629696550) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007731) (lf 118761216049220) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 11208351879) (lf 11208351879)) (node (lf 8191210140077751713934) (lf 774698303698042896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 6715425586424339398702) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 6789149491433807593480) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479126669) (lf 3539297) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251173) (lf 83568118530072) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 1008923977160851542) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 135249863294996) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 878300893853155356) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 864785696924467228) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839151123) (lf 882790749182656534) (lf 5839151123) (lf 5839151123)) (node (lf 893033) (lf 15973679214) (lf 893033) (lf 893033))) (node (node (lf 118208171532423) (lf 105565196410932) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 783720896249823272) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 1098986069473263684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248936159) (lf 140751985492038) (lf 17248936159) (lf 17248936159))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 101715094462601) (lf 117660629778467) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 100060793061416) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 127557308735592) (lf 778323) (lf 778323))) (node (node (lf 84122371432581) (lf 3227973) (lf 84122371432581) (lf 84122371432581)) (node (lf 8412526040113556504708) (lf 7895990169053459496976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 8265096203806836424750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564909264) (lf 1107999866670202888) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 43432789794823) (lf 3187075) (lf 43432789794823) (lf 43432789794823)) (node (lf 7449468967) (lf 864791194214252568) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 118756383612936) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 13959987236) (lf 1908841) (lf 1908841))) (node (node (lf 117108525703317) (lf 105563719753758) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 918839887569453084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 1769595) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 140751985213476) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 4630814725) (lf 4630814725)) (node (lf 1286299) (lf 1008923970718318659) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 117653516173352) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 140753461534830) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3359055) (lf 11476787339) (lf 11476787339)) (node (lf 22542605918217) (lf 963849490866487312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477220814650114056) (lf 8265096207105371308084) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1892515) (lf 936838891842076684) (lf 1892515) (lf 1892515))) (node (node (lf 783713206245908614) (lf 954870333050617872) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3154452497) (lf 1008889885857792024) (lf 3154452497) (lf 3154452497)) (node (lf 8707800064226900869260) (lf 1044920335097200652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 127555697705016) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238247673875) (lf 12885450792) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 918821190502776862) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1044925281758674980) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 8560181064089500958776) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 4764803079) (lf 4764803079)) (node (lf 1302559) (lf 6715317483540607893520) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 954868685662224428) (lf 140750441922744) (lf 140750441922744)) (node (lf 1810589) (lf 107761266884616) (lf 1810589) (lf 1810589))) (node (node (lf 81000833945388945089052676) (lf 3539287) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046766601) (lf 6420178589958019465240) (lf 7046766601) (lf 7046766601)) (node (lf 128107668906181) (lf 954873085050912840) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 8560027918612425900046) (lf 6778560549) (lf 6778560549))) (node (node (lf 114358941237384) (lf 107212584894488) (lf 114358941237384) (lf 114358941237384)) (node (lf 8929043885775664726162) (lf 783712100156768284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556881) (lf 1071941932995690510) (lf 123709085556881) (lf 123709085556881)) (node (lf 1067481769849749676) (lf 134153707094086) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834835) (lf 954857684640227372) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639465) (lf 918839887703670814) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 1071957876786708536) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248985277) (lf 1071975471724216388) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 13356032135) (lf 13356032135)) (node (lf 1368227) (lf 900799095143464976) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 7822230230848925761582) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556818524) (lf 1153012773199069192) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 112711552835717) (lf 3342691) (lf 112711552835717) (lf 112711552835717)) (node (lf 7315234829) (lf 864785696656031768) (lf 7315234829) (lf 7315234829)) (node (lf 7181295691) (lf 1008923970718318670) (lf 7181295691) (lf 7181295691)) (node (lf 7449927751) (lf 140751448211476) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190542357) (lf 107215269888028) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 7895981168451274506268) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 1071941933532561430) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 129757942218856) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 105565330522147) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 900814488306286632) (lf 516147) (lf 516147)) (node (lf 119311441764505) (lf 140750642962500) (lf 119311441764505) (lf 119311441764505)) (node (lf 140753999085758) (lf 127557846040680) (lf 140753999085758) (lf 140753999085758)))))) (node (node (node (node (node (lf 548871) (lf 2105537) (lf 1071986467645800556) (lf 548871)) (node (lf 1253401) (lf 1008906378532118582) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 810743593928343592) (lf 1564861) (lf 1564861)) (node (lf 123709622493337) (lf 118760544362566) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 40134926016521) (lf 3359031) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140078338053) (lf 6420241635954756255760) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182341) (lf 900825490267897902) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179345) (lf 1153022668803866632) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046286980976582794) (lf 3506547) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 6715398552731947221016) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 135250333098102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040927463) (lf 13959872534) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 107212853329948) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 783712102304301084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 11141341222) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 135255903092846) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 119309428007061) (lf 954873085252239432) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 12885540904) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 130856380489838) (lf 1827037) (lf 1827037))) (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120682653817520134) (lf 8264952072126085890064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 900825490670551092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 843811) (lf 1153049057083326472) (lf 843811) (lf 843811))) (node (node (lf 87420906365067) (lf 734172510832263184) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971407) (lf 900825488791502872) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 698136016963354636) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047028777) (lf 17181212708) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108525670533) (lf 107212987547678) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 8265042150715703230492) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 15973179502) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 1153022670817132582) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000375941) (lf 3293463) (lf 10000375941) (lf 10000375941)) (node (lf 10478020865789331144716) (lf 6420151563962208682000) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581247) (lf 7822203208151649861676) (lf 1581247) (lf 1581247)) (node (lf 6241820701) (lf 6124949611188743929864) (lf 6241820701) (lf 6241820701))) (node (node (lf 15944059559947) (lf 3539279) (lf 15944059559947) (lf 15944059559947)) (node (lf 31338833174537) (lf 6346382606463792283672) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 954868686333313078) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 91268994875406) (lf 1990819) (lf 1990819))) (node (node (lf 1140973577) (lf 711652308504789016) (lf 1140973577) (lf 1140973577)) (node (lf 368657) (lf 6346391615862070296604) (lf 368657) (lf 368657)) (node (lf 43435743043599) (lf 698139315632504846) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742797) (lf 108864805060676) (lf 7315742797) (lf 7315742797))) (node (node (lf 47830433718279) (lf 112161125400616) (lf 47830433718279) (lf 47830433718279)) (node (lf 9076653869361651925142) (lf 8264916051025648255006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 118758397141030) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913337) (lf 1108004267937939512) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 4764917767) (lf 4764917767)) (node (lf 86441664369572064459407374) (lf 7895909104260166680592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 680003) (lf 7822338316140471222316) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 135249057988616) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049483) (lf 3318163) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234443) (lf 774702701744554008) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 963882483328925772) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 82473304375316) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 711654507528044572) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 918820090991149084) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734800) (lf 891797948303196180) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449731119) (lf 15839395948) (lf 7449731119) (lf 7449731119))) (node (node (lf 100615582834823) (lf 105564794544174) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 918821190637289502) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164759) (lf 114362363895876) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753864851644) (lf 118761216065606) (lf 140753864851644) (lf 140753864851644))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1108013066178445416) (lf 1138821)) (node (lf 31337759285257) (lf 112163071557699) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 1008901980485435432) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638552) (lf 1098987171132375110) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 79791760605864921497911300) (lf 3522871) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 774698305979777040) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 963875885051199534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345474265) (lf 936857583271591944) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 25840603766799) (lf 3277175) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 7822203197156533583896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 17181098006) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190675) (lf 963877533110681628) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 864790094971043868) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 13154345028) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852679221) (lf 6789149506826970382372) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 972878684850667668) (lf 1008918473160097859) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 954873077803057192) (lf 12685058205) (lf 12685058205)) (node (lf 1827027) (lf 17181638779) (lf 1827027) (lf 1827027))) (node (node (lf 900803498022609028) (lf 3424585) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 819750800901554310) (lf 918839886764146704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 963875885453852724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 82472767504396) (lf 1925349) (lf 1925349))) (node (node (lf 96217938927759) (lf 774698305241579536) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071952929991475342) (lf 963875883574804504) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510062301325) (lf 9396248588) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541542600) (lf 130853024677926) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822122132367603810436) (lf 1008893184392585246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 963856087936253980) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 16509788278) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798679) (lf 140751448358950) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 85837127663780156267462668) (lf 684626313432203280) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 7896017206044386557996) (lf 12819226783) (lf 12819226783)) (node (lf 1843421) (lf 6124958618387998687240) (lf 1843421) (lf 1843421))) (node (node (lf 24740957921293) (lf 3473749) (lf 24740957921293) (lf 24740957921293)) (node (lf 2751766537) (lf 864776900562878488) (lf 2751766537) (lf 2751766537)) (node (lf 114912455614601) (lf 7822338321638029361206) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852597349) (lf 14496677902) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697059469) (lf 819738699561877528) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691421747) (lf 864778000342958108) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423038629232654) (lf 747682759824424974) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726093) (lf 129755526299716) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832446984211) (lf 123156241842216) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515577) (lf 7527082316872943042590) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 1098969578946330662) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206716105818168) (lf 936857587298123844) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 11208302727) (lf 11208302727)) (node (lf 999886538786652302) (lf 864777999537651728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 1008900880974069804) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 972867688592605192) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743109) (lf 3473761) (lf 95117487743109) (lf 95117487743109)) (node (lf 15771984011) (lf 105563317141528) (lf 15771984011) (lf 15771984011)) (node (lf 8560262138234951729288) (lf 123158187999310) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 13959856148) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 107212853018652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1008892084880736284) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1071941933398343700) (lf 5839167571) (lf 5839167571)) (node (lf 7449976937) (lf 2097360) (lf 7449976937) (lf 7449976937))) (node (node (lf 118208171532435) (lf 1008901980485607470) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717040857240) (lf 1008893184392675358) (lf 101717040857240) (lf 101717040857240)) (node (lf 8191327264458147414166) (lf 1044942873944719428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001711) (lf 1071975471858434118) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 1153051262549065832) (lf 1138823)) (node (lf 1261038683667202056) (lf 13087801422) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1466523) (lf 1008905279020367912) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 140750776918086) (lf 778333) (lf 778333))) (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 1026919682631049378) (lf 7379481334988652527632) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 8265060175009817395246) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976714764496) (lf 1044949471886901256) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 43432789794827) (lf 3449251) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062952877763625100) (lf 864790094702608408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124504285601153036) (lf 114359612276744) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781927) (lf 140751985098774) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283283) (lf 107212987236382) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 7527091322972686172188) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 1704091) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724904574675183108148) (lf 8560118002699601379364) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 4630618117) (lf 4630618117)) (node (lf 1269787) (lf 123151745400899) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 954875276826345512) (lf 1548445) (lf 1548445)) (node (lf 1728667) (lf 140753058881640) (lf 1728667) (lf 1728667))) (node (node (lf 9597722763) (lf 3440973) (lf 9597722763) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 1008911879311720464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 7822338320538517733428) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 129751768203276) (lf 1925351) (lf 1925351))) (node (node (lf 711647915559436422) (lf 105564056190992) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3154485289) (lf 7896125281440327368728) (lf 3154485289) (lf 3154485289)) (node (lf 130305886822541) (lf 891797947766325260) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 108863999754296) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309060) (lf 100059182333987) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 810734797835272222) (lf 100617327796375) (lf 100617327796375)) (node (lf 9002984002601856041108) (lf 891802896575283236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880279) (lf 936856486981173304) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 1006706695) (lf 1006706695)) (node (lf 990895282651873428) (lf 6346382602065745772560) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 900825490133680172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832803997) (lf 90169080578056) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143932933) (lf 3424599) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112224777) (lf 7895909108658213191704) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013061) (lf 8265105215404137693238) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 135249460641806) (lf 7315693605) (lf 7315693605))) (node (node (lf 936828446616682632) (lf 900827138058944536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308936883) (lf 7895918118056491204636) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644899552838074382) (lf 114359612325902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 14497136710) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517438318590189256710) (lf 105564660326444) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655849) (lf 7527091324072197799966) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 882806692436803640) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007723) (lf 1044949475913433156) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 13355835527) (lf 13355835527)) (node (lf 303139) (lf 783705503087001616) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 864790096179003438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 936839991085285384) (lf 1826975) (lf 1826975))) (node (node (lf 112711552868493) (lf 3162467) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094009381) (lf 1008889885857480728) (lf 4094009381) (lf 4094009381)) (node (lf 5302231115) (lf 963882476215320652) (lf 5302231115) (lf 5302231115)) (node (lf 7986815079) (lf 17181081620) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801122323) (lf 819740898585133084) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702322573461) (lf 7527046286976412385308) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 891797948437413910) (lf 14430150867) (lf 14430150867)) (node (lf 202317522370664) (lf 16376332404) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 118209782210711) (lf 107215270084660) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 810742494416699432) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 1107993270875504708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248936127) (lf 1153049061244076102) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 119307280507017) (lf 117660629778499) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 954863182198259752) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 130855843618926) (lf 778315) (lf 778315))) (node (node (lf 110510650499205) (lf 3293509) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368103) (lf 6715425569931664982032) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8265105211006091182126) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214430691536) (lf 140751448113160) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 43433863536647) (lf 3219847) (lf 43433863536647) (lf 43433863536647)) (node (lf 7449468943) (lf 7527091320773662916632) (lf 7449468943) (lf 7449468943)) (node (lf 130306155323595) (lf 1044920334828765192) (lf 130306155323595) (lf 130306155323595)) (node (lf 860263) (lf 14496858148) (lf 860263) (lf 860263))) (node (node (lf 99516071190661) (lf 105563720015902) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 105563585888284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 15570526312) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 936849888703348774) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9463472261) (lf 3522833) (lf 9463472261) (lf 9463472261)) (node (lf 1302683) (lf 5756068777307456864272) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 123151745400872) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 1108019659154571380) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624270987) (lf 3408207) (lf 13624270987) (lf 13624270987)) (node (lf 57727112241189) (lf 7896161305839299887120) (lf 57727112241189) (lf 57727112241189)) (node (lf 1477237857281687560) (lf 8265105214304626065460) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1990891) (lf 8560036924712169029644) (lf 1990891) (lf 1990891))) (node (node (lf 783713206178758790) (lf 963849490866397200) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 385065) (lf 7896161310237346398232) (lf 385065) (lf 385065)) (node (lf 8707854109071898132620) (lf 1071941932861472780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 129754720993336) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830433718291) (lf 13087801384) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802505322663) (lf 1008893184392364062) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 1071946881670430756) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 1044949475108126776) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 1543626759) (lf 1543626759)) (node (lf 34636696838159) (lf 864776900026007568) (lf 34636696838159) (lf 34636696838159)) (node (lf 140750441906360) (lf 963875884916981804) (lf 140750441906360) (lf 140750441906360)) (node (lf 1826911) (lf 108860778528776) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57728185999369) (lf 864778000074522648) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 963880284305670216) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 8560036925811680657422) (lf 15906709733) (lf 15906709733))) (node (node (lf 114358941221000) (lf 954846689523949592) (lf 114358941221000) (lf 114358941221000)) (node (lf 1482805) (lf 810733698323644444) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1107970730014720014) (lf 123709085524113) (lf 123709085524113)) (node (lf 1957999) (lf 135253218738246) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 954870334929666092) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 105563720106014) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 1107986673805738040) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248919773) (lf 140751985475652) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400995) (lf 918813493921382416) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 7896017207143898185774) (lf 117111478853765) (lf 117111478853765)) (node (lf 193520556818524) (lf 7231952413996934955016) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 112711552966797) (lf 3359083) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 85221547401228) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 1044953870738718740) (lf 7449927719) (lf 7449927719))) (node (node (lf 29138736029701) (lf 900827138327379996) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702591025301) (lf 8264916049926136627228) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 140747891458070) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 130857453863016) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900690) (lf 105565330628662) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516123) (lf 94563234840616) (lf 516123) (lf 516123)) (node (lf 123709622509769) (lf 140750642700356) (lf 123709622509769) (lf 123709622509769)) (node (lf 140753998954686) (lf 130856380924014) (lf 140753998954686) (lf 140753998954686)))))) (node (node (node (node (node (lf 548883) (lf 17248821441) (lf 1062977069904658536) (lf 548883)) (node (lf 13745439023113) (lf 109964048269379) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 105564793585704) (lf 1548467) (lf 1548467)) (node (lf 119311307448473) (lf 1044943975603830854) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274378863047984037892) (lf 6715389541134645952528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 918839888777412654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345490649) (lf 936856483759947784) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7527046286980775231620) (lf 3277173) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 864786796167675928) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 698134917183275016) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 14496743446) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801122309) (lf 954848888547205148) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 7822203199355556839452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 11141079078) (lf 64327135043605) (lf 64327135043605)) (node (lf 1108019665060905138) (lf 17181818990) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1089541) (lf 3227913) (lf 1089541) (lf 1089541)) (node (lf 119309428007049) (lf 954875276826345539) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 116561118134312) (lf 12953559197) (lf 12953559197)) (node (lf 1810643) (lf 134154915373172) (lf 1810643) (lf 1810643))) (node (node (lf 900799099506311300) (lf 3293511) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617059360903) (lf 864791193677381648) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 918839889180065844) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 942147) (lf 1153051256106614792) (lf 942147) (lf 942147))) (node (node (lf 96216999387275) (lf 878287698908119056) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 918839887301017624) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 698139315498287116) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108541542600) (lf 101166210285606) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136348821) (lf 954849988058832926) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669491) (lf 918820091125661724) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771093) (lf 16375570548) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 972886382303821862) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 10478164980977407000588) (lf 6641512492847125954576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 8264925065921484406828) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 8559919828922833928200) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957888523) (lf 3375445) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728185999399) (lf 6420169582758764707864) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 963875885588070454) (lf 110514274869385) (lf 110514274869385)) (node (lf 1597603) (lf 107761669537806) (lf 1597603) (lf 1597603))) (node (node (lf 1140957193) (lf 878288798956634136) (lf 1140957193) (lf 1140957193)) (node (lf 335889) (lf 6420178592157042720796) (lf 335889) (lf 335889)) (node (lf 52232104501263) (lf 698140415144149006) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315742765) (lf 13960249412) (lf 7315742765) (lf 7315742765))) (node (node (lf 47832447000599) (lf 112163272884264) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 6641611579735509680158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 118758396878886) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986815033) (lf 8781695115361749106744) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 4765048839) (lf 4765048839)) (node (lf 105014031999119) (lf 711647908646338576) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 7896125292435443646508) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 17180983304) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093899) (lf 3375457) (lf 112710479093899) (lf 112710479093899)) (node (lf 15772000427) (lf 783709901133512728) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 1008918479602712652) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 101165002326036) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 878288799225069596) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 85767141785628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329702032) (lf 114359612375060) (lf 123159329702032) (lf 123159329702032)) (node (lf 16040943791) (lf 15973613678) (lf 16040943791) (lf 16040943791))) (node (node (lf 118207768879239) (lf 105564793757742) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 7896125284738862252062) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 118760410406980) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753864720572) (lf 1044949476047650886) (lf 140753864720572) (lf 140753864720572))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 140753059381352) (lf 1204357)) (node (lf 1261021641035644936) (lf 112163273834572) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564843) (lf 105565196288040) (lf 1564843) (lf 1564843)) (node (lf 977398781112287384) (lf 1098987168984891462) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125905692565637) (lf 7822194185559232315408) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 1008911881324986414) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345474257) (lf 972886380290555912) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 43432789811215) (lf 3309943) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 7895990173451506008088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601153092) (lf 747682759421771784) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911047) (lf 972878684648570902) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 1008892084880957468) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 7527082315773431414812) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308434414017740820) (lf 13288824902) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564565) (lf 972868789983297572) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630585349) (lf 3457291) (lf 4630585349) (lf 4630585349)) (node (lf 7969822186296669536392) (lf 116553870327875) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548469) (lf 963880277192015912) (lf 1548469) (lf 1548469)) (node (lf 1827019) (lf 1071984265065775208) (lf 1827019) (lf 1827019))) (node (node (lf 1138699) (lf 3457353) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652258) (lf 105562780581904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646665) (lf 1008911881727639604) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911371) (lf 878296495001272336) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 1008911879848591384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323533) (lf 738675560435449868) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638249672) (lf 135251071254566) (lf 15638249672) (lf 15638249672))) (node (node (lf 7822230220957885309074) (lf 94568939094056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 8265096193911231774748) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 2097307) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 1044953871946678310) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 13221798021) (lf 13221798021)) (node (lf 103914386137229) (lf 7895891089861657165840) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 8264952087519248678956) (lf 1564847) (lf 1564847)) (node (lf 15101304989) (lf 8559928836122088685576) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143965709) (lf 3539285) (lf 42333143965709) (lf 42333143965709)) (node (lf 7046766629) (lf 7526974227183351070744) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906183) (lf 7896125297933001785398) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258181) (lf 127552879132686) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059465) (lf 878301993096364056) (lf 114908697059465) (lf 114908697059465)) (node (lf 7717969971) (lf 7526983236581629083676) (lf 7717969971) (lf 7717969971)) (node (lf 12322920480632667160590) (lf 828747553117241358) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906726061) (lf 135253084520516) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650327047) (lf 123158389325864) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339772813337) (lf 7896017198347805163550) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 1098969576798847014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 206716105719864) (lf 972886384317087812) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 13355786375) (lf 13355786375)) (node (lf 999903581552459926) (lf 7526983229984559317008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 8560027915313891016712) (lf 15101321375) (lf 15101321375))) (node (node (lf 112709673787525) (lf 3490145) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 900803493189976088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769480) (lf 963886881375436884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 14496727060) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 783712100156727324) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 6420241642551826022428) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718215763) (lf 10403102742) (lf 7718215763) (lf 7718215763)) (node (lf 909421) (lf 15571026024) (lf 909421) (lf 909421))) (node (node (lf 118209782145171) (lf 1008913530592428078) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897432) (lf 8265096195010743402526) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076798002144061571222) (lf 1071964473856475204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249001695) (lf 1098997069622706246) (lf 17249001695) (lf 17249001695))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1153052362060709992) (lf 1204359)) (node (lf 84122774184073) (lf 116561118134339) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 105565330522152) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 14497218715) (lf 761939) (lf 761939))) (node (node (lf 110510650499207) (lf 3178821) (lf 110510650499207) (lf 110510650499207)) (node (lf 1026915284114751620) (lf 7527055287578597376016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834057990151) (lf 963865983540903982) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153045214564942040) (lf 1062963870396416008) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 43433863536651) (lf 3506553) (lf 43433863536651) (lf 43433863536651)) (node (lf 1433647) (lf 7896017195049270280216) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 114358337101832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15503777959) (lf 91270471270436) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657349) (lf 810734798842003486) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307581975) (lf 8264961085922410414108) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771155) (lf 1704059) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662549) (lf 972886382169604132) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 2483200005) (lf 2483200005)) (node (lf 237595) (lf 963886874261880899) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 963882476215304232) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1099009161364930670) (lf 1663131) (lf 1663131))) (node (node (lf 11476770955) (lf 3457357) (lf 11476770955) (lf 11476770955)) (node (lf 2751782949) (lf 8265042144118633463824) (lf 2751782949) (lf 2751782949)) (node (lf 57729259970569) (lf 7896125296833490157620) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 135249326424076) (lf 1990887) (lf 1990887))) (node (node (lf 783705509597364358) (lf 105562780491792) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3154485265) (lf 8265060162915189489688) (lf 3154485265) (lf 3154485265)) (node (lf 8707854109071898132676) (lf 114359612309516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 13960151096) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 12885229603) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 105563719794718) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 118758262923300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 8560172056890246201400) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 1543577607) (lf 1543577607)) (node (lf 990895282651873420) (lf 6420169578360718196752) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 918839888643194924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810637) (lf 91268592222216) (lf 1810637) (lf 1810637))) (node (node (lf 42334217805837) (lf 3473751) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541129) (lf 8264843990133075312664) (lf 3825541129) (lf 3825541129)) (node (lf 128107132035269) (lf 918844288031883336) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 17181032462) (lf 7852564549) (lf 7852564549))) (node (node (lf 936828446616682632) (lf 918817891968114712) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282388627) (lf 8264852999531353325596) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 118757658837006) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307497500845) (lf 127556637229126) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84023517546404981246148614) (lf 105564659540012) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 8264961087021922041886) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881991) (lf 891813891691561016) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248985325) (lf 1044953873959944260) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 11208417415) (lf 11208417415)) (node (lf 319523) (lf 810727101253877776) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 7527082325669036064814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 972868788104249352) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3260771) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020201997) (lf 6641602569237720039448) (lf 3020201997) (lf 3020201997)) (node (lf 7181279307) (lf 8265096220299510841420) (lf 7181279307) (lf 7181279307)) (node (lf 7047274567) (lf 1153022669609173012) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944596496389) (lf 105563585536028) (lf 15944596496389) (lf 15944596496389)) (node (lf 103916265447589) (lf 774704903049543708) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 114359612391446) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 16510550134) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145159) (lf 918841538447507508) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 819749693805658152) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 1107993268728021060) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577847487) (lf 1153052359779008582) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 119309428007063) (lf 117660831973462) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 963870381587218472) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 135253890130038) (lf 680011) (lf 680011))) (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 30239724216359) (lf 864790094165737488) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 864791196093300788) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 1044953869933412360) (lf 843877) (lf 843877))) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 819738700300075032) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082829) (lf 1071941932593037320) (lf 114912724082829) (lf 114912724082829)) (node (lf 860261) (lf 127554355527716) (lf 860261) (lf 860261))) (node (node (lf 117108257235077) (lf 107215269904414) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 954868684588482588) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007239381) (lf 15570264168) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443547829) (lf 8560118003799113007142) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 10000343173) (lf 10000343173)) (node (lf 1269907) (lf 5829855753602429288464) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 1008923970718318632) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 140753864188020) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 3440975) (lf 13624500363) (lf 13624500363)) (node (lf 3825541159) (lf 8265105194513416765456) (lf 3825541159) (lf 3825541159)) (node (lf 1477237857281671176) (lf 900825490804768822) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1925315) (lf 140751448145932) (lf 1925315) (lf 1925315))) (node (node (lf 1187857) (lf 1008885487811190800) (lf 1187857) (lf 1187857)) (node (lf 385041) (lf 8265096191712208519192) (lf 385041) (lf 385041)) (node (lf 8707854107422429315212) (lf 1098963530625744908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 130854232637496) (lf 15772246187) (lf 15772246187))) (node (node (lf 30238650343447) (lf 109955994943523) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 6715389548831227346974) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 882796796832153638) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805189939383) (lf 140751448506424) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 10551960965571011592206) (lf 7526974222785304559632) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 1008911881190768684) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 13959757832) (lf 6510338135) (lf 6510338135))) (node (node (lf 86321394720907) (lf 3391835) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485291) (lf 7526983234382605828120) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1008916280579457096) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 118761215606798) (lf 16443580645) (lf 16443580645))) (node (node (lf 1543675923) (lf 963853888912908312) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 819740897712603164) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 140747891392526) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449960527) (lf 17181491270) (lf 7449960527) (lf 7449960527))) (node (node (lf 87421443301511) (lf 1008900880973979692) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825541145) (lf 954868684722700318) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 140749837656120) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248919741) (lf 8707908145663846449220) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 79170072018960) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 8264952088618760306734) (lf 125907571875973) (lf 125907571875973)) (node (lf 193520556818524) (lf 7305739390291907379208) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 7895981166252251250712) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 90170356359204) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 140751985082388) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801155093) (lf 918820090991370268) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 6641611578635998052380) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 140747555692566) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 135255500439656) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 107215270101046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007679) (lf 954857684640038952) (lf 1007679) (lf 1007679)) (node (lf 123709622509721) (lf 114362498113606) (lf 123709622509721) (lf 123709622509721)) (node (lf 140753462083774) (lf 17181638864) (lf 140753462083774) (lf 140753462083774)))))))
set_option maxRecDepth 524288 in
private def p34073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463e18d82a28be71f7c20c45f18be218b42f9509f80f6427a8c6c5fb231715d42f751898ef61bac36451878dd6168c88848f588ce23d28bec39922f93aee01680291d75461637f85c3093520ae472882aa307087403580a887931c4c03784aa878f0f1c20683c8a1fb09d487e517d84ee45f2485c27706320a8c09088731077242c41d5181801e002c0fc517f801607ea8bec6f900c60a92252c469094945ee47f8842a2f3139c055438b80ea12a21c3c38b080e0e1a8bbc6490cd61a5283dc07b20f545d60f186730bdd45ce0cd86550b6545c62ed84a4a2df135c8b6c6e10e4d45ae312916988961ff2100cf39041a3bba0fec201002e07f28b3d16722d23c7c1688f3aa2d30b5416e8f18a2cf398c72c82d31ca9459613c80470525458e1ef8b14a2c33bbc79c82091e0d457e0b081aaa2bb00740739038a2b71a5c2718698a2b3101440187fea2af155c3258540a2ab1bbc14d459d8b3a18e28a9c0b501fd0eb61d683a7083145463368694a29f111c1e0514d82c207ea770c1110eca3b82143c27500660bf4143514b82c206c28a4c0b50205451e3bd87a4a0a308f48288638a28b11048475143826e0b9405a8312a283109434ec44508b11a6e34e86250d35222648a888884af08ec12b513f8cde1a5289ec2410476040289dc5770f0d44e605a8134a26f09f41728024a26b1fb43c3511b80b6446a1c8c391054944ce2208452a2631c0c24c50138e221daa24cc46109313f1680987c91f8944be23080670935241e47f8906a25b0d4420c512b843e07ea7e0c7c51f8144a620584170615449e13d87110d913ea602c805b1f51449609d8822a24705a42ea857ea2430234433c867223f2474412511d8b2a18e288dc4610932446604688a19142246c4115117802e007409a511585c60ca2889c2e30ed5232e48a88caa223119c26e80430919443e36487810c71443626d8726a2171c14394491391d219f240ec81d1225442639187d088eb117c23a510792362282882d1051e560adc78f5105859e0b0c78b510384ea0a1a527c06b014929265278a4903a628fa880c7050e4d43fe1b7841890d320d4434477d8efa18e287ec35f0da200dc14450fb9d62050c76550f98f421f9a87bc161035943d627a863f0a21042633a84510ffd0416082800d021140ce2249032a1e7194423c8538a1e319c43de87fca1df1fec1d88330a1db08e421d81bf04c143ae11c843d023e098a874c79d0f2e1b22137c23d04dd439e222866d100e1ff438684290c9a1fa4872c7350369146633690e48a27144c30c8518a1cb201c871c4450ffd43862e490dfa0f2217a22ec6570fd106d63f387e90ef61b9436441af835e003c0da445b84f20104376837b053102b622e840508b502ae056800b0155437603580aaa1b701342444811904a203e0048811101d436639d8504895b01e425650d791d6212e48a884a895b11a42f48713095943562278800a1a71b8424350d18dc61caa867c6d1050d433613d90cca15311a485450cd875e0aca865c44b0ff516a62d3860c8b37166c2d48638a19309ec38582b0a18f02ec1908132a18b0d6420c50c386a20f0a860c04d036142fe00e81faa17b05840ff50bb88ce09e40278024a17315d431c50b785c60c2a85acd5b0c7142ce377804f09152276472889ca163247443350af8ef61f02856c4cb21571c2485250a98bba1324255486d80960dfc0d8481b903621b2060c2410181429e05e8134894f11a425350a588d212a2851c7170655427e234909e9043218c33f882111e54256331866918d9216e84a885aa1431534430c81f10c10ad615a87110e2a200284fc7170951427638a82b2a137155c34a50218c9e408284cc6610c82153484bc67f117722ec84ac92111cd424e0d28193004942460c7819f0049423e171832e84ab195412a508d8ca216c2845c469095942262348717095941d611d9074a10f09ec38b82b4a10b192c2ab8538a10715d42db489b913620d64858834a0e708ec8395081924222ea83fc64b0a71220e4108882a0fb247444c507b8e2e0aca468c92111a1230642988e8903f207c46045cfa0ee173a46cc8f111b141e640e88d4a0ef2364478888aa0d308ec83450758cb241ce2138256a0e32274472886aa0df195c29f506d884a416a811c659204521fe43f891510a941a632d9068a0d708f41208134a0d310d412b4f7d9ef61dbc7be506785c60caa832c7070e4d1cc67b787c91e711cbe39786ab0e61240640f8900a0c70f9c813506187960cce2098332a0bf03e412b505d84fa09fc20c505b85c60c4282cc5010c71415e21987590fd541563e18f6ea0a701c409a4853923e214a828c16904dd21f648f887ca09f11ac2368638a09b0d341b4504b8ada1632824c56d0b91411e07d828b062541161b69040a0870d44820c2e30856106281fc16f042140f62168199203540ee2158310a073095c129842d036140de1a6839ca06b06841195033847a078413750318dbe1c9a47ac6eb091921be432813b923621ba09cc139002a04ea406c80d11ea1aa243cc92110f140be0b0802484e308f4138502d8aea16ca815c92110b540a630c8550a04f108c229502588560c32811c23b01fa40862188256a03f198433f42558476066c12a501d8d7a1ad411e826f03c607843e0501b84760952341c4ff0a6d1a0634186150d01) (ReplayFast.packedGroup 6 0x166292ac3e508a5494e42c824aa4a30c0c39c924488ab10fc22a524f8cfa20bc47451cf80c2476418e91cea49b0d441c0524b86b244ea924c2eb0d91491e2d6848ea48b02dc177489b8e0a42f2369c6d3016200d417d80dd113611d2921c62d0b61490636e910aa47f112c20c523d8c9a1f8a91dc40904ad48e61d281fea46f1c3c845523588a248ce33a8270a463192c29b522f832a05b236bc6d708ed30be0e3849a97732bbc61781c1177148b618c82a2a45710141e55217a42e048a914c0430dc2122a913c043244b01b40545223889a09aa910c4272035487e221826aa19f0e3c867521d86a605b290dc35702d9247e48f8f9505863e3290bc83b102546568ca849aa3e716c48eac6330a7146fe33a826ca36f18bc34a519b8b5a23d28c9c06f094d462628080c0a30b36d431c5061888e4182877c81710e9439e02f83190df20a8a255c70f0955433e898905fa326468a43bc0610e060c6443b9130a0731b9c2454fc181be0092490c66f04e121de45488770545247e16c82bf1f21247638882b092371c5c255490b80be242a48ac44b21dd243611d9038920b01948db42b584f60ad2398c7311ee9240e233921691ff01548f948fd80b2466a47dc467231123e603391be91ef11848c248f180ce4752477c7c31f81239613a90ce91c7439c28c4249846e0922131c23904c5225632c905e851309d4144424b846e092a126c2370499091611b8244848f08dc123447388be11ca132c23904c9098611c826084bf08e412f42a184ee0a8224dc46109350a8e13b82a2911b22544464863912a218a42cc89510b1213e44a884e907b225441e48c391e223ba449c8f111852136478884c9033224c40c482d912620b240bc8e5102d229e47288a6908b239442240b3920602ca45bc903116d22be48188ae915b2454456482f923e20ba40ac91f102922ce48f88b28e672484399488f9242223a442c9211109238647f890c90672474419480b9236202a3bcc9050ef11cce47e87328d5323ec35448df91f21aa246ec8f70d51188e47086229123238c311488f91ba188a417c8df0c45100e4488402902b223c20140b3905e02ca004c8150011204e40980089017202c0044817902e002240cc8190011473611d91cca4331c3c25251d980c247628bbc5f722ed45e61139178a347019c8d1438b88d20e2a8aac27922a90a1e36a8286a24711b4891513180ce44c28acc66d22b1436623590d8a1d719a487550fd85a643f286dc46721b5434e23390d2a19b01dc86650a980f242a2868c70b21a1431e03990c6a04308ec810416d847e05b2177c27d05dd0ac613d82b0855f09ec157450588d61412128c23b04a1094e11d825284b308ec12c429b84f20a6a14cc27905310a5613c8294852f09e414b42ad84f60ab2244c4670911123e233848e895711a4255435b84fe0d6a2bfc46d0afd0a4e13c829284db08f41364273847a09ca135c23d04d5122e233848a890f119c24343bf80ee0efa8f5c71323d543c622590f0a10f01ec84350b388ce42ca82bc65720ad485e295848aa42b104c20783c2a4270c9c86a52118aea17aa907c1d9004943760928024862b086c86e430f861e102418a520d898e4292905c06f24131c3c85243c989a211a42ed83c8a3771b9c8dd5043888e410a903c16703fd48161ae81b090ef224c43b5203874610628c1c04309ba460a900c70d0e6a1b2246ac62311aa172284ec00d026d0efe13d83bf213947fe1d883eea3fb09ec1d88715055d457632c915c856709ec15951718e2645c28fdc58923f323a4464c91f1191422603d90888b57059431c459d8b56167223bc45f08ed0a9613b82a4a3ef1c3485e51f58282023283dc27b20f5463e13b918e91ab235448a88e0a0f70ebc83d51f38df2466a8f8c07521150ace38a82b2a3cf08848f345e7a24a02222f0c5e70bc147be38484af214916662cc8638a3db1c2439351eb88d201e42f484aa895311a403784a8906f246c41b51e98446479e01f80a8a33b1b848ce51e5895e1c9a8f1c66d0d314786257872ea33b16948ce51df8e161c9a421c84311fe20a2886c6e12219477635a8728a33709dc160919aa3671c1c8d951db89ce1cba8ecc6fb0a9212628ebc6bd0ed547561c791a289a711a438484d3095116e613d907a8b6b16d431385b8a3a71b7c885448d88ce12328e8c499239f048c41d88a4a39b195412951cb8e524726356876aa36746cc3e04841923621028ddc467009246ea1c8c2770721471e3c18418a38b15e431c51c38d721aec01251c1862e04da8dfc461073246148d19193a326229a8dec4690dba012426291bb8a6a122a299c5330a4618e22f0c5e10c7146e62ef81fe877b1dfc20c43b7876e0ef420c51b78dfe11848c285c3114e1ecc472890e9213246c484516d8e1213148b651b589b61cba8d9c6af0e5146c600e81068e031b7439443918e020e42049c7350eb50246227841880030244000809285670ec415951af88be00bc23b50bd8e6a1daa10cc21921794676233919ca35b1c1c39451ab8dba46928d4c85310b9447e17584189133447c44c51a7849e06ca8cec04d233946963858728a34709dc38182a4a34309ec159519f88a219d43fe519d89b612328cdc31905454666228867504dd465e2d281aca32b41f4451519391ca21d28c8c62f0a6d17662ec85d50c71)) (q (ReplayFast.packedGroup 6 0x41a402293b8a81307b40f98024a80f17c42fa85750c2550162ba85f90b61500e174832ea80318fc9c153ff8f321e7c36453fd8f561e2c3e653fb889219cc0fa826ea7f31adc35587a4a7ef13c4274870921154fd632093d4a7e711240f0826aa7e319cc0f1826ca7df15349f6c81f11ad4fae33981e304dd4fa622481f104d54f9e33093e58c824f549f1c8c10cfd4f86087826327bf216c340483d907a23ca9eec6eb2336123407cc0f904b14f6e319862f0bdd4f664108262a7af17ec9e353d58842033412553d38ace14ea7eacfd51d2a12cc7f34909912e24243d953d18e6e14129e7c4350fcd4f362e98638a713196c9c453b98cb64ee29e5c65b20790cc633887fc865b0cc4207832ca39b066c8e653a1885a4e829e4c56d111d4eae3de93aaa78f066c2d853c5a42a0caa9e1c1e704614f0622787fea77f193c81e53bd81e641a29ddc64d0cda200c34c53b9886a406a9dbc43520d214bc22e53b5818614529d9c66b0bfe1a529cdc64d27350abe38a82aea76310a499ec44526794ebe21487e8a75b108c1f38456a75707a41e253a98cda1a5a9a9d3530fa14e9e222880508ad4e9640287e6a747107414183db06d54e860cc8250a73f1ba414b5303887a1d9433484f5023e4c0a9cec44120c54e6e40487e8a73305943c0857ea72f1e0c97051e3900e478a9cac6e905294c163249304a7270d341e88366a72318f433c538f852a1bb437487eaa0eb03cc83a538d88524e2e4029316a71310d43f45387886a09529c2c16f0b154e0e27a8514a7031b943d286bd0eb54dfe3728092a6fb186c2c6537b8cda20029a9c8831231453e153914ea4ab10fc92a4fc7871a0a7c1ea8f9f26a63f1a9bcc67926ef230c48b537580d6029a9a5c64d086619b4401844b0fd21ff43ff874f26954dce2ad864b0d294dbe076936ea6e30b8c227832ea6df0384012536d86a20e129b5c6e709194da61b493679106233a9adc64d26b54d9632687e6a6c703d40ae536189ea143a9afc7230f9d4d7640187e6a043193c810535b8cda200c34b5021a042406c02280e5031600929acc43b0cce074c3d88265073a4d5e444885ea6ab1bac24553538e220aba9a8c64f20354d3e039832ea69b200c3f4534388624d0a9a5c70d03694d26401869aa68f15e40b6534590b2233a9a1c64f25ed4d063748298a67f1114212933d900a116299dc425262d4ce62ba85eca66f03c483453358f261f32999c0f104a14cc633585ff0d2d4cbe27a8550a65b06841c2532b80e60092994c06902794c9e07a8310a64b10a498b5309889a4c22991c71309494c86140830aa63f19a40e9849321420992981d3030aa14c760bc8248a637201c22c5319834e406a98bc44108b14c562cb8638a627124c2e653118c9e4882987c1c707394c163359304a61b107432180d7261706141265309825a2482983c6050c921a5a982c5f70d2d4c0e4308264a60322dc42b52ff8e2612a297ec6ed05294bee2828638a5f311bc28752f781e2095a97ac04d2071409e21f83e1204d4bce0258292a5e3157439752ef8dc60a52976c64f20e54bae3278256a5d301e425352e7887e0f9422b4a458db649f2201ca4d148a047c51f439780820a5a1cac2cb24f90bd602a814501110bce106927b10ce0002059c27508c2209441190b10276441c88191a30932126c17a82f3072e0e540e68403101e13f4059502f80e240ba972c70305454b8e93e814722414b860b1835a90db169c43652df805a051c89092bea5bb19b43fe52db80ea482236bc5870dad4b6683e805904ee00bc367880f08ee11d427e88918c86154440f88908b4301cc2d052d7904604ec47f51d78d6e475a96ac6ef009e0a5a958c6ef256141de83b85c8a5a70b3436c83630112219c14452a180964a828e0c6db23814b463398270a59f056c08252cd8efe0d6a965c6e32215469e02291a6a5931bbc027925ca58f1a442b252c58562410c8d052c380921222960c69102a6159295fc6d124f94af6377804f091d4aee05c90d8a5731cf417752b7805e023a95ac6bd0d5a1e928fac02900aa47d2959c04b06fe49da958c04f09194abe2eb85d10c714ab62608902a5571b3c95352a98dc2135c481519b809a466a481c04912054a9e23b84750c8615b4952c515116e2242951c6d924f9463e37e918ea5431b8c94fc37905314a6e37e88fc86c30d8494d529d8db611d2265c70909954a6e36c8288a53313fc3a0529786a20f1294ac70907154a4e046912505454a46270872ca51f138439744cb89960e2a946c4cb0e554a2e38b82b0a50f015494352898dc64692943d1d9250b2284045430586ee0c12941c83101b9293e10e8a4ea5030104053527f80d2052c05a90dca4fb00cc17b9102a4f700e41af828880c7018c1c782a4a4f3232c31152778dda0a6293ac351088e0f12939c6250bdd49c63558296a4df10ac82d526d81ea14ea935c1a1205949a60ee816ca4cf0b0c18c8c08a4cb01ac10d80a8a4c71b8c14b52618c5a1a52182c3050525497e36d910320e211da92ed1a105620a648218296a4b71bbc14c41b98372202a92cc04309b2029a269c06f09a5495e03480a2a40b066421686592035470601d84770512160490248878df20b241514541910e0e7229dc53b0c52150286ec70300ce04ec8e082a2923b058486e914c8b430c9c48e45998b42) (ReplayFast.packedGroup 6 0x477c1954d13881610442294a95852a474c6838c451a22342436e8d13285a509c68f8a9523da102c2088e03287e159a689d42702a63482684c41708221564684832f28ca344c690ca9306722a2268fd0c92851344e3188411100a1ffa688d1d30dba47743ad4d078dba14a43ad86b522dd311614a8d07188a474a434c86901b934262ac906a988b344468f86dd082e104431586351a264694687832b0636348ca0a92a11a4234242db8587188a0d0c6054d239a461f5c205841525de508402583849a27347c36e87291a1a1bcc38587091a1e507c689831b00ce291443782a2852b474c92082949c07380c2598de6925b00b40148d2e8e371b748804295a3a624b472081b91a7634746f58029028e3aec14a8db9148a1b6c435882b0e364b8c8fa80591ab250cc6e4471b895e12cc9048e06852b347475d86e90e360a54379870f0e223ea46e4808d1046509495f42958e6a1ba414a52bf827623f46ac429584f2102c31584150c6a508414a801327fe1b24895d1350fcd3aee39a82c1059a0b5c6e48db91bb209ec38886e9284250c400986c8925b06e44968d9c9a7f1fb471a492d8e0a474c205841706161ba4394471b848208fc85d84af24121c6c8808d1c8e3712bc38d84b32202381a38dc4af220237aa0dcd1d3082e08fc20582410e3634fc0dc84ab21760c2c72044ab895e482425584b7096a3402255cd13096234420dccd150816105c120823f0e36446485d830b1a7e12bc11e82db096a51ac70b8d371d763c6c6ff827505ee4afc96d84ab10ca21ac0ab8d550bba20ac4968a69016201546bb81b905e9446668a84b71bc934fe69f94729c6f510c6b34d3f8e3612bc8e98417081644641859461096e12d471b8d391a5e34cc69a802d0dce14a497a84871c76349c2d194651a4a34fc02a92d3040a081ca364e3785b6102c20a87711b7a38946f782f70dce14a497a84871ada168c71b838906c62fd288cc71b28c2090411f90bb096e428e3b88dee9c77105c2088241047a04f4851838a9bf72094044471b847e090468582db1b2a51bc85d91190052051c38d912b117a1bdc02d911b011a2094411907d220e38fc6fd943b0ee2054c6f786cf08ea141c9638e3aa877199411a810b0ee2340c6f786cf08ee11d4448c56d0a162242960c7711b4944ae38d8d0b1b2a0b6c6fd84170822090411e84c928ce429438b832b027a054a6fdc7711c49375602a80571aae42a46a348bd8ee2382a38dcd9528de22f48e98dd50e3651143f68e110f86516238dd1d31b2a51bc45e8dd5048208fc85d871b1c06515c9044dd58e6a1ba413c86310822375470184690e1e1b2484587b50ff93756a228e129a03379ca228de0917b342c6ca946f2232051c0148241047e42ec16d86f700b6023441191071c7e16ec45e8de7047e08f46fd87ed1bea1f1c47b8dd5225635ca45ecd0b1b2a51bc88c814705b600a437b911b00b6023441191071c7e1994412907d0d9e11dc23a86430ada141c28588bd1b324b046d748bd8eba08d4120823d021604f4a128551064e22f4680882ea233090411f90bb05b6474c3a18d391a6600bc3b88d3d288a51d4a1d8d350dee016c88c8e3ea87700bca229475287634d2a37cd951a160b6c8e98743082e102c185877128de34e46978d3d005a511469a86f700b651d40468823220e38fca1d94719a6639063738e40a877016c37b8cfd05b608d488d808d0cca2094a1d907d1a4a1514955546f8ee2365468582db28de51c402d92df1b0151bea3794451b4951bea378db6a8f3135429494778b46121aa3ac13f20d65192a28d4511ae551ce3b88e1ca8e30b6c31b86310c5618d48c292df0ee2016402a8e0b1b8216846a9546f85b64b7c3b8805900aa38946e294331aad51b6a288d28a8d7051c69b5469828e34aaa33d06b099229eca32c145028e3492a31c15d20d551863b88d1ea39f02c40a18549239d474603091d0a8bf0b3c95f5457a3a61ba413c8735082a18d4a2b84ed0e1e1b243f687d70f0d5176026915e9c8314a40494d5f9abe1c443868dd09abf38e438a8dca9abb357c3f68d5c9c7f016c24d4ddf8fda377a71ece411c6e38f43f68e3e9c8351743eb8e40a8bb1b943bd87d71c76374ca2dc735224d51663eb8e0ca8af119c23484eca8ab1b9ca255285a50a23daa29c6b50eb5514611f823d0bba07eaa27c28b0615513637384d5289714a42455449904602328e1c23f0482470a948c6dd2521511e3769414a3a7474c6d0544589924822a21c057040e0222a20c0b102860372a1fc69108b150f66c784b11b3950ee02d8241047a04f41938d3105821c0ca1251d3a3a650e63b98d9ca86f1a442af54358e0a45baa15c8990119474ea1591d3081618ac3f55433848208f4193813c8da714343695431882a18d415994150f0d50be1d79180a7b3198c9ec542da84e054aa15c76f1b4950a6a14831d0632372aa14c6370c6218ac31a8d4d063642d2a13c241047a04f2a10c23f04825082a12c241047a04f48358317027e4a4aa11d1250119508614b82790d620092a0fd41f056e0b34687541f9b620b04686541da83a0b3c1618db0a83b36e415b8dc8a837053c83554198382097a87cc653085e43e2a0bc71700f64b22a0ac37b0529504e06b824aa60318fc06b824b26025002a08c73b0c71503e13e827b06515036320931ca817))) (q (q (ReplayFast.packedGroup 6 0x11d241bc1b900a6002c14a81231b4234ec6ac8029230a0234411813b106e35e403b8dc9125b1c0c47e48379b42356469d81b9001646148e78e2f052a014c0918029011a208c88388f71a7e38ca090c8270372014c14a81231b42105c208823d225224b4895808d104a208c85891071a32118454a831706520a9c1978077024236e469d8d591af209d497182f70162203c34f8bb30396126a090c461052a06e40298123125a02344118837220e44a437b849b232e352c6978d71016204840e581d3136a202a8cbc2950372014c36881230dee368411a92df19fa3494a0a94711a6d34667038d1911ca36d2895d1290372002c89584b5230b37ac70d512b9c0e12dc6ff8de11c8222f26f5c4b509663884a268deaa19b352c8ec8dbc9ad7152488d4a9580fe0a540918a9522520a5403f8153067229ca64bc4c128a927ae6e487711b9522966aa8d771a6e370c41d802901620c64969483ba3ea34aa413c1b9082201d420b807b06520a5403f8123104e50a454a48398a5242ca413c411037201d420b807b065227146d046a58e1e1daa091cda120e250fc6ec86a5269e06e403d9071287e1a94374934f0372002c4f5829906f6376403980770036105c31884110c6a0b6c7038d791ab2209c09182b3065e38bc2fa8e33063a325a413ce070dd2102c31584150c6a152471787352256449a352c2db059a36e2091c73520e2105431a8dd90e2227ac86682db059a381c6ac8d791b72118402d81450dd24d3c0dc8d3b0036002c01480b1224e0a6414b837906f60bc46b58787040e057c8fe8317024620e441d8833101e229441394410d4a4b0404585071bd612bc85949eb85b627aa838d18520e246ac9a78d0b037201dc03c80712482465ca25943105823702a25c2c11a9950c60dc8071082201dc20b8329052a1524a148153153146168d5934f037241c420b8411047a1c04384870b0e0a01f41959431251e4612a18c7010e1641c468582c11b894d3e0239430a35741c48d5941e8567105c20891fd269e0acaa1ed1ad10013436a1e8d0d1a3950fe8388d0aa87b50f46e482bb1b7150f616482d51b61343668782bd1a1950ee0f4822ca8631ba41848296a0e350c483891ab1b0941c683882bf1b1150c68388d8905b23672838d071044e3662a16c52f2279509e0a581b8a0e341c4a10c00b007a06e24e0c23f04822702360c23f04821afc3608024a83b361415e8d9ca0e341c46ca4c978b86325aa0dc70d0ed541c6a0d81510372025c036872f20e1506e05580a309c613940368dc505863882a07c317281d505602d802f011a446c41288230a8e151483e9107254e38faa07c13b05454b4e8f7882281b7036c41a88268e571bac39552c7882e102c11d824102020414023830ca58312cc24c52bf82a200f405352a1847e090413d807b0049448636d803b2242440a94dc637047618ac120810501fe012429b528b857602328f7c277106e04ec15182a102421a8c0e4880aa3db18242ff84a4a387470c85251e1801604f28eece1d231e370a8cbc2c11b9546160ae81389bcf12dc6f3516f80f64a2a864c4110c621ffa838cd9d0586361275dc23f0476465a6ecc2c105b63722691c7ed0369271638790bc8a17142c4474295837234ac0a181471a9201a468541b9a3a606e46ca892b0529270e01d86db1a4629124e0c6b10d660092495c6e700861364a2542959d7637646ca81b9082e102c4e1827904f60c2ca0e89af052a24ac17b941b04f634c4208940f1a4a0c644d8492b847625a435d82791a5e035c06689c512561564852916f1381270e838840b082e06e44e1804106163aec6ec8d95219234ac6c582f71b32138c5fd943d24124b02864c0411b0141c60dc89c300823aec1678d8093873aec120823f004a270c3588d95037241c416182cf05b24324054516f896236d2864d1c31b0236146c4829907c646824e1c4691bb236540dc9071138642eea1e8d8aa0e3138c6cc4fa98d7e1ac42ac875a9d7736746eccd95037234f6272872e9a4741c423a4d1f8ee234f214ac2951a65346631b86310c5618d469a82f7230934266d883191a95302620b84111a110a5617b8db28373105c2088241047a0a546048d151bfe51ac68c8e1d03720cac6e1813d0636055c6aa8549153106e614a81b91c361c2c68c841708220ac4a31832e9a33474c0dc82952482386a604c1b91b3a474c36e8c090e2e1ca2604cc09052a3452604c29518120b046e14c45811a44948c74c0998120a5469b4c09981247bc62245e780b2179c8c74c45852a51ac60491d3248200a46e18059011a208c09d918f1c39302614a81b91c352a560a98a74852b06e414a8d9c93d70b5c6ec472b89aa51da14ac295251e346214ac40b082e2a5418591d30dba0a542088c45065e47844f584e121a21caca14870918120b0468849eb852a104431889eb18171c1c40049eba3c23114a328417052a10441978241047e102c54a830b2176341c13c91d30dba08ec3158635251a0ac4a1489eb004a0a2c02585b11a220b0402c8b5b180a02346058823030a04ec6b6929b1a8934466988dcb1b82473c6a649eba85226cc4f582c11b9637042a48d4c9a130caca134d07805200bc6994c45a3a61b7414a8241082e104411e813d234a0caa54ad1d31a0e3114a34829523a6341c6228d111a121b7420b8411152a) (ReplayFast.packedGroup 6 0x4b5c6a8481b800201f40918da1082e08ec20882411072206c005805300ea0ca447f852f138a50b4083813f05e20c2404691211a1222f247fc8ff1b85206e41c800100fa368440d82b38566370c02c8c448567105c20889c505660ca2622c6f9188923fe6aa8145284623fa622c1231b42105c20889c5284a0ca240dc83900fa048c43394291036015445e89eb828a023245ec8230276221c4f54839800201f441c88bd00f6051440d48bd80f650cc45e8a95828a355245ed445107705146ab483980fa000423492a1008a01ec41c8d670ee235b4a228d689073048c0008469254201f4023807b00fe368411d883b104a41f485888390dae22f4a198a951e36239417892ce952b048c6d094451b6e389c47286e505e2024a45ec07b082e1044433832f22dd219e085881a90771c5c03d808d00aa20eca19881b8ee2206a41dc0551baa355240dc6370c6218ac31a90b5056638721c8c17f05110bce02c8d8482434d3c6d9400180fa04840008235804e00bc0168da10476090441381070612206a000c1231b4208ec1208001046a04fc080942d01fe20e41788309113e0e4478d42358002048c6d082f300b60234412907d046a20e62838838846b048c02d808d104a42c483e8da1018608ec120810705e20c24472823510373c6c6d9944d1b6d0bce0918da1047609046ff852f285a05340838d5305e20c2402a8db5011a219c47240019b421cd4091800b008a206c000850701de0bcc83e8839936a209a40dc047008a002c09182f101da0bcc85888e51b010bce179823f047a2094451808d011e05141028d8f0dee126c2dd906b03f635141038d4685e7090411e805b00b201546e08d53064e04ca000c047008a01240618123047608f4082813f10362094046800100b6016402b82051bc235946da8dc11aea1b3c179942f1bad206e0918da12162206c6b18db30da20a243ad83630dca37c240dd07d1b4208d46b286d71c1a1b943ad42358d9e117c091823500b61bdc046911b1046441c24d88390fa61f5467f827510190e4640d88e4824301f4090813f1b4218dc318862b0c6a05143b890b51c3a50b4005906a824301f41c888bd0186048c6d082350476090402d86f722360234412882320fa42c4883849b0ee2340c41d88391bde048429a88e511f30bc408348398cca1b3c41c84749077340c33280c3046a01240238def1b7a1b3c94e883989ea4a9a41bc3091e35209e29785351bc90e466d08027005e00b43b88121847609046f781211b790ace0a6906a824314d4184810680fb06e403e8073024227ac09181b900fa01cc0908da1104e0acc1c888370052347a41bc1b900a60a54091808d104604ec443831b0372014c09186f9052a0234411813b054a441c4128417082201cc19580710216002c03f8da1046a08f47058d7b1a063894230911b093619942df81cd02720574a2692d91bdd0e460dc8053052a34ec6e48e2f00523112159c1b9001644ac15991851c0d0ace25a82b28243209c0dc800b1b420e44090912b1bd60acc703412180fa368439a81b900e201cc4138053052a048c41b81211a6a37046ba8029011a208c09d888722fa0c5ca0d8e108243048c14a81b900a6209c03e807300e2368439a8391106e002c41c81210fda350a41cc6f70216048c014808d22362094411813b220e35bc37b849b0cca11846d087350eba048c11a88f70b7e20e444391a3062e0734a0d8d051c564b64a268df4907337443f68dd2906f381c69d8dc91af200a438188f9011a38cc411940f28350e466d08735037201f40388073104e048c1c888371072381c6e48d7911f2506c7194839904e0e440dc805300160a54091883910ea20ac04680011a0e00a401582051a4e3aec69c48398246209c03e8391106e368439a81b900e201cca0d88391b8235d48be8e10907306e403e807100e6048c6e18d7711f2387a41bc1b900e6014c18b88371c0e370441c8886906f06e40298295106e34ec6e480290e064a4a41bc1b900a60a5441b48398372014c14a8875105602340148d2a906f34dc6e180292846221a1c8ce1b096a37fa090cd3b1a5234c46a084b511f101f6413812100fa0e4470344999a4618c420884150c6a1e1c3eb87fc8723354c0918d351b420acc8fa88230276439c6e086e903720064005801b082a18d445e87350e22449c14c84991c250ace6ff84af096e20e46f0407d8242209c0dc805300160a540918837096a1bdc03e83910052023488d8823220e20ec15987711ab50ace03b8d470eba0aca41dc1b900ee368437480190016006c20a86350a920acc6bd87350e22449c14c8d7d09334ffc89a42b380a623dc14e8d5f1b421ba4005801b082a18d441d849905320dec159878728b638e2159c0190036102c31582b30fda439241dcda10f9238f224ccddb1bbe37721c8c6f7096a048c6d0823519fa349441d8825104641f48838499093615142a38d391a6e513468392ab1a6501f60dc800b1b4201f468380291a6e513469c407d80fe06e403e86f7096a014c14a81230c6e18c43158635047a0234411813b220e126c2dd8a951a9a463c8d190b5071a07f46ae808d104604ec1c88d57043e353a54ac4b50372014c14a8123011a208c883813b0822105c19491d9024612d46d086310822439c68887350ed6506c6af87fd0f861f5c6e649b58d9e)) (q (ReplayFast.packedGroup 6 0x4b8a682cd031a09354e33093e09aa310849804d4f8c7a16326a6c2cf25bd352e006915c93631bac4d84d478886116236cc65f20910d8e36c83629a8b112c9d54d438aea4f5a6a0c667283134fe01594428da7050c3694d3b883e4c723eac03b24bd1f4e0b3923880bf017c91647338faa1cca3bcc7d30ef133fe2108cfe9a7300ec94e4d3780ce4b9269ac429274d1b5e01c86d69a6710c497b4d318caa4c62182c047060934be16190e69a5311a48b848f780ca23da693cfc50f861f1c7e1489584762252692c42704a91bee1ba86fa8bcf1bac2f34d2388d24a8268fc4292735346632d93ce9a2b137c914491b80f6246a688c04f22a9342611d84350fd61d4c3a686390af61b22683c44521c648043fe4d058cea04248cf90330e1a1f02681c44327d5340631f867e99ff191ca094cfd8c82325e20f867d11825032622d0b323760c2a604d01b04ae02d48494a99834a096254ac42f03421e841c249b38cda45a24d8c4870cb24f7241bc647106d23fe218902091fb197c320867c91f3438413048bd885a0952452c66703820982443c1e108920f02433c32b065e02d49954531888a113c29848419732033c66b483b8cb2095a41cc75908b920de067824a8a63321419f8aaa8a431484298863887431b94a2d439f87420fec1cf48278cd2428412f480d8fa61f54406481b8cca15b438dd3ef0b8d093e022824f2362469a37dc16325991b0602c88868d3f41f485891c08bcf013492344e780761b6c23b44ab80d6058410b81fe824308fc120812086c70d8c14444998dce51e2179c00b21490a56038813c846b01a4a1340019b320bcc000806f09a250848e140018002342c6ca94210956126414a8da1082e10444958235037201b4034832909ce01a46a444e780da42ec9338d8489570a546ce449985e6138c6ca42f38002342a14ac0010e5e139c2708d14846b0544a16405380761b6c8814027847e09044d889b3004900066d082350002009c38584aa804f36840008235095e1c6c6d08027046a179c000829509320bcc18d8052893337042598dbf289a370a14ace031036385a029cda1004e08d42f382f3082e104419584af000201fc0918499104e46ec8ce81b9052a014c34f815700e2477443a882b0d8200a40158d268d8338dc6bb469f847a04e454c8d550a9237fa24cd28f00010bce70584b31bde3874a268e24846b368400086dd05e608d4384928c85e70bcc11ac2351b1d0bce24c80270002048c6d08469254246f441d86c120d604fc1798d8b08d24a84120823f004a09e437d823b005e0234412907d284a1a7c23a8507020e0bc48908d808df71bec6df46c188d2009c95086c100b201546a646c1882211a401392a1082e0ca441d86c1093200046d091bd0e12048c3b588388df708ec1208db1106e1bec890483b893200046d091bd08d2009c9508123082e10440298075065220e438490bc90732a546f291dd005e508a41bcdb11b7e00b4a15929c8933048c013823503720a54029801b1bfe4a8403c8075114908d60008499005200ac11a8d071a4e467469c4235846a126602d80270002048c6d0823b048220ec4208499103614bca16814d020e04fc1788309011a208c88390cd224235448ec8dee8933210400081230932016c20b8411047a0cac41c8139027e0234411813b106d20e66aa88391b8521066d09241000120ee6d08001248220ec02d8123052a0234411813b1b42000436e8867234a2102433c05b052a0234411813b037201cc433918f1b8613846e24867837201cc11e841708220cac09c807f1c4a13840ae483b9b42000438d805b02460a54046882302761b7441d91df10831244688942925c920ee02d8295011a208c09d81b900e620de6d2918f1b09206e26b94548df7141c47c44ab8dba4792013c001004e126638584aa804f206c2f380110026368400086dd0246126400581b9009236fc6e084b3004e372c60486fb1a9a05146b5481b8bce002c0dc80490002048c6d0829d00b2206c7018837181250a441d88230276463c15187031c1520ee013883b011920de00880130dba126240dc5e70022004c6d080010dba048c41b881b1082126639a87050d921cd40088013081618ac24c4841853a009c0058c091aaa20e602c829d028a0234411813b23b9206e00581b90dba14bc270881a906f002c0dc80490dba12bc413852f10374a4435a875b01da206a413cde5096637fa40dc52f0ac5179e000870909571c046d042b38db649ea03ec7090dba4a32000c07f0246368420b823b082201f400084af2376367425a84b72232379c4138de10566002c0138045008e12ac6b18db31bde38ec19786d11aa201540a2831d16b6206c04485e7104a208c6df90b110821c5c48d9087051242a42dd838d02e2075c6b9481b840a081ca2842b388d2048c6d0823b04824a84a1681071b7e053417883090df235446d988fd005a21bc472412184f2011c01240019b3a01f46d0823b048200041598027005e00b44138121020e23fc41b42b3800201f46d0881b1072219c159883908d2124495080491a023792433c07d0002206c234886725420124851486780fa000440d88390246368443388ff28e5219e6df886700b235440a288bd011923fe37392ac917b50a445e48399b42209c091800b00a601ec03a913d11fe04fc64b808d1b7e) (q (ReplayFast.packedGroup 6 0xc0c8344839886620e2a52c65319e11dfe3bf8d78a94710cc20c54938ca214fca49853ca93f107ca4f54a18e423d8aa4fd46528d5527682b87590fda1ee46b890e89a9304346a4549b803e006409954998f621f32a4bc74f0eaa35da933c451047a417493387e8a92b007400b8136a92711e42b35491879e0e72933c74f24cd523e3de918ca91b1e142be835aa91751843f251819dce46048af5489869a0d9aa43c6c300460d6aa42c01d020151960c294649a6f118469b548383820842719ce3310ad52060878d40a8ff191c9c1547d8e864eba98ed05d2639469e22591a68d531e343c886a8a8f70614a3cc79306d148b62b6858aa1df11249164d3780ce43bc69b4d599ab22152a3bc5790aee0d6a95cc32525712206084919f203a506a426c84d110151d60b88181103151ce374946ca8e30ed4194546f86ae1062a36c041053143cea10863321e551ae20f8645030a09226b2c43b1ac951a64298248a8cf013c92d535783a6199c1ce935704c1519643f8368a8c7003c00b80a2a8c30c441869459808e49daa2bc62f0a71515621792ab08ad4eae2b28eb08d3b1a749d5545187ce34d26bcc7671af1512e00581ac9c1710bc70587eaa88b43dc9f75443865e0cac0399138a87f00540058102a87b10bc3d086530fd550ce328853f0c6616daa18c5671e6d50be9f78041070139ee1638e7aa85b11bc28b54298dc61b7c1c35419a832317aa13c16f04b1509635e86b50f81508e2fc8575284311e48464919911a2462a0cc341185550561488386a8274f043fd86710e2b1c543e0540f84fa09ec19553ef87024c6414b53e18aea17e432884790b5d0e6e3e1839aa7bb07c40f58024a7af4e9c9e7c07706514f1e21d8db2a7570d1c1a28c02a74f0cbc194871123414e6e32890b8a6eb11447e1532b801604da955d2ab1a314ae605d92b8a3cb479401e801501fd4c7e32d823b2712499c39a8108a63b195c22e874d24cd4c3e42993d4a40b1ec49874deb90be35664258210912b34c4216823b0cb2481444a8d4b1bd6356298cc3810dda0e12980c8b31192144430f85889acf0d446b352f782de4ee2972d02b1a81382e1c186e91c154b8e6f28418a5bf01c40fc52d98ce609ca96bc665210223442a8861f0b914b4e3288536a45b19cc0fa82729ce71ec42b681d30b912046408808e9cd339cc73482d31cf147268e4922d1cb14b3e0db8210a58319d48274c0b8e0a302a955c37d27714a9e3d892a18ada23e633388f8a5231914948529d8cb64ee41be87eaa48f491c615529182f60922946c06900da0ca234ec69d1b7d453e0f2914ea4f7104c1b9830ca4cf467c08486750e1a45ca92fc80526751a76402842b0d39483e215836d241d49260bd904aa48f0f541ef8b22a47310ac3cf87550fc948ce0678246a45b0b6c1608f9e9d1b12c474652298106084a6e0c06b1b81483e1808418a40309bc0388270a3fb10ac0d180f704a1479601e80a2a3bf442ca1e51dd8e52442c38387faa3b315fc31c4f17a3b20b441628f16a3b3395c15c8e54a393472416382c51cc5472679582dd1cad470e03581fea3830cbc194871100da46828dec03f070d37d62278df4a363113482051ab837e0e72843c083042935ee32a8d7a855f0abc84382ad00ee17c28d3c7bd1001357e2158d5f0701468e2b38eca9beb1da43b38df4a32f1ba41c4518591664e0a8bec7210fa138ae223823d03c2221c20c8321237d0f1622583e306a2078444383c50e2a38aa8b9d04f036945c63d08388a2d3113c3b4832b22bb1c546be51558aca3cda89ec7a11b492a561a58a94856b114433a82b4a26b043c754512b8c4e17b2894c21f04dd449e0f3849f0be1448631386330a7d446613f8dfea1cf0b9c20c50e583be483a870c069014d37c607e8df0a19b11440859232a16b07649a350a389261532850c23326ea08b2835c5fb0aea45ca822c43d04c5408611f835320813f1630082309c2f04c470b4e2b910e078471582b09f8709c405a8dd09d7701dc1584e3d8cea40ca71cc1910346009271bc66921d938ce45b93829b6f19446db4e2f8856104c1b8830a9c5701cc8df42b5856a01cc9194e278d564722712c1c70421387e20c82e70ed538762098409082e378270dc41308120e0a70bc12f0049384e0c680249c2309bc82881fe9c1b0d543c34e0b87060e14703c04b052d380e29f84d50a7937fe1a980249beb10ac820905d06aa1b226b1c65108f2358c2d74df18cb209626f7d34f071135de3dd8d769bd706440124de7865637741974de589fe14041774de1a0ba492420c4ddf808e498a6eec0732341376e1aa84189baf1abc35587c09bab357c1c44dd38832417417386c89ba309bc1388071026d3736024848e9b9700740ff4dc98cb23db429782569b8b21bc1444dc38aca3db26e0c069237d36fe1a38c2a9b7b213c46d4db985c610ac0009045061536de23c85369b6b02ec1774db3821e19a41314db1a33e506c0844da588f2181c2da4d8f86da10626c5c75d1afb19d422888009af7069c12c4d798ed21b226bbc7b70d91302632a8c089aeb03449c14d738c5a20026b8c2e7253135b630393c69ad7042c1384d698ece4a626b3c449083134c62168d309acb074c33382609ac718cc29b4d5f88260c4a6aec34b0709356e0cc842d04b13566216901a9aaf10ec98f4d55859a) (ReplayFast.packedGroup 6 0x1c84618555f807611da52cc64d14b1348e0278d23282d55762639192a53f089c0544899913244ba949c2c1028e016494944ab871a16ec2554d3780964a7a13bc2771a6d3eee2d28fbaaab71b3c25b91aeaab332fc1e88ca4a0bf417c79352b7896e4adaaabc5dd25d155569588557257921be38182b700be21bc0294a5988522962aa9c2f92205554634592aeaa9f1bac52b554d884e09421b8c37125c1475632891d50b6d51c62099470aa9705ec6ac92909f23111c7c85549837e43b41e78deaa8b30deca2c4e1f8856410470f5441882a10441e0487380be510441a8872aa8f03cc29d528b805a4a2a897c05905820232793c703225d3c6678c8f2705763962aa2d3090ed5550e32885aea897005ca25550fa7c6091a996c4290fc94c6e31e865f209640b68fc867a9a0f06fc531c43b1f29296640487e694af19242fb902c94ab10a498d4a518e460f543e8492586a20f8c99648d9889a19d491a826f03b2385a30ac64114ba190431e8a63124a249ca8786170c2a18ec2149537100a11149d7883921f21f9c977874d14aa29643c4879714a2341c3388a6514ae1fec3d38d7714b6074c1e888d894af24944938d790672295aaa0d4cb122f0a0c78d48d98f9a172446c8916aa7f1c842498f631ea654f638484a4aa771c843978f62aa731dc43e752998e9a4a62a9bc7530f3a1faaa9ac80521e154ce32f867caa63107c1244e738cce39ca919c647246544f60d0913c9adb19546b64e3ba5b638ea6a5c23b1a95533e21d94cea16b063c85a4d6985d635a21b1c03706c5351e2128d46a81b107ca06552f882e00043a1840b0621503e0168f1a8167019c0594d098cb63422433d40f10cd47be02e91ee9f8f0c5c7e3491d80e22472a96c421049554ae00a800b020d54a667f8c509087063442155278986182aa92c5a525a54116375848e9f77168c1c2479b821a536a3c3c3550f361e1a7dbc10d20893ebe26186109d53005400580fe9c87390c72481471d510dfe32d93b906fe547a6e6c5351b9939fe16a82bb1f5530d631f863d18690bb617687409cfb39f42588e7e9d1f3edc2598fba9bab37542444e89aa0e3a247478e9e9cef3ebc74f82c31ced548e31986290b6554862108248aa3f10bc3f5551d881a10141c1551b803a003c081551986aa44eaa8bc2b7059a39d2a84c2792a11545632d87eaa267108c899551381761062a88c41306a2379a917c00f06a606549f74d7b885a35ea2bcc579245d543e320863f14bd4c561aa9314aa1b12dc7e94d67847a359aa85ce392035541ea838fd709663fa2a84c27d06193a3e2588e8eaa0f12d425b8fceaa0b18fc31e8ce2992718fc31e8c92a4d31d0c00048438afa49a20eac84303a9540e1e6822eaa0342cc24390db0dd60e1a7d7c2c105b63ebaa7fc6e109194a76217929ca9fb190431f863d175137560278dd4a4f710ac93d54fb8c7e18f45144f8f885e4ffc3f545378cae14da736cf8f1cee0adc7364f8f859a0b047c74a6994d2294467f8a6ea9f3033c5a252e5a5ca239aa7bcbc119fe2d32a7ac0ef004948be1a9922ea9e71ba41cb526986a649a2410c6631042097aa78cc87170220dc54953158f3644ea2cfc59f262947ae6be845123d609ba6e9c42b1ba5384e0228e12a9df214c67f54ed9fca3fec25a8e92a9d71b9c2434dcd8dce3732a74c19d00a1390e0a281431c854a067658eb10282397a91fc06f25013e56331882104c13e466bb88009b1f0ddc6c74f8d86a248fa735cc51154e4f945c94e699f223e3473582bd05aa39a27c6cf9105ba0b1c7344e6b9cd60b247c64f919f223e5415c82d11cd13e567cf82bb1d053e467ca8f91058a39ba7cccf9929d20af416a8e76a9d339b41648f8e9f333e6474f82bb1f5d37562158049009a3752a73c41308120e22a72c6b70afd538e0f186010bd953860678b72a9bf41f48d74dffa0ba37fc20c4f2d80de056a19dc31d06323cb219ad4df06760cd45fc54df9886301c1a08a92907703cc41d54dd976e2f041a08a6ca9b710f49ec44bb976e0f545e94335866a0cdc53c4083810612eaa6cc65f0b89535e1eb8aa69b9700546e554d58d861ae43e0433b86760cd454454d38caa34caa68c017001606caa67c66703a6099298ec6c30d621e92977c45126393cee78c92ef1e754dfe68c937f27115336188804b2681532e96a939522ca14eaa3ec62b28fa048a423c65321d21f9a1fac211108e21244428853073a0fd4948549f8f26527aa64c1c11bd622920f2c1e5054e0f1aa63d16525e60942a62c23b2989521e0cd82588eff521c3bf54c58cb645ca40ac43b1029350e32a8d42a98701c40fd52df8dd20a6a099c13325bd4c7e228823b086a417498f54bd81ee065c1285419877252f26dfd4191b7d4cae006932aa983086c1375419a2825062a31c00d001604d28e1d463238552fe02080a28267007400b8132a21f413c8875419a97e506298ec23d263952fe222842908b152f60b394bb8f060d6a9abc43b26ad4c2e20f930aa9730a0c615530b8c8a4c2aa5bc35f1e3537c62188df09533195421880f7153152d612c92b3061552ce15e8e94a96319cc8c554af85063c92a56d2fd272a1f92a55c17f06d146ae3d387cc911305fc825481590be22248d542df85be107440a51ab869a0f3c8d554a9801a00740d854a7a772502c0d843038832))))) (q (q (q (ReplayFast.packedGroup 6 0x3c6678c8f248fa71f4c20c491fa61e23a2165c91f05960b3c15b8f9eab3f34d440283e52b011b0e1d18d7d0cea1b0aac5d31d0fd556061d184450ffe571cabfc4450ff555e64028f6c932b11ac2338539132a14eaab7c2cb1e35558e31290e29f5b3a7415d8facaa2f0e8c28c5281aa2e3c6a73cc2cd056e0b3c73c51b9a37209ba7edc0a525013a46ac58a0888ab108c22a4a239e6250324e3ce8b138e3a424e4c12d2b011b4e235846714450e8e36989c907461934ab7840b0fd10e8e4e493b10746273c7ed89d90d0223a4429846b08ce25ec8e984210c8257b41254fdb8da627249c446d393924ec41d186d30fe63f6c34695df0cae273c34088e910a6474e4bd89d919fe283a7edd1d3209d27261d18743132a27243f98001209d27261d193b113923db47d48fdb141127269d886d307461afc35889950eb627dc00d80211b5e3db4827852f2ac63ae427181351cce3b5c0a08938938f12c475249a5900a4eba4cac6bf0d62195c3ad496d8ce218421d1c3a312da55fc32d8d331303408c2b2496d8746577c7b643a387461ae435887291b2a3db47b187f30ee6413c3ee8f648747567c35f86b92bb61afc35c876b24be567caf895f30d7e1ae4ad3876b089e273c2ac89a513021b4c33d88e9086657d417188b310a60c5c27084e30746042c193814d06162604358801305320d7490791c9132a25b4abc93d887471afc35c876b089e10ccafa874305c610644e786b10036004c19491a124ba0e8c18580c322ce271ca0089c8abeb0b8c35c86b10036004c188830d029a497419455a7abe2567cad3855eabe7006c0dc80f50da6157c2709439a8720002af8d1af0da557be2358467106e092c50795ed818641baacfc6d3235e10cc35f86b90ed657b401080130202273c2b2959f20b61f747b6559f8cee15946ca959f1ed957b6369846b08ce195c3ac88390a6e200c3f98567209e1384a1c8da0abd7201441c55e9819e3ac24b9c6bf0d621d6ca1e8972ab971afc3588435266e4ee43ad87eb2b9616a2ad8c46b08ce11b42cc859f2b61579e0bd9232abcb1ae4358846908ce1c9c85d55e388420bec12555e182f63bfaaefc7f32a1d35463a58d50abbb195c29c4a238cb2288a369c6d31b3257743f98f78abbb195c827559f8fe6413a369cf6108ce3d246cc935b0aca157c3968f790fe6413cacf814f02a23b3475986d30fba3dc2aedc76b140704b491a49ab8aca13aa4ccc9ab140607044cc55d98c76260411d904e929f074c4a755d7821e3b7aaeac99f143e286421d81d325413f6e2338fdb1ea1574e320863d13113a1e25a8e86aba34b5cae7c8e70cf1573645b88ecab9740f412a931cab9312bc309872ca9df53bc47452c181ae3ae2361d0330d8527de11e92c092e727dc4e88cff12e5571e33894d4934b198433189a4ab8b05fcaa449818c8218fc4c055c3888a1062ae0d3770fa156fe32295bd8f26412a747d46b268a1632741c087042939f673e8e8f1d05288e079853893df03cc6bd49cf94464e344f7833d139d56ee40290f8ab731964079825888ab0f8422a55b78ce217d28dcc02300360ecc8dc46c38d721b0c3e095b588a24faa7d9c42f070939f673e84b5096e3ecaad9c46708da1e84ad8c6530b6d56be3c491aaab5b12cc73155ab869a0f443d89356ab5320146df55a788d6119cad2c75901ea41baacfc6b90d6211a4233959eab431ae4358846908ce5682ad1c4511ba1538e33994e2ab430284acfc72909d95676233846d2af7194c2d8550f8476196c82743c186a20f8421f83c09fb711a47af957b09623e027ebccff1e6323043404f199cce0aec7984f17a65e42044284e239e2e3c622c1c17b2a1d09369ad8a230cae283c32d897b0ca62864312846908da285427a959d0cc2287c9c885eb11ce23a44758853103a1ef44ff8fd7049a29444de424d846e18ec2c1888f07f238b412687dd1c453f5e3298a1926b6288c32b8a0f0c4a2854330939108da11a4ace8a1f0bd623a445984f50c761ae435884670a1e3f743f68fdb0eda1ca47eb559d8cae283c9ad8a23142a13d432d897b046e194c50c863b08ce197c2b6959d27221f743ec88e711d2214c44783f91c4638a46f4824d8a1a161c126559d8c764d6c5118657141e197c33c88e70ca628642b6865b12f608dc716888f09ea2852acdc0cf1d7155be326956eaaff08ecabf5599900e4ea2acbc66b0bd9565633885eca5a3110c96855938a5e1d6a88ac441222956463278696aaa71b54aa9558f85f2014aac6c327026d562e507847114315626312901a8e5b11a47aa84af0d721ac439684671ede12c47a449ab837e071c4d555878ce218e2ac2c52f20d1560e7a48f550966398286bd0d7042146568ca89b4ab031134138557f8c9e55baabec68f0c7155ee25786b90d621c9a746c4b71d1955e621d89ff141e27d44f4904319fe2762abac5490ee916162c2888ea35f46bc6ca95751ed955de226826eaaeb1a34343904eaae7108c22c55718d721ac4394556f8cda413a8d7c6911b5e1a14345904e91331b3c25b8899235d480e1d49202a8a71aaca294c1382fe05e45b44b5d98262d740bd8ae8a3cf01b48f34c2f8276441c61782a4a50b015c942556d9cc2051476649258f422492ab5c427181155a67b782d91e71559e3e38ff0aacb42cc07a92d4aac719b42b355618e46) (ReplayFast.packedGroup 6 0x238e00988e2836b004c0da46c980261b22012c0130049022602b820b01111afe85286b50a09075602b820702be075435f49239eae3d6c3e48f34916b053c87047ef80de4832052c15901491b4e02184888d7f00b402b808e8d3f058410b803f0d3d1ae602c928a8d630c6c01492928d4315d42fb85ae88db05ec123446b809e4b54937925a88d3004c07194f488cf004c0758fc087473c0472c82071dcd099657683dd181d09366098b5c8403004c374945a83f3004c09081b880074744001911a8047003c8bf40218042398c1608f2a80430b6c1618e568037170c7aa401383f2248c011801b08d6099410086710cea287c4cf801313fe535410181d31e26181caea401388d61a844e78923004207e41008671143e19d44cf8631142a02841d186b90d62006c009844b08ce25ec47e88e7205643ac4f4824d05c6419c219920324ba26f43949166849b11ac35089cf124608043388a1f004225ec47e88e910a61904126446784021894235802103f21afc358846708da1b4c6b68d33207a10d43ad958a849b27648e9952d0ab2030c4ca4201924611ac35089cf004207e450a866107461ae435882010ab25764126844b206620044cf86792a1e239c474902b10a643ac8e989e905c6419c21983b70e5250e2126c92308d607e413283a313fe0934300860729aa35f4aea424d924609346cc904e84cb248c50a892304ca1c8c4de4265924611ac35089cf004207e43d38939143e0e8c6be899f0cc608e4050846908ce22d43038a190fde15b49c888e7205655c42758559141e13d444783ff1c6238242e1854904c924e623581f908d211b433886010bd522d623580212b4207e2350c6a103f11cb609693f288d7248c504872d03f211ac2fd86710e421ae4358872708ce57947a5904f0cae3a42235c92314121cb450f846b0c1624ec4918a0903f211ac4e787211292267c233846d12f623f4320865311ce23a4475902b10a620746b289ff116a10cc49289f52a6205bc2db87890fa20f6c4de48b5924627641a189bc8d87232c45a46a18c124d6a010c6a1124624e40fc801b004224ec50c86c3133e543c312903d142a04d44fa931d021e1e4c769493ba70e07e2350c923127211ac4e7897b0d0223a442993f513b207e432086c3133e1a843ac95ef07e6354c50a46a1924624e4235897b002600840808a0f019e4eaa0fcc6a1129e248c4bd81f91272254c34088e7205624ec4cf950f0ce22854a408a1e929f1a044aa894f12461904474885327aa27644a9940d13ea56cca1e816f0eb248cc5074955924607e449c494f8cee090c0118013035a248c0fc802112a6286449c817b1ac23bbc3068671209e195c0808a0f019e3aaa4a4c65313ed251e33989c891ef19b43fc47efa9f6574c369c5590da507e60fc86a1939e11ae8d7935a83f31ae40fc86b10e4e19dc235872d2b921844396846908ce42ec33895b088d7248c50481f983f212bc1d184690402053c0a884e31ee63d5476691cf1d65080635c86b10e523d8c1d187711ecd07e64aa846b03f208044a48f7884030e8c3f782011b123cfc82787dd0ede3cf2100c9230fde543c00d894f12a60f5c4ff87bd143e080432995b313ee413c8a6899f038235ba100c023002618340d682011cc107e64aa846b095e07e41c683a308d2008c00d84671afa112c400867103f64a5c4a3894f1e663cd472c8f011e7223dc482860d11461a842c094de929f259c49183dd13e9251e011801b03f6248c7328f411e16082c4a941f988d60e8c011801b12b639947a08d7d03f23c2c4b6820b12c2253c4a3495b8746008c00d895b1afa07e24adc46b12b60e8c6be896712da26647838f0109c21f1c784496d88d211b4adb49679246254a4adc46b095e04fc23484671ea63d1c72f8f051e6e00bc105928492ab15749dd46c788961ffa235c46908ce1ae4358872909d613b42ac855d1292248c4e783ef0746112c34088e910a611ac312865310021ef4306446b92460fbc22589550d721ac439483f106a20d741d18023003611ac40086310ce207ec30695cb07964b144b9446b92461b1c35f86b90d6211ac8ff87ef221e36146ce8d0b059226f24aac3a308a235f433a91b892930e8c7c38f6d09c21dc47c049438ce24ce249dc6752a1d248e4029141124524c633a89a4925f10f46a9492781e20c2a491c9552a2e273cacf8f2512462624473892f205625547928927074620144d281090ce2259c4c29481131924bea8b89cf2b3e3c944aa89230c8226244748853281a250c498892f08420924948816f2b6624ea4a1d517139e567c7928955124619044c488e910a650349ea89d1100a1154ac049239292250c49193e712b525564aa9517139e567c4be898911d2214c4b68949281a56ec4e8496daa2e273c4be864112aa262447488530ca61084124816f2b3a10a4acf95792a2e0e8c40287e921c63ea44b64989aa2e1a044e7497d92aa3c94acf9517074626244be872d0c2219c44d2c80521c52626abc8fa90ca626924aacf252b3e55e4a8b83a32b9225544ee897c92ab545c4e795791e4a567cae48989144a567ca8b95c91e4a008c00981ad0c26255440295e0944b55e41d189dd9f5210a440295630fd126264ee8a25131215645148d5114614c3e21092909e4b1afc358865b1e4a3e7e32d89a52b0a55e2792c75b1349)) (q (ReplayFast.packedGroup 6 0xadc6d48dad1e8223c4867838f10e2417c83e90b10b7e17042738d392b1e0e548dc46b98d724494709522594520534a058104a423002c253520d8172147c86c520ba772272c2d3935aa40b195411d85750c724ee48348953142a47ac2d38939094617aa8f5c4352a290506136826b0c4a05028e9c48b091a149e293851b2239473e2d28dcca363003c00581fea35f0104912517f847e253ca9750e9a81a230447e4c3b8cc2197c61d4f2b888e0b8c19482a708663cac4a7823f28dd3cae219844705c654bc8628f2a9d8b19c476250a3888e104c1ac90e4a0bb17ec87449d588762752236c64508d93e1e0c295be9e7f08f48d84ed1881a51c2762c1e9291d1a4e32486929c2701647094b5d8bee2d72747c6731e7d24868d789208d4319243504925885e249272cc6572a6d25f6207897c9c7701d471d4a158a4a2852712c6e328d935c63a88d709c23133490540b3856e02ca3bfd2011c2109fe13f877e937b26f441c4dd5886252d26e4c44f282536bea758dd493ff10b44ff4d81881a54426aac3d7240935261eb8e24986f19948514c3580663552619c67523d5306621992668de31cbc3784c018ce243547e08f3c932319c479e87fc802300444c88641068a2d848118bf8924f19c419dc429088a34aa008c429132218ec4938011067611143388d2a867757ac19d8b59868a300219dc33b068a2ff24c8c63f1866308c493863f067630dc6a9843b2a6a3062493c6410c7e26445ac8b65124e2bc25acc64116b2408caf58b6096b3190461a834516b134ae4028f87134930d64c8834515ca34945fc49918c8218f461a8b6920460d145ff4935a5660c3a493cd25184521a621a8dc927111aee0cd8df08d670d145fc433b821e4b94340431b9d1e239a13ec8031cb109e62198759264d0406218892681ff00cc4349102804f1574304913e803f0cec768831b1d8900662148445100a36bc82e4011802209f4008813f0201004649a8019004e04fc008801f01fe10a4220905d0d761acc13d82791b0234ac8bf87292839009e22091d280331114402842920ba04fc8e7949b00220064a3e80271a9226428ffc85311d234028e8c41f106d27961be83ea926b11148d7427da35e0cfc22789e4820f19b43ff41018022007c083893523a20402083c27d04f2041c49a84330615041e13e827908520c2c08351cf847a473a790c21b044e17ba75ac56d1c713abe337826e9b6f3c8475a82f985f60be475749d583a64a9a349c66b0bee1a4a4e6c1bf2a95272e4018d18935f196c1294935926a0d144ea49698cc63eda083c445020d1b162ca8532820f004413e801904fe007c21491af083200040dc91ff0e86041c68f86c5287a25a422989af07ce02a24d7c0010e8618dc2ac853709ba36624b4c0190372030c11e827b04f2507c4b48991139627344d786630c8a19f4460952c8d8b46bc008801f003209f413f8429083206e4083862b00021d0c3f591ff0c6e1aec35986c50f4a483481885591b6d483613e827f085250e420c52038d761acc13d82790e5244128ffc0110032007c11d80ff0371474e13e827f084a54249348418a3a31d642199508a39f110c214905ca373190c27a92a4a35f08ec21a905c9e430bec17b8f20a2ff26bc0668968a2930d34a48513792f6432a197c7b91d55080622382e3065e08ec218841906ae0d6410080e501ee009288cc7bd0ce244ec4ca90d4a1d31e8493550e5865e25b419450bb8d3a2ada849c0150016040252ac44314a940de0e983d10f6210ec81b509186a20f8c1c2508f8a22187c2c5504f8cde28c278bcf17106d40be33284930aa53f0617592989f5307047ca4f91889a04b41354f8f8cea568a7c3cd890ff925ce138920112e53d6e32f93909e7f15f40f685ee9e7b1ee43da86c881f310d432d81a501f138768258e1d1149080617182009e570b8c84782018652416c100830a9e4b19b440384450ff93c4e3a1943c9dcf16cca2e85ae9da702f491a4eab8ce21fe26f5cdeb04c13a46401842f0fcd3a3e81590ea9cb319b432687fd1b121ffa72bc64f275138e632281851d1d38c60e092a09c3b232c42f430786020c1c20c48a18e0638fc450912e9c2f027c04c80249c270b048c74e09806a11da6ffc0732b1937d617d80dc9bc302d402280129ba709c40a0c40504ad036e058814101b647d2490c64d0cde10d480d92eb2816248413780b50025362638687e90e6a06d26c2c60526b50e863cb83a0872300dc83e90b10722557a4f5c05513d535e603a84a69aef34bc89282f49a131cd438786c8982714ec6888f1a981315b432f85c696bb19ac9084a318c96156c34c4a29829a4522512cf8d0f81287e0248dcd091e286637587ea942b1cdc05c85048027004c8174a0f802655aa504c0131f21236600988d893ff004ca8549f78026374a4fac0131f1d27a6009911893bb004c6ff48478026211a4ecc0131c2527460098e38939f004ca4b49bd802652724cfc01327b9266600990e4932b004c6bc4895802622524c6c0131c2d26260098df4930b004c6f0497d802638724bdc0131aed25ce0098c0890cf004c4334121802604824b6c01328b50e8600983a091ff004c47f4967802634224b0c0132811256e009909092ab004c9ff49538026424a4a7c01326dd2526009934a923b004c48e493b802644da49cc01321d1) (q (ReplayFast.packedGroup 6 0xb6c3b889eb1f0a3b5496d8f5d00b61bdc7bb849b256e3dac2dd82050c221a447c5403580fa3d3c0598f7f0d9e117c01a8f2f00da00ec7ae86f700be3ddc4df91e91de600e403188a30ee23dac7c292bf0e2216847c58eb723420ac476a869100c202c424d85bb0c1618442c091cd044e087423b8b6324ea227ca3a8c1080c701f47a78f77006a3cbc03691e91de6017c0598f7f0d9e41f485886d71f12018c7a0822708b62bbc1c88f2280c701b40598f7f1b5643f479180410dda023a02fc0b31efe017c1678f2280bf00d4797806d01663dfc020805f1eed00ee031803581663dfc161802d1e4601f47a780b31efe36a46d680ff1f061ba401d8f5d0ee23e1439a8f6b02663b5401a8eb70612564a01ac6cf1a5e019c37c8875114e126c438907d10ee15142a38319006a02c40a18e09136a09dc48586430ada072c46a4133805a3c8c7b58041116903fe05980fe806701c4019813281671cbc7b584e11eed01f6001807d1efe46747bb407d9ed601f426a8f7680fb000c8cd8f890f92000c03e8f23256216947bb407d9e8202cc732802d1e5e01f425a813a80fb00b4797827b00fa000c8cd8f89009a05347bb85a521b612349b58c2d0d561ab4309864b0f2627d4608414d844a3dda059c00323ce00b4797407d800601f47a080b31e460b5415e8e6523ce3cba059c6ef1a6d01f6001804d05ba0b4c1638e651e463cbc8d786ef2562068414c4063a13e3cba02fc2d900c500ce09b82672a25000e7b5805f1efe000c791807d009e51347bb400380063b5402f80b301fe3e0c732802d1e5e3dfc0198f5d096a016c7b58d4d0ee23adc7c280b5029a37fa019c02d1e5e3dfc0198717064e42f2059cf7f00fa24ac7b540038166000c73284d91ed5000e05984af00063c8c0168f2f00be3dfc1678ef3006e01544f58d4d050e209475b8f83216237341b18f89074200ca143c05f01ff1dcc7bf40b380063c8c02f8f7f0166399402a87731f0646ec75b8d4d01fe1dc425a800b1f0a48247ae40b3808603fc0598eb68277427c7ae40ff859e1b440a180b105ee03fc3b9850720723e0a059d1bb00f9000e02f8f7f1de6000c0188eb7269e01f63b98f8280071bbc027805f1efe36ac0018e6500fa01b4047d25d0e2200ca03ec0031cca1bbc02f8f7f1e5e34bc43888331ed6136449590b312063e0c2838eb7028602c46fa40038dde013c02f8f7f1de636ac0a282db00fa08341038f411e163ddc0018f2f1a5e21d4415912f1ed612bc25a91d31eba175c9744003875e41ec03b82ad23423d7418b86f30e2212d400185491f0901f616d8dab1aee3cbc03e94171eb901f603e84af028a01fc027810b0ee64a1c7c18f851ed63904a2685290612054c9ad856480fb42cc3b98f830a523daa031d29f1e81017e7b584d70e5d014e70880338ee23e12016c0331eba00b4732803b80de3dac7088f85215a1dc47bf402d80663d74016805f1e9e018c7bf87091eee3dac85484cb1e163b54029814500763ada031c05f1e9e00cc7ae877300c61dc47c18317138a3e1202fc05900663d7415b805f1efe01f48c78d2f1f0a3b5496d84c11ed501f60168871027642c4255945f2aa612bc75b91bb1f05017e019916d1eb9014e18c80331eba0adc02995531f06018c7bf805f1ed5018e02c82b7096e1b0409d84aa80bf00cc03e8f5c80a70c6402c8dab10ca21ac09d882b231e0a8c4f58f850de612bc7bb8f6b241a129495795510a5a157a01dc03b06320adc52280b123de2192019c2b700ce023c05980331cca12cc7b58f4f1eee4aa475b94351f0a463c3b788711f0642c424c92a31f1100ce05984af011e1c0c03382b7050e3d3c01d86db1ed63ddc01991791e82017c43890b124fa554c02983611d6e3e0c1788f890a5e514c818405f8546017c03183171daa3c2c034909d149d0a1e7b5808f0dc202cc2578067056e24ac9548f831d6e0a1c432813b231e44047c240b3811e1c0c03382b7050202cc7328f6b006613941448f4f12564aa47c1830f1d6e0be41438a8b10ca04ec19f82a28513023c0598e651ed613940198491056e0e5415283151e8102ce047870300ce00b47b580b31d6e30d40a392930daa1ae418b8f8311363e12059c02d011e0adc9548f4f0db602cc4118865112e27ac8818d391daa0bc4283922481671c0c033813b0546017c18b8ed5029a02d409c90dd00e24662047c0671efe1b4414480b31cca30d40478f6a81673dfc1448771056e36a46d68f6b0166517c432886b0ee604ec883889d1f0634bc8988f27125619947a789c31122139a144cf7f0e060adc25784b5096239947b58f4f006602cc02180a728be01a44328ed50276017a059cf7f1d6e023c25784b5096239947a78f77006600f429580a7212650fc96186550862169480d408f9d6e1b443818067056e36a46d682891cca00b4255813b125a1b0476a8317029a02d409b80711e1630bc059808e895700b4368882310ca02341a2910285131b4415b84ab10ca225c3b98f831f1624ac7a7803b09ce0a243c987d71f1112ae09d927f1a5e3b52019c703056e05440a78eb71daa0bdc019805f10e621bc43885071e9e42c468a88e51efd0a961528ef3056621944358f77220e227479384e70b76160410e860e854b1c0c033869f10e2228c15284ab1e4d0e567ae839522f23dda1cacf0b0db6) (ReplayFast.packedGroup 6 0x4e4447388d10b8e235e0db9198917f0a7c1cf48ab88be119432d84351036197c31e902d1319206e05989ad0e37466483493b9107648d22c7c17f0b1d153e059846508c608e433381c11272236c83c886304c20ffc311863d0c86263c5108a2d100a41d46df893e81670a24509871b133a200c4558a1d0a9e047c4f3844f01664b743ae87a71455153e4558a1d0e36267433388030a9e281c232846108c615346ab88bf13fa41e44df89b28e371c6c4558a1d08c2118c8cc9235036e042c40d8a128e370a24509828911562874232846108c619944cc895111ae26748cc9235036e042c38d49998512361450b48d791560a2450e86670a9e281c49c88d7115e2662515c46508c2118c332854b27da17122ccc6850c9e4884976823b0a3248342cc4a0f8ab644fa455c28911551b0e28886c30b1522ae50988ab133a4d6c2a78a0708a228a48cc85df233e1c8450748aba6b617fc4a8854f140e19ac334846108c62664455902b210243b42a589fd0eba469a404c46508c220224cac45f08c226522c7c7930b1d283e336845f08c21a447e68a0f1fcd28a691a92db1865283e605910c94134eec40193b69333117c230899893ff0d8401284830b6127d62cf87e293d71e8482b49d98cce27460e98d6521be171a4e7c4a5094e1aac005848a938b122c35049c38bda1c4c1c549bf8f4e17124dec23b2036095c95d85989373121ca7586eb0fc5267e93c858a93331c8425c459790064eec084919f0e1a158caa2873502121cec35e84512332467c337823d0c9a4d6ca0887e320a2177c2cb857e932b36346c8916d1b3d1046208840b04f92646227827c931b4e1480d492183ea1ef4a5848e588be118423c93e109fe3f3c24e82a291a71e4c71c484f86a20f8c6a2480991ca234c2e3454f8a9e4d24144880912f2117c23285fd0c06182450e8a1712a219140bd858b119e213c42c8d49252227f420d894e90132024144899d08a224824bdd345252125ce30186968a9f155c404866d08be1184231864d10060a245068a13133a4c7c2288109183225e43ae89d70c8e1d2c28788b1210235ac2a74967886a09f2404c80926b5258651593bd1315257e23084630a99256e4a88a17270e25e24aac64b22a1254e325909a92930284115492d8f7a17c2404c5fd0c061824404895f12ba27544a6866708ca11844a485c511a624b43228953128125263d388031365202630185fd08be11944aa88c910122524144895b12f219140bd858a92b7199c49c88db10c610d413e8437886e22924a4c6030512285a404ca370c9a2524322898b143a117c4048d1f262241cc8e78f5092ab17f44aa86690cce28ca4aac8d312720a2450e4953886a253e225827c9293117c232858b02de05ec9dc898a9273119423081c10b8d24b6232864d1192117c2c487890f263a444a5459381020f6410a458f8b1e185c2c947ef8e261fba493c2ff1b1d24761da8272921750f43d08dee858b3f2c75282c51f6123fe47f8fe109663fd247fc4b7096a3f4247dc3511f6523c608793df04bd23962318465105d238e1eb83d11629119e233923b018123660c5846691ab0114a4281ac914f193445387e90fc6101421786eb228e4b72453c52929d521c622284290cae21c244cd0bb196122562188256866710341994891889e419a43bd337277a514c9c440198032481243ac0191e5521ce00c917e90e30064695433b80320cea437c019124d219600c8990908f0064600483b80323782419c019223120ae00c91368e07006470b46fd8032342237cc0191e791bce00c8d8884fb006413e42018032080236dc01912e5119e00c846688d3006423440138032004a368c019141d1b2600c8a088d83006446c46b9803227fa358c01913e91a7e00c910e8baf006442345c1803227622a3c01913a114b600c94c489af00644e744cb803226f2255c019133d116e00c8998877b00644ca43bb803222521dac01913190ebe00c897a874300648b943958032259a1c8c01912c10d8600c895a862b00644aa42f98032254a167c019129d0ade00c89488563006447f42ad80322472152c01911f50a8e00c89388513006447141b5803206d2143c0190d91009600c802484f70ef43f342778dfa1ac2133c4f5186d0536312826e8033480c00c413b8ab20572099c6490c1d006600c89b8820f10b441d40ff88563e32059c44f020d023e22694a280fb30ac5db8a63182d019e32b87ea80c70eec1da841880bf01ec1e3405382be0174405403b80ba02c490b402d81663dfc03e8f4f005a12dc7328f6b0962014c7ae4035ab1209ba016c02d1e5e02cc7bf87711f0a1c4407f8f830e6a00d4193876a806b02cc7bf8f77006a3dac2648f5d0dee3e2c34880ff00fa3d3c02f8e65005e00ec6d48dad1daa27ac0a288251046446c83e91070a8e1514aad89b51c7e141c321856d0aca4a940618152805b00d47b5802d1eba13247bb402d805a3c8c02f8e6501663dfc7b587731f06018c0a381451d6e3b5402383090a5e28a2031c0b31efe017c732807d1e9e00bc7b58035092213b43b98f831f161f5c7c487c91e821a4444c88a10b02161c2dd8ef3044a183202fc0351ed6138c7bb403b81661c8c7bf40359ed63ddc01a8e65007602cc7bf807d1e9e00bc83e89b50a0e50dc7c5403b9146209403e8f4f006a399401780b31efe)))) (q (q (ReplayFast.packedGroup 6 0x236c4ef87e50cae10843a18a2d01ae145c92988b88b230064322841f069a1e4c1e8818526d216423fbc7ed003202cc51c8a050fee27e44a6c34d07a2527a3fbc0b30ece27b439e87350fee10bc46d87e50c56106493d833913bd252e0598671134a28824a0c0b30ce2291451048ad9afa15d433a91bf115a17ba2c8c01908be11940c28590927f05e41ee904c927b030c489c16f135d23962ac90f284e719cc1c882728d4b235c39444018df22194755844f0d49020e21a84011362020c4d748db8fda1bca46bc6df0dba47aa135c255239a101c20280eb01be09aa466c4312665179e22f84650c7a162a200c04d23364dac8f543fd8aea19542f387a1287a069c6bd91bb0b6d053650a91ea810737348f54019880205340598019147602cc32d886f144100661fe80830c7618f44378019142d0e5633891a708961ef421a823b1f1a0d4494b83cb06fa1c4419190571bca0e5200cc3fd010618ec31f886f141a0ff42ba8401010618ec21a823b1cb219c431c850109fe1be400c48cb8ce215d422883911afa09cca5888ad8bea17e496d408387fa100432d886f010516b633992d1088641a49dc883b04dd020e1fe840108ca118c2d6893701062544ada899d0472198c92783ff1aa6284a041c5ad115a19c404185938cc2284a041c9f3126e196c11d845f08c219f447488ed119222bc2c78083142e281c2ba85f90c7223942c98a0c8b5b117c23284630e36267411c8663249e19f44739081119616b44a848cba70e4ef44ab45ad8cc619c468389fd234e1d742d68a12915b19c421a865b04761c6c81e899d12a222ac68383ff13fa3e543de844b1f1a0d448d381b707960c8c4f3833d1375179e32d85750f42069c2fc85b287fb053450e84010cb6053422f846508c6201419d93af1a324c7c32e8743135228cc11c83fd127a41d4910906912c2179c061863f1bfa4a921fec10f07fa207c47686809157119423182390cc6493a446c57d03da064490e48098ce221c2311c681115a23aa2d6c46108c6152a200c14d131602cc4c7845f08ca118423186710802259411c866312f211142d69535100a29144ba87fd130e341c4a088090c46232c2c493ad0f2625c2404ce150bb638b22d6c63b06751006059898f0d02239c84092350216260c1fec46108c60bf6330854c829b02cc2328461029a0bf44c7865f1012259433a9199206606dc4ba85c70b5a236c1fe8401111a1ec41ce83d512d5202617e8979047205342d681d30da225d22d6c2fd12f216b4059898f0cbe053440488051a6a38b410f8d7e8b5b0bf44bc80b305fa263c0a6846508c222ac2d694d891570bf4059898f0852053431f897f11b622342228805146e4eb4973896512e240dc4ba45ad88521ec492a897485fb053405985ad05fa22ac49f88cd270e235a466c0b3145a119423088cd2102234451a866512be171c085810f022206dc4d6922313d9233632d845f08c622c44638913119a1442489c0b308be11940b7819b0b1628e2455c14d0b5a244c9dc865f08be11940b7819b11ae22ac51349138cbe164e22f84630c7e164c83448cd8166030c06882590862277a40dc8b312250bf60a6938705f909ae85a894508b609aa17ec5ad05fa235c40d8a4f277241a40b780c308be11942c588cd116e1c6c4d090f51345235e059894d1472190c5164141928a050217ec5ad1296253433382fd266e08e422f89db2772123c0b78d8d11ad253631e863f144d0bf62d6894b0cce573c333823908ca118c447894d05f9255e2478d8c85fb117c2308d8d1b22366c69692bd0986360ca7582fd1b45253622f846101d636346c88d9b098612224a5c667047202cc22f846508c628e451693b9091e190c0b7858b118e363444745ada77a16b24a2c129024a0092494c46508c227422d6cf9f0b59235e22f846508c618f44cf48ab8b1623243fdc8e927211b461f28d348b5b02cc510814d040a24dc4ad863d0cbe117c232867911d223242c4878920ae0d144eb414d829a250436880b312c616b431e895d0c7e255c21a8e5908be11849c48d1921f21d343cb894b050e4c7c4a287fb0f622534415870f1fe6168c7e847fb8166258c232846129b2236c4469037129a1eec415870f1ff116b6059896308c211942d687a729b241e447595328b5b16b4368c80512a116b605989630cbe1194230931f128a16b422589d1129916b605989630ff61d744ac846108c6425c2a5454f82524fa20a6caef0382053446b8964829b2bbc0e089bf0a9e05340db91991339169622f846508c637f46fc924e87831d6482b85ad24d9053621381c1036e053480d86551156269a0a6c1b70382197c22f8463029a0f0483a88d7134e268432a863f20e6164e06185a4829b109c0d28045134e095c221814c878305bc0db81c1038e197c1e0921f134e24a469889970d0223ac42585931325169633e95cd0a210f06230846302160f043688a2f131a1a021e0c1b7002e01d403985a503620f0450045a588be11847a285a51ea92bbe4df846108ca197c2e39079151723ac3404a4f8e36269a522c653067528de33a887094570f3469a49bf8166263c51089b3884e4cf24ccc2f706c924e621384430db5123e21a865b143e26bc02685e7091e1b9c8f548ab88860534910454f8a9e02cc23284611156263c49c8964931b22ec2a649398cbe) (ReplayFast.packedGroup 6 0x5c00581b0932b196c2e282e30cb637524c9c7930fa1059e0b38328931f0ce462e498d820a24dc75c498b81ee009228ac3570049075e3a585148013075c8bd8008930f05fc10849838f2605fc6a747818f0205a42bf497592ea0cea4bfc7550e9e0a1a4bcc66102221d949974975868e30a238ac34716b10ede1db87830e2900d60ec818b006925c620f824a92d725743604965808608ca4b1d09322712586304895292bf11c4288495d886252f22ccc6630b31256e80f885b278d25663308cea92a31c8c1ed87d092973edc8d493f485bb0b7473d48e19c4623848e44937926e03440678b7a926f319c0668baa91c31b8c8ef48dd815639a21b8c44f05c637c407e843104760dc418986af1bb6012c14c4371847610c407e8df108320dc4189405391c22372001c00300a500ee001803a9023000c40846a980061aa2494c00328e92036001880c9027000c40940098006002240cc0031031202e001880a91bf000c46f48dd8006237240bc003102d203e001880e92371c843e7490f8cd2043c78b48ab991a21868758cea908b3d4440ac6911e911a9e061846f0a211a8e810904303fd188e3308bac8bcf198459c45cb88f21844a9145a59bb628922ccc66117d5165e228823d085224c44028d052572471c8cf45938e464e8c1ed93528aab4c44976864f047619b428c8f25100e478c72b920d0b324e6431c44618cd21182260c43304f911863b2811f21d62184997445f902a43b219dcab308be0cec5388a5508c112b63068f7888c32afc3308aba88bf0cec538845f157e2954559445f88be2aca0b3c16708c1117e22f833b14e2118e402931e88bf117c4028ab288c301dc0ff445f94ca0cec538823d08be20e455c8451021230648cf8653157a3404474885328d62a8c91c89890e1a506c70f83512849117e559833b14e228dc548846114c90cee19d8ab308be2014256845f05122afcaf58ab91a02118c47344ada6762a6a232c28d0705118e81590eb1575117e5598289100a370c7cf8ab314ca2a442148289100a2afc331861508aa2ae432b845d0e9a1d4c55d8339203e2a6c475881d08be201421487e70f121e641de882b15522944541446195720414960445f952210a4551845d272a52bc5414455a9de340219dc6691575009e32693bb004e156c2cb40b38ca211a424191f280331c4c22a40058df2232a001c0050676164c00c833b0c8208dc2328463249e000c00c833b0c8211942318237249e19f447388d1000a02cc503845f08c212b47028de309aa3802256c0050166281c22f84ad1bd2130470c44ad800a0cec22f846508c2130c2678ded0f8653646fb85db1439000e001800508be11847148e0f1be6130c0598a068007000c228800500320cec320845f08ca1e24256867d11ce23a446485891426285c2aa87a1143a27cc67e93eb12a112b600285930675000e001899d000b000c0028445095a20142d28671148a269c4a593ad132d169600184ad100a006419d8641046e119423189a90cbe493c2e58936895b00148cc8d35100a087c7bc40b38676117c23087210c4612e2002c0190676190411b846508c600142e58a450cba493a002c33b0166198400289588167201400c833b0c8208dc059846508c2118c92785a51c5a38542618612800b0cec330868111d22324517833b095a0062001c019067619044558d9b0bce001400c833b0c8222ac1fc86630cfa23a4429824902de117c23089951b1a36442d185db1b4e1f0c001400787d208ba002c00500320cec32083ff115500162f3833b00321904059845f08c222ac7ca8d9b1b1a36442ed84c30c2616ec6d684611b22001c00282050d46075c1cc909f1b0d1a8e2308d910d4e1a8c422890f0f660e341cc85b91b0d179e2f3891b12b6287400c833b0c8222ac1fc86630cfa23a4429824902de23244948a1700320cec320845f08ca252c2c489fd13e61e24217909092b70cec33185e7003219044558805126f0cec00c8641016611842d28e152a4e38b248dc0190676190448d45e780320cec32085e7123722ac059845f08c2366c6c68faf1b21179e2f38a1d0bce0cec331892913fa179c19d80190c8222ac1ff953327b223b4457891b126e043c509491b924a117c23089bb1236256c50387250971256e22f84610c0e02846e38e051bd2346c15d82c9098a519c6dd491b88c2246c30390891c09246e230891b1b21179e19d80190c8222ac2e5c65308be20142e28dfd0b4638b228bc65305461f8a256c17b0bcd115684584ad00ea46fa19dc0b3144220142228019067628e432285171476117c232894b13f24eb44b1817b0b16231c46885cb08aa28124abc58902de1e24848494b8032119446945cb8f62119423081c70b9525061ac83bc8b9f194c3f387e3080e1d4c3a683af105644ec1de45c588524e9219dc0b30ca6145c51d801908ca118451a8665144210a419d88050cea43e44d689f90b8a28149738963038205e41ee85c71b7a08422e2c46508c21ec40e985cf206d1556332846508c2118c84088d10b8e06dc8df85c502161e9c6c585548b23112c3db88008a2f02cc2c885168fef15ec70645178166145c33887fd088a28821d0c7ff219210141d086390e6e1fa22c8c8051441145e05987bd140a1ee400c845f08c6250451c864512961fb43fb86f90b2227e42179239062a)) (q (ReplayFast.packedGroup 6 0x28163de91a7140a17c2490cf3128d507b691a86730aea08f431c80bd124211448cc8dd103da3b9c9668090940b1d7424885528bb7001c33b85db0c2a2a7c52e8aaf0cc219fc474885328d650345588a0d1495176e50285750cee001c2ed8a4f0cc62994320867f11d2214c538841f1a76474412580c314ea043c41081b70ca615d433885671b2a3b2c7b086390bf6429c51d8b2700ea1ef43ac8a1294eb28345944a71949e198c0038677140a15d453286410cfe23a442988e7205632a46a9810f278e0fcc4108c9f106e092c0db86710f7a329c061918b0eb2415c533c5a327a529963318677173a043c6a98681087a10ec4738b81172640ac33891a70f7a097c2b38769036e3b2c1c585f4949f281433b80070bb62f745e58b4d0cc233f456e8a0d8bf61aea502c677000e159c34088e910a654ec37d49f397be2f2ca358b4c93a3190431e8b9e938712c47af499f821a32224c0c5ef0bd6079c90448bb8d7248d244ac48301f614ea3f8c6330a6d1fbe4cf8c168df7336c5cc946b19491aee2b38f608d73078c33989c322e9176e33b85672b6a1ae20a2c5db02891ae69fd8a3a811f0b8c04744598bbe46621bfc3eb11c63d0a184d3fb1725066e8e89531030a338a0cbcf531ec612c425a8f470086397a0b0ca5d28d62a7a074c0e902c212c4ad641619eae12dc72e40e99e8a3d2c25a8e5a81cb010c026822a810727cc0748024800f10c43388007010615d432a8a990d7617ec6a1819b1d8a281412c80e5134e46342f687ef093e08bc4e883e881fb40ac1814083800e058442781e908961ef433891a7086208ec33b865b1472065c2b3808301fa275c184876b05c64314143897f23d61bb418792bb14ca262a184c1e90e1e1c442f883c7044a406a181ca9321d62aba0b0c007279605820f2c2e70621058600386710cee058451c81970f6a1ee437c897f11ae47ac15286ed1302196c300823b01fa13c44eb809913160c3a0cbca710c0219c489385ef0afa28320b0c68111d620740b087a70f6a1ee44bf91eb0f121f2c3e687212ab1058611d80072b6a28e4338865b0cee159c04180fd13ae29c421881970c7215ec1ad809102720c0c400840f0d7207940b0409185c60242181ca39086208ec3b593f923d634643fa8302832f141417280bd0d7103f607e87590a75058621880251316065c12c40f79d020b047ce40078cee001c11d86710aea195431c90231a62293c44a4007800e19c4218823b0cee2aa4811856501ee058432d93b90612236c3de87b50f72174c1d0897f0d621fc422c91ea86133db4338906906fe469c40086fb0fae0c241f7951c8df719c4400840f08622a6a1bfc8bb2772408c11d87f506fe42f470f837523d50dfe8348c0b0e221bec882934f06fd1bee5338a7f14ea118453e4161a04619c411d94a70cb62a8a07bc1610ce210c411d80f71ef21ef43da87b90fe2287c4bf865b277247ac35884598df6439a07bc0f708b12aa60b09198954728e44eb4a918cc24cba50fc3eb11c63ce20b0c431047619dc81185650cb641a450f93b901ca0584a53898b00d601e454885d90a0a28541738a9b86fe0c32548c4e908b12a0e9fc876a88b319dc81185691ec103de2f7845901ed29562f881459afa4b6c8df40078ce205145388a550aea2a641fe86bb0bf6350c0cd8ec50bda2814263800684eb3c6c13a8055281e204252ac14514aa29c60f381dd141929560a28a55147241a407e865b0862287c33b8565047619c44eb898b01ca1414532c63903cb07949dc42239002528c388911283cb19c47b08f470c0208942e985d104463cdc7a98e5f096655648d381e520260f1a52ad3cb028b196c338823b028a15d41fe8639204641a43388677149f159495d91a71477238c1f58f36828b196c338823b028a28e481189d7294d28e63a792b523d528b60b788e3042105160a288bba7720644a05906904760b8c227904106ea47ac3aa81f79312219a0a2c71b0cee408c2b2813911761a0476588e711d640ac4258145079a07dc5164145a77205bc0a2821491772cac5938b0711762ca239dc73b143b02f428248e391c6287251ad41b0ffd28ce23f8050945f32041e88c7483ef112c3de8431047647f47c6929705ca07be0fb81ef004928b6513896915ba0f5c5e94a27960e0f5c6404a258cc62f92510c5a10ead287658d83dd193d285e1eb8c16942717d42f894070c66380a506c98b20d111662f88a0d093e116444a4a05940a350a4e8c4310332210c4e84a0d8c4e49ca503c6131ef128169aa906a8eaf0d441e547518eae1d4414349f393e6009216ec2dd0589280649d94a293fb3f547468e871f99271e49d80c0923b113448e48ff91fe271a4fcc4812a8527ce49d918893db127414349e78c5203024efd09f25b6419a4edc03f135d275e00e857d25f5269e0f389a693a309644c5c0e5131526fe1ab94a281ef10c4313857d112a406c07b81b09377103c900893a936319cc226827104de07b41da49ad8c02449a4d4c6010ad1269e0ee802492f318044bc49a3927610624bcc0250e064f0a45dc66112f222ec9c849a192f22f724cfc3d123551ae607280c10c52225222cc0e50d7110fe9d88974815b26744ba80ad1a32196c9d793b908524b9c37d907304764c5c92895c2815b26744ba8429015a4aac1f6843f08b126764028974932f) (q (ReplayFast.packedGroup 6 0x302c46b48ad83ea1ef44564a6580022994a974abd8eba1dd255dd2f90b6d2ae6693900a95671c8c3e54aa99e520b0473049a3a976268a551c84910962324475937d0cf52a6e8598c450619235e46b87268fbb0c2c18680b90fba18e253fd3890cb62a6a41ec83d107229fa509ca130e512a6e13d897e90cb11144324a7f907a143a198d41b066129f633887ed0be9080688a82a7040129d63ee874f25f529963a192c6857f3ca415f8f38925b07a44964a4f8aea55ea509c49d0e0e17c2502c625232127b68e4916f09dd270e31386250bd9079685e81e4926b1d6449a9056802318fc0088bba933f19c48d3497789de13a4370910a907b201400341498d0220f40a44969a072466c3f548f3808600fc2d841e583ca1daa2edc06b00de4ce216ed09f25fe0f1a07bc0f705ae176a169c04320890b1616282dd1d0a0b247d242b991e60b4c15c8faa91e73ef415e8f9c91ab082c72844fb8c6a13ea168c2d11e35209e3a090010ee240123a0c76f0ee6400a086c10d02222b82378ce47058639122edc2bf1ce915a618886e9061513eea46841888eb00944c580c08727338465491d11739066e44188f28067270c7c04007800e20e42878007800e00cc0cd867708ea50f4375847b0bf215a46ca40838ce6078c48e40078ce200cc171819b0856001c33b84750aca020c6ca809108f63d847c686010726262486a86f90e8218a493d951e87270a343cf830f07de23541c340838cee159c3388033033613ec6ca847b1eca020c4c490d51ece41943b68f6281070a343cf86f08067020c54980332b6a29b421e80070c2a4f6418dc11f155d03ee3e583930fa100ce07d80831526001c30a819b0eb2415c0198aaf14da03f618d901e81f7020c33b819b0d0203ec47380fd14d91326329905c81071324ada819b0bb6415c3cf8309104e210c30091270272020a413d5b50cee04e440f91a28bb719dc26488270c02176a413c677099256d42b484d58272207c76544c98cee19c40cd84c90aea1e84a1e865320ae1d3c37585f90ad2365431c8505142a003400a80bd1fb5132633b819b0b76209c283875920ae1e7c0198139103e0c24766802d0c263b2c25784e3099213542708e491d923b1c767805b0dfe00bc8ca48278cee066c003868111ce23a4815885301f6209c4b48c8b1702321caf38b06904f2f7c5a68add2bce2f6a07dc23d01f6176a40fc81f133e2f7240fc10f02222f223fdc42b208d11ee338874f0eaa262437c90d488b311648cf40fb8ce2114491a91991f8648046e894952656175449d80bd0c721f7481d408381060a2c07d847b013e53a237ac6770d7500ce33893fb006648d2375c5750f4250f432986710e9e1d542d785b30df24bd42f587f713d9176e2b28f608a1f19dc6e144fb890e1bac6d743098fda0c22265c7a313f10dce2ba85eb00f2462a019c451047a10ac8cc920100660dcc8a14475a0ae1e7c3cc8a0c86cf195c35843099ae21be20cdc0070bb6066c30a8a9f14ba2abc20f8309156215d42fc901f11ce23a4815908110a622cca98824b02de030ca118aad09ea10cc32985b3280a11bc23e850f0e860d9c536830305c649dc18943678ca610cc52743098cc20c24a3541ed8cc213d42a6419b8bb6001c532819b03da0d9c23a8641203e239c474902b10a64744a98940d02de508c5ed8b27278e3b1466044758cc217e45a6810f08ea17e42ba86190c7e2e6c33884cb231617ac0db8491104d0d9e5ee8b9d0cc619049f191d12a6233840b7942283db176c0cd857514ca08f4339836703da190480f88e910a64744a98940d02de508c59394e30922194c31c84f3219a42620f6c23d000e176c0cd83670aea19cc329863909e610cc33085f903da293c8ba881f099623b46808b9a86cf29940038b9d144656d4594419b94ca176c003819b06ce13ec300868111ce23a4815885310fa27cc6d983f307f61bd4511946b16551bd65cf8acd0f260f74a5544fb8cc213ec320901f11ce23a4815908110a651ac4f9810f278e20845098cc489f719845cf8b4d0c7a043c23ad01f27b22084473843b036e19c48408a0517250d9e6748bdd173a51ac331830990a61fea0cdca650bb6001c3398a750cc20c24320841f203e239c474908110a621f4a35940d0336092c59580c30c02078c82b87590f1248d40858a05198a0d341e8836705020c3a184c00714ca29d433085db173e18f49c888e711d223ac84088c9103a12bc91a810b06121e4c4bb83d127fa1f343e887a70dea35f43ae8551265e1c7c30f84fb11be16342c4889d030e11d253acce912422e72532c5db000e32a45c686610c8219fc473902b210229942fc84330ca629d45e5810f278e097c64f8a13836e284a53ac575195208f4339863909e6293e2fc8575246a07b40858a4e94cb32a40038b8d0c82198433f88e910a6239c840902b0bb632ac5328bcb021e36cc9e3825f07e6327c0db92910ce22c54538c601140929963398ca9000e2e3432086610cfe23ac42585db08a229943008b1527f609bc0bd88e3259d29960039235021619cc6548b8d0c82198433f88e72102299464f81f5140929966548007171a1904330867f11ce23a442988b30b0a329c82b878911d620745288c0e949f0bf424894e2942719c450245858c8208dc3308837019e13d491983f90b0a43d2506c3bd108d) (ReplayFast.packedGroup 6 0x267c3ae86f718b11bfe28a834500a620f428a86630c7e19fc473902b21da54d46848805020a566c5b846f7821e2a4228ac6630c7e19fc473902b21da23b44808053107a19dc28a8aa721e21ef44cf802d0eba1594544874b0eea3d943e187d71ed11456331863f0cfe239c81590ed0a2a1154684953514b5145641e9535150d055e223912c80c701fc0ab40538d0223a403180531a4222cc99b906917822f740618d2c8937202c41141a5834a064c15cc12702560092031c63f0cc619f40318d210cc6239c81590ed0572314417bc343182d0ae699b805280c7014c69086631a02001c47384350cb6111c331823b0c7e4cdc37f806306a2447c20c82e90a0a19c43de899f0eba0c8c2f585d90ead018e003823b0cb623a446488ed120219dc4738063266e1bfc27a88eb103a212c4599081071a198c31f85bb0ce21ef44cf875d0ece17ac548854b13ae184c08d84af05721d2ca00877501860bdc37b8343135e126c0b781b11152276c025882d23ea08543e38e708573316c62483dd02fe1e4c4c182110f9a15bc48240638cee001c47388eb109623a44599081086a196c2238663047618fc2ba83fd0a2a1bfc27a86710f7a267cac3875d0ece1da495d85050bd6152c15189af001a02fc2fc849123d605bc96f84190abe235ca0387431e3606dc03183a526c20ae410784b318411bfe62c86cb8686309228ac44704760b8c43a94a31532049c095851488f7113c33893c10ffa1ed43b482e3086607dc4bf948a80a7348423d80530d96198c680866311ce23a4815885321da06ea029c47b1a42014c365c68111d2214ca7b4053800e0e3423d8d210b76198c3de899f005a1d743b387691a0235fc18a87f7050e1b2c6b886631a0223a44298cff1a0223ac40e88ed1202239c84089d318b22fe427a83df0e46152c3ba87d10dfe1d140294d7f9ae235de47488530c7e070a6b8cb731ad70d0c5b0447b9a4218fc0038d5708f607dc6b585831a0135ae474885311192ed65a18a23176911ee31f866303ee35ac33e41f78866113c171902103ee18ac000952f0e8603b481287eb10ce0a343cc83bc83ef113c171847b24de4094076828d03ed35ae33188e7205643b45c98a23193d355e0038d4d888e0b8c4cf8769086621d40958873012243141ab828e807b00f40544d4384ca0f648b14d2f8f124422696c74b2801040681382e3020134ae33195c49a434e340034d1f888a19c421488051a6a26948a087fd23ee4ae41f690ff2659346e1f68d348203109c0788101299a5532684c65b10dd341633b8cb18aca55e264bccfd169d319e63b8d3b1705311630e81d6986b30d475c4c37a296094261ac0d129f130b6473875d185930ce3308c2f9a021d944738c2da1022a422f5d081205608e427a854b092217ac2f8856b036e223c1ff826098233dcc3b88f6e86df0dbc2824beb8e223aea5a3c7a3035250524f0cb4714462f1a4b7c96f144627823bbc1051d610a3e167897f06220c3c173893b051e0a1a18ec721063a1dd239fc3151c19014e3bb805286df1cfc20c43318cc23402003c0070ce2201422287fd0f6a21bc31590e30e1a29142148331217a1ab439e932d0f4a10641b78d3492d301344b44475927611d2485c42f1215036e01480da828b17740a2493f883e24fa21fc83d087d2af61eb9498849b0814126452d886a14b2513ccff18b11ece320863f17051d2617282e70a091bae59390ed1981001e00386eb190e32245e486630c7e19fc47390810ce22c1c81590ed1902469c3ae84f50a961ef4475881d11da24042dd875d160e278c01686ff180e0f7c39187d10eea1ddc3a4874500a7014c3d946eb800e1bac6708bdb11474f7c87546eb800e18fc2c186eb0cfd22365a68d3b17951bae473902b0a0643ac60045838cc2198c5ee4503867a2eda1ccc63f01f9088e06b8a88838733fc69d8c48837754a45c940078e3606ec64380070672315a003c50303762e6c643868111da24045118ca719c21d942dd80070446070c671943d0e861bac3ba85f90e42335a0e1cc87198210e434088e910a61904330817b0b064a441fb81c284471144339823d03ea469c3de83511c3e1c443ab41c3827e1a04475881d1096239c8408879190e1d943308cc1111a0f5c0db8215237e00a40858553063e0e6448d88a083772fac5c08c890cc218fc281867b11d2214c67f8c43192e31d42178673047a11441118c890cc218fc281867b11d2214c67f8c43192e31d447689010b7606ec645943d0dd61d0c3a787550bf21be46428d7d0e422af20ddca2719023224330863f0cf623a442988eb1096239c84084f513c605ec236888d01aa03240db81c3037646fc407810b11464cbc84c876309363a0c60347e5885e1e7c3f24beb97d6300619e8c24844707d43de8d6706a21d5c173822297d718fc330867f0eca239c84090cd265d223610883d707be305a25fc72108e212fa281cb0716521d945f541a38ce622340d180eb01be25141c8826c834719cc44681a302820e444a28502834710b40d1825097d72ca43308b2709ea18fc91a810b212e15425f2cbe5107a34825f2c83d067e0d1462149e7868a315a281c271081e279c6e942ed8a060bb25acc5df16b217622f4c6730bc617a431c8b59a57635f2577c547135d2afea14872885370a6c0258047135d276e01e89da91af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f4474885300c218fc32f867d11d2214c473902b10ea042c0968d4111190dd6429837519d50e9692f802b805628ac6a1402b8c7e001c015933f074a197c33e88e711d6420442585bd1526014c536865f155e1d94997810b237e06dc0f581f183e208444c589128b7b03c438d863f0cbe19f4475881d109623a445988e7210226bc0b79483042208545e4899b038a06f45ee865f09ea1d9419e932f0a96045c2e184930f9a1e248f58743280200a424d91f4874b32341d2871b17c10e963318d0111ce40ac4304319a9b6047c6754055a66e0cea015c00700aa00ac409406194ba34ec54f402b80aa18fc32f867d11ce420447488eb1096036440e88c910a60e344ed8b8d13e231d411b833d0a1632ac18c87890f9a1f443d387a90f5a1c8438f8d7d0eba32a427a932f0a9601842de8905249e084c108880d0056512218cc653086618fc32f867d11d620744739081074a1fac3e6875509ae35f4925875d12da32a427a932f0a960c642de8dcf249d142e11b856d252211b40bd850a874b10cc31f867d11da240447488b311ce420411e844b05e2160432987eb0e861d5426b8d7d24961d744b68ca90eea4cbc9b087210f860c6408587d51f463e4c8df83a5060d276e31f865f0cfa23a4429940d12df2e0444bc33d16c120d63c988889027036436bcba1144632b206cc8051a8d015631f89db00aa197c33e88eb109623a4429888d00a6520c63a81791701015602a89e1067a2ed202ac63f0cbe19f4475884b2906014c1788ac90c7e014c4b7865f0cfa23ac42581c10426239c8158d4100aa520c0158fa907fe08e440e88e91166214c27a8115249e15b42b98813101620d444b80d91a76301463d87230ca61f443c485c481b300ac5ad80d90e46021c28886d70fa12b2663c81791709276e4ed85991a01276e47388e92056214c4ed8bcf281a2d524edc6630c7e276c8758bad1a7632e2548c2e902ad2a3669886a78c1a3c1a12cc65504b21a9c2db419181e210c48fe82510a9e064449d8d66950f104c204838494d343e42564a61951233fc52e4a5ba0862f4a51fc3dd25ee520a285c58b07f2142a4c6c33b133a10fc4c64a2597c2341c66349e7a79e1a8a4edcc7d19fa2e224e4c12d27ae3e424c3d40b22964ee2029c43d1f51001e0298d21000e2c9a4a3c661144924f63908fbc9067279c55640079a42014c003877798ae07ce1a18c22800f348402980070b7610fc0f9894717b507ce0f985bb087e03c42188d2100a6198c3bb8cc1037e10ec68383d70c76509c6f547778b76355c21f41f39a4207cc41e8053155a315c5cd93e719c11bae460901e8a2b34ec65341f3800e014c69086eb025a07cc22692d9036e43bc339823d18ae2e6c66084210c820f5caa58ce30aea194c31c8f310ca6315c2108d3b0492329c0b787a1287a14542db41f3800e1bac226812d25b207cc87782e3274d1bae00380531a4220cc5ed8d2100a6198c375891f0eed1bae473902b0dd520ce6a68bdb1066247e3208b9a90671ddc474885318ae2e6c210930f1a7609246718ca702de1e84a1e8351085e0e244198291273d20b63208d068eef198c33e46ff969e34ec5e646f7923e1a022f4cc97179916b61e7898680a71bfc37b86770aca20f42f480530c7e1ddc3308d0111d222cc41685ad14961d2c6ba482d8cc23404474885319fe041451e80d11d611dde37f86f70cee159441e85e900a6293459480d10b5a1dda37fc6f70cee159441e85e900a61bfc2318afa8dff290c08295e9158917a637b8053000e4fec41684630bd2272449e91bf025e04c41a28aaf0e961a04474887d1166500406189af15de0be454f86ff156124f60db8345155e1d2c34083d711d223ac459884b280224f410849c98c7e330c553874b0d0203448c288e88bd3118c33b8565107a19cc5448c5118b20f5c340866111ce23a447590811166212c40e85e9237e042c997875d21aa1e9ca9c45e988c6316432d823d036e48a4109821118aa01fc0b789af018617a45ac90f508de13a2416c67700a61bdc2b2883d020a20b40858eb110ca034406b8a6113922972432c63f13b62dcc5bb8865203d276e0678a8d151227263408865985a24c2416d23500a51bfe1eb841d069a05fca3c46f780a619cc4e480068a2b1b9c39b875a86eb23a4198405380a60dd456e837500a6145441e86ff147d14561ba80530dee2b646848ac11aa22b821bac053105a20f4003844f0cc618fc33f88e91166219428a940b277241a411d84350cb6040c061951b05d202e420c95870aea529c1ba91eb0e86500459448659a0a20b60298865105a269657d88a986862bb2432c053105a001c22786710cee0b8c23d81f70866353427d93371476157c43287670ed21fb44548acd16362c544a68b2a9153194c15185f91dce462a432c67121aa4dc444887b91bb920b6003844f0ce2198c31f86f70cfe23b447588052a6a26946848a451a6a240440e87fd0eba1d9c1e687a710ca20b43f287430eea1c8c561845515c920b6416845515a64cd4564482d958a2be457b894d15f91bde003880508f51456474885315f633fc566405380a6145437b882d107a0d145e0482d8dee1454029883d0dff3424402810518691bde28a805314da20f434088e910a63424534451580a620f431f86630a2a19fc473902b210243b437f834518a2) (ReplayFast.packedGroup 6 0x654a21450b969a223441b8a5b07e63552256c02b05360eb431f813f06ea197c33d88e7210226845e443ad8c7e00ac09f8375053619dc32f867b11ce40ac0e08d411aca520408583ad086615946618d951e0a3b4404843ad903e35021bac007015a263214dc677027e32c20cac6550fe626f202ac3f3106d00ae015800700aa0a6c1d683750e3618fc32f867d11d2214c53086bd0c7e197c33e88eb109623a446488b310a6239c4688b730a16316c3d08653287a1d0c0ca81bb038e35243d8816f0b92187c2b58aba832b50f42178d670e721d6c374819505d22fe419e8c4286eb317438d8ba106ea33fa1d6c63f053601542b983ad0cbe19f4475884b11d222cc47388d1205600ac25685ad0e961a9c5e981c71a921ec40b785c9135e187c9da46a78c7e001c32f867d11ce40ac2d6874b03fa23a44598677038235943538d7b0186500466145ad9782359462844ad8c7e015414d8573075a197c33e88e70056069c2d684ad0c7e197c33e88e7034e16b411c8fa907fe18fc32f86cb09ea493c2b686d78686309a2d6c65f0c7e2f0411c8fa907fe316c2b6888f09ea31620d3c351034e242c6bd43ad800e0a6c01583ac8ae70a6c02a802b0c7e001c2b9865f0cfa239c474902b10a62324a7b8a611f5235046b283f3021606ec2d686bd99fe35aa2d6c351085e2dcc28582490496316c0b780c30f4250f41c494f302a515ce5d08be118ba198c22a43d9884607f4011835107c2511214dc055100a43e40bec0070499015602a871b0056015414d83d902fa135e5e084ad86862eda0bec17d07db312412cc343181d05f631f865f0cfa23ac42588e9116605f43a58343184a500406189af02de0994a41417d8c7e3ea41ff865f0cfa239c8158d41038208e421a88eb103a212c47488c91166274c62c84f5023604541ee8835249e520c1098c5b0ad615cc0b7817d04b226bc40c87890186227c3e8955b21e90f66003802b00aa0a6c1d6cc5d06bf0d0c614429b88c6109c222823b000e19dc0e1833b0cb620149c485c50dca0a6c2b294530eb63ffc78d86bd0e721cd420c957f28321f0478885a9075a070477d8fbf06be29aa0e1c427088a08ec4029389277241a49928d3510ee42f4928957f08320eb49cb4055805618fc003805507b2070c36b43d9800e0f4e33a84512402466491a823d085224c469a92b90fa50156015863f000e01541e981c38cbe19f44748853038635c21e9cba117c2198c6bb8d0080ab00ac0038054849b19dc25640559a6a01541f640618f12194c2e2405580aa197c31f867d0852201403083d907a634d4475884b11ce40aca56824d168a0d0c5da424d879a19dc0e08d412906084c08589150ece1da42eb860d049a0b347cd43d98c7e014c19c8b4487a72dbc1a18b5a80c318fc32f867d11d6207447488c910a6239c67f850b1a76312c3298d350b8a0f346978bf480ab166402a806116f60d0c5b540619aa233f4626405598d611545d6402b8056015499f863f000e01845538d0714da08f42288675233248040c8cdcb0d463742030c19108a208f4003806105c604b44f391be80c3001c0c8867508a210ac15a80610c7e197c33e88eb103a212c473888507de0f640e383d3180e10e46a48abd1aaa05bc3c48d5c87a70f4c109821100fe05bc1c143d999020cf460b41918c7e001c0fe819107de0f645e98c1703820f7c78043d99a0e071c5db83d307de3c021c1d1c918162afa02ac02b0c7e001c99f805508620f6432f867d11d6212c1c18aa7153e071c68385ad14da2ac422886750db50e0e31f865f0cfa23ac42580f10706135c0e38d0717960f3c81f89ae89af2f4c4d781c114590f6602a833b03220e0e07884312332534c8d88c36832318fc51240558c7e0e0c36b81910cbe0b8c227867d11d2214c02a8d07111a08f409691bf065201dc90394a2870725d452e90e9153d064636b863f0cbe19f4474885300aa239c442819118ea0aae19e8c0e8323071c3d8940d229210e45c04055993e50345c9402b805601548218a650203410c439812b10e90156015863f000e015408082ab0cbe19f447488eb1096064418cca93060f0cf453c4191919208ec1a8842b089618fc07881911af60f644d7816f20961e248f5830707060f3438f42ab8c7e0cec646819106322f82080c05500560d44215863f000e018432f867d11ce23a442988c902022974549850b00a62ac45368d6703e2466417284ab035245c2080c63f0cbe19f447488c910a6239c21581011ace07c417281950556142c4b742ab99160cf4613419586a21e840ca8388820318fc32f867d11d6212c47488c910a6239c215844b000e040428583d90f4250f43aa874f09ae492c14387a926da430c94b82ab22991ea63d0835108560f341d2838902de1c7ea4185bd8a062f221d2c37907490f665ef805319150e96a1e890b2a5e0c1a0cac1a9032a12ac4a291be83e310ac6b382e508960d4411e90e7051a0a2c1d784ab1afa28848df41019702014c5a64061991a0cf46144055a04e00ae31f802b00c208ec218809106ae040402a865f0cfa23a447588c910964cdc54f83a50cea0f7441a8ab1153224740db81f0874b10c45368a7907b2520c0b7817f203619545584055800e0152080c44b0202118c218823b05c626544028a7f0ed2510a030c02b0c7e001c1d286d70cbe)) (q (ReplayFast.packedGroup 6 0x1ffc3fe91d70e1a506c3e085d3282112b6217827c88c7201425643a5874a1292197c5a9065e2cdc31d8b3b08c62b5c36d933f16011b6e323874b01ae38cc67f46cd93aa2d0231dc32f15c616a42148b37167611849c58b108bd30ebc40045a9865e2cba2aac34315e90cbe144832f0aaa2c1c2b8c33915f515565938afb0e961554566864719fe035c42b88b727062ca22aac43513211456248854a8a2700b482a8f7489cf49eca30449988661d5436f87ea880342941c58f2c87730fc40ab83ee874b35e41bf439f85c6111c4df437f8e1e427c196426584ca0f6c8b1432f886626441cf82b710060dfc9dd855d100610cc32687e70fd24d6c24c874f0dca43e418a860f065e100438288451ebe3e042588b24873f2c1c19f8a4a86eb0cf45764201840203440678ac4840328f406b8a4282ef201c792866d0a3208ec32792ed0aaa56448f1920d2799053611d8431012102360e0805280b70f3c029c3b91a7500460d380530402004401580070cee339466081c700b619d41eb814c80b707f45464053840200ac5cd81a70022001c02982010056016c8cc867508a248040ff923512ea197c11e8aad27ca315c351949480b70e941ba813f0402069c1ae802b1736071c32f88fd11ce23ac44288d1109620743d883d7157a41246a485cd0f9e17241cf821302ee016c16486cd096a15c40468795120e20a21d2c201002200ac6604375840200ac0038ce480a70804008802b000e33940298cc106ea0e945a743758c82341c5ed4201834e004401580070cee201487c820108c612b430681fd015a014c78a4201800e201427381a7100a43e4a7e80110056001c33b81fd04020dd4029860d1e290dd66838be6840353f46678b95199a2f54a99817b1f5223a41f99468834f001c2d481a7015a0044015820106ea238c33a8cc1029b071c32d865f04761ec434088e711d62344425881d0b92084455e856b02de1e2431c814d135d08060568463100a07f410041a78056001c28981a70cea14522d4c5a90e3618ea2d4c1a703860dd60158011000e3394029837519422f341d2c5ad0c2e341a1bacbdb2b5633020d3c011000e00ac0d3420180a63c320d3c1a70cbe17a41ba82012a9233f45ca4375994220b45c7420182f256ac5ca41a78db62eaa029c1c703822f52008c3a50e36014c00883a50056001c0d38bdb19ca54140e08663047219f47d4882111ce0ffc4688ce30ada3024927854519c1014e8138011805600445ed8681000e00ac1d2801119ca329c475884b147d00461d2802b0cee070c2b28053040229bc1a3801084030dd434088e7205620147ff81c1114a3c4421e820080a70e940e1802b00a629bc1a38bba80a70dd41d2868111ce40ac40286770aca3ffc0e080531e2208061ba8d410216070432d85c5100a4ebc372802b128e10d400386770b5226bc37f82012a3650fc0fd46ff992223c454b43a58056001c1d286ff0e3e2e6c3bb88fd11d2214c320871f085e359c1a887a918ae1084987824919c605bca1e87a10e72465c3ad47a98e3e0d4479f8c87067a308a3bbcce50e3f10bc6b3880512620f848cf873d0f760ebc18a87e50dd2386a37fc3a50c7719d401580070a2a144e5cd86410c7654cc47488530a2518ee65b8cfd0cc233d228ac02b000e19dc4028a450c1a06bc77f8515171e05fc5d4451582f205ec65a43a5805614548138b9b089600ac0038ce511fa23a4429864106a210bc5ed8fa907e60924948816f19c61e8447d8389074a1dda28ac02b000e14545d58b4f171e2e6c37f863b0b8a1e241ee868111d620743e8872316c91bfe0e0805310422e0c0858ba7021e297c43a8b7506862d9228ac02b000e190437f8ce52a6623a442985148dff1904225802b000e201421486db2a66239c474902b10a61bfc69d8fa900a635041f98c6702164a4465a8cb3148a194ca4086310b8a4ebc55087970f3a21d4851945313091b6e5f3866319fa32da35ec6530f42382a353d1a9261d16b621d87b111f1142e28588508ae70ba401245138a2a2e6a285c8d12091139e6a383d2840308ec1008091228a262413f44ad888a51540e14427884e4c5a1dcc1791ab10e4e62a8cff17310da65138b9c86cb330c2498cbe8537238c1f58f00838b071c0e08bd2832b2f2c5a68eb517bd040e6228454815f15946ca402b80561c6c057402b805604fc08180af0cee041491a810b0aca3ac406888648323183476141038c7e00ac09f843f0cbe19ec47388e9020619dc057908110a6159438d867508a208f409f80070cee46649008f611b2e364c3068653032a064451d4195827e48d408591990cea114411e8007032a0e4c82181bd82fa37420cac13f087e197c33a8451047a18fc27a932f249e1d742b58d7d0c720ee43a494a282fb0b9407f8dca820702bc05bc8050cea29140be40af805604fc31f83750cbe19ec47488eb10a621f445988c910960a6c0ca84ad29ee2f044cd823b277241a4a05843501a205bc08180af016e35245e9844b1f1a10645e5834b07ba20d420e836506d2084484382850f1207140de881923d6227c3a184e70a2512b60ca802b027e0a6c31f83750cbe19ec473902b29020eb61a28c58832b19dc015813f053618fc1ba865f0cf623a442988e7110a001c1d684ad089e0b8c219813f0aca3db46ca8f61012218341a5850b20d2) (ReplayFast.packedGroup 6 0x26f43fb8cc919e60f543d889d526ae2a5467843cf83860914a2888348527156429d41c38aaa09140e1938d03ee32bc9de8ba305263324ad5894d19e633c41cfc5fb0aea24c43388847141a1ed43cb8946852707dc9de8ba3195e30ac141839f19e230ac39181f71d8a173c6768cf3079e1f7c3ed83d919be1cbc2498f1f1eae484414943d98ab2181c6b143cf8cae4e3c72c8f1f0e521cbc38480a10ab2181c23c84e8873f1e4c0c2946b10fe4e8a14dc28307b61c8c79d41c3906a10a40e18805088a0e7c2d68913295a117439182831e3e1d4c8ee4245848a0a6c62f8bc51602118c402844516fa43e4637817b079e314c21d81bf13aa31c433887fd0f4e0f5c1fa43cf900a43e42318b01178a0f84a9a860d18e20f6460181c107be3c3a14dc24505360f3c231880521f20fec5718b5717de4c3c0bd8855109623fc33888710ec50fee12283cf100a43e4231829b07f60ff433888711a6a0f34406842108ea1b6c66989cd19f116b63b089c888eb334467b845f837e0f5caa543fd848a0a6c1e783fb100a43e42318475264a23e4353890a87f7201487c832f16462cfc32b886f0d990f3e14d8245165e2f8c664843b037e0ce464783cf19ce195c3fb924719da247444d8cf310be27543d894c920f216b4678816f0b9a15ac3d084930b6e11e466f43cf8e960f3c4f08ba2879f2cbc66481bf0876491c1e78cf307fa33c43218ced09ea19a48768deb10ba05bc45993b5135d0f3e32d81bf087627546b294c90b5a33c442e816f0c3e15ac30b8d7b0f4222cc2db80c328590a6e1229027106d09164c48657048a317c5e28b01189e41d443885c516fa19743c4829b18a62124876429ba0ea2df432b886f18e22014601833d188e173c3ca8c6e848b262432b83fb048a32bc5e88b19194621bc2e28cbd120e1e2442f881d1579091632b829b20ea21bc2e28789048a2b8c5ab8bd702f224fc42688fe848b195c2e2878910e219744379075079e117c122888d19aa212642e887d127d117e5a095ab16450f3e5cb8ad717621ec422f429b965e2f8c66483cf037e21245d1817907d6460414d4849965e10d4adc816f19da19a4aa443fb9312195c1fd8caf17a22c644ed880510de10841cf8cbd182a173c0e08cbb07be552a1fdc989133220dc1fd855586862ef21fdc65710de15541a18c3f048b0f740bc841d0382532410883fb048a21224ccc989106e41d44064989865e262462f8c69178a313c0e18b7d212a191c69a8d3b079a214481590ed18a654d40468c709313279c4c4424590a621f44cc82448ec71d8c5f449e793ce0d0c61c49e78db60d0c61e49e18db633b24edccaf03862e424c4c80d08c620da2e7c9890b9e1d343a98797077a20aa1b3c6572a3e0d9c3cf87690d91272619c8c94937f02844b6c55902a91bce21786f30fd225b486149bd8cae0f8c3f9c3511c1610bc227879f0fe526562ac860708f24fda4c6cf8726ce21da4c5c0570fc926266b485cf0a2e1e743b4882a930319d43a68753120a1b248cf83bd0fae492a4b7c74d05dd16468eb859092bf14ec29e84830a0200924a3d3e113011fde4a3874d0ea6283437c87990fed251e32b951f1ad20d9c3cf8769108d24c63ce89f8801305cc00447f38f3224541de90c31f820aa418a45d79cb2195c3b3876911b60ef42eb82a30aee44ec3f980670b6e1054290491d8cce19a467d49158cae236c7e083ae92270ce460649079946359465e48f9920e359447c490b8672326a483c339193924163a68753075d23fe5eb8d4917e123e619c8c8291a7156490485f4916f106419183ca90331d4c1b347618ec2206244dc8a51119223e46d87fc911b335471b8cfa910310d4a634867893a1daa432ce7321be533a3eec0a11f891e0e206872d88260d5487245df8452177c119447596ae2e5c5d789d517610a7e171872c828303c44a2814103be11d20fbc84510ca332499b8ba3086607dc61583d5053e0b8c82d80c301da1ac46579461069a1fac43994a48d6310cc171830d20b6113c810828d10ce1da43b389890c561ac214fc33d191d07de43287430eaa30ac09181f707d20cf464782e3089e40844c48db901da219a0fbc7431856048c66483d50e461d54219829f05c6280c227809117c61e0c679867108f607dc27d8a75001a4d043ee47838696113c17187b126b2042c9b890e524821e0c7e4429f98560f543918ced191e1d9414f8fc7113646947d04877883e51ea439c41f26161e4ca324865851e2186647833d1855215e98593451f0d11961a884330f760ebc18a8464908b317c41bc343185520d619c8c8e8e5b1cb422689c8905b025401248298cea1144440481997160ce45be439f867231fa147c44f05c610cc43a812b10e60e7c862828f05521da444848138896430c94b8beb100120361a18b6c8fcb203c6fd47d5831a067401247d38cb640f49c39389270234623e0c1b7021617bc3f693708f53194c20f84332a62092c0b780c30b661f5c82d4763978a1b6c5f647618ebe0ce436d8c988ebf31b42308c468e671d8c3af86a88a2b4dc43ae851514f902264078825011113de1c387d71abd073e0e7849b1a7d0b8627b87610e8a0b8439944999816126439447958ada234a3bbc72f11fd04360868b0b021e2b6a39ccf87268a4c3237fc28b00491b7e33293c88c77190c27a895e8b53))) (q (q (ReplayFast.packedGroup 6 0xd419a40b786020bfc29d4035806a27ac0a040358cee20f4534860d0cee3d846cc85650eb2415c7b8879f0f3249ec3b787731ee63dbc3fa870513ed00a605b8035005203641288c7481b3036407541a98f124752075c4510cea480491a81250faa56d464683c519021ec432f9199036e32240758b810c8219e447388d10db217249898c8b0ad632143d086530c0e16ca01ac029016e06a463a8d0318fa00d45bf8641055623ac40e8c051c7a31cc0f2c7b10c4900d601480b7035200d40f242aba03e31e20f2c029016e06a41e78c74835351440c5ca93068e301a0beca51180d02de014817d016e2c0c0d4802902fa02dc51b8c74816f062c05b8140831728dc0c541bda6ee1f3a0c5c657160e041c5c0867708a219d40c58c4303ca27ac645860d180e1264172817b0e463bf20c5c343180d05f6014817d1606062c0d4c02b18ed062e51b8029152631d40c589750cbe1c6c5c093e5037a310a0c5ca930d0223a4429883d18864fd438d8b8082832c1c0158c86805300a40c581a9028209464028828828346640db9235021638f4ada8339189205046568c9f19522e3432f87b10eca1904ae841a9835202dc51b81a980520aaa0c5c02903520e0c41e833f067629dc71e9199153a06dc0c540358cea114411e895d086200d4819920126ea26ec4d18251083235f48eb92e0870706a40148383079e2a7a1c1c1a900520f3c19bc34518910b3e3c2835a835300a40d4833f148e2a7caf58010835319d401481a9148e2a7c4388010835300a40d482cf002200a433a887118922e3418fd3e719510b3e33a8029067e291c54f81a7127217320d4c33715ed00a601481a928a20b3a183c019246e35f2167d199246a049422d809b08a219d490087d503b206dc08583c5056a4fac075830708560b3c14584cb09ee44a40d18f99063e2d82183d199246a049422d809b08a219d40db810b078a0ad49f580eb047a0c1c1c191290346363c1fb8f99063f190418f8c24870703ac1e2845127d648d408582b52332049422d867524021f5404d81b707ee19046008383063f198461485cf182d0c1e91a867508a236d495c901d1af906a60149451067e0c1a06cc45120c502ce1d68aae805305f401480d90165068e33a84512366179c6be418b8e4618aa059c375005200443ac80f5035200a4059871b0aa502ce33a800710e20792014c0b307a600a42b840b3805219d400388710ae100a60148011246a04948cc867508a208f40c5842f016650f44b78f8c831700a40089235024a466433a8451047a10bc32b80b306a216440f592e323b102ce32b842f240208f48d8877f1bca2772014c029146e001a014c1f5000e068c2dd813f016611444e883f703161984014867d11820c7a0c5cc591986062c67441e583ca001a2a9c01120ae1e2444b865d11d6207419e8c17157a30a21fbc33916e50c7e628930f198900a6330867d11d6212c47488c910a6239c840887908720ce462d83d70eca05ec948846d042a08441fb8029036e46fc08585510aa60c7c30f88a10966162a32ec64111fa18c64ac867c8b9718cc2e5462b8f620f5445f89190f9d18961ea935e83170f5c0c5417da76205f22e5c6510b9616da2f3cc0b239505f633a8451047a46646e8817d0669132e228823d0212467ca0d870d05ce16920bec83d02f90c269318e2284df1514604426d9186224c814867883171084987954b10a606dc474826f0cba4e42002c483090200120a0c8cd1a6625740c58629028107c63d8867911ce23ac96b881d2a7106a60f8830e816719cc11e80b3287a14749cd40b3885e19d4228823d0f4250f472c939b06124f84059874d0a0206a40a286f904d90e4667f8afe8613195c1c841e5a0ae0b943cf842f25de19d422881f506120fbc0f28d7c85cb03d449a41e581ea1d642178d5f051609e40f282e50e1e09b21c8c7a1287a15d4290908284e7197c2f341f588a243bc4cf87bd03ea2882059c675047a4e6c28084ff0aea132c37c88cb06e63a3c0d480b284db09cc1c885f50afa2512075d03d274203ac06f826c8c2f181c53345cf8eca1ec4ae841bd847a06f22e6cd4b1f1d06f62288675037a46622a0c045007e054a16fc34d08720b7c2a042db8ca227fa160c6f105820b6c75e45c19e364e5460942c985923b622d6c4072455165e007800b04050a5603890bf05291556026848a8a8f00348f04097813a025c01244758c5618c444790c888bb1f0c0164429a362457a1fec7490c7107de3aa879d23d5070e0fb81c310722014219875901ea416c43041f783864cfc0fb426d88b6189c312826f04da103409489450b8205b21fdc00325050fd62a393b886ff0dfc85243e1824e500a1abc5fb149d063e1ab818f268d0a6e0508607046509163cf951e8387070c1228c5f079e09140e18c5f047a280c1e9923527f6347a122c1c305360f3c14d8245038608f450183d30e3e347c91a43d98fda54641de42458386091414d83cf8b2e48d214dc1c3140620d2122c2451a36070c12293fb07a5091665783f1053630aa0e1c1c318be0914a2881c318be4e340e18c4f048a317c5e283cf0cae34d41f28c532b5621bc63843cf83862f143af8c6883870f3c0e1824528a22f8a1e7c1c3048a0f3c9ce8c2b03ee26f43fb83d9199233cc1e68d650f62275442f8cf1103a44f448d8cde87b3) (ReplayFast.packedGroup 6 0x1d343a1842f1cb21e841ae82ef089e004c0008073120a3e3498a83d905d20a1c154875720a60cb2039c14307762674216842f1cb21e84a1e835d05de113c00983ef0d7a1cb4134810b00e646941d69463052e459c201868111ce40ac6a094dc885b56ec0a143bb86ba1fdc17742d1a22e530a12bc2d11e6d050e0a1842d0cb2095c009835d05de19dc9d887f70c1a1264190929d0a5e3d820a1c35d05de113c0098677099610bc9d887f707de18344ba83511b321a04a6e841911ce23a481588530776050c085946324ae431c6a08aa915d90eee1dd84f786862a220a1cecd2ada050c8f28eb28997004c1ae82ef0cee44cc3fb83210c1a12664ba81fd1e0e53740e981c115d60d1c52444658c8218fc5674453a8d223a21fac007034d0eee5398a8114a64c3c52043b392fa379a1d7c44d047a04bc098832513b90eb605194bf2379082610488d485d715cc9d3424d889a08f420983b704d107fe5618af119fe2b920c8c4210c820922009c1ff032216ec1ae82ef089a08f41758109233e1d9c3b49235025a04bc19285a5233210ac1268013075e12ac1d98b4680270fbc8e191b11e86399c00982d71dea083420142eb83fe0d74177844d2ae508061de8577075907fe0ff835d05de48d409686770aca0044098812f032216ec40283f506ba0bbc226823d23321a8c0828eb104022c9a13bc6770c1a3d8210cc2190ede1dc48034219a0221dcc80441ff843219d421781910b7608f41ae82ef246a07fc1f783b905d60c941b387530d9107fe8cc8131025e10bc226823d0d460eec19091b103fe48bc13b43218cae1fca13bc9e9288909a62098355077a0caa10cd19906ba0bbc91a812d06ba0bbc91a8131077609a421181910b76113433b8453204e08648e181ff04ee19443d085cb20a109de0c885bb204e46c41ae82ef026204bc211844d047a19dc3068e6113ba1a8c192832122a63dcc7948eb304ee12bc35d43ad8fda1e1c1de4315889a08f488f83150709059e209816683230d741778a030cee10fc1d68007015a0cec4ce8105126e43e40c840058aea08f4328958709fe0012222c32722ba37720eacefb1e223eb40ea8e9c875b28dc1d6440394820d1457243f985c610aca2743d380f20c1a1e2c2e923110eb61d6835d14060bba1d6c97506ba0bbc3fb8006821b04342014395a7be35921c9cadd1aca2c6a1c1c0fd16510d3e0e98b1a8603118459c42ef82fa51440be82ef100a43e412642ef82fa514417742f5813620b2177c17d1012001a172c01116690abe0ae815900d202a2155c15926520572146c6410c7a2d4a137c78b0ade1eac1a78778834f0044596417d806a069c0be424784be06ec4e984bf03921f9206ac0d50306091a12fc39319ad09464e880fd1739069e4518c008317228c5ce417d8052140c01a406386722f0201ac063267e00d2031c06318e900d60318c7502fa2dfc62086410052018c5e380350316018c63e81a718f6194c43741a780c631f40148bc70cc64e44474885319fe202463b418b8556239c8158d65031505f60318c7500522f1c01a8d2518f605f44ea818b8da231ca0bec06318ea196c4378c7c8277028409d4063806a514403140db8faa08ca004c4212a5a031c12480310011018e0148063179200d40c593cb085e198c11c8029191a2e0432088fd11ce23a447688eb2056234442988c9120220746b28c8106a20f8c492844b191615b40be81a7190e301c39180db041e048c3ba90e708ca4a5c0db8c891042152460440db991a322c2b6895701b5083e429850d0a12092c1fc882e834f195c82b875901ea1e2460385890e4611bc3e5853f0f4e18bc409417d806a32044928c8b08960f8c1a88b810c8210bc3318c4302fa1084a9686570492030c0b7909126321e243cc858908de578c00092e30a7e1f5c3a686f31055018e0148063179105f66438b8108aa310a031cc89006a13240be8c93109e320421d8f95036e4f640858663190e2f949e58b8108aa310c645867d11da22bc47488b30cee069c643855f190a18ec25f80c300c5069e0508601180e0abc7368e77051a284a0bec84f034e3224640843b0cc61a04473902b04c6045413088eb103a23b448088af11d24f2c2648c81170227441078c4320ae1e240be420f93c601744298205084254b412480d30006208c1078c850e420d0caf182f50eea152425e420f827e081425780a10c0215640458e92834f213c644868111ce40ac64093c7152505062b681c10c7a198c11c867b1f2a239c47483ff20562344417826f1a8100d601a8b03034e0504af58c41068630120a0c03518e903ae075948081b3074c531403581b200d2075c85b203d036622288052ae500d60148035028203644f590570f122c1c6458c070b064e441ef87232b81036e5e48c8b191a198c31e939123f248b206cc0d9287a1d0c3a6800113de10bc5e48b07170219046838c811f1a49146da82ef02b2054c00680150ab202a206cc0d90d0223a44298b071886322c9878b8081b310bcadc80f30d0223ac42588e711a240ac0b7823b085e2f245838c8b0b0643b46408f8d1bca036464681c129064c6c3e2904881b308ec2178f8d0c7a23ac42588e91192239c815816f0486195c2839587133e0e542b585e30e7a06dc2ea858b1a9e1dac12f8211041e11bc3e4870507be541c06d8ec0806b)) (q (ReplayFast.packedGroup 6 0x8069f283411685079e0118347176507560098077085e063401181d50cc6079c9f2815707ce1a04220820111ce40ac6b28203868e2d7a0f3c1d5002601dc217818d0046055c1f3844103ce08064ce845683cf079c473902b1aca07d61a38bf682af055c4ba41e791fa3d6c5bc418d86a20f8c0c641d580460a340f394dd03aa1c5432f953327ca23ac5a18b4b103a07920f3c02317862ecca9988eb103a2f040ea81e5177d0756009807707ce108c1a8818d81b650ba03bc01300ee0f9c0c684c9279627440ea86630cfa23a442981e70fee04020f3c01300ee0f9c0c684c9279627440ea83e30cc639ac21d93d90216390c3fb810483ab004c03b83e7034f008ca6e419d98a2256c62c419997f22d849f38c24831b01dc011801327960f9c4ba865f07c606341ca8e6a831b0f9ca6e41578cbe53744e8867d11ce40ac6b28e6a80fb043c9ec407782ae008c009844f046208cc81a818d033a06642178d3501b601f403b867103ce238417583bf242501f60db80230cee069c3fb94fd00f9069e0db81a681b70d448a781450fa901de10180db00ee0c220abc0130046055c122842f0cee07d4100824d0e5e0752126c013033a19dc12684e124c6095c72f424da2ce472470392d50b72050c4d54201889e08a4100824d0ce2079c86a88e10ed24682126c44f0b2e036c9f79429234a09a2122c4c9034250f43d08229070e165c9cf4201889e08a42ef83bf0b2e375c13493ee83eb34d400993cb0d0223a44298bf903ea08a40b7819116c107d600993cb1a6a055c0118677036e069c30087f70bba1cbc2b38c212a0227f20d3c6771876069c31e807c83ab159c0788f3682af004c1a8914f085e05143ea88fb0f32055a0d3ca8116d24f945ff415786a2004c8a781450faa4c64926844703f2055c4c282a90f7648520a2c2411521036e8b391c900ee080c8d0800f24e1008e50180130046370433a844d298248d409787d5085e0804217812f1b821134222942f13d209a4020879f070d020e10e91988047004c9e592350026051406d844d047a19dc09781310faa008c0f187f7010604142b281a71afa29548ba87690ece0c942bd82871b1e28ca0d3c08309921fdc0f18131025e1f540fa844504b61ed43dc824d00a23c6c0d386b9090e53ac3138244834f1ee42dd84af08fe0eb40ea40238262004c09787d5028a07d401180db088a10bc226823d0cee25d4183865f034e35f419283af1b1e10641348143020a1594028897725021b84a768272834f004c011814502620c1c0fa8445236625d433b81a70ace53b432f8e7704e729ec5fd93e516c5069e27692d5220a1a040d388e8849b113411e837706da0a444c240dba46a04bc09880da83eb0d440f083e3229e46fc119812f0fa9051600993cb002648d4098812f0faa19d42269129085e05140fa8381070e0d543cf83bd049a35f20fac0130cea1134894842f03ea08061a88e2a83eb008c009842f246a04c409787d50cea1134894844503ea1e7c34091df11d247240d3c853034e2fe20fac44d047a2a1c1c289dd052209a20d3cb6127ea29e20a2c42f246a04c409787d50cea113489481f50fee13243008083020a0514a808051052211143978269062a1ee43b487188107210c041414d8c7a3d6c2b691fa8203298455640f185b20b5c74a40af868629e2011c3cf0027008c1ae82ef015e0404011835d05de02bc1718279000e0804139801301e2053471789ae8027069c156820100261194174867e834f001c15681a6815f0d7417780230cee0a8415f80af20850ba6473902b07250a86011883d06ba0bbc15f9043004619dc15042bf80460ab40098201087e4f7c1c942ad80460d7492f82ee8403008c1ae82ef002209dc41e86770402410c150cd9913d6183213bc44f204210ac07a82772a5e024213bc42b05c603d406083f9062215a413b80248403008c1ae82ef089e4084008842b05c6004c33b95eb13d61d643fb87fb06e207f430681ad1b320ee48b04073963a2b2c67f8af8806f0aa43ab4023806e008c0088afb002222a201bd027100a004c011800703fa00441ae82ef0cee43e43068f15084e1a044748853006e01cc0ff81d306862be2039c00705ca0e4456a403795be2b0467f8ad88047008c01b867721f2281a01bc02300e615647b6402380e6004c1ae82ef006e08042238351085e50f43d08e590fee1d3448283d9262a0a1c154875700460a5c1c482ad0659080601b835d05de01cc06080130cee0eec0fe85790542184439782011ede1e8c6eb845d1ee9030617481270a02038c0604201889e07f42bc820107c20a84308872f18210a862ac809702b60574095846884ef04ac39641418cbe166201bc67700e6004c1ae82ef077618346cc8141085e050c48a803700b30d44223842f223e055c1548323130a1b24316873e806f0c842178143122a36641a88447223e195c1c68107062e0d743ab8f2900460a5c87b8f1d1dde0e2401b87d70f320d9c7b883bd0c5e1b5402c8e6124ca156429e814b0659016602c82bb1b8a0a820a0c073077619dc3068013100a050c1f78f39097619dc30681fd1e0e05042dc91a51eaa55a47b782bf0ab209da15fcbb9096a12c473092271e91050679c82bf1e520e3c60f8c1b15d6050460e43ad889e1fb43da83b282871aac356881880e7050c87c8143287a) (q (ReplayFast.packedGroup 6 0x66619c8c50831b280c03f826b246a466401481b7021605041e781a107ee08dc0cc414180fe09ac5018141079e310c3d9865f1702206c0774141828238f40c683cf18a1063671e8a0302820ce451b8c808283280c91a810b233206dc0148141031a0f3c0d0c439069a197c62c83d10f621d941ce826d1115063651b8c428283050411b8a03233206dc014818d033310e41a6865f07a21ec416f839d0c4241da0c6c1411c7a280c91a810b233206dc00483cf0c82197c51781f11911050603f826b140605041e783f6828328dc5c0409da7e204a4092836103c617ec4a4809c81df321c64480d71a5902762ba88ba80ff1c6c04e807f079e316a03fc07f013a03bc0a081c91a0606645cf414180fe0274077865f27ca0502077c3cf1561027603f80ef013a24840c6409d81de340c0048b8d00fe297431e8793013903be03f81a10392197c7ad88e910a651ac1e780ee83930f3c4ba41a183420f3c0d3c34516e5068603f800906763d6c4748853079e05820ccd3e719d106360048d0302af2a7c0aac31f189103be0048a9f27ca312204ecb9d203e23ac40e8951033101fe1e780ef0c8201fc91a9199036e042c50180292b6a38f404e8c8a81df01fc0778b7882830f3c5cf40ef94060ce45c3407f80fe0f3c501802928d6214cada88e91eb618f4318407f879e280c03f40d981ae0d341e88872813b027432f8958813b263c04e8ce90b9e331204ed02d1f0d02261a683d1131901fe1fb8b8080ef197c311402381de156404e815480130d74177807f00260024011939d1782004c9ce88bd169a190449284c917a62f843d8953300ee23ac89e881d0976246c5ec407f80260024492807f0026002445e939d01aa190404440d597260e545d0408980264e74004807f00ca22f4331867f11ce40ac0448b931aca2e82044c8e910a6239c81586630b020d7400982050842092c12480d3018e022421d82f68113098c130805d02be062441f880b13f6074c50d407f80261324004406598a20e5462e40598ee63e0201dcc5101b23172004c01327960164011800900762f0202cc00900b200ec5b940598cc6190433e88eb103a23a411c8009085e004c227803b18b6019462e89d50ada31441a889bd07c6036c8488c5726321e245fc814d0e46083c3e581230f4e01641e140658012316c4e986630c8219f4475881d11da2404474885311ce40ac4618013109e19c43fb8c5118ae10ec13780d504c63e5402e81c900ca0f345fc872314a21f3c3c787a70f5e435462c875d022a1dd440b874511bd019633b80130fee002462b80890c82213c628843b1f2a198c33e88e72056098c474885318b60354475881d11da22bc45980650f4e01fa044c13f019e041475989a91d6101fe0e481b700ba03544e98a6100fe1f7462a407f8e4212fc23887cf07aa022427c80c90a2101960048013109e314421d8f950cc619f4473902b04c601743fb8c570ce2316c47688af11d2214c102867721aa067462c875d022a17ac3008c55048e54042af847107aa3ed2004c0230012019401d8b4c80ef004c7eb939d17b501960118009051a08dc011801300762f7c7eb8bdb0fee2f840a0953327ca239c47488532a5a2f7406980c700ca26f45e9406591a229b42b6899b040a1ec4a6c85c900ca124c0e68bd9101e1564050882501163a6c68b8e9d0fda1b7c2a18e9880774e7400940098012004c9ce8d6a80130024009939d0c82198c009867d11d2214c67f8ce30fee26f467783951989002633193e50cc64e4403b81a10c8223a4429952102e605bca9680c701a633fc475881d11da22bc47388d100264e742278663047210bc00483ff087601fc2b6924f0076055c0db8821031a338201dc23907fe198c009939d087601fc2b6924f040a26f44fd8cc3031a20840e8803b101e12bc0508559104a022c72f407f99ca26f4663400991ce40ac3318261036e098c32088e910a654840b7952d018633fc475881d11da22bc009939d089e10bc00489d502ae01fc01d415799820f8c84892970f121e9c5598c2280ff0284085896c807706dc0b7939d085e19dc305803b19820d441f1942f045d00ee0db816f273a26f465f83650e4212e425e858700fe540c3e8400991ce40ac331826104c60174085864111d2214ca9081732a5a034c0618cff062e08146728a1b007600240ab89bf19b9068632088e910a654840b9816f2a5a034c67f88e72056004c03b939d0cc60c5c42787f71982282c21d826104c606dc01d815704be18044a4415791d2214ca9680d32a4205cc06381570686073a0c6c25d0a8a171a0abc8e910a623b448088af0e4212f4af1957480ef004c03b842f031a055c0d090f9287a1e84a79838729ce0e24113840d0b6a470402186e721c244f41ec94531b01055e00993cb002651440ea8615002601dc217818d0046069c0ab8a8914ba198c33e88e910a633fc3fb8aac83cf198c9f241d580264f2c0f3866303ea004c100842f0d02239c81581d500ee063410193c727ca004c1f3867704662d9a101c66327ca080a0fac1e700260804217868111ce40ac0ea8077031a07d49e3801307ce19dc5fe823387aa1fdc8aa420183ce198c10093e5002601dc217818d1cd610ec6a98b9c8403079c00981d500ee10bc0c687f729fa06720f3c023051a079c34088e910a64f54100866116a1) (ReplayFast.packedGroup 6 0x9640e4805c81a735c432080190b0619fc474885300120964a3586d6807700642c18d710c82008c085820500122f2c4cd8bc100762f7409f84550cfe2f6c47388e911da234442988af13e654b40c880c301a6031c0b78171034204545e48bd9073e2f843908493213212f430f83431316171a089c1db031d04060508994813b002404e8bc11512315c624866323fe474204ec09d0cc64f9422a8aac813b190404e8a6d117221649ea40238032008c08985830306190433f88e910a604049ea815523a2315a0c1c10514ba2dcc5a68b9d1736034489a415580120552089c0190cee008c00481830c8200ec0898a89189231640ce879b203e043c20f8c4311d23b2c41088530ace06dca35824b0492316c061816f0c0e063c1e287030455044e00c85830226108400c803b0c82141c102800927ce2a7c4998339203e2a4c474885328d654b41248ab1018e034c1cf833b023624a444f81cf095e11e430384731e91073e9f381b28307008c0d38a5c82274f94557403b97822f749f38a6c8047008c01d40fb863a1c8428684b90b86125435487ca8047141c0e78183027e35c401186630c8219f447488530012274c6248c4312e254c421e803127b23e5408983fa8047060c3318d710c8219f447488530046073c09f8009032254b40b780c3022a1904081805d8cc6190433e88e910a606440b788eb103a239c8158651040a074445585fb0aea3b142d9878900ba10f44518f9519b2330c39080fa80bb278c6428c8119121c8402e41d1867206cc64441cf839e00ee6b886410306198c33e88e910a6008c00481d318ae3124a98816f0ca600ec7628c5d00fe1904331867d11d2214c0048c4912e20324a9889d311d620744768901023624a45fc81bb8e460f6c3e787d10f5a1ccc35487450ee900ee0048c4918ae198c33e88eb103a23a4429803b037617ec2ba867107a2298c2d981b703a1074e7eb81f283a356bc2f741cf9ae219040c186630cfa23ac40e88ed115e23a442980230012073c62489712a62030c0b78065822a315462c800918921944227839f00ca31743908493097211bc5fc83db12361f443d387892866492c2db8753077a35ca0e7cd710306008c00481c9873e09640e4835e80bb1904331867d11d2214c0c881712a5a031c06988eb103a23b4480843b14c60f449ec805d01f61f3c49488170f221e343d7873311be1d1c3ba41c98c82198c33e88e910a606440b7952d0186045409f82050d9606ce32086630cfa23a4429819102e254b406380d311da22bc08d81b3068630820d9c4930e4212f41a189b70fc9046e08d81d11041068600c80628307006426b41738482068208ac60711c9040e01a80fd195102765e08bdb01ae040a011c02313a2006400481b30cc619f44748853013a2e7c0e78c5a813b002401189d1003206cc331867d11d2214c6b881cf03a5022e4e886fb0dd63362011c9d10032002408a809d0cc619f44748853011632ac4b880c3039200244e88019013a198c33e88e910a6008c0ef86fa811727440048019013a198c33e88e910a60454011813f040a51ac62489f1032254b40b98183018e32a40f084af0142156476f8e930236126c04541e18cc619f4474885328d632940efc721031b1cbc7b7411580322d345cf8663272223a4475881d10a600245c6818d0df615645b9811517190636390818d1325008e01194fd003200240d986630cfa23a44298d7103ab073c62d81d3a8d631220e7ccff0322338c0c28ca683672d345e08fd717b5008e4e8800900320274331867d11d2214c01181b328d61b5c62d41c98ab204ba0d9c00907d9008e4e8800900320274331867d16e62e7c5c68b9d0f2606cc3008ba1263605d40114115aa822d82011c559014212bc1028f690046397c7659277022a245c13a41b3971a2e7c3c988eb103a23a442986fb0e421f440c6c3db16c102764e88bcb013a214c47485830cf104c622583ca825f316c61380bb8506170204ecb4d28d62f7a041c1b3047e16aa028c47d0b6a4bf40284019879e006203fc36919c1006604e80190cee15947b0807f013a0cd203fc07f0ca61c6c33a8451225217ec30392350106006404e8131060e02ec097810911b61c343b38327080e145c3ad88871bad04be03f809d0032020c91a86070cea1c6c2fd8131060e02ec09786530cee158411e87ed031a165431c85050d5a1cdc8328826831b01fc2fd923502620c1c04e80090bf638f46eb81c88177194c33b85610cea08f46be873b0e5e18e4340859511d227f4429825e80330f3c03f818d013a0cd48cc81cf0176006403f865108a219d411e81e103be0764a128dd7034218cc34f8c0b03a611e42769235025e1c0a0e9c1cf013a1bd20e7c0bb00fe02740049199246a04bc00c81e108b6375c24181c8839b448484641c988a219d433b80830c0e44a42b38f3720ca27f4aac40bb80fe027400486770175068632886390a020b6a05dd19f1afa114433a91991c7a07640d08dd123ae0d6c05d41a1a33e35f432886c10ed21d9c0cf84830546175c6d285b70fbe159c3f8418d8bf615d433981e30bda4634389823d273613fc15193e12a861ae429092d9080a019a0a0c3d10f62246a05dc501047a09c47e180bb0be6524a04ec07f028202740c683cf131d063603f8141013a280c1e78c8c828338f40c68141079e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe3d38671231900c60018019086601fc03b864104861a0447488eb10a620745e589f317a61c841e8805d0fa22f843c485750bf6415c0ea400380ee190408b810300ee04fc32086630cfa23a4429953112e200c449088eb103a23b448088af11ce40ac0b5811d01fa10f45088ce927b23e5476280b10232000c45589291062037417080fa823b1904331867d11d2214ca98817112e200c406188eb103a23b445788e7210240ac00c820513c6322403287211d8a22ac249811b097212f4237811d190e1d6482b906f0f1213cc4a8854d01621f9208ec171006223ac40e88ed1202032449481bb0fc9045e00c807f00ee1904102813f1792266c5e589210e422f7c3408ec511ce23a44768bdd17c2420442988af0eca124c4b89531067a40bc25e803102e2045c08e87e480ff19dc91a91992b6a28a471e812508b601fc2af81a3032d01fe91a81252332116c04d875920ae01fc44a84832b064a3c07441d58ca616cc4b485ae837b47040a9409d8f6206f4198407780324cfc00c9337013a0d7403b8b4d003207440c58b8083a71e243c987eb0ca62e7a0e8c4330cc60b8c227828f04f2035427d8b9d17262e6c23d84f5066210ec31f88e727b2298c840810b036e145204ec077169a02745cd8b8d0032063c01a8461173902765c6801904ee00d44f5825080ef006402f829f170248d4ada810b173a01dc6178b9b06ba02720c7c44f031e408435882b90e861d543c18001208105ce0b982da81b70f8c06d41cf8ca2257a0e4c3dd132506ce22393c48343104c2734127802a049a0cec00705c906463229248831f03b41fc4187802211920c1c40b08e905d62129254811f08f4047416b85e200620afc35d05dd055e0b582ce8057141c0154011840a00420aac13f09a9053631e8aa28293104c1db4141847e275a097c3a10ff1049e00e84668203197c47840ef9006229a059c0190eb203d432b843320b6415c32095b51c7a48d48cc807f056a049409481d908b604044af83610906026c0e6928f043e47246108c1700ba30a204ec0190eb203d432b843320b6415c03f95b51c7a48d48cc82b5024a04a41e981d908b60d84080895f0906026c0e6928f043e47245af8b6307a239f203fd2b508a24fe4ada8e3d0cea1dac857880080bf0a7c014405d8cbe4de40a040519a1202b2011c66308a619f200cd3b10166002402f8c4918b61e4c00c8bc10cc6014462b863f0cee4e4447488c900fe017401180c3260211c462a8601287e2a245e08c590aca44e4aeb4023a0d2008a02ec05f00322f0462d8663001231249c888e9119201fc01188810f26081462e805d263501fe028805f18ae18fc0048c4900464ee4834816f018656f404e8c5d00fe315206fc10f04cd02ce9c3802280bf008c9c380230166014402f801901be0d14a8286630cfa23a4459874b20d2030c9c18aae81bf0d1453640d3868a2aaa059c0511066017e011938700be0144a828023003200249dc906902de030c069807f0166198c33e88e911662324097809d024e3292069c0ef00bf008c028801900122f6c33180d32772502c834807f02de037c46c805f19ad04be31f867911d222cc3a5940119d1017e4d38009194e338c3c995050e4219c433c88e911d6232440e8d4f0f96264c2b587a7079a0f442fa805f198103be01193870dae002400c8023277205bc83480c3018e03bc31f867911d222cc46481278f26163430f81d681df18fc3a5939111d222cc9c18ca881a7329c672938727725414671816f0f2656f446788832746308a063c65f0cc62f82059cbdf013a2f6203fd3b920d2236404a9387091e180403f409d8c7e11c404e88e90cf2187430d86c2813b22cc464908e80ff26b424f84ed0f721a92028c05100fe2a241a38bf880bb05bc4d780c300123124544868111d223242b687930c7a16340ba818711d62074331823913a619dc62c805d021e01f408d814907fe0d1c92784fd102101fe1a28051015d017625787210ace52dc4c94051a77a008a01dccad072a327a011cd710c8208dc011810b003200242c1803b00ba4f6433f882107fe10ec47388e92102214c03f81d500a2315c62884f503da3b1441785bf18b901460048d7100ba00ec320802302164f641f980190b0619fc4748853049602cc0ea824902de030c03f88b3087a10ec04e813f040a03bc67f8127025633040898ec5004a339404d81b30c0e0142059cca701ae312202ecd7100ba031c011801928c6454c09c810b0c8202cc32b803b040a407c9ec88e907e6214c125824902de51ac069839f025e369423c86070f3a1e5c0e685b1077a1f5c31693c0825f02cc4ba80c70cee159c0e78c5509261c847a992951ec5034e55880cd18b5031e004815680bb195c01d80190b0635c43208023021600249ec867f07e623a4429824b0492030c0b7805d0ab2045406980c71891034e2ac946b025d031e6b886410046042c9ec83f30032160c33f88e910a6092c0638249006220840af80c311ce42040db843b07fe00244f88ca91956327c0698cad0ce229c2069c641046e002408d86df102e13cc435853908de34440a68f1b06860d8a032c03528d6322a02ec03b1ae21904011810b27b20fcc00c85830cfe23a4429824902de092c06188eb103a23b4457843d001201746248c4328d6019462d405d807635c409f800901a6) (ReplayFast.packedGroup 6 0x25d40b081670c3219045668b4d173a035400c810f020210cc3408e59122a239c0169081023d059e03293b112ea058433b953311ce23a4475902b10a620740b38acd0726107c9ea953104962bec0b780c308661d642eb94931cb235a431786c882cf4ec433b80190eb2415c3c4816702d725445b04167883e54c4125816f0186185ca4981cd0a363d820b0d3b11496297400c88fd20ae23ac3c4881d02ab254453c4065a762019441e801915f62b745258acd160e198c4a5414982c22ac2032d3b112ea0d740aa95330292239c081902b00ca0c0c3cd8b8082ab190430a8b4d170224bc5ce414982724ec44ba86772a66239c8158149103e3b340aa85670c0e2b741c18b0682930c0c536413b8472197c087807d020213d40f683ff0b7e20ba096cb2b115a2cb2094c5f90acd04960a48332823f170c17e411da9c2315a08cc63f2802573480f41178caa521a08ac33f068a0d1c5f9410386ba06543c98bde816702cc5ee40fda2ca4bcc12940fb8e7618e2074c7530e9a1be206ecafb18a234ac62d406591d201944298ca928d633a205dc17902fe2e7a02dc1c700b502ce66195ab1951019647388e92056214c8758065170102c68c984a7011f01d40a9408b806a3204aa48b0680ff2f2c5db80bb178101de594802b19c101ce3ac926c80d700ec51b835d0b76000c33b8acd0c8223f449088e911d62cac429881d12e254c4061816f00e62c1c03588e3163601743d88b250f9a156423c81a880d704b48df80c100d501ce001803b146e0dd2035c9810a9e12ac0f58483039e07342ac861080c303d43ac843320b5017e32f93910c7a1e4c8fc88888077000c009806b100a118c01d8663000e0044030819d162e2b544908455167a2bfc329805f16720e64587406180c2000c009806b08c6061c402803b002254cc47388e92056214c6b2807316262c7456589211642194c02f807707322c12030c00300d6118c01d8663000e0044030819d15aa115457f828f06022c3a030c00300d6118c0c3803b002201fc0308b0901fa2cca03fc011000601ac23181872a6623ac40e88e910a620141478d3503fe0f3439187d10f9e1e243d3916b0b890186001803b00d6118c00881872a6623ac40e801300c200d419e8ae880c300440308461067a2bca030cac715ce24844a88061161901de1ca8b1e80d7000c0088b270076198c12d83f51a02239c815839300d62c1c14789a480d7000c0088b2700760e64594403ba762000c0088add0e36000c0088add007604b42268003000e004459383f5159a197c22a8afb10ea023c0b391be807700440018375160d00c6094921f00d6056a001d3b100ee01fc00c803105c6000c3208433089e063c147808b193e00ec21d8a630ce2180423d84fb0f824f62045c07700fe190433180310032000c17182790cfe23b448088e9116621f442988e7110a0a3c0c7844f0866107c49089712a62030c0b7952f0616416c04882810e860d2c0ab808b08760f449c993d902164dc4194875d053a0e6c3ba408b9986330466293610c0e194c23785b080ff4ec400c8031053e01fc0c78bca80ff0d7400c8031053e0b8c00180770c8210cc13c8bdb051e160c5e983d1069a022c5ef86070ca6017c68088e910a61ea431a94770121017e147844f08660b8c0c187e90fce024413d875504fe3724448403180324cfc03b805f006219040af810280bf006499f8031006a006402f85028063006499f803100fe01dc21e864127b2047c600407f80324cfc00c8433000600c403b8921083e0d74320816b027e32244f18c8b203e181c32988e910a621f44b89531018605bca978115190e01fc64685751d8a561c2d98c81145e1d243c49321291101fe320901f11d2214c4b880c92a6205c40c088eb103a23b4480811b1252203c0dd887b069100c600c933f00fe00c42de408ba722066c43b403186ba000c03b92352b6a38f4092812900622484677407f8cbe01dc00180a10c8201fc33c88e910a625c406181530276042c5e48bdd18662f6a03fc65f00ee0d740018641003248d48cc8e3d024a04a4085845b01da04ec33c88e911923e1c03f803119c630cc674403186c200c203fc0770cbe190433c88e911923e1c429835d000654c40b78c8b00630fa414d4003800600c403f866300320b8c03b864108660a3c0c78279153619fc474885327621904121808b194a32fca98839502de0d5c66e407f80320a7c9d88bd88063006499f80770062000c3208c8501fa3362018c019267e000c00c803100be2f62018c07706ba000c6428bd9246a02cc0858cd91866335a001c003089e006433b803102ea4e74397807f01ea157ca50407f884a0b8c836830b037a51cca3389df01d100c6001803100ee1904227801905c610cc147818f00fe327c21d8a6327b200ec0db810b08f613ec9b88329213e29f203fc01908660b8c13c86770abe01dc32086630cfa23b448088e910a625c4061905b06161d0c39087750eba22448688f6280634ec40018019031e0064001829f05c619dc14782790abe1c8439783e909763ef2001c019267e000c1ae817c800701dc3208031020601dc00180310e42248432086630cfa23ac40e80b101fa10f46618ce91f2a0e541e881b719d601fc3e740b18c82198c33e88eb103a23a442988e7205632045178065072a298c3e788ab036e)) (q (ReplayFast.packedGroup 6 0x214c32f811f0866194c228823d06ba01fc1e8805f067e018c171806480ff4ec400389750d0223a442988eb103a194c32f811f183210cc33a823d06ba0cfc031809100fe017c0ab87b10c721f343c487eb1da629d203fc2e30866194c228823d00cb43148b4897f28c21faa031cb81083e53c202fcb9323a2330202bd3b1000e25d402e802f0c2a54cc47488ed11d6214c480881d27622ab452e861512e20324a98800712ea4ec455784f514ba24cc91a810b14f242640dd8497125100ae017835d00be004403180650e3604fc9d880bb07ba08140158a230d022e7c5b988e911d61e4c20e859310fa2324425881d06d6163c108821503920a1425b8d3900ae50aa031c05f276200bc03f8063156101fe34088eb103a212c47488c911ce42041ee93b102fe1e4c4c1821112a21f3430f861b036e1e9c8df8d7d02161d742a88c2480c70d1c613405f805e4ec402f80030e36018a032c43301ea1d6482b905b256a4fe43b58d7d0ef61e94376830e80c72cac4908acc80bf4ec402e89d100be10fc00c8afb14961bdc566405fa762197c02e835d0d0223a44298149023e23ac40e816727620d7434088e910a60524475881d02e22e7c3c9816a80bb1c6c017c02f00ba4ec4073805d276200bc02f835d0cc633f40c58b8103a235c2017c02f086a0174008805f2b72064c72c80f901e608ec1ee835d2762022c0318be10ce24e6c27f85010df200941b985a723d6415c28e807e80c710d400895b902de4ec434088eb109608440db881d0326396407c81c50166018c5e480c1034a019401240b3a0ae0f043c485590fa21c845ec408b80be0174008802f086a4ec42c195b9032605bc72c80f90476195c1ee820506ba5524059808b089e03040d2802501ba19c49cd8847141a236c3cb91eb27c2492c28e88d707d624f465f40dd80224ec466380650d0206dc86b408b832605bc21a8e5901f208ec9d880dd0ce215d49cd84ff0a021be401283730b4e47ac68c90570116267c0f7924b0dfa29f206ecceb11463232059c3dd016500be02e93b1005e02ec102867706ba06bc008805f1dde184c2ac8eec805f0174102801100be10d4adc816f027e0f7401593b10d0223a447588c910962074108821501ba015c5ef87930b1e07244a8802f0e4250ac4da40dd80ba0f7421a801100be56e40b793b106ba08142c1868111d6212c10881b72a92037c08b814d02aa058c66280dd0f26164c60b4163933e1ef433884352b72265c079823b00ee058c1ac90c1141a1d4caa3912111a505560b79549047608149d8808b0d0205bc1ee88e911d6232442592cf02a9022e0cc808a82ab19c40088657040a4ec433b87bd133e05542b5898319160ce462d41558bde17d4a0888670c25053607984352b7205bc9d8875920ae416c51c93f90ed6267c66188a30115045e1ee820500564ec467787932722053447488eb042a232440e858f130607243e6802f0ade1c7439089091369037e02e820506ba10d4008805f2b72265c1ee93b10cee16ec0e0860d229a0fc4787405f80ba4ec402f80df01cf2d342c18cfc81bf4ec43318cfd14ba2e7434088e72056520421f81a680bf4ec402e80112046017ca6e40c7838a25d202fd3b100ba4ee40b7801120d2039c21a823b0cae0f7402f82f91cb202cc4ba86710aea561c27f8a150df21fac2d383728167520c4258a8a80bf4ec402e8205277205bc33195490022408c21a823b06ba529c4c3816300be25d419a8077154e0d1406e4077889e1ef445b899e80bf017c0e08ab1020233a2032c915054e01da02ed3b100ba000c0328afb2762000c4544077a0c22504098406580062b7401d843301ea1d6482d8b2911462c1a02ec0652762037c0aa810302ea019406f81552762001c4ba843504760d740fb868111d222cc03b8add17b6045c31f80c301662f240488bdd030243d45e9815708de01746b68bd881674ec434088e72102268203bd3b1000e25d434088e7210223a40598b270c7e04ec03b40b3a762001c4ba868111d2239c84083952056031c7db817d03ee10d40c080b3198218fc09d4181822e08ec171844f218a0ef4a21417da762321c31f813b191105d69d880df000e25d4a82953311d620740ba8bdf0f2625445db417581be01940aa93b1000e25d49d895052a66239c84088e902ea1e4c671813b19d105d6a9988eb103a239c84088e927622544612813b184505569d8800712ea2ab431f953311d620740ba8ab10f2605520bac63f2a6623ac40e88e911664ec432d8a4b086a045c55780c328021d0c53c87eb0f12254206fc06520464ec406f810380320d1457d40df9496408c00c406586ba4ec4032800712ea037ca8281032a66239c474908110a605240b88b9b02762e720b8c92123a2338a06fd3b100ca05c434088e910a605d400389750cee15947b0860701bd05d656691d1164d037e34088e72102037c320817481bf2d345ce8b9b01be2e620bac68111d2214c20f824b23a22104a9f8ce082e34ec4032800712ea29b452e89330c2a2ab420f88fd155e008c47488ed11d6046c4298901103a092c53c80c9125206ea003c007107a0062032d3b100ca20f400c8afb15ba292c0f38acc80cb0d749d880c712ea01944e8953311d223ac429881d0292047c0b3d0570f1205ac4908951184d047e00c8afb27ca2b32032c0652762) (q (ReplayFast.packedGroup 6 0x112c326866d0eb6514c9bf812f0ff2174ca124027804e2aaa0c1c0d11752033463241338266000a07cc3a3041203e20c0c62f0d2d022e0458289173100a69a193bf0051035665f828901a905f6245954f09110026004805f00f905d6227937a82e3004400cd3b1003105ae0968776817f02fc20c41679e06081c77541638c9a017a0b0c16113890476068811d019a2e6a0b0c6a1009a295a0afc48729d628620abc68b0bb1034606780d1013905560aa8e4f1dba0aec76d415582aa393415e8e4a82ab0b54164414d9e3639fca598e74829313448c941478c4e49820a2c38906a20fba07fc3ef01fe0fc20a1c44b0bd104fe2ad895482773c241038ef082673bbc73082071e0d04b6694921911ed04a666b8c8519b24c0c5ec4125882e0ff2033d36b091223d4033411f8c5246da08dc64b28ae4dca08cc095013605440a789c705e9045e336840f05c60b9c51a92dc822319347484103a776156c001402780be009c40193090c9248d4228866f047a413c3ff8db10d2e1cec39a89f4804f040c013935b27761574307410388a24c24337823d27f6193440185a926b5027604e828916e50406324897281f30e8c729820d1dc903ce6b08d0b040e35ba075c1b903f2105c20580010e860c3494d40e79bb234741618d0e805700ac008801881bf137c021848c806f111c3df80368007000c19740dd8006226206dc0032ac103560018cca8197000c5f740c9800633c2062c00319bd03060018cae8177000c59840b3800630aa04ec00316f902460018ba28117000c5d2407f800630c203ec003156d01ce0018c6080d719b434d81330d3101962fe866b12a5018e33381c11c6238743e28dea80c3113c96e405f8006070a02ec64b141d006e00d802c804f000c01381c280af000c9ad81c280a71fb417686f880a32ae43c488ef1a4e4032003c007000a000c422403b8a564b0a01ace932a1a3fea017c00318be52e4657402b800632bc1ed8c2a800b00a40028050805300a43278005015a0ac400b801512ba408c9d9802b0ac60fa44bc402b8f7a26b42b1402980062ad4014896b17c633b40879023001232bc00280ad0aca00bc3eb802a805f000c338865b047647ac83587550e9e33c437c879321aa3b8c1de873b0af6561a015c23b0862068404840298006006421882551472408c00280ad191e32bc678879319da0444ada856502723b845418ee28013000c6df4005a796001c0018005154a0024011c0032b5100260018caf000b00240028659244234d44028225276e3ffa004c023000600249c38cf08013000c62f8793277205bc0044023a0464e1c0018ce719e21e4c32193b902de56f4464891112a230aa00cc0031569004e9df80068023000c34e40079006001a004c5931855001e83493871a324e24372865b047619b49dd93f9256a1e94296877d241a23da002d33f100a1f4a001c00500220024171842b089e001c11e8ddb1e7e004c4b5902100464ec4001883d00321d640a187fb077a0ed40928d7c803300240098003087e00a447388e911d6214c459881d003200ac01780090026000c21f87b10c4a308c61280cf0b0a04647898c26805f079453c402b954e0d1c60b401997362e4c5ce8b610e460f5404e40078022001400482e3000e1d643fd86b0800f00140048013276219dc00180190022113c8108023087e20f4171842b0052239c474902b210215942878d95294600ac003864101a900ae6ca8bdb169a29b45e987b1019e00b475887ed12c60492014c65f2a66340448f402388560f8c0a280db06a249348a786fe8033001400480110476410c00993b10006408c21f80190c7e2f6c1ca8cc0803354cc47388e9205642040038a6d068e2eda003cd65154e330409d8cc2800b00149d880071796004450193b1000a2a7c1a38c0e800f4ec40028011000e00ec03083ec800f198c00293b1153e001c00c8023171a19049f28c49087e03ac6544023a0460cda00cc0052762195c54f823913e22c5400c843f05c610cc3ac90230d022e3447388e90c82214c654807d023604041f983ff0396008c12580c301960314189880b28ce20fc29f818909e61b7a003d3b1000a2a7c3318007194e32b431f8d0111ce23a4840813b19510046002803500524ec40af8bcb114632a2002c02f00560044029805707ba00ec38d8675047a4ec45118681174223ac9cd881d0a0200146b884330eb201cc0e985590fa21c845cc405780761c6c9d890e90d0223ac40e816b0f12415c6b840538056004401d802f0e36000c32985810cea08f41ae93b100d62ca45668b2d025a1984320939b11c619fc28088e911d60014429881d2a6205bca029083164a1e248be4011805e4ec433b805d00ae08148cc81b700560f741ae801100a625d445683eb143e04a479b4053a7620f7402990e9034d014e30a805314b9004600883dd276210cc21f90571cb243a43c4879714ba1a04475881d0f9a1e9c6be833f077a2e0202bc05d005600bc9d8805700be040c34088eb103a415c3cb8789086639643ac8675276225440318d69077a35f436487ee80c710fc34088ed115e23a4429875927620cfc6448b8100c619044b887210926051c25e4063960e2e0464286412a6225c4303847902de030c0e6405f80ae01749d88a4b0032058421f405780ba00ac01780572762001c4ba868111d2) (ReplayFast.packedGroup 6 0x5141f841bf9f6a3a040028fbc837b0704333842100124c3c3d3885125ba40ac21b41118f420442097c12f00bd06ee4018060834b01f481c81a4836f4bc402f41ab8e5e066a0d4c0051d2d069e39781a58312401a0d1cea11fb2001480340bf817e18e20d0c6ad090214120c5c18b1cbd00de01b813c833b3de43478f60816702cc052419b9ea63d1c0af8f628333156c14a815a832f146c2ce40c5818a14ea0c9c0bb1e6d00be0b9830f08d600ba0c7c72f01b5008e01180b281f702e407d418b9ec600147a341098212396c731815f1cb902ce1a380b2830f15b44ec4181867e2e020b9c3470d65050606d804d12c904de0c480d31ead04260848f4b02c63d5a084c169000a3d1207dc51f0a0903e605a9139136204da074c66b27350366005848c81af464c6bc815a81974b54918934f20fd030e33a80fa81132f7c14480ca80b713b406d40138032200c02d8aad10722a24009899106722a4a009c05b155a006400980f90112200c32685810cda101421a842f22b21f843fe8a5d153e4ad49fc875d10ae3e1c15280c3118e455c29f9081155e13cc33280d30a95016e00c801301f2016c21a842f0866297454f87391511016e00c801301f209f44c8894f08a22a4c5538a6d06362192009c019100643c4553805b14ba004c98f8967149629b422781bf1526035c5569303155d035e504801880b7006440190f1154e1934336805b10722a24210869726621164525845f14d9016e00c880321e20224326866d155a1a5c00c864d0b0217fc2fe8003011a26e402d817b1e66279477440898032200c326866d0fc604444e587e7153e297420284330ffa2a24044897521e203a455380d91559022600c864d10061f9c2198a890cda10143fe89cb14ba044454f87e310ae022406b8aa7120a2ab207dd1990212467c91a814101f504be00e88031cae282409740cf969a033c5ed4113a20a2fca06dcf6f1eaa057c7a4405580aa36ca060c66b0d36456c266912a8037089c9ad801a812318a40c04073863200be1a3833f180d006e03983e307ca030403983e307ca036c0508007044e086c04f80b301320884048817312ea1e5406481130e0609043ca80c90896006c1d381871c4a3c74500802e830f1c8c7b7401b8896006c26992372aba144c86588010fb2490a0b9c3e307ca02840038091044e088476280c9030a3bba06dc22701b60632052c05f003101ce03980a507d101ce02f807282d712bc23b4005896e0012042c085000905a625a800482c712cc002415f896200120abc725000903b62fd80ec8237156c08d40279ab6009a0a0c5e50f01037e37080de822304440524129895a0292092d1932a7a00d208bc603028e508207cc28912e903b62ba8373231607740b9401b80363c1a03dc36f0c71015e38b807b0cd6422a00ec05f030e007402b869123b61574025c0050e423e0200ec05f26b6012c00e805f030e156c0b184330d221a143f487e70e861d3c000816b0c72167c3be91230afe059411480f90005012e00e805f030e156c9a18163086619ac02b86910bfe17dc3f487e700061d0c3a78001028205ac0ab80f910da06b4076804b0616103c757401d80be058c219801d26b903860b281690265007602f866d0039012e02581290a8100760c5815f01c21e8408b805f030e15742ad934302c610cc0928a9b0b62063c3a1874f0fae000498386390a0a003400e81aa831f058c02f84332699057e02f81870ab6058c21987550dda1fa41868689024903860b1805f030e1574219855b02be045c070866b03264fe41be818f032b00143978e888327001439384a51d1103860b1805f030e156c0c58117024a064c31c869700be061c2ad84330fae0c4418680e106f64ad4282419380be061c2ad8163024a10cca9780010e865164186418fa5d204ce11581328317017c0b18433269a18b408b805f02c61f5c34b416b942a141405e8152822f017c0c38691022e058c21987e90e8600042ad872b267e157400280ff0bfe05aa0c4c7210009061e9dd805e82ef1c5c385807e82e3007400b813c825303b485b8546806b00d4278800481fb0014397803481bb3d943b98f62814b017c0b84051808201bc97f919309a619ac05280dd0856029c05481591086046449d863306223c843eb8050814b1a442ff80a481bb12a4355946c806700140198f5081ab1b9c88840d389260012062c46b061d02ee05d83df07aa2c6a05dca1715d90236a6b8a4a810f021c002408b89de53b40024081aaca377c03fc4eb13fa001203ece89000901ce011801880b711c40024027a0e6001a004c50b25210016002808b001201cc66b8647018a200c03e90f9194a01fc30285f7164a33741ee805b011a03545ec82b718aa0d14013407d801203144018cdb010201f4652408180fe002403980c5095a113c225845101aa2f644ea8cdd0bfe2c940df812880ff00249ad80c480fb0024002808b129a1e5406a90f119b901ce00480c5100620e462a866d1462034a004c28900110046067947e800b06240bb807f0312061c83a807d002200141a2807280ff061c0c4907500fa01fc05d80810156004406e8659204603f472a828300e506260c493bd030d06260c480c4830f061c0628009900a00220c3c803030e193c33685630d3106262988966830f4d0c72b812f90064e244e586e512ce)))) (q (q (ReplayFast.packedGroup 6 0x2d42ba85e3026601140d681b1253a013210ac201040606940a880bf024e085435b820f02c508560f181e7024e06940a880bf0afe005c25381639ebe058c0af81691d1508360db80bf03aa02f40d28151041a1294084420d817e075406d8173040218d40d28151042a0422100c6391b3218e409380bf0e5e38d405f8188839f00147a841a583aa02fc48192c3216601248dd86ad03be03ec0d281eb0b2a18e411d840b082e073c4e041a5a55202fc0ea8201009205440d2877325523dba100c9030d5a03ec35591bb21664b0c85289cf03de081c2ba82550476102c20b81cf861a54aa0b5c1e70405058e75281631fc1051e04a87e882830674035c1e703ca08ac035412584ca073a06dc0db024e029206dc72f024a050406d80a7015600d2092c14101b6158c01f820d0249050606d80bd0e5e029c200803e81b7029ca7580c183be0802053c1270405027e7308f6f000a091204cd0d3090e1b4c24486ab05e6022a029c01f0922078c0f78051048e014c2ba88f3128600e411040538e5e078c029801f0922036a029c01b03c6010c47a80df0e6100e60f789a70bca090200fc1e303de00e400f8095029d00e60a381e300de02640c7401f83c6007c04f803909a606247b74039813e1cbc00d809f03c6050200fc1ef03c6007c05384cd09ca03047ab81e3028e3f3c0f1801b042e3ee44d381ef003e029c77c82591f4e0b1c01c82b31f2e078c3e387c91fe23fcc7f786ed00a500e601c86cf10d622740b585870f8e3fbc7f88ff30fae1fb47f5876d1fd909660f1801b1f720efcab340c183de078c00f80a7099a006c12e8f3503c60304266825884bb078c0f7801f014e13342728f5680a71f5c02942598be21fb47f687c90eda3fbc3eb8fea828f07bc0f1801f028e07fc2ed9258828f051c0f781e3003e096400d8f34828f037c0f781e3003e09640218fe904be3be410b9595028e136447a825c84bf07bc0f1801f04b2037c7f48043003605bc850822f05a609763e48fee84b3010c03784c7014d03f627480fc84830144120905880ab004445888b92056216402a420d812a083212bc0d302ae3fa201fcfd31fca057c7fd4023807e008a0dec1bd004507160e28022837706ec0114255aafa008a0e4c1c90045070e0e180228183030401140cb8196008a074c0e9004506660cc802284a75664011413f827e008a02bc0570045045e08b802280cb01940114251a6ca008a048c091004505f60be802282c30584011412d825a008a08dc11b0045093e4b38022828f051c011411f823e008a080c10100450936998802280d701ac011424ba6e6008a02ec05d00450186030802284931304011424792c2008a122c815004508e62088022846f253c01142339322008a077c0ef004508c65048022845f254c011422da416008a115c693004508a64e58022844b3c94011422196ba008a10fd3490045086e52c8022842b55440114211aaaa008a107d1ed004508369d980228417478c0114209856e008a103d3050045080e9ad80228403454401141ffa2ee008a0fcd157004507de89f802283eb456c01141f38a32008a0f8d085004507be335802283db1a1c01141eb8d0a008a0f4c5f70045079e302802283cb180c01141e38bfe008a0f0c5fd0045077e324802283bb182401141db9006008a0ecc66f0045075e403802283ab156c01141d38aae008a0cec69b004505d634c802282e71a5c011414f8d2a008a093c6910045044e347802282071a3401140e58d16008a050c6890045026e3278022812b193401140518c96008a00fc023003e4dcc0508f61031e24ac68a8f710ee63dba00fc4d300464dcc050809b012a007c0ce8694803f008c45a81511c22427c254837f017a014400f8db7061e044a064c22d003608aa05ec01d28a502d60818022816719b401140af82ea008a052d3bb0045016601181891ef63dbc3488058811f4d44011408380de48da026c04d1cc101f63878067a14a01bc047405f80860752011c0230149013679c820b1e0d00fe05e80b5210900ae064880319d20324326883900563064044402b99c60324219899108c2322a014c173015e074a013c02700ce00ac92a84071a89009e878804d03d219ac2ff868f0052017c00d82dd28764ce4acb803f109e18cc04180270076063a02fc02921e2013434785ff03d208c41f183e50e5e001c762805f0bfe08ac335959700fa18cc072808280bf17fc0f4822b04620f8c1f28029000e3b14a68805e80533b142ff866b26e607a4059822b21b600a2059d0f1009a1a3c2ff866b03d2006c427814f01360b74a1d95970c6615f4041812705e900a60f4872f0bfe19ac9b98231045601f41f183e500be534403a802902a6093c4a7405fa412267a026d0f1009a17fc02f806787ca02ca02fc04d0bfe2014015c05f0055013649681e9009a006c16e404d83d2427c3de85ad045603f40268ec500cd00ae01594308033006455641d5809205720e9c01915110746228812880330a2400c40d181a2318c0668ba6839b3f740e68ea2817f157402f407b817e01ea0e7c3f1037d046669e811909c63dc208cc1891ef5014625486ab232605440378041072e0a640548051108617fc0488118839b058c7f941cb8bc24c8a0e4c8f700c2389a0e2c8032479070e0cd869101b506862aa859d0d56068400a90a4828b) (ReplayFast.packedGroup 6 0x427c021848d00e2039c9cd40998086000430792b11a1a4aba021c06f0085024611f81b908d203aa021c4c7008601b603080a880cf003c0338a8f06862a02033c067001e04140c181d71d71019e6718c5b0db633a2030c2030067029c01981dd00c2049c036809103ba019a036c061024e00cc0ee8045808a399a030c1dd009100ce10e8032807303640cf81ef007101167c081691ebd00ce01981e303ba049c8c981ab03c607740498033024e089c0f3918701aa3c148c980df276225d47b28045005a1fb43a040458b86248a019c03303ba3de2019c045012603bc079805100c203b40f3822703d600cc8888dd724b201b4a208098806703bc3979193006503b607980510181018603080ec81e701e4022c0ef033a079c0ee80e5008a03ec39780f281f705240ce40f3833a07740cd40ed812a03bc059817303ea05d469e81e701da1fe436383c91bae444407940ed83ce384407640f383ba00ca077c1e3003e093424889c281db00cc713911081cb0144070c0b302e90376028820a81b7014412940d983c607bc52784830071035e8218028807300e407640c1816605ca05fc1d3022d02b609780ac80d301a407c40bd816608ba05ac5a102b502c61118a5c8133005c005848d09121abc28d91d88103059c0b4813a80fb110c0fe407189fe140414384a3004901ae00081ed020601f40f081dd289603cc8ec405f8002183a024c1891ec500c6018918300020574024848d0d5e448c961815b00e2270405985328063555c0cd4001813207a4000803103ce079405581090316049c096403183ca062401881e50e5e00fe0938f62806301ac0f281eb0062149c39781891b3900c600081e50ac5000601f80b5001e079402f815900021b1405e800f03550006007805f02b2079c05a80f50282102c31b800101961d0c96995250b4600c40eb814480bf02f405a800f03ce079402f840b0c6e000411a874302ba4b4ca9280f50102168c01893b10289017e05a800f03ca02f40f3872f017e02c402f819a817f00fc007814b0d8a01fa05ec00f03ca07a406b403d801e056c0ac806f007902d60f2800f0282026406d800f01b902660f2872e806300fc01880988163003c1574031890600fc007859503ce0794689938d0a660904155815d006202a201fc00f007d026604c81e503ce120c00785950a660aba04cc1e703ca105420580011f760262053c1dd0e5d0266007872f07e209943b98fbc8127003c052407d83ba02d202ccddf25aa0a4a002cf65000a01643978f5902d23dea02cc1a7024e3a9a002c00d08de1cbc0d18059024e3a9c002812720290166397800d03524002006c00d031201f404990071b420164800409380fa00346d0953d2156002ca7f80e90a3607fa03ec1890e5e3f7a006cda1001a3d3203cc00f0ac500364e781ef00f205f4006800b214a1afc35584870b36058203dc0510a36072a03cc1a121b5019e0f181e7041e129c35580d880b303940f5851b00fa18e42e884a7094a005ca72404589ba1b4a01fc1ed0281005600a813f001e030404c401d87e21d5c1f740158e5e003c01f80151dbe3fec96d801c802b1cbc007803f002a035c0f7800f0e5e00fc387824b017a086200ac00f0e5e0054254803e803b1dc47fe40158216056c007c015008a075405f800f003a134c03380b11c2202f40f48218803b007405f81d5001e34544958058803b02fc00e81b70385007605f872f017e00ca007c0bf0e5e01140a98079001e007402d4079802a01140ea80bf00ce02c471d86b5143a01e200ec00f01c20052007c01d001e1b843738219024e01ea007c01d008a054c00a81d5017e1554245800d001e002c0dc80a700f201f43978092814f28749e886b5014e049c397807b81f601ec08940a7aa4640c410c409383aa04cc00e801503be02fc0b581fb03b205cc06d821880fb077c0f5911c803b01140a9801503aa02fc39d807d01260074245800b037202cc2cd81c48127075439d801503be121471382b9016608fc8e2407d80fa02fc39780a100b5005605f872f014e024c00a807d1ef9029e05f80ee8127005405f81d501b63e0200ac0bf03aa0054243811901b602f400e80670ee2029a00ec1d5003a024a08cc0bf02561dcc08c81a3024e01f40b1412b8ee6044c093821882271dc480c40fb80f64052053cfe302be3fda03dc7730ede405a00ac6ad0d5602cc00a80a703921ffc20280950369005600a812700f5005600a80e500f701f407d4015817e389c089812b03aa005486c81c9002e113c05986af008a054407d8153251a104c204841700f6174c2bf4151a13e486419484170bc1044e05f872f241203be07d812701de00ca07dc0ef017e063a077c0bf01dd01f602280bf00f9019e02280bf00cd038602280bf03d202c4050c12702c501e60f781df2171011605f804503d606940a881ef00f254f405081cc80f3011405081eb00f102e67308f6f000a3d22022c045017e1cbc072811300f306940a880bf1d46403c0028fdc808b02fc0228079024e1cbc0d28151017e02467c081cf1ccd01e60a881a5017e065404880fb0d6a1ab40ea80b9017e1afc252807927b6419405f8151034a027a022c1b7040218d40d28151017e01140938109255e04b2022c215041a08040d28151017e068c02d804524321dbc7b94045834a054402d81d501c2)) (q (ReplayFast.packedGroup 6 0x24c553803703a600ec01c803d80262ac201cc0b303a60624029803300721cbc0648d9d032e02e201dc093155e0cec06981871562024c08895ab153d00de019821e806b074c0524031800e529a017c095183100a601981f6800f024c9e593b1000d009e049811d01620062012c345013a10cc1198180804707047564021840e25d200fc09303b608a41288433020a047475c401d8136243200dc0930271002633381c102f6191403183f3001e552c3e28008802f1cbc0254015816618e2007c97b0321002e0bf8185158100160078005001600540e9808b01fa1b8400d8061016625dc394801f0d6a00da00ac72f02ae0054042800f000a3a7a00ac00b00c2003c002801b0116016c294852b002e007428d801502ae008452680231c4203a2011c01504ae25d2010c00502ae003c0438e9e802f016c00a8016803b016c0458211061d006e06d8005801e002c002801b00fe074c050401b8036074c0078127000a002c022401b81ba001400780210036018400f83f107de007401180d700e5008e04882a700e50076002800f003a4d8c96a401d82ba056c29a814d0b42209a00dc049000b0014000800f00c246d439781d303c2007400f83f107de00940148107005e006c01386dd235a00c43ab84490046074c028815d02b605d40718525027a05c40354031a24600c40ec81988063014431c8a1502b900be030872f003a007c01483ef03a646d400783b102ee0ea43808a05016a2002014c0290e5e074c00e8061003e0fbc002800f25020ec401640298e5e0074030801f07e20fbc1a881d3236a00943d380b30896302c4008e1f0051007600e872e800b1b8c39487070e5e00bc0188005044a007a018c6e30e521c1c39781d3251246d4017800f269e05740918225003601ca017c7430dc646d4397872903f2074c3838ddf004a0bfc112806101fe007a002c6e3001e0184091800503a6136c29d910b1bbe0bfc0f980fe804f074c005800f00fe009400d807324da016494040258c6e41c429b401b80c2007c1f7800f03a6002c1f8801b0a76111c1a8904100fe377c940401b80c2007c1f78447001e074c005807f0dba006a011c1ed1e31007e00f802303a6003c0058027004a00bc15482a7012200d4018402583a6003c00580250e220a9c0488031004a00d694482cd1e3500c603f92c922cd00be22391c91c4606cc19586e30e0e25f2013c09300e5007e0e9800f003e03dc07892892add007e007801e804b47249658e22804701840e98192803f074c740400f83b60184072800f03a602aa00dc0b323bd005e01784f68017007c00b800b03a6009400d800b03a6007c00b802500460532012c4d1045e015c882401f80161c2400f87288047015c117401f899e13140e986dd140a08ba00dc1e12112053200bc0170016130c05e40178016008c00b81d3004e1aac24e84a11a6e00c43a1934f024607c43198501003e00d400d804101460e5c04b947300ba0d4c0b6920f075607f200fc6ab093a1284018934f1a6e1c4c38781d3003e00cc0129447043600cc0f8862f0d5600de0a183ee804b4d3c0f885010c661d0c091822507e20fbc145920f0756486c01240319a6e074c02881f9140a14dc3f88047029e04842808299052e00cc012836d124e05b41d5807d07dd009e00581d3003e008c00b8051050e1ba40fc8a050a6e0c1431b814f006613440f0908b23e2009c8448031016e44541dc40318dd207e40e9830529960de401881d302b5009e00581d30046007c01382868063023c754402783a61ba400f876b104d007e028801e8047074c0288709098a1b8c143801f89fe1a0c9a795dc802f002c0e98031003e008c07a801713da131c08d4023823e032a00bc01f00c200c400581d301ea03143a887172392047c00b401f8062009c00581d30922014401b806f098e52fc00f81f72112020c039832d004604d201bc0310016074c01a8d23239100c600584d103c242248e44027801600760e980dc802f074c065806f098e5694a5f400b8016014402f82528017005c013872f0016427c00e800f00c20054018800d03de174412091c9024a0fbc9fd8036804f01bc020806c803b005c397800b213e48fc00e8027006634a4aab83c7017606fc09382c4804f002c3978017247e02e200ec01d2646486400680af0075007600b923f0e5e002c00e80330171007600b923f0e5e002c00e95570171007600b83f106ee0db41f7801d1b3201dc01d401d87e20db41f7909f1a5204c200bc72f213e124400b8043006634a4aab8071007a013c46e83ef003a009c224813902aa04340ab80871cf239ba01ec5d12aae00cc0f7909f05960fbc1f893fb048200de01e838b00ea00da038c04300bf34a411240438e5e005c24880150086013e00f80aa8087002c3978017006a07bc028809f02e5009e0138447003900ee00a8072802f427c8c98f99001b00cc02f400ba2da010c84f80510016003c03080150132148c0ae400b801614a4373800d009e519c14b89eb2561003684f80430299002e0058827001a08440008218801b005c956851b008611bc006909f00a2343418782c105f600ec1d2832d03de4e6c31c848d0bc655dca31403b822a0cf45424017a13e1aac1c5832d276201ca005d09f0086002c24086ef1a1a053401d807b061e0894014400ba412002c00b921903de) (q (ReplayFast.packedGroup 5 0x4ee401894a9007e059451c85050029003611e8009012a076c061400983b621a4003883900320272003c005001a004c021824303b600d40038049011200243a1800f08422f745ed805700222f02007c00503b6003402480890026010c0078789003d00260ed81c5028e1e2420d800e800f090c006803503b600b4010800700120794761400983b608e404a80c2800f090c0134005801a4ec40ed8095000a00240038f6d018201240e981e119c6005c0de8042802f02540028009000e315c060804903c200aa004c1db00c2005c0014007800a002402a876f000a0024017866900824cbc1f988c510c600ea002d3b1000a007405689b3000e096c01281fd0046076c78640258896093a011c1c1069d00761168007003a08c4001401d801200bc01193b9000e096c01e8047003a013c02c8075005220ec4d98007009a17c43de83ee8047076c76b4009a7620024009c02300190026004825b004a08145ce843503b608dc0094025801200940308ad0804b001c594402383c2080a004d3b100c20034022824300b6008c0e980530012010c0f08eb28013003401181d30006090c022805300b6002475981e500cd008e02d80450486008c0298eb08047003402d80650072010c02d80450486096c025802500462ca202dc045048600dc010400d801a080a028c1271ddd00ae01580090085011612d84332762006e0ed82330036011476b403783b6005e028801703a60382012cb9d006e3162008c011117200ac42c846c800b0094002401f803e001202cc09300d1015602a800480af033c002405381a20012027c09301f1012e04982d080230044002404981660402023c09328c5011640f80048087024c4ba4041921e001201fc0932a3500f60499116807736cc0024039a1f6001201bc0cd000900be08780048043024c0824019868a0012009c09303fa031c7864005a762024c00981db156200840498013156208b404980131562076c5578005003200bc01381050406079403c8ebe8033024c52e8a6d0126004c5588111153e001400c86db2b562a241048aa680030004101402d88a20922014c1e1001b0624397803f1f01001605980930052003453c80050b221edc0dd400daa6a0144129820b03a60032014c029016621c2014c093006e0cec01c8a6d154e10ec01481fd1496071c452885f109641e40468d491ce61ec40b78ab11e0e084c01680bf1a521cbc040403981262a9c0148a4b07ae114401b833b038e076c094871b1e1a2a7c1f5842914ba05e477b403780ca00dc04981e9007900de0c4818c805302cc0498051006e29b422880292b6a09c40e9833b1af21cbc09b8aae806f) (ReplayFast.packedGroup 1 0x40600cc01b800327620004002842f03a2006a002c005000e08140068089001206bc5a4800b1dda014477a4009801208ec04a820520d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34073 : (runProg 6 (evenMask 217) (s34073,get4 s34073 0) p34073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h40 h44 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s34073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3263 u125 125) 127),(R Z7803 u40 40),(R u1 Z3 1)⟩,⟨Z563,Z4487,Z563,Z563⟩,⟨(R u29 Z1478 29),(R Z5321 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2277,(R Z6571 u40 40),Z2277,Z2277⟩⟩,⟨⟨Z158,Z3569,Z158,Z158⟩,⟨Z883,(R Z4792 u84 84),Z883,Z883⟩,⟨Z1755,(R Z5521 u32 32),Z1755,Z1755⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6831 u40 40),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z295,Z3829,Z295,Z295⟩,⟨Z1128,Z4961,Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z5903,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z476,Z4156,Z476,Z476⟩,⟨Z1354,(R Z5104 u32 32),Z1354,Z1354⟩,⟨Z2136,(R (R Z6294 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z605,(R Z4535 u32 32),Z605,Z605⟩,⟨(R u29 Z1508 29),(R (R Z5363 u32 32) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2307 45),(R Z6630 u44 44),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z185,Z3642,Z185,Z185⟩,⟨Z957,Z4829,Z957,Z957⟩,⟨Z1801,Z5589,Z1801,Z1801⟩,⟨(R u49 Z2492 49),(R Z6864 u44 44),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z321,Z3881,Z321,Z321⟩,⟨Z1186,Z4995,Z1186,Z1186⟩,⟨Z1956,Z6018,Z1956,Z1956⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7406 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z501,Z4219,Z501,Z501⟩,⟨Z1385,(R Z5142 u32 32),Z1385,Z1385⟩,⟨Z2175,(R (R Z6330 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u126 Z2991 126),Z7584,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3422,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4735 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5418,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2333 45),(R Z6710 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3684,Z244,Z244⟩,⟨(R u24 Z995 24),Z4904,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1845,(R Z5654 u32 32),Z1845,Z1845⟩,⟨(R u113 Z2517 113),(R Z7016 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z354,Z4051,Z354,Z354⟩,⟨(R u24 Z1213 24),Z5042,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1976,Z6094,Z1976,Z1976⟩,⟨(R Z2731 u125 125),(R (R Z7442 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z519,(R Z4274 u84 84),Z519,Z519⟩,⟨Z1407,(R Z5211 u32 32),Z1407,Z1407⟩,⟨Z2207,Z6414,Z2207,Z2207⟩,⟨(R Z3049 u124 124),(R Z7712 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z747 u16 16),(R Z4760 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5468,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2384 45),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z276,Z3737,Z276,Z276⟩,⟨(R u29 Z1057 29),(R Z4929 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1861,(R (R Z5717 u32 32) u103 103),Z1861,Z1861⟩,⟨(R u113 Z2551 113),(R Z7148 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,(R (R Z5077 u32 32) u84 84),Z1322,Z1322⟩,⟨(R Z2078 u103 103),(R (R Z6174 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u56 Z2791 56),(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z544,Z4369,Z544,Z544⟩,⟨Z1440,(R Z5262 u32 32),Z1440,Z1440⟩,⟨Z2229,Z6534,Z2229,Z2229⟩,⟨(R u126 Z3202 126),(R Z7758 u64 64),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3306 126),(R Z7819 u44 44),(R u1 Z18 1)⟩,⟨Z568,(R Z4516 u32 32),Z568,Z568⟩,⟨(R u93 Z1486 93),(R Z5330 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2286,Z6579,Z2286,Z2286⟩⟩,⟨⟨Z162,Z3575,Z162,Z162⟩,⟨Z907,(R Z4802 u32 32),Z907,Z907⟩,⟨Z1760,(R (R Z5534 u32 32) u103 103),Z1760,Z1760⟩,⟨Z2469,(R Z6841 u44 44),Z2469,Z2469⟩⟩,⟨⟨Z299,Z3850,Z299,Z299⟩,⟨Z1140,Z4970,Z1140,Z1140⟩,⟨Z1930,Z5962,Z1930,Z1930⟩,⟨(R u113 Z2604 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z483,Z4164,Z483,Z483⟩,⟨Z1358,Z5109,Z1358,Z1358⟩,⟨(R Z2157 u44 44),(R (R Z6306 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2946,(R (R Z7486 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z612 u80 80),Z4596,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5367 u32 32) u84 84),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2315 109),(R Z6643 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3651,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z980,Z4843,Z980,Z980⟩,⟨(R Z1814 u103 103),(R (R Z5600 u32 32) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2505 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z331,Z3983,Z331,Z331⟩,⟨(R Z1195 u88 88),(R (R Z5004 u32 32) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,Z6038,Z1962,Z1962⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z505,Z4231,Z505,Z505⟩,⟨Z1391,Z5158,Z1391,Z1391⟩,⟨Z2179,(R (R Z6341 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u60 Z3002 60),Z7599,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z694 u16 16),Z4739,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5432 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z256,Z3708,Z256,Z256⟩,⟨Z999,Z4908,Z999,Z999⟩,⟨Z1849,(R Z5658 u32 32),Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4064,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R u24 Z1222 24) u32 32),Z5060,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨Z1996,(R (R Z6110 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u56 Z2746 56),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z524,(R (R Z4284 u84 84) u103 103),Z524,Z524⟩,⟨Z1411,(R Z5224 u32 32),Z1411,Z1411⟩,⟨(R Z2212 u44 44),Z6426,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3067 60),Z7721,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z768,Z4769,Z768,Z768⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2397 45),Z6793,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z283,Z3759,Z283,Z283⟩,⟨(R u93 Z1082 93),(R Z4939 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,(R (R Z5725 u32 32) u103 103),Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4126 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R Z5081 u84 84),Z1330,Z1330⟩,⟨(R Z2082 u120 120),(R Z6206 u44 44),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z2831 127),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z548,(R Z4380 u32 32),Z548,Z548⟩,⟨(R (R Z1461 u84 84) u124 124),Z5280,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2235,(R Z6543 u44 44),Z2235,Z2235⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7776 u44 44),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R Z7823 u44 44),(R u65 Z22 65)⟩,⟨(R (R Z588 u16 16) u44 44),(R (R Z4521 u32 32) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1491 93),(R Z5342 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u124 124),Z6594,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z166,Z3594,Z166,Z166⟩,⟨Z929,Z4807,Z929,Z929⟩,⟨Z1765,(R Z5551 u103 103),Z1765,Z1765⟩,⟨Z2478,(R Z6855 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z310,Z3859,Z310,Z310⟩,⟨(R Z1145 u88 88),Z4974,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1946 u40 40),Z5990,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2614 113),(R (R Z7376 u40 40) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z491,(R Z4190 u84 84),Z491,Z491⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2161,(R (R Z6315 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u60 Z2961 60),Z7495,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z616 u80 80),(R Z4624 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5377 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2321 109),Z6659,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z985 u84 84),(R Z4852 u32 32),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,Z5612,Z1821,Z1821⟩,⟨(R u113 Z2509 113),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z343,Z4000,Z343,Z343⟩,⟨(R Z1199 u88 88),Z5016,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,Z6050,Z1967,Z1967⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z509,(R Z4258 u84 84),Z509,Z509⟩,⟨Z1395,Z5178,Z1395,Z1395⟩,⟨Z2184,Z6350,Z2184,Z2184⟩,⟨(R u60 Z3009 60),(R Z7622 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z87,Z3451,Z87,Z87⟩,⟨(R Z718 u80 80),Z4751,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5443 u32 32),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2360 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z1003,(R Z4913 u103 103),Z1003,Z1003⟩,⟨Z1853,Z5675,Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z392,(R Z4079 u32 32),Z392,Z392⟩,⟨(R u93 Z1281 93),(R Z5065 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2001 u40 40),Z6130,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2770,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z530,Z4320,Z530,Z530⟩,⟨(R u60 Z1417 60),Z5242,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2217,Z6442,Z2217,Z2217⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7740 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z774 u80 80),Z4778,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6804,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨Z1095,(R Z4943 u84 84),Z1095,Z1095⟩,⟨Z1870,(R Z5733 u32 32),Z1870,Z1870⟩,⟨Z2574,(R (R Z7196 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z465,Z4139,Z465,Z465⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨(R u45 Z2095 45),Z6238,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z555,(R Z4425 u32 32),Z555,Z555⟩,⟨(R (R Z1465 u84 84) u124 124),Z5298,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2239,Z6558,Z2239,Z2239⟩,⟨(R u127 Z3244 127),(R Z7780 u44 44),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R Z7845 u64 64),(R u65 Z26 65)⟩,⟨Z594,(R Z4528 u32 32),Z594,Z594⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5354 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2299 45),(R (R Z6603 u40 40) u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z176,Z3633,Z176,Z176⟩,⟨(R Z933 u84 84),(R Z4818 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1788,(R Z5561 u103 103),Z1788,Z1788⟩,⟨(R Z2485 u80 80),(R Z6859 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z317,Z3864,Z317,Z317⟩,⟨(R u24 Z1154 24),Z4986,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1950 u40 40),(R Z6002 u44 44),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2626,(R (R Z7400 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z497,Z4208,Z497,Z497⟩,⟨Z1380,(R Z5138 u32 32),Z1380,Z1380⟩,⟨Z2166,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2166,Z2166⟩,⟨(R u126 Z2979 126),(R Z7546 u44 44),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4655,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5385 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6694,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z227 65),Z3679,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z991,Z4870,Z991,Z991⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5626 u103 103),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2513 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4008 u32 32),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5030 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1972,(R Z6074 u44 44),Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z513,(R (R Z4270 u32 32) u84 84),Z513,Z513⟩,⟨Z1402,(R Z5198 u84 84),Z1402,Z1402⟩,⟨Z2188,Z6378,Z2188,Z2188⟩,⟨(R u127 Z3042 127),(R Z7698 u44 44),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z722,Z4755,Z722,Z722⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5456 u32 32) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2364 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z268,Z3722,Z268,Z268⟩,⟨(R u24 Z1007 24),Z4922,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1857,(R (R Z5709 u32 32) u103 103),Z1857,Z1857⟩,⟨(R u49 Z2531 49),Z7082,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4091 u103 103),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R Z5073 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,Z6146,Z2069,Z2069⟩,⟨(R u126 Z2780 126),(R (R Z7456 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z539,(R Z4328 u32 32),Z539,Z539⟩,⟨Z1427,(R Z5258 u32 32),Z1427,Z1427⟩,⟨Z2222,Z6510,Z2222,Z2222⟩,⟨(R u126 Z3196 126),(R Z7749 u44 44),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4788 u32 32) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,(R Z5513 u103 103),Z1749,Z1749⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6812,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z291,Z3773,Z291,Z291⟩,⟨(R u24 Z1108 24),Z4954,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1880 45),(R Z5818 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2579 49),(R Z7258 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z471,(R Z4147 u32 32),Z471,Z471⟩,⟨Z1347,Z5095,Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6270,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2916,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z559,Z4451,Z559,Z559⟩,⟨(R u29 Z1472 29),(R (R Z5316 u32 32) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2270,(R Z6565 u64 64),Z2270,Z2270⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7796 u64 64),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u126 Z3293 126) 127),(R Z7804 u40 40),(R u1 Z4 1)⟩,⟨Z564,Z4492,Z564,Z564⟩,⟨(R u29 Z1483 29),(R Z5322 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2279,(R Z6574 u44 44),Z2279,Z2279⟩⟩,⟨⟨Z159,Z3570,Z159,Z159⟩,⟨Z894,(R Z4793 u84 84),Z894,Z894⟩,⟨Z1756,Z5527,Z1756,Z1756⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z6833,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨Z1131,Z4966,Z1131,Z1131⟩,⟨(R u109 Z1917 109),Z5939,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2591 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z477,(R Z4159 u103 103),Z477,Z477⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨Z2144,(R (R Z6295 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u113 Z2934 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z606,(R Z4536 u32 32),Z606,Z606⟩,⟨(R u93 Z1527 93),(R (R Z5364 u32 32) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2312 45),(R Z6635 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3644,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z959,Z4832,Z959,Z959⟩,⟨Z1811,Z5593,Z1811,Z1811⟩,⟨(R u49 Z2497 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z323,Z3976,Z323,Z323⟩,⟨Z1187,Z4997,Z1187,Z1187⟩,⟨Z1957,(R Z6026 u64 64),Z1957,Z1957⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7409 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z502,(R Z4223 u103 103),Z502,Z502⟩,⟨Z1388,(R Z5143 u32 32),Z1388,Z1388⟩,⟨Z2176,(R (R Z6331 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2992,Z7586,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z671,Z4736,Z671,Z671⟩,⟨(R u93 Z1582 93),(R Z5420 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2334 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3686,Z247,Z247⟩,⟨(R u24 Z996 24),(R Z4905 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1846,(R (R Z5655 u32 32) u103 103),Z1846,Z1846⟩,⟨(R u113 Z2518 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4052,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5057 u84 84),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1989,(R Z6098 u64 64),Z1989,Z1989⟩,⟨Z2734,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z520,(R Z4276 u84 84),Z520,Z520⟩,⟨Z1408,Z5216,Z1408,Z1408⟩,⟨Z2209,(R Z6418 u40 40),Z2209,Z2209⟩,⟨(R u60 Z3054 60),(R Z7715 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z748 u16 16),Z4761,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z277,Z3738,Z277,Z277⟩,⟨(R u93 Z1070 93),Z4932,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1862,(R Z5718 u32 32),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R Z7149 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4103,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R Z5078 u84 84),Z1327,Z1327⟩,⟨(R (R Z2079 u103 103) u120 120),Z6194,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 Z2793 56),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z545,(R Z4377 u32 32),Z545,Z545⟩,⟨Z1442,(R Z5263 u32 32),Z1442,Z1442⟩,⟨Z2230,Z6535,Z2230,Z2230⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7765 u64 64),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R Z7820 u44 44),(R u65 Z19 65)⟩,⟨Z573,(R Z4517 u32 32),Z573,Z573⟩,⟨(R u93 Z1487 93),(R Z5333 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2289 u124 124),Z6586,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z163,Z3578,Z163,Z163⟩,⟨Z926,Z4803,Z926,Z926⟩,⟨Z1761,(R Z5535 u32 32),Z1761,Z1761⟩,⟨Z2472,(R Z6847 u64 64),Z2472,Z2472⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R Z1142 u88 88),(R Z4971 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,(R (R Z5970 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u113 Z2605 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,⟨Z1359,Z5110,Z1359,Z1359⟩,⟨(R Z2158 u44 44),(R (R Z6310 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z2949 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z613 u80 80),Z4599,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5368 u32 32) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2317 109),(R Z6646 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3652,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z982,(R Z4849 u32 32),Z982,Z982⟩,⟨Z1815,(R Z5601 u32 32),Z1815,Z1815⟩,⟨(R u113 Z2506 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z332,(R Z3986 u84 84),Z332,Z332⟩,⟨(R Z1196 u88 88),(R Z5005 u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1963,(R (R Z6042 u16 16) u80 80),Z1963,Z1963⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7417 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z506,Z4232,Z506,Z506⟩,⟨Z1392,Z5159,Z1392,Z1392⟩,⟨Z2180,(R (R Z6342 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u60 Z3003 60),(R Z7606 u40 40),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z695 u16 16),(R Z4740 u32 32),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5436,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2357 109),Z6734,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z258,Z3710,Z258,Z258⟩,⟨(R u24 Z1000 24),Z4909,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1850,Z5667,Z1850,Z1850⟩,⟨Z2522,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z380,Z4071,Z380,Z380⟩,⟨Z1254,Z5061,Z1254,Z1254⟩,⟨(R Z1998 u40 40),Z6114,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 Z2750 56),(R (R Z7447 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z525,(R Z4286 u84 84),Z525,Z525⟩,⟨Z1412,(R Z5236 u32 32),Z1412,Z1412⟩,⟨(R Z2213 u44 44),Z6434,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7722 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z771 u80 80),Z4771,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),Z6795,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z284,Z3760,Z284,Z284⟩,⟨(R u93 Z1083 93),(R Z4940 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,(R (R Z5726 u32 32) u103 103),Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4127 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1333,(R Z5082 u84 84),Z1333,Z1333⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7466 u16 16) u40 40) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z550,(R Z4392 u103 103),Z550,Z550⟩,⟨(R Z1462 u124 124),(R Z5286 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2236,Z6546,Z2236,Z2236⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7777 u44 44),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R Z7830 u44 44),(R u65 Z23 65)⟩,⟨(R (R Z590 u16 16) u44 44),(R (R Z4523 u32 32) u103 103),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1493 93),(R Z5345 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2294 u124 124),(R Z6598 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z167,Z3613,Z167,Z167⟩,⟨(R Z930 u84 84),(R Z4815 u32 32),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1770,Z5552,Z1770,Z1770⟩,⟨Z2482,(R (R Z6856 u40 40) u44 44),Z2482,Z2482⟩⟩,⟨⟨Z314,Z3860,Z314,Z314⟩,⟨Z1146,Z4979,Z1146,Z1146⟩,⟨(R Z1947 u40 40),Z5994,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2615 113),(R Z7381 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z492,(R Z4191 u84 84),Z492,Z492⟩,⟨Z1370,(R Z5127 u32 32),Z1370,Z1370⟩,⟨(R Z2162 u44 44),(R (R (R Z6317 u16 16) u40 40) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z2962 60),Z7499,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z617 u80 80),(R Z4627 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5382 u84 84) u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2322 109),Z6666,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z218,Z3672,Z218,Z218⟩,⟨(R Z986 u84 84),(R Z4853 u32 32),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,(R Z5617 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2510 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z347,(R Z4005 u32 32),Z347,Z347⟩,⟨Z1200,(R Z5021 u103 103),Z1200,Z1200⟩,⟨Z1968,Z6062,Z1968,Z1968⟩,⟨Z2705,(R (R Z7434 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z510,(R Z4260 u84 84),Z510,Z510⟩,⟨Z1396,(R Z5193 u84 84),Z1396,Z1396⟩,⟨Z2185,Z6362,Z2185,Z2185⟩,⟨(R Z3025 u63 63),Z7688,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z88,Z88⟩,⟨(R Z719 u80 80),(R Z4752 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5449,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6764 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z264,Z3718,Z264,Z264⟩,⟨Z1004,Z4914,Z1004,Z1004⟩,⟨Z1854,(R Z5682 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2528 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4080 u32 32),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z5066,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2002 u40 40),Z6134,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u126 Z2777 126),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z531,(R Z4325 u32 32),Z531,Z531⟩,⟨Z1421,(R Z5247 u32 32),Z1421,Z1421⟩,⟨Z2218,(R Z6446 u64 64),Z2218,Z2218⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7741 u40 40) u44 44),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z776,(R Z4784 u84 84),Z776,Z776⟩,⟨Z1734,Z5509,Z1734,Z1734⟩,⟨(R u109 Z2421 109),Z6807,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z288,Z3764,Z288,Z288⟩,⟨(R u24 Z1096 24),(R (R Z4944 u84 84) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1871,(R Z5738 u32 32),Z1871,Z1871⟩,⟨Z2575,(R (R Z7200 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z466,Z4140,Z466,Z466⟩,⟨Z1342,(R Z5091 u32 32),Z1342,Z1342⟩,⟨(R u45 Z2096 45),Z6254,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z556,(R Z4427 u32 32),Z556,Z556⟩,⟨(R u29 Z1468 29),(R Z5313 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z6559,Z2240,Z2240⟩,⟨(R u127 Z3245 127),(R (R Z7781 u44 44) u64 64),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z599,(R Z4529 u32 32),Z599,Z599⟩,⟨Z1500,(R (R Z5355 u84 84) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2302 45),(R Z6606 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z178,Z3635,Z178,Z178⟩,⟨Z934,Z4820,Z934,Z934⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨(R Z2486 u80 80),(R Z6861 u40 40),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z318,Z3866,Z318,Z318⟩,⟨(R u24 Z1155 24),(R Z4991 u32 32),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1951,(R Z6003 u44 44),Z1951,Z1951⟩,⟨Z2628,(R (R (R Z7403 u16 16) u40 40) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z498,(R Z4209 u32 32),Z498,Z498⟩,⟨Z1382,(R Z5139 u32 32),Z1382,Z1382⟩,⟨Z2170,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2170,Z2170⟩,⟨Z2982,(R (R Z7551 u44 44) u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4675,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,(R Z6698 u64 64),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z992,(R Z4877 u103 103),Z992,Z992⟩,⟨(R (R Z1840 u40 40) u44 44),Z5633,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2514 113),(R Z6951 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4024,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1207 24),(R Z5031 u103 103),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1973,Z6078,Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z515,(R (R Z4271 u32 32) u84 84),Z515,Z515⟩,⟨Z1403,(R Z5199 u84 84),Z1403,Z1403⟩,⟨Z2189,Z6379,Z2189,Z2189⟩,⟨(R u127 Z3043 127),Z7699,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z724,Z4756,Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5457 u32 32),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6783 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z269,Z3724,Z269,Z269⟩,⟨(R u24 Z1008 24),Z4923,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1858,(R Z5710 u32 32),Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z7089,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4092 u103 103),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1304,(R Z5074 u84 84),Z1304,Z1304⟩,⟨Z2071,Z6154,Z2071,Z2071⟩,⟨(R Z2783 u120 120),(R (R Z7458 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z541,Z4343,Z541,Z541⟩,⟨(R u60 Z1428 60),(R Z5259 u32 32),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2223,Z6518,Z2223,Z2223⟩,⟨(R u126 Z3197 126),(R Z7750 u44 44),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4789 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,Z5514,Z1751,Z1751⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6817 u64 64),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z292,Z3774,Z292,Z292⟩,⟨(R u24 Z1111 24),(R Z4955 u32 32),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1885 45),(R Z5823 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2587 49),(R (R Z7271 u40 40) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z472,(R Z4148 u32 32),Z472,Z472⟩,⟨Z1348,Z5096,Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6278,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,(R Z4469 u32 32),Z560,Z560⟩,⟨(R u29 Z1473 29),(R Z5317 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2272,(R Z6566 u64 64),Z2272,Z2272⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7797 u40 40) u44 44),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u127 (R u126 Z3294 126) 127),(R Z7808 u40 40),(R u1 Z11 1)⟩,⟨Z565,Z4495,Z565,Z565⟩,⟨(R u93 Z1484 93),(R Z5327 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2281,(R Z6575 u44 44),Z2281,Z2281⟩⟩,⟨⟨Z160,Z3572,Z160,Z160⟩,⟨Z900,Z4799,Z900,Z900⟩,⟨Z1758,(R Z5532 u32 32),Z1758,Z1758⟩,⟨Z2466,(R Z6838 u64 64),Z2466,Z2466⟩⟩,⟨⟨Z297,Z3840,Z297,Z297⟩,⟨Z1138,Z4967,Z1138,Z1138⟩,⟨(R Z1920 u103 103),Z5947,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2602 113),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,(R Z4160 u103 103),Z478,Z478⟩,⟨Z1356,(R Z5107 u103 103),Z1356,Z1356⟩,⟨Z2145,(R (R Z6298 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u113 Z2939 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z607,Z4564,Z607,Z607⟩,⟨(R u93 Z1528 93),(R (R (R Z5365 u32 32) u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2313 109),(R Z6638 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z189,Z3645,Z189,Z189⟩,⟨Z960,Z4833,Z960,Z960⟩,⟨(R Z1812 u103 103),(R Z5598 u32 32),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2498 49),(R Z6873 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z328,Z3978,Z328,Z328⟩,⟨Z1190,(R Z5002 u32 32),Z1190,Z1190⟩,⟨Z1960,Z6030,Z1960,Z1960⟩,⟨(R u60 Z2648 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z503,(R Z4224 u103 103),Z503,Z503⟩,⟨Z1389,Z5152,Z1389,Z1389⟩,⟨Z2177,(R (R Z6334 u16 16) u80 80),Z2177,Z2177⟩,⟨(R Z2996 u124 124),(R Z7587 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3428,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z692 u16 16),Z4737,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5424,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2336 45),Z6718,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z249,Z3688,Z249,Z249⟩,⟨Z997,Z4906,Z997,Z997⟩,⟨Z1847,(R Z5656 u32 32),Z1847,Z1847⟩,⟨(R u113 Z2519 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4055,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5058,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1990,Z6102,Z1990,Z1990⟩,⟨(R u56 Z2737 56),(R (R Z7444 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z521,(R Z4278 u84 84),Z521,Z521⟩,⟨Z1409,Z5217,Z1409,Z1409⟩,⟨(R Z2210 u44 44),(R Z6422 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3056 60),(R Z7716 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z750,Z4762,Z750,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5474,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2393 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z281,Z3756,Z281,Z281⟩,⟨(R u93 Z1076 93),(R Z4937 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R Z5719 u32 32),Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4123,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,(R Z5079 u84 84),Z1328,Z1328⟩,⟨(R (R Z2080 u103 103) u120 120),Z6198,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2797 56),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z546,(R Z4378 u32 32),Z546,Z546⟩,⟨Z1445,(R Z5277 u103 103),Z1445,Z1445⟩,⟨Z2231,(R Z6538 u40 40),Z2231,Z2231⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7769 u40 40) u44 44),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R Z7821 u44 44),(R u65 Z20 65)⟩,⟨Z579,(R Z4519 u32 32),Z579,Z579⟩,⟨(R u93 Z1489 93),(R Z5335 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2291 u124 124),Z6590,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z164,Z3579,Z164,Z164⟩,⟨Z927,(R Z4805 u103 103),Z927,Z927⟩,⟨Z1762,(R Z5536 u32 32),Z1762,Z1762⟩,⟨Z2473,(R Z6848 u40 40),Z2473,Z2473⟩⟩,⟨⟨Z308,Z3855,Z308,Z308⟩,⟨(R Z1143 u88 88),Z4972,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨(R u113 Z2612 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z488,Z4168,Z488,Z488⟩,⟨Z1360,(R Z5116 u32 32),Z1360,Z1360⟩,⟨(R Z2159 u44 44),(R (R Z6311 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2950 60),Z7490,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z614 u80 80),Z4603,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5375 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2318 109),(R (R Z6651 u44 44) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3654,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z983 u84 84),(R Z4850 u32 32),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5602 u32 32),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2507 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z334,Z3991,Z334,Z334⟩,⟨(R Z1197 u88 88),(R Z5006 u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1965,(R (R Z6043 u16 16) u80 80),Z1965,Z1965⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7419 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z507,Z4235,Z507,Z507⟩,⟨Z1393,(R Z5166 u103 103),Z1393,Z1393⟩,⟨Z2182,(R (R Z6343 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u60 Z3007 60),(R (R Z7611 u40 40) u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z696,(R Z4743 u103 103),Z696,Z696⟩,⟨(R u93 Z1593 93),Z5437,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6735,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z261,Z3712,Z261,Z261⟩,⟨(R u24 Z1001 24),(R Z4910 u32 32),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1851,Z5673,Z1851,Z1851⟩,⟨(R u49 Z2524 49),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z383,Z4075,Z383,Z383⟩,⟨(R u29 Z1255 29),(R Z5062 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1999 u40 40),Z6118,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u126 Z2768 126),(R (R Z7448 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z528,(R Z4294 u84 84),Z528,Z528⟩,⟨Z1413,Z5238,Z1413,Z1413⟩,⟨(R Z2214 u44 44),Z6438,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7733 u40 40),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z772 u80 80),(R Z4773 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6799 u44 44),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z285,Z3761,Z285,Z285⟩,⟨(R u93 Z1088 93),(R (R Z4941 u32 32) u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1868,(R (R Z5727 u32 32) u103 103),Z1868,Z1868⟩,⟨(R u113 Z2557 113),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,(R Z4128 u84 84),Z455,Z455⟩,⟨Z1335,(R Z5083 u84 84),Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z6218,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2841 56),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z551,Z4403,Z551,Z551⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5287 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2237,Z6547,Z2237,Z2237⟩,⟨(R u127 Z3242 127),(R Z7778 u44 44),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,(R Z7836 u64 64),(R u65 Z24 65)⟩,⟨(R (R Z591 u16 16) u44 44),(R (R Z4524 u32 32) u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1494 93),(R Z5347 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),(R Z6599 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z172,Z3620,Z172,Z172⟩,⟨(R Z931 u84 84),Z4816,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1773,Z5554,Z1773,Z1773⟩,⟨(R Z2483 u80 80),(R Z6857 u40 40),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z315,Z3861,Z315,Z315⟩,⟨(R Z1147 u88 88),(R Z4980 u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5998 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2616 113),(R (R Z7382 u44 44) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z495,(R Z4192 u84 84),Z495,Z495⟩,⟨Z1374,Z5129,Z1374,Z1374⟩,⟨Z2164,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2164,Z2164⟩,⟨(R Z2971 u62 62),Z7516,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z618,(R Z4631 u103 103),Z618,Z618⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5383 u84 84),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2324 109),(R Z6670 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3674,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z988,(R Z4854 u32 32),Z988,Z988⟩,⟨Z1828,Z5618,Z1828,Z1828⟩,⟨(R u113 Z2511 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4006 u32 32),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u24 Z1202 24),Z5023,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1969,Z6066,Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z511,(R Z4265 u84 84),Z511,Z511⟩,⟨Z1400,(R Z5195 u84 84),Z1400,Z1400⟩,⟨Z2186,Z6366,Z2186,Z2186⟩,⟨(R u127 Z3037 127),(R Z7689 u40 40),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z720 u80 80),Z4753,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5454 u32 32),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2362 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z265,Z3719,Z265,Z265⟩,⟨Z1005,Z4915,Z1005,Z1005⟩,⟨Z1855,Z5693,Z1855,Z1855⟩,⟨(R u49 Z2529 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4084,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1287 93),Z5067,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2003,(R Z6138 u40 40),Z2003,Z2003⟩,⟨(R u126 Z2778 126),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z534,(R Z4326 u32 32),Z534,Z534⟩,⟨(R u60 Z1422 60),Z5249,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2219,Z6494,Z2219,Z2219⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7742 u40 40),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4785 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z5510 u32 32),Z1735,Z1735⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6810 u40 40),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z289,Z3765,Z289,Z289⟩,⟨(R u24 Z1106 24),(R Z4947 u84 84),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 Z1873 45),(R Z5790 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2577 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z469,Z4143,Z469,Z469⟩,⟨Z1343,Z5093,Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z6258,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R (R Z7471 u16 16) u44 44) u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z557,(R Z4428 u32 32),Z557,Z557⟩,⟨(R u29 Z1469 29),(R Z5314 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z6562,Z2241,Z2241⟩,⟨(R u127 Z3246 127),(R Z7786 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3333,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z600,(R Z4531 u32 32),Z600,Z600⟩,⟨(R u29 Z1505 29),(R Z5356 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),(R Z6614 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z180,Z3639,Z180,Z180⟩,⟨Z936,Z4826,Z936,Z936⟩,⟨Z1799,Z5572,Z1799,Z1799⟩,⟨(R Z2487 u80 80),(R (R Z6862 u40 40) u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z319,Z3868,Z319,Z319⟩,⟨(R u24 Z1158 24),Z4993,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1953,Z6006,Z1953,Z1953⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z499,(R Z4211 u32 32),Z499,Z499⟩,⟨Z1383,(R (R Z5140 u32 32) u103 103),Z1383,Z1383⟩,⟨Z2171,(R (R Z6326 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u126 Z2989 126),(R Z7580 u40 40),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3399,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4733,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2330 45),Z6702,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z993,Z4883,Z993,Z993⟩,⟨(R (R Z1843 u40 40) u44 44),Z5638,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2515 113),Z6965,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4027,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5036,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1974,Z6086,Z1974,Z1974⟩,⟨(R u113 Z2720 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z516,(R (R Z4272 u32 32) u84 84),Z516,Z516⟩,⟨Z1404,(R Z5203 u84 84),Z1404,Z1404⟩,⟨Z2203,Z6386,Z2203,Z2203⟩,⟨(R u127 Z3044 127),(R Z7706 u40 40),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z741,(R Z4757 u32 32),Z741,Z741⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5458 u32 32),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2382,(R (R Z6784 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z270,Z3733,Z270,Z270⟩,⟨Z1009,(R Z4926 u32 32),Z1009,Z1009⟩,⟨Z1859,(R Z5711 u32 32),Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z7101,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4095,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1307,(R Z5075 u84 84),Z1307,Z1307⟩,⟨Z2074,Z6162,Z2074,Z2074⟩,⟨Z2787,(R (R Z7459 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z542,Z4344,Z542,Z542⟩,⟨(R u60 Z1429 60),(R (R Z5260 u32 32) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2224,Z6526,Z2224,Z2224⟩,⟨(R u126 Z3198 126),(R (R Z7753 u44 44) u64 64),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨Z139,Z3564,Z139,Z139⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4790 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z5515,Z1753,Z1753⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6829,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z293,Z3801,Z293,Z293⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨(R u45 Z1886 45),Z5879,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2588 49),(R Z7272 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z473,Z4152,Z473,Z473⟩,⟨Z1349,Z5097,Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R Z6290 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z561,(R Z4471 u32 32),Z561,Z561⟩,⟨(R u29 Z1475 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2273,(R Z6567 u64 64),Z2273,Z2273⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7799 u40 40) u44 44),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3300 127),(R Z7818 u44 44),(R u1 Z16 1)⟩,⟨Z567,(R Z4515 u32 32),Z567,Z567⟩,⟨(R u93 Z1485 93),(R (R Z5329 u32 32) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2283,Z6578,Z2283,Z2283⟩⟩,⟨⟨Z161,Z3574,Z161,Z161⟩,⟨Z906,Z4801,Z906,Z906⟩,⟨Z1759,(R Z5533 u32 32),Z1759,Z1759⟩,⟨Z2467,(R Z6840 u40 40),Z2467,Z2467⟩⟩,⟨⟨Z298,Z3847,Z298,Z298⟩,⟨Z1139,(R Z4968 u32 32),Z1139,Z1139⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u113 Z2603 113),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z479,Z4163,Z479,Z479⟩,⟨Z1357,Z5108,Z1357,Z1357⟩,⟨Z2156,(R (R Z6299 u16 16) u80 80),Z2156,Z2156⟩,⟨(R Z2942 u125 125),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3353,Z35,Z35⟩,⟨Z611,Z4595,Z611,Z611⟩,⟨(R u93 Z1529 93),(R (R Z5366 u32 32) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2314 109),(R Z6642 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3649,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z979,(R Z4838 u32 32),Z979,Z979⟩,⟨(R Z1813 u103 103),(R Z5599 u32 32),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2502 49),(R Z6877 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z329,Z3980,Z329,Z329⟩,⟨Z1193,(R Z5003 u32 32),Z1193,Z1193⟩,⟨Z1961,Z6034,Z1961,Z1961⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7412 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z504,Z4227,Z504,Z504⟩,⟨Z1390,(R Z5157 u103 103),Z1390,Z1390⟩,⟨Z2178,(R (R Z6339 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2999,(R Z7598 u44 44),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z693 u16 16),Z4738,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1590 93),Z5426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z6725,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z255,Z3707,Z255,Z255⟩,⟨Z998,Z4907,Z998,Z998⟩,⟨Z1848,(R Z5657 u32 32),Z1848,Z1848⟩,⟨(R u113 Z2520 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4056,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5059,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1995,Z6106,Z1995,Z1995⟩,⟨(R u56 Z2738 56),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z522,(R Z4280 u84 84),Z522,Z522⟩,⟨Z1410,Z5222,Z1410,Z1410⟩,⟨(R Z2211 u44 44),(R Z6423 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3061 60),Z7719,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z767,(R Z4768 u84 84),Z767,Z767⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5475,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z282,Z3758,Z282,Z282⟩,⟨(R u93 Z1077 93),(R Z4938 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R Z5720 u32 32),Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4124,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,(R (R Z5080 u84 84) u103 103),Z1329,Z1329⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6202 u40 40),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u127 Z2828 127),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z547,(R Z4379 u32 32),Z547,Z547⟩,⟨Z1451,Z5279,Z1451,Z1451⟩,⟨Z2232,(R Z6542 u44 44),Z2232,Z2232⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7770 u40 40),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R (R Z7822 u44 44) u64 64),(R u65 Z21 65)⟩,⟨(R (R Z587 u16 16) u44 44),(R Z4520 u32 32),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1490 93),(R (R Z5341 u32 32) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2292 u124 124),Z6591,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z165,Z3591,Z165,Z165⟩,⟨Z928,Z4806,Z928,Z928⟩,⟨Z1763,(R Z5537 u32 32),Z1763,Z1763⟩,⟨Z2475,(R Z6849 u44 44),Z2475,Z2475⟩⟩,⟨⟨Z309,Z3856,Z309,Z309⟩,⟨(R Z1144 u88 88),Z4973,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1945 u40 40),Z5978,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2613 113),(R Z7346 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z489,Z4171,Z489,Z489⟩,⟨Z1368,Z5118,Z1368,Z1368⟩,⟨(R Z2160 u44 44),(R (R Z6314 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2960 60),(R Z7494 u44 44),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3366,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z615,(R Z4623 u103 103),Z615,Z615⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5376 u84 84),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z194,Z3656,Z194,Z194⟩,⟨(R Z984 u84 84),(R (R Z4851 u32 32) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1818,(R Z5603 u32 32),Z1818,Z1818⟩,⟨(R u113 Z2508 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z340,Z3992,Z340,Z340⟩,⟨(R Z1198 u88 88),(R Z5007 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1966,Z6046,Z1966,Z1966⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7421 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z508,(R Z4254 u84 84),Z508,Z508⟩,⟨Z1394,Z5173,Z1394,Z1394⟩,⟨Z2183,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2183,Z2183⟩,⟨(R u60 Z3008 60),(R Z7612 u44 44),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z714,Z4745,Z714,Z714⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5438,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2359 109),Z6742,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z262,Z3715,Z262,Z262⟩,⟨(R u24 Z1002 24),Z4912,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1852,Z5674,Z1852,Z1852⟩,⟨(R u49 Z2525 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z386,Z4076,Z386,Z386⟩,⟨(R u29 Z1267 29),Z5064,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2000 u40 40),Z6126,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u126 Z2769 126),(R (R Z7451 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z529,(R Z4296 u84 84),Z529,Z529⟩,⟨Z1416,Z5241,Z1416,Z1416⟩,⟨Z2215,Z6439,Z2215,Z2215⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7734 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z773 u80 80),Z4775,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R u109 Z2412 109),Z6800,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z286,Z3762,Z286,Z286⟩,⟨Z1091,(R Z4942 u84 84),Z1091,Z1091⟩,⟨Z1869,(R Z5732 u32 32),Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,⟨Z1337,Z5088,Z1337,Z1337⟩,⟨(R u45 Z2089 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z554,Z4404,Z554,Z554⟩,⟨(R (R Z1464 u84 84) u124 124),Z5293,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2238,Z6554,Z2238,Z2238⟩,⟨(R u127 Z3243 127),(R Z7779 u44 44),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R Z7839 u64 64),(R u65 Z25 65)⟩,⟨Z593,(R Z4527 u32 32),Z593,Z593⟩,⟨(R u93 Z1496 93),(R (R Z5352 u32 32) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),(R (R Z6602 u40 40) u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z174,Z3632,Z174,Z174⟩,⟨(R Z932 u84 84),Z4817,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1783,(R Z5560 u103 103),Z1783,Z1783⟩,⟨(R Z2484 u80 80),(R Z6858 u40 40),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z316,Z3863,Z316,Z316⟩,⟨Z1148,Z4985,Z1148,Z1148⟩,⟨Z1949,(R Z5999 u40 40),Z1949,Z1949⟩,⟨(R u113 Z2617 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z496,Z4203,Z496,Z496⟩,⟨Z1377,Z5133,Z1377,Z1377⟩,⟨Z2165,(R (R (R Z6319 u16 16) u40 40) u80 80),Z2165,Z2165⟩,⟨(R u126 Z2978 126),(R Z7532 u44 44),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4651,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R Z5384 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z6690,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z990 24),Z4863,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1834,Z5619,Z1834,Z1834⟩,⟨(R u113 Z2512 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4007 u32 32),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1204 24),Z5024,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1971,(R Z6070 u40 40),Z1971,Z1971⟩,⟨(R u113 Z2713 113),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,(R (R Z4269 u32 32) u84 84),Z512,Z512⟩,⟨Z1401,(R (R Z5197 u32 32) u84 84),Z1401,Z1401⟩,⟨Z2187,(R Z6374 u44 44),Z2187,Z2187⟩,⟨(R u127 Z3038 127),Z7691,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z721 u80 80),Z4754,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5455 u32 32),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6780 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z267,Z3721,Z267,Z267⟩,⟨(R u24 Z1006 24),Z4916,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1856,(R Z5708 u32 32),Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4087,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1292 93),Z5068,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,(R Z6142 u44 44),Z2067,Z2067⟩,⟨Z2779,(R (R Z7455 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z536,(R Z4327 u32 32),Z536,Z536⟩,⟨(R u60 Z1423 60),Z5253,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2220,Z6498,Z2220,Z2220⟩,⟨(R u126 Z3195 126),(R Z7748 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4786 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5512,Z1736,Z1736⟩,⟨Z2435,(R Z6811 u44 44),Z2435,Z2435⟩⟩,⟨⟨Z290,Z3771,Z290,Z290⟩,⟨(R u24 Z1107 24),Z4953,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1879 45),Z5797,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2578 49),(R Z7247 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z470,(R Z4145 u32 32),Z470,Z470⟩,⟨Z1344,(R Z5094 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2115 109),(R Z6262 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z558,Z4436,Z558,Z558⟩,⟨(R u29 Z1470 29),(R Z5315 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,Z6563,Z2269,Z2269⟩,⟨(R u127 Z3255 127),(R Z7793 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3335,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z601,(R Z4532 u32 32),Z601,Z601⟩,⟨(R u29 Z1506 29),(R Z5357 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2306 45),(R Z6622 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z182,Z3641,Z182,Z182⟩,⟨Z941,(R Z4827 u32 32),Z941,Z941⟩,⟨Z1800,(R Z5587 u32 32),Z1800,Z1800⟩,⟨(R u49 Z2490 49),(R Z6863 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z320,Z3875,Z320,Z320⟩,⟨Z1174,(R Z4994 u103 103),Z1174,Z1174⟩,⟨Z1954,Z6014,Z1954,Z1954⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7405 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z500,(R Z4212 u32 32),Z500,Z500⟩,⟨Z1384,(R Z5141 u32 32),Z1384,Z1384⟩,⟨Z2174,(R (R Z6327 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u126 Z2990 126),Z7582,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4734,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5403 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),(R Z6706 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z994 24),Z4889,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5653 u32 32),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2516 113),(R (R Z7015 u40 40) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z353,Z4031,Z353,Z353⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5037,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1975,Z6090,Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z518,(R Z4273 u84 84),Z518,Z518⟩,⟨Z1406,Z5210,Z1406,Z1406⟩,⟨Z2204,Z6410,Z2204,Z2204⟩,⟨Z3045,(R (R Z7711 u40 40) u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z746 u16 16),Z4759,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5459 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z275,Z3735,Z275,Z275⟩,⟨(R u29 Z1044 29),Z4928,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R Z5712 u32 32),Z1860,Z1860⟩,⟨(R u113 Z2550 113),(R (R Z7145 u40 40) u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4099,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R Z5076 u84 84),Z1321,Z1321⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6166 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2790 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z543,Z4351,Z543,Z543⟩,⟨(R u60 Z1433 60),(R Z5261 u32 32),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2225,(R Z6530 u64 64),Z2225,Z2225⟩,⟨(R u126 Z3199 126),Z7754,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4791 u84 84) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5516,Z1754,Z1754⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6830,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z294,Z3823,Z294,Z294⟩,⟨Z1127,Z4960,Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z5899,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),(R (R Z7277 u44 44) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z475,Z4155,Z475,Z475⟩,⟨Z1353,Z5102,Z1353,Z1353⟩,⟨Z2133,(R Z6291 u64 64),Z2133,Z2133⟩,⟨(R u113 Z2928 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,(R Z4472 u32 32),Z562,Z562⟩,⟨(R u29 Z1476 29),(R Z5320 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2275,(R Z6570 u40 40),Z2275,Z2275⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R (R Z7802 u40 40) u44 44) u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34073 ok34073)
