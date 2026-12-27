import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s35169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 9003074058645175894072) (lf 57349)) (node (lf 10847144912192639614982) (lf 7379481339386699038744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 1130531059751780372) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 675621310113693716) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490135185) (lf 13087703092) (lf 9076897093423981297774) (lf 13490135185)) (node (lf 1071961176664260774) (lf 112162400469046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 925713) (lf 1130511269750145062) (lf 925713) (lf 925713)) (node (lf 132507192107241) (lf 7231952421693516349462) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 1135006073083625524) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 8855220876281263800364) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288921) (lf 1130537660177088582) (lf 6510288921) (lf 6510288921)) (node (lf 14020088509751603462204) (lf 972886377069330464) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10330573028833030774804) (lf 8264916043329066860560) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107765) (lf 8855446067257749012544) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 8707691942095406694412) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 8781541983078813581350) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3408255) (lf 9002983993249698086980) (lf 1597579)) (node (lf 1908901) (lf 9298023787849274884120) (lf 1908901) (lf 1908901)) (node (lf 7047159881) (lf 1130537656955863062) (lf 7047159881) (lf 7047159881)) (node (lf 110016382146554406048989228) (lf 7305649324896429572116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270329483268) (lf 15033720928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914795126800) (lf 116561923440716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 138001863180336) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 1153055655092715542) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516071190675) (lf 1135019267223158860) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543159) (lf 8855355984270085161004) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 1130538761970434152) (lf 680011) (lf 680011)) (node (lf 141304224555201) (lf 1071986461069115424) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10551681742394114621454) (lf 9297969740255699828752) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 4228243487) (lf 85221546786828) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 6124994650483552600078) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 891820483057057840) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 878307490117713936) (lf 8781695123058330501190) (lf 11074117765)) (node (lf 26941055082509) (lf 123155906297886) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 138004279394336) (lf 5167947789) (lf 5167947789)) (node (lf 9298240007368016167116) (lf 1153022669609173012) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080514063) (lf 783720904101576748) (lf 2080514063) (lf 2080514063)) (node (lf 64325255864357) (lf 8855211861385427648542) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 882806692436803640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 1062940778772611104) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650327047) (lf 7822104113566684741648) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953526425) (lf 8855446057362144362542) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 5534689831825006821388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 1107975676205858852) (lf 3195149) (lf 3195149))) (node (node (lf 53328528744465) (lf 9298077826646756917264) (lf 53328528744465) (lf 53328528744465)) (node (lf 11806208974138999439392) (lf 1130537656284774412) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16443547813) (lf 1098956382188863502) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 1062977062656868400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 918841536568459288) (lf 1153051261475323992) (lf 11208351879)) (node (lf 1433647) (lf 109962840309806) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 891802896575283236) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317913796782) (lf 1153051256911921172) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206245908618) (lf 864786796906020910) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759972) (lf 8265006123018195828766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577519767) (lf 1130531062973005892) (lf 16577519767) (lf 16577519767)) (node (lf 7852597305) (lf 891813885987192864) (lf 7852597305) (lf 7852597305))) (node (node (lf 12282224791) (lf 6346391609265000529936) (lf 12282224791) (lf 12282224791)) (node (lf 1564851) (lf 9298239976024551850036) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 1107962482066194444) (lf 1826975) (lf 1826975)) (node (lf 3178789) (lf 9003056033251550101540) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927599370608674) (lf 6420178589958019465240) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1728707) (lf 1130512367651176462) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 8781478919489890746382) (lf 15638257831) (lf 15638257831)) (node (lf 3408225) (lf 8707746009480191049784) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 1153055657374416952) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 9297942723055982067736) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 82465519788054) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 7305586274501646270484) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 138550679928886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583932433) (lf 1044926383417786406) (lf 7583932433) (lf 7583932433)) (node (lf 1153054011731837160) (lf 8560172038198548529174) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 1135007169977540662) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 8855247897879028072492) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 1044953871208480856) (lf 14564368585) (lf 14564368585)) (node (lf 139104127525053) (lf 1107994367903711264) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 119309428007063) (lf 7084333429808762830864) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980123837) (lf 9298239987019668127816) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 8560181039900245147660) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 9076770953051996094502) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3539327) (lf 9003056050843736145988) (lf 1089541)) (node (lf 3154485291) (lf 9298059816646293913624) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 137999715434528) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639757) (lf 6789149498030877360148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95117487743109) (lf 16107044931) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 138003205521456) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 882795691481792544) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 1135030262339436640) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639449) (lf 7084369475098456277038) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 1130537662727225452) (lf 1810635) (lf 1810635)) (node (lf 141304157438144) (lf 1108016358136594464) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 855771350710796430) (lf 7822239221555506102288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 882790748511567884) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 8781325797102559870990) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 1071964470836232240) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 1080953530431176720) (lf 8781713137456840015942) (lf 13221798021)) (node (lf 59926403915789) (lf 98967589650476) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 134150821412896) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 9002893894868871446548) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3154370575) (lf 900814494413422636) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 8264925058224903012382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1130531062167699512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974951) (lf 140748628738080) (lf 974951) (lf 974951))) (node (node (lf 87421443301523) (lf 86871082516496) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 8264961099116549947444) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 6789077436038792790028) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 9076626836764408348708) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 1130485979371716622) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 8781388847497343172622) (lf 7449944167) (lf 7449944167)) (node (lf 3457359) (lf 140753058463792) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187975) (lf 1134996726496591896) (lf 8781713156148537688168) (lf 1187975)) (node (lf 61026049777679) (lf 131953073193006) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698319) (lf 1130531060825522212) (lf 7449698319) (lf 7449698319)) (node (lf 131407344877742) (lf 972859988789952534) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143082831885) (lf 1008913530592428078) (lf 18143082831885) (lf 18143082831885)) (node (lf 9002857885867424645268) (lf 9298059819944828796958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004269683425430) (lf 1130537660042870852) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693418338862825528) (lf 1071957873766367264) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 18143619768341) (lf 7084261372214724771856) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466539) (lf 9298023804341949300790) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 7969732107153134878732) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309861) (lf 828753594659766310) (lf 3309861) (lf 3309861))) (node (node (lf 12148121765) (lf 7822131139562495524888) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 1130533258372415502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 8560172033800502018062) (lf 16577781959) (lf 16577781959)) (node (lf 3539297) (lf 8707755016679445807160) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 8707755023276515573828) (lf 1335429)) (node (lf 12416508069) (lf 8264952076524132401176) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 137998776008726) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 882786895388737556) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 13422362691) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 123158187999296) (lf 35737416622097) (lf 35737416622097)) (node (lf 7584096273) (lf 1071947981182058534) (lf 7584096273) (lf 7584096273)) (node (lf 140753663525096) (lf 8560181045397803286550) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7748434236364146507923) (lf 1080969474624847936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8264961094718503436332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564270233) (lf 140751984590875) (lf 14564270233) (lf 14564270233)) (node (lf 9335178535360133824700) (lf 1098997064119549984) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14564139161) (lf 8264925050528321617936) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 698139315498287116) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 9003056020057410568204) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 882806686598234160) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 1153051260133146692) (lf 2483200005)) (node (lf 11745452171) (lf 94568603549726) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 16844718112) (lf 15638143177) (lf 15638143177)) (node (lf 132507057823949) (lf 882786895388868628) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 774698310208405636) (lf 16913031292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308936883) (lf 138553498501216) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530437) (lf 130852286480432) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 1071946878649925664) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954846693886673028) (lf 5829855753602429288464) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639157) (lf 7527136368864564609070) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1130538762373087342) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 140753998102560) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140077751713934) (lf 7822284257551779889168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 972862741059141644) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 78068547059726) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 1062958370958917680) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 1153055658313941062) (lf 2617434119)) (node (lf 130304812884133) (lf 112161729380396) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 17181925408) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 9002902902068126203924) (lf 7584210991) (lf 7584210991))) (node (node (lf 87420906365063) (lf 1008900885470511148) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 8264952079822667284510) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967054535) (lf 1130538758749208632) (lf 14967054535) (lf 14967054535)) (node (lf 135805928259766) (lf 118753161773088) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10671562903) (lf 100065222246416) (lf 10671562903) (lf 10671562903)) (node (lf 516123) (lf 8265006135112823734324) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 76969035431948) (lf 15101305045) (lf 15101305045)) (node (lf 3375385) (lf 7969885242734605287460) (lf 3375385) (lf 3375385))) (node (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 1130493675953225742) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986864231) (lf 891790796242944014) (lf 7986864231) (lf 7986864231)) (node (lf 3424597) (lf 140753326932016) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646727) (lf 11544059948) (lf 9076897090125446414440) (lf 1646727)) (node (lf 91277957943850287122137102) (lf 109963242962996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 794701) (lf 1098968479434702884) (lf 794701) (lf 794701)) (node (lf 62129856946225) (lf 747680004737122326) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2214731791) (lf 819754099167117364) (lf 2214731791) (lf 2214731791)) (node (lf 65424767508519) (lf 8855392005370522796062) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 972886381565771846) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 891820483057057824) (lf 2072827) (lf 2072827))) (node (node (lf 48930482233367) (lf 8264852992934283558928) (lf 48930482233367) (lf 48930482233367)) (node (lf 2056363) (lf 8265060179407863906358) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 891789696731316236) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227943) (lf 7969822193439333613606) (lf 3227943) (lf 3227943))) (node (node (lf 15369412773) (lf 6715389545532692463640) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342661) (lf 1130493676355878932) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 8560181040999756775438) (lf 1908841) (lf 1908841)) (node (lf 3178857) (lf 9002983986652628320312) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1153030369411907652) (lf 1335431)) (node (lf 15637880999) (lf 7379562404179991855128) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745223) (lf 1130522263792844822) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 1107966880112705556) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 13691805772) (lf 42334217707533) (lf 42334217707533)) (node (lf 62126769446957) (lf 116561655005256) (lf 62126769446957) (lf 62126769446957)) (node (lf 1745107) (lf 140754334040102) (lf 1745107) (lf 1745107)) (node (lf 16577880275) (lf 9003056025554968707094) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981044251920580612) (lf 1080973872671359048) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558581) (lf 7527172396562072010796) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622395033) (lf 1130533264412213352) (lf 123709622395033) (lf 123709622395033)) (node (lf 25636487230) (lf 1071984262045827104) (lf 25636487230) (lf 25636487230))) (node (node (lf 1269907) (lf 7527082309176361648144) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 738675560435449868) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 5534689832924518449166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 1071957873766367280) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1220741) (lf 783715955024183312) (lf 8781623065464292442182) (lf 1220741)) (node (lf 26941055131685) (lf 105563719991326) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772246155) (lf 108862053597216) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 7305739396888977145876) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891447050372) (lf 1008913529518686238) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 7379472335485979164702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 135250333057072) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 91262686642208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087250813060) (lf 6715299469142098378768) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416639129) (lf 8855337970971087274030) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 140754334679156) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 891802890870849572) (lf 3449251) (lf 3449251))) (node (node (lf 35736342749201) (lf 8265042144118633463824) (lf 35736342749201) (lf 35736342749201)) (node (lf 11806208975238779568176) (lf 1062934733606715404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 972855590743441422) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 1044953867785797680) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 878300893584719896) (lf 9003056061838852423768) (lf 1237127)) (node (lf 1062944631225090188) (lf 138550008840236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990904631520952460) (lf 137999715532836) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 909359) (lf 9003056024455457079316) (lf 909359) (lf 909359))) (node (node (lf 96217938911367) (lf 1135014320024813612) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 8855256897381701435422) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577667223) (lf 1130512371275055172) (lf 16577667223) (lf 16577667223)) (node (lf 7986815065) (lf 134148203610144) (lf 7986815065) (lf 7986815065))) (node (node (lf 10671546515) (lf 116557896908816) (lf 10671546515) (lf 10671546515)) (node (lf 1548467) (lf 8855355988668131672116) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 972854491231813644) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 9002902910864219226148) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 137998239137806) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 7231952417295469838350) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 140753863868464) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1253509) (lf 13087653934) (lf 1153052362329145452) (lf 1253509)) (node (lf 131404458746023) (lf 131953475846196) (lf 131404458746023) (lf 131404458746023)) (node (lf 925769) (lf 91269867372582) (lf 925769) (lf 925769)) (node (lf 7584194665) (lf 972859988790083606) (lf 7584194665) (lf 7584194665))) (node (node (lf 3288473613) (lf 954862087988478004) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 9298239963929923944478) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972287513) (lf 1062958374113345606) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711436585663037532) (lf 1071964470836232224) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 48932092846101) (lf 6715389541134645952528) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575925) (lf 8855337980866691924032) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 1098955282677366796) (lf 876647) (lf 876647)) (node (lf 3391789) (lf 7969876236634862157862) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 8264916047727113371672) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1130504671472320532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145191) (lf 8781623034677966864398) (lf 16175145191) (lf 16175145191)) (node (lf 3195245) (lf 9003056044246666379320) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 9076861034940148318264) (lf 155653)) (node (lf 12282355879) (lf 7527055291976643887128) (lf 12282355879) (lf 12282355879)) (node (lf 12027736542807803314182) (lf 1130537656821645332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461640) (lf 675621311187435540) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1646737) (lf 12215148598) (lf 1153056760509939822) (lf 1646737)) (node (lf 1071952929991475342) (lf 116560447045686) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510190665) (lf 891803996086911014) (lf 6510190665) (lf 6510190665)) (node (lf 141303419363565) (lf 7969822184643240591382) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 1008906383028650038) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 7084360466799689891884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 1130538759688732742) (lf 5973286937) (lf 5973286937)) (node (lf 141304224719085) (lf 1044943972181000224) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893333) (lf 8855211853688846254096) (lf 10268893333) (lf 10268893333)) (node (lf 8389107757) (lf 8855355999663247949896) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 7305793435686459179020) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 1153030367398641702) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1153040265016705092) (lf 1335443)) (node (lf 1908921) (lf 7822320290746845429784) (lf 1908921) (lf 1908921)) (node (lf 119310502125765) (lf 1130538756467507222) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091627) (lf 8707601874500905631764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95117487743115) (lf 15033172035) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124835161333678096) (lf 123158993305676) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 108862053597232) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 1153056754604359702) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108257235091) (lf 1135019269370642508) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655833) (lf 8265096202707324796972) (lf 3825655833) (lf 3825655833)) (node (lf 1558296054108602394) (lf 140754334580840) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141303419248833) (lf 1099008059235991584) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10551816850933027127318) (lf 7084369458605781860368) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 516143) (lf 137998104920076) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 675618012652552206) (lf 7047258149) (lf 7047258149)) (node (lf 3440955) (lf 972885277557686320) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 918823943845543952) (lf 9003056051943247773766) (lf 13221601413)) (node (lf 59926672416805) (lf 131951999451166) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315496973) (lf 129752774836256) (lf 7315496973) (lf 7315496973)) (node (lf 9298240007368016167084) (lf 7305793440084505690132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154255887) (lf 810742501865848876) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864341) (lf 9297933719155262193694) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 1130511270958104632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 1071947978161569824) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10256524826167014998022) (lf 8264825971336519286800) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864792845495992472) (lf 9298239972726016966702) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 8707529812508821061644) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 7305739405685070168100) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293657) (lf 9298113855443775946768) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 1130538755796418572) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 1107963581577822222) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 1071984262045827120) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 954852741401444376) (lf 1153052360986968152) (lf 13355835527)) (node (lf 26941189316623) (lf 112161863598126) (lf 26941189316623) (lf 26941189316623)) (node (lf 909383) (lf 1130512369127571492) (lf 909383) (lf 909383)) (node (lf 1080995317913796782) (lf 1153055654958497812) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206245908614) (lf 878307492130979886) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857885867424759956) (lf 9298023791147809767454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568621060294) (lf 1062957274601717828) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7852466233) (lf 972878680487821344) (lf 7852466233) (lf 7852466233))) (node (node (lf 12282159239) (lf 6420178585559972954128) (lf 12282159239) (lf 12282159239)) (node (lf 1564843) (lf 7379562420672666271798) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 140746883858444) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 9003074047650059616292) (lf 3195173) (lf 3195173))) (node (node (lf 10773348923200854310916) (lf 6715326495137909162008) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1044920335231418382) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 9002839848374808018958) (lf 16577847527) (lf 16577847527)) (node (lf 3440993) (lf 1153029269094957112) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1153056756886061112) (lf 1106053)) (node (lf 100617059360903) (lf 6715425574329711493144) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 738675561106538518) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943819) (lf 7969669061156398088212) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 12885450816) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 109964048269376) (lf 35737416622125) (lf 35737416622125)) (node (lf 7584096329) (lf 1130531060959739942) (lf 7584096329) (lf 7584096329)) (node (lf 132507124990184) (lf 9002893895968383074326) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161191059) (lf 900827140743299136) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9297969755648862617644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 1130531064315183192) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345131196) (lf 140750776483872) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416393365) (lf 7379481334988652527632) (lf 12416393365) (lf 12416393365)) (node (lf 12685058221) (lf 9298167936022699835476) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 8707754992490189996044) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 9076861025044543668262) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 734170311808974864) (lf 9076843027138708570180) (lf 1409392645)) (node (lf 11745468587) (lf 9298077831044803428376) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 91269867290656) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127639725) (lf 7231871355800711905300) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112709673787525) (lf 16107724912) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 131955623329876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 127553751547952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 891802890870751264) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136316053) (lf 1135039058432458864) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 7379517380278345973806) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 1108015258624950299) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 140753461166112) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999886538786652302) (lf 8264961079325340647440) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 1130511268005314572) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 1153003977508569102) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 1098986069003108400) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 1080971122617221136) (lf 9076861042636729712710) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 100067101294636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 138005084799008) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 1153029266679037972) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81604190059559036492267526) (lf 918828892922937388) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 8855220868584682405918) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 1130534360702631992) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974903) (lf 101158828245024) (lf 974903) (lf 974903))) (node (node (lf 100615582834835) (lf 94567664025616) (lf 100615582834835) (lf 100615582834835)) (node (lf 499739) (lf 8855256909476329340980) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 1153003977374351372) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 7305793448880598712356) (lf 3211543) (lf 3211543))) (node (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 85221680873486) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 747675606690611214) (lf 7986815079) (lf 7986815079)) (node (lf 3244369) (lf 1071986461069115440) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490069639) (lf 10940039198) (lf 9003074085033454960744) (lf 13490069639)) (node (lf 91276186993368266130636814) (lf 138550143057966) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449665551) (lf 1062939682415673380) (lf 7449665551) (lf 7449665551)) (node (lf 1974385) (lf 1098960780235374614) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854093) (lf 1080959579020197934) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 8265060166213724373022) (lf 1499191) (lf 1499191)) (node (lf 1108007568620961942) (lf 1130538759554515012) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1693418338862694456) (lf 1098979471933243424) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759301653) (lf 7379409277394614468624) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 8265042165009354391606) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 9002749775282748817420) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326245) (lf 972868784883105830) (lf 3326245) (lf 3326245))) (node (node (lf 11611185285) (lf 8264852997332330070040) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 1071941932995690510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 8781532962685419290638) (lf 16577781927) (lf 16577781927)) (node (lf 3162467) (lf 8781541992974418231352) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 8781541999571487998020) (lf 1597573)) (node (lf 1368229) (lf 7084369463003828371480) (lf 1368229) (lf 1368229)) (node (lf 57729259987013) (lf 1130504671606538262) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 972858889278324756) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624270987) (lf 13423370312) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473472743178256) (lf 1130534359494672422) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 16577896691) (lf 1153030366324899862) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 918844286085726280) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7527136367765052981292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493385) (lf 140751985139800) (lf 123709622493385) (lf 123709622493385)) (node (lf 25636552814) (lf 1108004263508508704) (lf 25636552814) (lf 25636552814))) (node (node (lf 972878684850667668) (lf 8855220860888101011472) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592311) (lf 1130484879725854732) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 9003074034455920082956) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 891813885987192880) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 711647910458277904) (lf 1153055658179723332) (lf 4630683653)) (node (lf 15772016811) (lf 95668115193886) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 138001057775648) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823917) (lf 891794094777827348) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918813498284261508) (lf 774708756708950046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 138554572243056) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771155) (lf 138004682096688) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461493) (lf 1098968476816801824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087250813074) (lf 6346364587667236257808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107974297) (lf 8265006131814288850990) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 140754334629998) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 7305658340891777351716) (lf 3260675) (lf 3260675))) (node (node (lf 18144022437905) (lf 8265006115321614434320) (lf 18144022437905) (lf 18144022437905)) (node (lf 1581121) (lf 1130522263121756172) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 828740400520101902) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 1071965570347876400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 734173610880778264) (lf 1153056757825585222) (lf 4764917767)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 747687708499165220) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 1153030366190682132) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387271) (lf 1080958479508570156) (lf 96216999387271) (lf 96216999387271)) (node (lf 103916265447589) (lf 9297969747952281223198) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967054487) (lf 140749837656120) (lf 14967054487) (lf 14967054487)) (node (lf 7986913385) (lf 127550328537120) (lf 7986913385) (lf 7986913385))) (node (node (lf 10268893319) (lf 105562780467216) (lf 10268893319) (lf 10268893319)) (node (lf 417835) (lf 9298023803242437673012) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 828739301008474124) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 8560181053094384680996) (lf 3424537) (lf 3424537))) (node (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 747682759824424974) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 972855590743572494) (lf 7449927719) (lf 7449927719)) (node (lf 3211609) (lf 1108016358136594480) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10268844165) (lf 13087637548) (lf 1153055660595642472) (lf 10268844165)) (node (lf 91277957943849737030778894) (lf 112162266251316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 925773) (lf 1130537657895387172) (lf 925773) (lf 925773)) (node (lf 7584211049) (lf 8781397859094644441110) (lf 7584211049) (lf 7584211049))) (node (node (lf 3288473615) (lf 878307492533633076) (lf 3288473615) (lf 3288473615)) (node (lf 65424767508503) (lf 9298113863140357341214) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288981) (lf 1130522267014070342) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 972885277557686304) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846103) (lf 9297870661063897497616) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056347) (lf 8855446061760190873654) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 972854491231944716) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260711) (lf 9002839861568947552294) (lf 3260711) (lf 3260711))) (node (node (lf 99517413499013) (lf 7084324427007554584600) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 1130494775867523092) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584161865) (lf 8707754993589701623822) (lf 7584161865) (lf 7584161865)) (node (lf 3211625) (lf 9076770962947600744504) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 8560262135479863541828) (lf 1597575)) (node (lf 1908903) (lf 7527136356769936703512) (lf 1908903) (lf 1908903)) (node (lf 5973286981) (lf 1130531059885998102) (lf 5973286981) (lf 5973286981)) (node (lf 68726792429613) (lf 140747420729364) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42334217674757) (lf 14228414548) (lf 42334217674757) (lf 42334217674757)) (node (lf 62125695672337) (lf 123158724870216) (lf 62125695672337) (lf 62125695672337)) (node (lf 16309199059) (lf 101165472088112) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 1153049058022850582) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645284720658) (lf 954875284275494988) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 31339772813337) (lf 8265042159511796252716) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627771322520) (lf 1130534363923857512) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 210014640652350) (lf 1099005860212703264) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269899) (lf 7822230214356251344912) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 1130493675819008012) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 7231790287708884205582) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 1098979471933243440) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1351813) (lf 878297594512916496) (lf 9002983994349209714758) (lf 1351813)) (node (lf 26941055131661) (lf 109961766567966) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053954476615417994) (lf 138001997414432) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 8707691946493453205524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891648401540) (lf 1080953531370700830) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 7527046288075924013086) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 138005219033136) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980596) (lf 828753594659684384) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 9298059828740921819182) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 140754334695542) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 972867685371478052) (lf 3482023) (lf 3482023))) (node (node (lf 53328528793617) (lf 8855337954478412857360) (lf 53328528793617) (lf 53328528793617)) (node (lf 11806208975238779568160) (lf 1130533258238197772) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 1044913185855111182) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 1062968266563715120) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 819744752580083736) (lf 9076843038133824847960) (lf 1368199)) (node (lf 1062952877763674252) (lf 98967723868206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062962225558880396) (lf 1130504672546062372) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090799) (lf 1153049057888632852) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6420178585566483398790) (lf 810743601377476654) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025301) (lf 9297978755151535980574) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577618071) (lf 972885282054144068) (lf 16577618071) (lf 16577618071)) (node (lf 7986815033) (lf 135247849455648) (lf 7986815033) (lf 7986815033))) (node (node (lf 12282159251) (lf 123154966773776) (lf 12282159251) (lf 12282159251)) (node (lf 1548459) (lf 9298077846437966217268) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 1044912086343483404) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 1153030367264423972) (lf 3440927) (lf 3440927))) (node (node (lf 29140078338053) (lf 131951596797976) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 882790748645785614) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 7305739393590442262542) (lf 16040927463) (lf 16040927463)) (node (lf 3490139) (lf 7305793459875714990136) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490135173) (lf 12080021539) (lf 9076897092324469669996) (lf 13490135173)) (node (lf 131403384938639) (lf 138550545711156) (lf 131403384938639) (lf 131403384938639)) (node (lf 598033) (lf 137999849750566) (lf 598033) (lf 598033)) (node (lf 62129722695729) (lf 1071939182068629526) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288604689) (lf 954870335466537012) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 7084333445201925619756) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 1130533262130511942) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585663037500) (lf 1098986069003108384) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 48932092911641) (lf 7084324422609508073488) (lf 48932092911641) (lf 48932092911641)) (node (lf 4362575917) (lf 7822338327135587500096) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 140746883989516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 8560172046994641551398) (lf 3457325) (lf 3457325))) (node (node (lf 10846928735012479320070) (lf 9297933715856727310360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 1130511268542185492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 9002983963562884136974) (lf 15638257865) (lf 15638257865)) (node (lf 3309933) (lf 9076843020541638803512) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 9003083065844430651448) (lf 90119)) (node (lf 11745419399) (lf 7822203197156533583896) (lf 11745419399) (lf 11745419399)) (node (lf 15503794375) (lf 140747891441684) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 6789077440436839301140) (lf 7449976939) (lf 7449976939))) (node (node (lf 1646745) (lf 12214362166) (lf 1153056760912593012) (lf 1646745)) (node (lf 1071961176664260750) (lf 123157516910646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583932489) (lf 1130512369261789222) (lf 7583932489) (lf 7583932489)) (node (lf 141303419363561) (lf 1153022669743390742) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422740499) (lf 1080963977066709046) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669479) (lf 7527082324569524437036) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210304249880) (lf 140750776483867) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304224719037) (lf 1062958370958917664) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416393367) (lf 6641611572038928285712) (lf 12416393367) (lf 12416393367)) (node (lf 12953559221) (lf 8265096218100487585864) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 7969876222341210996748) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 8560262118987189125158) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3473791) (lf 8707908145663846449220) (lf 1597587)) (node (lf 127555698213028) (lf 8265042148516679974936) (lf 127555698213028) (lf 127555698213028)) (node (lf 13490512069) (lf 140754333909014) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873101) (lf 9002749779680795328532) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787531) (lf 15033983072) (lf 112709673787531) (lf 112709673787531)) (node (lf 11216124835161333661712) (lf 131955086458956) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327403610181) (lf 138001997414448) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 90163174998048) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542169) (lf 8855446056262632734764) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 1071986464089030764) (lf 1827037) (lf 1827037)) (node (lf 141304157569248) (lf 1108015258624950304) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10551816850933027127310) (lf 7379517363785671557136) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 516127) (lf 828747552983023628) (lf 516127) (lf 516127)) (node (lf 7852630117) (lf 6789077437138304417806) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 1044942872669356080) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 918841536031588368) (lf 9076843028238220197958) (lf 11074183301)) (node (lf 33538393350157) (lf 138549069316126) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 138004547862560) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 8560172037099036901396) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603750411) (lf 819749701120606252) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 6715398556030482104350) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 1130512370469748792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 1098969576328445984) (lf 2023543) (lf 2023543))) (node (node (lf 10256632912558071889926) (lf 8855121781696298680336) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 516157) (lf 7084369478396991160372) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 9002677717688710758412) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 8707691955289546227748) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293649) (lf 9298167898639304491024) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197728441) (lf 140747891376140) (lf 141300197728441) (lf 141300197728441)) (node (lf 9003074085041038983332) (lf 140747018076174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 1099005860212703280) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 9076897081329353392216) (lf 13356032135)) (node (lf 61026184060967) (lf 116559910174766) (lf 61026184060967) (lf 61026184060967)) (node (lf 581647) (lf 1130522264732368932) (lf 581647) (lf 581647)) (node (lf 131957436268718) (lf 1153056754470141972) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 783713206178758790) (lf 900815593925050414) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 7527172388865490616350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917878626533526) (lf 1130533261996294212) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 7047159865) (lf 1044936275599491104) (lf 7047159865) (lf 7047159865))) (node (node (lf 6715326495144419672198) (lf 6641539514444890226704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 8265006136212335362102) (lf 1564827) (lf 1564827)) (node (lf 6510288929) (lf 7231862344203410636812) (lf 6510288929) (lf 6510288929)) (node (lf 3227941) (lf 9076861023945032040484) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927598900822020) (lf 7084261376612771282968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 1130531059349127182) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 7305793436785970806798) (lf 16040911047) (lf 16040911047)) (node (lf 3490145) (lf 7969885253729721565240) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7969885260326791331908) (lf 1138821)) (node (lf 127005875364007) (lf 7084360455804573614104) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1130494776001740822) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 8559964871516177481748) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 13087801408) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365777) (lf 112163071557696) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510157841) (lf 1062940781927301158) (lf 6510157841) (lf 6510157841)) (node (lf 140753663541484) (lf 1153029266813255702) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7379517379178834346028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 1130534362850115672) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345000124) (lf 1044953867785797664) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563877013) (lf 7527055287578597376016) (lf 14563877013) (lf 14563877013)) (node (lf 16980091061) (lf 9298239993616737894484) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 9002902897670079692812) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 9076897053841562697766) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 1153049061109858372) (lf 2483134469)) (node (lf 11611234443) (lf 8265096191712208519192) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 137999849668640) (lf 14564270277) (lf 14564270277)) (node (lf 130307900154029) (lf 7305658332095684329492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552868493) (lf 16912769148) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 138552693194836) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 138004279394352) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664576181) (lf 1044925280483049504) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283269) (lf 1135039060579942512) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511056563710617616408) (lf 8264961095818015064110) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810587) (lf 140754334613612) (lf 1810587) (lf 1810587)) (node (lf 1157563658807279808) (lf 1108019656671526944) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 999903581552459926) (lf 9297978747454954586128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 891797947766325260) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 738668406630514702) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 972886377069330480) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 10939990040) (lf 1153051260267364422) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 105564659515436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 138005219033120) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 8560181044298291658772) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 918841537910636588) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740181) (lf 9297942726354516951070) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352199) (lf 1130537659237564472) (lf 14564352199) (lf 14564352199)) (node (lf 16577880247) (lf 107756703318048) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 95667175669776) (lf 10268893331) (lf 10268893331)) (node (lf 516147) (lf 7379562419573154644020) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 738667307118886924) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 8560172045895129923620) (lf 3277079) (lf 3277079))) (node (node (lf 352291) (lf 98966247473176) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 137998239006734) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 7969741115451901263886) (lf 7047274567) (lf 7047274567)) (node (lf 3293523) (lf 1099008059235991600) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1253511) (lf 10603749406) (lf 9076861061328427384936) (lf 1253511)) (node (lf 91277957880799342247591950) (lf 100067638165556) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1504262753647902734) (lf 1130533259848810532) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 62129856946281) (lf 1107967979624333334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973581) (lf 1135002774548742190) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796951) (lf 8855355976573503766558) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568218308758) (lf 140750642962500) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1693418338057388088) (lf 1107986671322202144) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48929945346069) (lf 7526983229984559317008) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056371) (lf 8855337975369133785142) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 828739301008605196) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162407) (lf 1098969576328527910) (lf 3162407) (lf 3162407))) (node (node (lf 15369347237) (lf 9297870665461944008728) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 1130534357884059662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1153029266276384782) (lf 15503777959) (lf 15503777959)) (node (lf 3260771) (lf 1153030368606601272) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 9002902928456405270596) (lf 1138823)) (node (lf 15637733541) (lf 7527091320773662916632) (lf 15637733541) (lf 15637733541)) (node (lf 5973286983) (lf 1130511268676403222) (lf 5973286983) (lf 5973286983)) (node (lf 68727060930637) (lf 1044916484389994516) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 13691543628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 138551351017536) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 1130537658029604902) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8560262110191096102934) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074117) (lf 918844288233209928) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 8265006130714777223212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 140754334449752) (lf 123709622493337) (lf 123709622493337)) (node (lf 210014640652350) (lf 140751984590880) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 253979) (lf 9297942718657935556624) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 85221546655756) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 9076861010750892507148) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 972878680487821360) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 774708755769425936) (lf 8560262136579375169606) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 98966650126366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 107762541953056) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 972858889278455828) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7527046280383705464964) (lf 819744752982736926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 6420241643651337650206) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530389) (lf 134150821412912) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664330421) (lf 1107975676205760544) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230218758660702340) (lf 6420151563962208682000) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 8855301942174068244526) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1130538762775740532) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 828752495148138532) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749209) (lf 8855301925681393827856) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953509409) (lf 1044920335097200652) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638241477) (lf 882783596853854222) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 1098987168514752560) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 774708756306296856) (lf 8707908156658962727000) (lf 4765048839)) (node (lf 846771849111306380) (lf 123156845821996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629901) (lf 1130494776941264932) (lf 130306960629901) (lf 130306960629901)) (node (lf 909419) (lf 8560262109091584475156) (lf 909419) (lf 909419))) (node (node (lf 96217938927759) (lf 1080971124496269356) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447573) (lf 7084369466302363254814) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577667271) (lf 140754334187576) (lf 16577667271) (lf 16577667271)) (node (lf 7986913369) (lf 129749620228128) (lf 7986913369) (lf 7986913369))) (node (node (lf 12282175639) (lf 109960827043856) (lf 12282175639) (lf 12282175639)) (node (lf 11584834534455200006170) (lf 7822320306140008218676) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980386013) (lf 882782497342226444) (lf 16980386013) (lf 16980386013)) (node (lf 3490073) (lf 8707755005684329529380) (lf 3490073) (lf 3490073))) (node (node (lf 1400995) (lf 112160387203096) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1130494775464869902) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1098956382188994574) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 140753461166128) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187973) (lf 11678277678) (lf 9003083094431732973676) (lf 1187973)) (node (lf 96218744414351) (lf 116560312827956) (lf 96218744414351) (lf 96218744414351)) (node (lf 630801) (lf 1130538757407031332) (lf 630801) (lf 630801)) (node (lf 62129856913457) (lf 1153012774138593302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26940249612301) (lf 900818892459933748) (lf 26940249612301) (lf 26940249612301)) (node (lf 30239992635415) (lf 8855446048566051340318) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332377) (lf 1044943975603830854) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056427) (lf 1044942872669356064) (lf 2056427) (lf 2056427))) (node (node (lf 31338296188949) (lf 6420241635954756255760) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227824150015983770) (lf 9298167919530025418806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668568) (lf 1044912086343614476) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309863) (lf 9076626837863919976486) (lf 3309863) (lf 3309863))) (node (node (lf 125906229502117) (lf 7379472332187444281368) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 85222083657748) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040712) (lf 1153030365788028942) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3228009) (lf 1153040264211398712) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 8707836088069808390212) (lf 1204363)) (node (lf 1515685) (lf 7822284261949826400280) (lf 1515685) (lf 1515685)) (node (lf 7047028805) (lf 1130533258909286422) (lf 7047028805) (lf 7047028805)) (node (lf 68726792233005) (lf 738671705970737172) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887652990688889487364) (lf 14227767363) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446929) (lf 131954818023496) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 138001057775664) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 8781713111068560949270) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 1080976071694614604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 8855337969871575646252) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 1099005862830047336) (lf 761939) (lf 761939)) (node (lf 141304224686305) (lf 1108013059601661984) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1302559) (lf 8264952072126085890064) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 747682759690207244) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 7305577264003856629774) (lf 7315726437) (lf 7315726437)) (node (lf 3277113) (lf 1107986671322202160) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1613957) (lf 810737552788455440) (lf 1153040265150922822) (lf 1613957)) (node (lf 59926672416811) (lf 112160789856286) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 118757658394656) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 8781478922788425629716) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 1080950779504255006) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 7822194193255813709854) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 17181138992) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513849524) (lf 882796790993436704) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 17044108140563) (lf 7379382255796850196496) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288703129) (lf 7822338317239982850094) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 639588115048153100) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 1044925280483147812) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293663) (lf 7822338300747308433424) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238779502624) (lf 1071941932861472780) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15906676901) (lf 1062927584633028622) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 1071975465952673840) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 864774695634100248) (lf 8781713147352444665944) (lf 1630343)) (node (lf 8707709974640019669132) (lf 100067235512366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 882795697320525860) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 9003074038853966594068) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 711647915559436422) (lf 819750800632234030) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577716423) (lf 1130522266879852612) (lf 16577716423) (lf 16577716423)) (node (lf 7986683961) (lf 17180262432) (lf 7986683961) (lf 7986683961))) (node (node (lf 100615985488007) (lf 131951059927056) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 8265096207105371308084) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1062926485121400844) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 8707836070477622345764) (lf 3490079) (lf 3490079))) (node (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 1130511268139532302) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 7969822180245194080270) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 7969876246530466807864) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646725) (lf 12080930868) (lf 1153055660864077932) (lf 1646725)) (node (lf 131404458745999) (lf 105565330604086) (lf 131404458745999) (lf 131404458745999)) (node (lf 925793) (lf 1130504672680280102) (lf 925793) (lf 925793)) (node (lf 7584194609) (lf 1107967979624464406) (lf 7584194609) (lf 7584194609))) (node (node (lf 9731956877) (lf 1008905283517022260) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 7379481350381815316524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 1071965573368102982) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585662906428) (lf 1107993268392067104) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10330573015638421454868) (lf 7379472327789397770256) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8389140541) (lf 8265096213702441074752) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 7305739392490930634764) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 7969885243834116915238) (lf 3359023) (lf 3359023))) (node (node (lf 10847144912193109418018) (lf 6715398552731947221016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 1130512368053829652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145189) (lf 9003056021156922195982) (lf 16175145189) (lf 16175145189)) (node (lf 3285391) (lf 1153049060304551992) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155659) (lf 3449251) (lf 9076897063737167347768) (lf 155659)) (node (lf 15503581351) (lf 8264925054926368129048) (lf 15503581351) (lf 15503581351)) (node (lf 13490512007) (lf 140754333892628) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 7231799298206673846292) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803498022584452) (lf 13087719478) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 1071961176664227982) (lf 131953610063926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510190609) (lf 1130522264866586662) (lf 6510190609) (lf 6510190609)) (node (lf 141303419347177) (lf 7305793441184017317910) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 1135007172595253302) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 140754334302278) (lf 15101272277) (lf 15101272277)) (node (lf 141304224653533) (lf 1071965570347876384) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14563877015) (lf 6715398548333900709904) (lf 14563877015) (lf 14563877015)) (node (lf 12953559213) (lf 9298113886230101524552) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 8707745985290935238668) (lf 1925351) (lf 1925351)) (node (lf 3195187) (lf 8781623047872106397734) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 8781695121958818873412) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8855337958876459368472) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 90170355646496) (lf 14564270279) (lf 14564270279)) (node (lf 132507057873069) (lf 1153011674492731412) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835723) (lf 16107462768) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 118757658394672) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 828752495148040224) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 1135023665269669972) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 8264952088618760306734) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130534364192292972) (lf 1810643) (lf 1810643)) (node (lf 141304157569216) (lf 140753326932000) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10551816850382935736334) (lf 7527091316375616405520) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 1130504670935449612) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 8707538820807587446798) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1062957271447273520) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 1008913528579162128) (lf 1153049061244076102) (lf 13221666949)) (node (lf 59926672416781) (lf 95669054717996) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939107644646129676) (lf 138004682096672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368015970476) (lf 8707745989688981749780) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 25840603750407) (lf 864785697394393132) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337380) (lf 7379481342685233922078) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 1130522266074546232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974963) (lf 1107976775717404704) (lf 974963) (lf 974963))) (node (node (lf 10256632915856673923078) (lf 9297843639466133225488) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 499763) (lf 7379517383576880857140) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 1153002877862707212) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 9002839860469435924516) (lf 3195157) (lf 3195157))) (node (node (lf 87046201075363972919787536) (lf 86871619387416) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115624304824) (lf 140754333827084) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 7305649321597894688782) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 1108013059601662000) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10268844167) (lf 1008913529116033048) (lf 1153055659521900632) (lf 10268844167)) (node (lf 61026184060943) (lf 123156980039726) (lf 61026184060943) (lf 61026184060943)) (node (lf 909327) (lf 1044925283906158628) (lf 909327) (lf 909327)) (node (lf 131957436235950) (lf 828744798566613014) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187857) (lf 918841538044854318) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 8855337962174994251806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568621060246) (lf 1130534361507938372) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1693418338862825560) (lf 1062950674377408544) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1253401) (lf 6715326490739862650896) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 8855301946572114755638) (lf 2056383) (lf 2056383)) (node (lf 1585320401323098144) (lf 7305649320498383061004) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260709) (lf 1153055656032239652) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414894044026257412) (lf 7379409281792660979736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 1062934733740933134) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 7969876223440722624526) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 8560181064089500958776) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 8560181070686570725444) (lf 1204357)) (node (lf 8486322024707295297670) (lf 7527082313574408159256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 85222217875478) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023324234301610) (lf 828743699054985236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 13423108168) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 116561118134336) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583899665) (lf 1130533259983028262) (lf 7583899665) (lf 7583899665)) (node (lf 140753663541480) (lf 7969885235038023893014) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 1008913531800387648) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 7527091331768779194412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 1130538760896692312) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513899808129212) (lf 1071975465952673824) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007061) (lf 7822203192758487072784) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091053) (lf 698136016963354636) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 8707836057283482812428) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 1153055656166457382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 9664225296) (lf 9076861041537218084932) (lf 4630618117)) (node (lf 15772000427) (lf 8855446045267516456984) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 10402267168) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091621) (lf 828743699055116308) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552835717) (lf 16912449603) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 131956428636256) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 129752774836272) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706483601589) (lf 1062939679260966944) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 810731505810817156) (lf 83572547584016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719541) (lf 7379562416274619760686) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1130537662861443182) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 140753863868448) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459918) (lf 7379562399781945344016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 1130512367516958732) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 747675606019473422) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 1044943972181000240) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 10201096216) (lf 1153052359779008582) (lf 4764852231)) (node (lf 130303739125901) (lf 109962706092076) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 17181138976) (lf 130306960629957) (lf 130306960629957)) (node (lf 925807) (lf 8707754996888236507156) (lf 925807) (lf 925807))) (node (node (lf 96216999387275) (lf 954857689941966892) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025331) (lf 7822230222052832739358) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564352151) (lf 1107986671322202139) (lf 14564352151) (lf 14564352151)) (node (lf 16577781943) (lf 108856349163552) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985504407) (lf 98965710602256) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 7822284277342989189172) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 747674506507845644) (lf 8389369933) (lf 8389369933)) (node (lf 3293463) (lf 8707745998485074772004) (lf 3293463) (lf 3293463))) (node (node (lf 417827) (lf 100065759117336) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 738675560569667598) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 828740400520232974) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 1108015258624950320) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13490135175) (lf 13087522846) (lf 1153051262549065832) (lf 13490135175)) (node (lf 91277957943850287122169870) (lf 105565196386356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 630857) (lf 1130534359360454692) (lf 630857) (lf 630857)) (node (lf 7584211053) (lf 738672805482364950) (lf 7584211053) (lf 7584211053))) (node (node (lf 26940249612303) (lf 1135002771931029550) (lf 26940249612303) (lf 26940249612303)) (node (lf 31339772698647) (lf 9298077834343338311710) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 140754334285892) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 140749836845088) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31338296188951) (lf 7822131135164449013776) (lf 31338296188951) (lf 31338296188951)) (node (lf 1400987) (lf 9298059833138968330294) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 882782497342357516) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211559) (lf 1107976775717486630) (lf 3211559) (lf 3211559))) (node (node (lf 12148056197) (lf 6420241640352802766872) (lf 12148056197) (lf 12148056197)) (node (lf 117111747322053) (lf 738675560972320788) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 7969885230639977381902) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309923) (lf 8560262128882793775160) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 9076689904751377694788) (lf 1204359)) (node (lf 1515687) (lf 8264961083723387158552) (lf 1515687) (lf 1515687)) (node (lf 7047028807) (lf 1130512368188047382) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930605) (lf 1098959680723746836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 13690830915) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 112163608428616) (lf 35737416605713) (lf 35737416605713)) (node (lf 12470512450370236071954) (lf 1130538757541249062) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 16443662515) (lf 1153040261929697302) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 1008916280780783688) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 8855301941074556616748) (lf 1515577) (lf 1515577)) (node (lf 119311307448473) (lf 1062977065811017832) (lf 119311307448473) (lf 119311307448473)) (node (lf 25636552766) (lf 1062977062656868384) (lf 25636552766) (lf 25636552766))) (node (node (lf 1302683) (lf 7379508356586416799760) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 137998104789004) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 1153055654421626892) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 1044936275599491120) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1155205) (lf 774698305241579536) (lf 8707836089169320017990) (lf 1155205)) (node (lf 1417261) (lf 100066161770526) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 138001863180320) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 1098959680723877908) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891648401546) (lf 864780749256523806) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308920467) (lf 6715389548831227346974) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 138005084799024) (lf 121510599237781) (lf 121510599237781)) (node (lf 134705544077493) (lf 140748494503968) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 6641512492847125954576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719513) (lf 7822320302841473335342) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 140753864188020) (lf 1728715) (lf 1728715)) (node (lf 3416479) (lf 882795691481890852) (lf 3416479) (lf 3416479))) (node (node (lf 53328528793625) (lf 7822320286348798918672) (lf 53328528793625) (lf 53328528793625)) (node (lf 96716463925156082222497824) (lf 1130531059214909452) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638241445) (lf 891790796242812942) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 140750776483888) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1171591) (lf 810737553325326360) (lf 8781695132953935151192) (lf 1171591)) (node (lf 1062952877763674276) (lf 131952938975276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 90170355744804) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909415) (lf 9002983966861419020308) (lf 909415) (lf 909415))) (node (node (lf 96217938911371) (lf 1135001675037114412) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 8264961087021922041886) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564253847) (lf 891820488761327684) (lf 14564253847) (lf 14564253847)) (node (lf 7986913337) (lf 130849266073632) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615985488019) (lf 112159850332176) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 9298059832039456702516) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 891789696731185164) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 8781541981979301953572) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 116558433779736) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 85221681004558) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1107963581577953294) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 1108019656671526960) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490069637) (lf 11677491246) (lf 9076870070726705397868) (lf 13490069637)) (node (lf 131403384971407) (lf 123157382692916) (lf 131403384971407) (lf 131403384971407)) (node (lf 794697) (lf 140754334023716) (lf 794697) (lf 794697)) (node (lf 7584210993) (lf 828744798566744086) (lf 7584210993) (lf 7584210993))) (node (node (lf 2214731789) (lf 918833290969448500) (lf 2214731789) (lf 2214731789)) (node (lf 65424633258007) (lf 9298167906335885885470) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385289) (lf 1130531063107223622) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 1062957271447273504) (lf 2072701) (lf 2072701))) (node (node (lf 48930482233365) (lf 6641602564839673528336) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548349) (lf 8265042170506912530496) (lf 1548349) (lf 1548349)) (node (lf 140752589652184) (lf 1062926485121531916) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326247) (lf 7305793449980110340134) (lf 3326247) (lf 3326247))) (node (node (lf 8412526040113556504708) (lf 7527046284777389129752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 137998641790996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789404873) (lf 8560262105793049591822) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309929) (lf 8781695115361749106744) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 8781623064364780814404) (lf 1335435)) (node (lf 15637880997) (lf 8265006119719660945432) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745221) (lf 1130534358420930582) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016824881924623630630988) (lf 7231862348601457147924) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000834017446539126980612) (lf 14228676692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678124) (lf 138551887888456) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1990867) (lf 107762541953072) (lf 1990867) (lf 1990867)) (node (lf 64329148440629) (lf 9076861016248450646038) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10182981059645284720644) (lf 1080976073842098252) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 35737953558553) (lf 8265060173910305767468) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 1130537662458789992) (lf 761883) (lf 761883)) (node (lf 141304224686273) (lf 140753058463776) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 18144022421519) (lf 8855247882485865283600) (lf 18144022421519) (lf 18144022421519)) (node (lf 516151) (lf 1130494775330652172) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 675618011578810382) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 140749836845104) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 819744752043212816) (lf 8707908146763358076998) (lf 10000375941)) (node (lf 59926403964965) (lf 116558836432926) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315497029) (lf 127553751547936) (lf 7315497029) (lf 7315497029)) (node (lf 139104127393965) (lf 9076626827968315326484) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603766799) (lf 1134996726899245086) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638464533) (lf 8264916051025648255006) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 17181925424) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 891803990382395424) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650343447) (lf 7526956208386795044880) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 8855392014166615818286) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 639588116121894924) (lf 1663131) (lf 1663131)) (node (lf 3383707) (lf 1098968476816900132) (lf 3383707) (lf 3383707))) (node (node (lf 35736342700049) (lf 8855355968876922372112) (lf 35736342700049) (lf 35736342700049)) (node (lf 11806208975238511067168) (lf 1130534357749841932) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443547845) (lf 1071934784021987342) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 1108004263508508720) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 878307490654584856) (lf 9076861052532334362712) (lf 10134610055)) (node (lf 1062952877763625100) (lf 105564793733166) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 1130511269615927332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436268774) (lf 9076861015148939018260) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 783705509597364358) (lf 819750794189783086) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 7822284265248361283614) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14966907031) (lf 1044942876092203076) (lf 14966907031) (lf 14966907031)) (node (lf 7852597337) (lf 882806686598234144) (lf 7852597337) (lf 7852597337))) (node (node (lf 10671546503) (lf 138548129792016) (lf 10671546503) (lf 10671546503)) (node (lf 2056381) (lf 9298167918430513791028) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 1098955282677235724) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 8707908128071660404772) (lf 3211553) (lf 3211553))) (node (node (lf 10773132750418740527108) (lf 6346391613663047041048) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 891797947900542990) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 8560117990604973473806) (lf 15638257863) (lf 15638257863)) (node (lf 3375457) (lf 8560172056890246201400) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253521) (lf 12080144436) (lf 1153056760375722092) (lf 1253521)) (node (lf 855780147877691534) (lf 109963377180726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794641) (lf 882796796832153638) (lf 794641) (lf 794641)) (node (lf 7584161841) (lf 140747555078166) (lf 7584161841) (lf 7584161841))) (node (node (lf 9731948684) (lf 1080962877555081268) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407855638) (lf 8264925065921484406828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287234073) (lf 1130534361642156102) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711436585126035516) (lf 140750642249760) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84628054252200188107210772) (lf 7527046280379342618640) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 9298113881832055013440) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 8560117989505461846028) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 8560181054193896308774) (lf 3457327) (lf 3457327))) (node (node (lf 10847144907794593103878) (lf 7084333434206809341976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 1044920335634071572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 9076861011850404134926) (lf 15638241481) (lf 15638241481)) (node (lf 3482023) (lf 8781713129760258621496) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p35169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26455151d3820e04d28e8c08b01bd473e04580daa39b022c05a51cb8de21ca26eac0fb1ba9472631f8724a38f122455150df832e437c2a0420f83a617ac10751c5875244e28dfc36304ad458e1ed85510aa60ffa2bbd163237d15d62bb85250ae91ece39186648f4b20a41aa87b30f49470e17f91c190461e564038794a37f27640d98a40a37b15f433049eba37a27ac0e281bb13c927ae8de89eb0372287a8dec1b3038206fc57051bb84ae097c11680b286131b4418484e4a3730c1c27251b787521982387c70f038a07044e851b58abe15ba8d9d1b3037e06e44e351b393a206cc51c51b1811602ca8d7c19b01653f1e04580dc9a7f03c407b80fb1a7d3efe7df8fc6a35b07541168026a35742541a0812ea3530bc410051a787520f1a8d2c0190b31419683286e10dbe3fca832d0070dca41928d1c5e50cbd3fbe36b86d51fdd46860e985e70b31467e21786029343087412a499ba33e2684351899aa33f1a9435389c28f0b20043c2519d8bea07fc8cdd0bf0fe146664058780a32f03e407d8d5ea32b005c00e80dca32732dc3698cbaa32308ac13f4c03999a0afc601518f895620543e8c8070fa146361ed842d22f300f41fe46998b321bcc34c85408f7f1efc201424f8b721a0c3818641049e114c8bc864296cf0cac1918b66a3170c8c77641e78392449c0f34811872a0ee239bc8110e6e1f842b35189902a201637587398e7220128c3c5490df10fa61e983e8a30b202c3df51838a5a14fc22c41e38392078a8c0ca8b147606d44e9517f80b2021a855c27f0cc51a561c086fa8967176c301424f849e1a0c2dc87030c86190439384b306ca443484a86ba89671c0c34187250ad615a439383870b7212cc22c853d0cca44348559103045645fa259c5b9089a1a5435c86bb096615041b390948d2b1bcc34a424f8d0616e438186430c821c9c39283870aa645e42b7824f0a6614d4332910d2156440c8bfc6bb059e0dd28bec3d30b4210741f4517b8e861d928bcc727070e199488690ab220608ac35d82d904a91a5634a8540a2ef0afc2d1803103c91e663b6880b0f3145d6115809101b534f607c80f31a7945ce35a870ca2e3041c09840bb82a215840d840b7816e003405d50c7875e431a8b4d1690acd45be2ab83ef08b145b60ca839d027e068a8aac195074203240d246b1872a4552355c6b10d5616628b5c3830c3a1bfa8b4c3bd22cf1f943f387ae835b065c0d6516593b606cc5215163838206ec4e3470f93b206fc54843d18ab61c3a09cc6f10e1a1c3c34985b90b3104ce099800f02710f3e1e88357079d458602383f8a2bf182c21d515d8e32456e84b87de8ea7201c3a94fc79f723e5c36e8fc69f7f456c7ca86db1f7d456e37286d91f3945662d181e29eeb0ad41ba4f719ee21b647ba4f898dca1b6c7c45157855a0c328aac37d0779454e1c6838f03ed1e763fe879ca2a30f6c0e88049004d453e2dd844f07fd453611582548e8f20343a34beb97da2fac2a0514b8b8601241fd47bb8fba1eea3b1c80d0ec51dae2ef9146821304241ba4045820e011416e81348e6b1cd43b54095833602528a4c09301b9451e1ee840aa28b17942f68280a2830f748a0513b83d6009a3abd13b0ead42de32682848f9342dc3e451438c0e197a8a0c5ed081544fe0e9820e821b04340b2513d820e059289dc81f0fbd04a60918129004d44e61158284a26f155c261513583a617b41075133893213223a1c8010e8544c61c483cc8e931ff43a4512f8d261ae2896c55308b144ae378870e8f6f20343db473b8e761f223bcc8130ef144a685187e0a24f1eec3ee8768a24b156c22f5123870e43ca890c7b7101a1fca88fc1970336037288ec6a507021bf288dc6070c85207640e881f0f1544661158280a22f17743015115845618f40f68256a22715f43685111a2221b7c3708ee2a2233b943718f0ca21f3bac78886e51e3544362c4858f0cbd442e2be857f0cbd44262f186d0a20f425c40751058c9e1c4a881c387078d44061c390ff86820f1a87ec33d212543ee1a382fea1f30c9c1dc4289862a0da414450f783aa075c1ba50f5a1e20eea879c22b04b543c61e08718a11f193c84750ef8dae1b5477150ed886e1502875c6f1071e18fc38850e98daa1b4c786473f8e7e1e4417f50e7a19e0eea872d0cf0771438e1a18ecaa1c307a41c58254a1bf043c0d650dd8f561e36409878ca1b70f7c1f08540a1b302bc0f9825ca1af0ab486950d586fa2a7a869c22b07160dd2868c3270d4a0ee437d90cfa1461eaa866c0c912d5432e4e981bf12a9432615482fea18f065c0a781aca18b16cc30150c38b7e0ff2860c761217f202c3b650bb819242ea85ec7170ccf0f041df46658cca161c33350bb8ca636fa071c0c121350386070801501c51ec641483b90e7b1cf43d850b98ca21b2c38a47eb8c9e1b2c389472f8e5e1fac2bd50b78ffe209285ac719216709bc858c8250eff1ffc3bf50af8ca21c62856c64f0e3142ae1d487268efb207c3be50a9820e009a853c197035d429624c84c4a147204c40850a180ae037284fc7a9213b207c3ab509b832a193c1d28719034a4266413875d8fce1d7284bc81f1039425619d9093870a0f1a848c38b04ad423e1cc8719211b0ef41e0c81d103e1ea21dfc3c1068a0efa845c195072e068a844c43508ad421e18f8393077d) (ReplayFast.packedGroup 6 0x37fc2308fcea2b31b9480147a7806a0fac0f284a30f4d11862e7915888b7116c2948460a537176402a9299a30a100a94bc5d900aa42fc94ad22103fd4a4e31c868aa52309ec2f3913ea2e745cc7c444b78fe61edc23a917c896b12dc25a528f80a6100a946c337078d4a2e1d383c8a513159c3c487e0a50f0ab416f528584661662941c111004d4a0625f83fea4ff161c320527d87560f3293dc4c10269050e0818142a4f310fc8be521f80a2487a93bc2db098149d61d483caa2b3444433f9158a4e7154c22b5271824a04427c4c02f1f1149be2d583ea9017202c1005253944a47d44f35249807a16d41fd52458a6215ca91ac3ab035148ce3428602a40f154c22c87cb8a6215ba3dcc7cb0f71480e14c908ea3eb157c0d5519d897e1d128cdc437012931866308c630a810a261d68288a2e744848875159a336443a7b8cf711ea610747a55143a21e168401987f30f6e0faa888c04d2491443e2d085f49fdf480c9074f89888245f27b8c417081e3d327afc5bb07f53d5e33f867d1ebd371e4068dc708ce3d5a734d10b0965372639183ce903f157c85348138bb6450a406c46508c63722403c18324a5200602a9206861317ac18440cb809a032a3ffc1bd1cd11ff62e7919c8fdf167492247ed80aa48d2127c607049d1f9e7c48f708fcb444488747dd80aa48ca3edc6d31fdd1f660e4915887db1bc48b941a5832a06920f0c1c903c1077e0e481de83cb07240f243e787a60f9a0fdc3d307d9069e0ca81a6834706540d141a1832a06820e5c1cb03f507fe0e581fe83fb072c0fe47d7883e47d23d0c7e70f411f563f387e48eab1f9c3aa44978fba125a3e1c7dd0f851d3e3ee874e8f8f1ffc3e3478f900e1e3a3c4c8130f111e1e40987868f47207c3d14791903e1e42399c7fd0e651f2e40087ca855720341554741901a1d022bdc7ef0af51f363f6857a8a471f6429147a38faa148a3d0c7db0a451e263eb8522892f1f3424b43558f460d523c3c7a106a90aae3c382aa8e671e2415540098e660022398c731001149b62c78642a3db141c8f6520f80aa483a174c3dd05d147860e891e08177065c05d515f87be457a1e8c6f107a145861ed9160a4d70ea4881515383a2454a8a7c3db229d04460cc8110846b075411a443b87be10ea845c1bd211507de0e881f687f30f6c1fc43ff87b60ffa307c6f50c1d1c36378870c8e171bc438542b983ae0ae20d5c197035506c60cb81b08353065c0d447118de21c421fdc3db07f50fde1ed83f6a26b019489a514b87b6452a875c55b21d549a61b483630619499e3658950a4cb1264271425f8cd6197a12cc25906b6097a931c113032549862129146a4bf17a48a351f5806647d292ec01d0161496e213925980ba495e2f29146a4ab181c32042d58b760b5286bc3ad21ad1e9e15d81348eef1e9c3bb5253807245c2928c5e323fe44228cec1cb04ca19d48ce524fa33617d2914c09301bd202e1ea92288f7f0f543f8880b0f7d47d61e985a123e9100e1ea8402a49b042c2a043eb87a60faa100c1cb0401487e0e585cf243d492e1c68374a42716e490951fd839647f2924c5cf2411491e2d085c90cea17d290dc6930b7e486a922c67b0be9490e25e8a270a361c7432552418bbe48fe2069146896b12d42a051ef80a247ba91ec557098948ee2ef840b87ba017420547f9901a1fe291cc76d054146660e59198885716d425d842a8f3f207c3cf8354a413072c90452378b62181c3408644a46b0f542ec922924670bbc9075231831a48be01c8086a45b1a4c36844cb87ba177c214840a898f131c29384caa4570e1c12a43fd87b60ff2914d203080546660ff82a30edb46643b6521f85de080216ac3db0086487a166c2d5059a0dd2189c313240646a60e591a8a44f181431052258b16488e2c68026a443098406f5203a4061f0a90fc45307f54876228844b0a81486e25f82db0d7d46a62eb91a8a4331a042ed866288570f6c21552178d02198a90ad1fb0c81484e34987030d7148461da832c8857011c215520f83961764100520d8bb619a2215c42b07f9482e25d9170a413098c0ff520787aa1764201520584c20392189c3d50625480e3ee8774a403178c884858f0cc147fe2c7866889a7134c2678540a3fb09940ff51fb8b1e1ae28bcc3d30b5612941f544eb87ba10948bc44e989d214bc275514180ca45028fcc50b23ef126427351f5894e0faa861c5bf097246323a2c3db2185175617d874486271754201431186220d8418951f3806e03f48e641438096067c0a15177839245da8f8c6b90562192a3a2c1cb23e1032e0e5826303fe032c3b888010e8947c62e78051040147be0e5810302d60bbc10081450ee61d363fe874c85d3018c20542e585d20d6417251ed8aa247ae2ae856ea3d305442b084e6a3cf3cbc75b82c51c3539a61cb91689c0338047098ee302d639a2700d1e71c1e05cc70051e782f205b473351e5820e04ba361c5510d7b144c2b7464b8d86160435e46478c9615fc32351e38aaa1c742b9477b8ffe1dea5bfc6a50d4e2dfa8f0c5c303ed477e3038660a3bb022c05851db8d261aea8ecc6690d1506be1ae83570abe06ba6fec5550e4d37ee04580b50aa646d47e34de3875a0c2a6efc597004d37760788dfb1bba377c36f8de29bf737f437286e11bf537f66fb86e31bf9475e27989d6a3ab)) (q (ReplayFast.packedGroup 6 0x43ca398c0ad08b5077e09590a482870534088402b8056050c7b2409d87524252015c02b20be3f3c0ec809d0e6203f46ca8259005a09043cd904b082a077c217906d0b4619fc3ec85cd0a5f1d8c3f985f483bf417c0158731013a03f40ec82591f9e3654120879b2096105479285650a5e2c6c74f807f03be05dc72f91ed100d1e6e02b842524ae1dac7e790770cee41b4345842116391d9e2f692608ebf11949584731813a37fc3988465209601743a4c46725691cc62128465209514be09d84e883bf4acc4fa409d805601fc04e41c78a5e15ba04ec09d1d3e417c398902f20be106c04e8e9f0056040407e8dff1e4a067c2b2808324a5040681781d91f9e365412c845b048211044fb409da05e00ac073905f1f9e016404e81011b2a03f46ff8f25083615940ef9003076a05ec3a4875f0f36071c0ce87bf1cbe060c3b347bf806a16bc69582bf0eef1ef439a81e48ecf479489e82bb05d60cb23a4c0350b5e1edc3b18d2b07d6079472f84a305761ddc8e941dfa05e417c20d81df042e3e2a0efcfcf08c2051e111906c82033f3c04e80350b5e417c12081e30ed21eec0808d2b07d6397c251818322e1040620d905e813b01d4015d05f1f9e040482581431eca00ac014803d007200dc8178e5f1b2a1044253824124c500ae82f81012096105482f802b0202412c0a1814720da3d9402c8fcf013a166c2d785ad205e41ec21787bf233a021c1fe8e5f02ce128c01887c103be1d9c3a4811e8f833c9482f82370482365423280fb0aca37fc6fd89b8813b051c8368f650f8a265c3e0902f020e00d472f8d2b0f7a1cd40f282bf01391f160a3906d1eca3f3c15d87c50306061472f82e5006216cc0f287610ed242fc3dd907f1a5640bc217821b02323e2c83b80550bb247f2695c4a707d51f1602c8087043610bc7c5902f00aa176401a81e525321d823e0c7c50f82086c4008f8a8eef060c0c28776932f3f3c21787bf132e25de07d8f248f8b01643db87630f8a40bc21787bf010e07940c180311cbd1f1601a83eb0946129c72f818302691efe02c842f010e088c0c18777a0060afc72f41479eca45642d184190b9a3f3c10b8f8b00aa19fc3df85f4828725dc82f41018056016482f8fcf020200a401e803b007200dc8178f651cbe36542538241028609043bb841f24c5050e2069262820300ac82f81431bfe0f7402c8fcf028e3e2c080840d084a10a4817906d0b42173c33f85f522e61fcc6ca87b701164a8c3eb8f651cbe074485447778ed641b20a3c0590bda451c10b900308524a920a1c02b20be02f4080842920da34ac3bb410180b2021c0c2900300964a92065c04d04c6173c8cc404b80b21daa015cfcf1d3e00ac6ca8037019637fc0258101209601740a1906d0852086c0438f8b02ce088c131900305de072c3b9874d256e051a0a1d05f0286173c3bbc7771f15050e080904b00ba3a7c0658dff009600ac6ca803720be3f3c3e28f8b04c607fc3b787730f6e1d34695808702ce48cc81781430316467483252338fae4a82695c40d25391f163bb905e8203040482f41439e4a050c72f4777842e4562080d2a91d3d032e0158d951d3e417c06581011f16085c10d92ac820310344bb8f650202412c2128429205e41b494f85cf25450406028808b00ae176420187c50eee4a52065d05f1d3e00ac6ca89771eca015c7e780cb2006085c1118f8b20da01442d184e908421ff495a40cb80ae00dc043816701163a7c37286e320da41ec83f821b0b663e2c02882ef01961dcc3ba874d0f86046483b85d3020234ac8a3904a9a57105420141018b1616340138101028904662ed9232819748840e5402b9d3e417c0158dff019604644bbc21d04424ab208ccd2b00ae025c7e78f6504b200b4120897d083640bc01e808702ce25dc8018223031641b472f87d909ee040c3b38749023125de0b3803d12ee4674371907a92ef0c5c7b28e5f02060afc4bb81df05ca1d9c2df874907fa128c08e52638b5e078c89383ea9a5734ac7e740cba0be3f3c0658d2b81ea3c92065c085081a3a7c7e780cb1f1634ac801821d04463d948369235805a09042d185cf0fb21d8c3f991e18cfe17d2695c31702e60bbc18889388197025c8f08fce8057025c74f905f1f9e0224075802b1a56067404280cb1f16478610b821320063d9412c8173048224ca065cfcf019617642e7904b085241b2695ce9f1f9e03ac792819f12911cc60b88f2480573f3c07580971d3e417c01584e900ba021c01d80391eca096472f824102da24ca04ec223200500ae7e780eb017a025c74f905f0056397c01c818b1e4a400c1da819f106e25ac4b4809d048b0e1c1e3836304b502767e780eb1d3e3c940cf83b512d21cc47b280bd1a560274122823b246a43f48f08221205e107c836523587220ea41d3896312ce099c17687a50e2920de2b081aa8e6303ac05e809703b2090412c809d92f648d44b0402b9f9e03ac0448e9f0096025c081802b24c608747b282590392090441b809d0e861cc295bc19f1e494a76212929ca56b495c83b52b38842105483692b1a476412a957c417081e41b4215902ea55b456483652ab80ba132a954c13b09de100427452a1a542397a953c7490ecd4a96372906ca54700d42d185f50fe61edc3b183e903c610f411b91f2a5431b940c59002a53f19fc7e7529da05e) (q (ReplayFast.packedGroup 6 0x6ec54d52e5953a4b8e1a08dc88f671e5c3d99298a5c315742878570a5bf1b2c27786ea8f671e5c1a08723153a0e9485692df0ca21eca96fd26b14c11ece39087b3153d4b5e3e5845c8f671ecc03f88250efe208485183a5070e4b5c4aa80bf052a09bc11383c704b60d8430892dc8f672084851926b070e0f1c1b083a725be2a5c05688270eba20943bf83a512aa29fc05f8295034e09c417787b31f314b7637f86fb0a9a1a7435292dca5af0d2496b8954a5bf153c30a911d0df21a7435192dd953229c496dc12b05c54b660308026a5af0a5405f826ea5ab16048f04b558d461a945aa47978f2e274a964c63722554b1e35191878d964acc95250fba54a1a8c41090a3230d1e5e0b381b7258e4b248c090fb0f2e2a6a969c3230d964a9435184fb25651e5e39183cd25520e9c6e483a514c229fc09f90c90f2e1d7496650c9862e0cec53886cb21914b4631c80ad04b543ee87d80ad153a2a6c2a983a50c9e03fc05e87191042209c851875d034e04fc53f855d23da48cc2b98a9914e21c8454f92cf8a9a447287dca9715362a7432783a50e322084411882721461e543ae92cf079e0f1c39083a7153e29fc2a78615027e0c8c36590fb0dfd4b3e1d28317259e1c8454f854f0c2a447437f8a71068e48cc53f813f0d960bfa967c3a5079a4aa41d38a6114fe04fc966c0c9034d4b2e16d864aa59306cc4aa52c7870e4602962c55f218d4b0e1c492a8a53f0ec494f52c1874a1c5c95fd09903494af632c8718a577428c88e52b985ce0da412b51bfa37e0f1a95bc54d0d461bf2841c6cb21054ad688386fca5671bac958c73910454abe3d08826a55b1f4425552a987520f32953c3a905094a961cf92a18d961c5a94ac55d25294a7e06a881ea53b15442b8529986820f3a94ac5070ae14a4606a8284a4df1ce440a525b8c3a2aca929c5e90815492e3628716a487205439c86ee9d2b37dc786819f1d2947f621d8540a3c3163c3205093865e424a8e6c4bd0c95467609d86c5061d45fe101827ea2c30e9c19b83caa2bf16bc6fd50a9926a0324498507f80be42a283dc5d903fd41de35f86b9055a492a836c0612521417e2b081aca097173c2d191e0a05f018c92b5003895249ba405c2eb10153f3e3358664961f170c58747a78b5e1e9a7c5c561214d3d9601f81369e4b168c6fd4e9f8b8601241ff4e5f874e43f2306c08f22bd08d630682349bff163c2bf86be9b2b168c2e486750a5e37ea587c04907f9265e26884cd0a81040608081e492fb12ec8b049778b5e0fa40f1843d046e47323a4c0472339183e2d68dfa8b3f174c8fe432d8b5e0fa20a3c4350c1d0476156830e82034a9c08e402b865a00dc0158101200606440a3904b00ba109c04380fd0e9237fa0a3c1012006167c2e681468b3f040480181471f9e167c4bb805b00ae3e2c6ff9111217e1fc43af4977865a00dc0158101200606444bb808701fa11946ff49778b3e0cb40158fcf085a40bc3af89970fe23e2c85f805508ca07fc6ff826101fa4742196c101200600ac7e78d95043a088c10b8f6520da3e2c120802d0fb21d84196840d084e4a6c825432d8202400c10b8f8b1f9e0cb474f8051044641b42e7821d1eca365401682410fb21d8485f92091bfe015c0ff826520ee1d8c3f9859f24ae412c3afc67f082e17d2196cd950202400c0158fcf043a088c10b8f6520da3e2c2d185cf1bf61d8c3f9867f0bea105c26b904a820300ac7e7907f086204041968d9501f208843af8f6504b23a7c12084d70f3225f4825803d081e40ba3afc13b1f9e0cb46ca80f9020241fc18b822104363d9412c8f8b062209041778978865b0404196802b20fe10c418b803704363e2c11087991d3e0c44177875f205e430c2da842b231a41ec72f82e50a2a0b0c0b58a0a8f33061c8bf475fa0fe08847b280350b5e0404015821b1f16417c18b8fcf02760bbc4fa83110ede1d8c58d81e51cbe0ca40c689771271040683f8fcf044201fc7b2875f1bfe03f46ca82591e4a09041da8799205e116c080844116260c8c1948b05161e48ce1d390948f3341fc015842b24851d7e015907f08621d7a196c02b20fe10c4196875f1bfd0cb6015907f0862417c7e78057246600dc07e821b010e48c479282211f16059c0c38e5f076a3d9474f82bf05de27d43cc832ca467365402b802b20fe10c47e7876b209648cc110807f1eca096428d8241005a128c921842b255e498c81752439e4a397c0ba89c8a46700ac83f843104423f3c6ca80f91eca0964120897d08ee260256ac19f15a944861f491210be941fe836802b0dc241ec861902f1f9e417c33f841d221e45cc3f88d9520fe109c82589971f1611846ff91d380ae03f40459296932f10747e7867f22e6265c6ca507fa0fe3d948e982131f15474e7e7802b0dc241ec861902f20be107433f91731b2a00dc88787f1217e11844fa8dff1d3e456602b80fd030e021a83fd05f1f9e00ac370907b218640bc20e867f221e1fcc3b1907f0b3e45dc01a81e51cbe0aec194818d2485417e015905f20da17242e6907724b6412a82fc02b0862086c7c585d90ba6412c92c90769bf700b412081e2963700cc15f81e493eb014417782008b3f00ac2d0859f205e430c83d49979f9e19fc2e684651bfe4a8c1098f64900f0ab41d6830e8f8b149427347c1a28e1794345479b8716) (ReplayFast.packedGroup 6 0x31ac01e8ce3177234946219241083a345a920d397191a00ec6358bb91a4a4904621c1971b2a345c214879118854e9604480eb013d4e5e1ae836f04b632349cb8247007a4e9461a80f500ea252a9d2c52d0a7e00f422f93a4a72f00a429f835d0a5a0dac01e803b0072117c5d4939317324ea45da939700f2088c4fb8ba505be0ca458253a98fb21da43dd9278a74f1d8c3c153a5848e11145285393a74a4e4c5dc53a58482091c6354c91a74a099c1318c90a74b14fc29a852d0a762f4c9d1c26517d54e7e0cd819701c932361ae836f04b614fc2968c8d195e2e849cf845d18ae09242219398a73f2e84657853f033214b40cd81d122a2009c22f8c9f088a226263fcc7f04c62f6a646cc8d0a7e0664296819b273e090c1238b9903a24544013845f17520f745d6939708ca103c5c789152743020c88f539f86ba0dbc12d9394a73b0e5c1dd53998332066c46588cd004d4e560cc819b10e221cc0134c8d8332066c5dc8c8d004e0744635824106ba0dbc12d8870991b0d741b7825b272a32345dc819b032e0f6c1ee8ce319f200bc2ec8055273231ac12085af03c64e743b05399a732088468b539da17e48240ff920517cd4e6664683dd19f20f6c67185a127321eec7c453998bb21fdc3af53958332066c0e98027272a2ee49cc821318d54e661208872a72b4e649ca539b8a5e1f629ccc52d0a7e0f6c22f8243119a4e5e221843f17514e569ca824710e54e561098b98a727090c5cc43ed8ab20e341f65367838a4d9a312c6250c6216629c8c5bb0b7213029c7c54921ce1bfa9c6c7950f594e2e0ea81d304fd4e260e1892ea70f05640af8026a70b18d42ad84990a120fbc9b684c121121aaa9c1c231050918be1ed83df08ad188e31786230b314e0635686b30b314dfe952915b0acd4dce11480c326e54df61d7856102c206b29bdc5890afa1afa9bcc3af029e06a29bbc56102a206aa9bac56102a206b29b9c28d07464dc632c90b4a6df0ebc0ae81a8a6db17dc20284328a6314dc29884e6a6d706943abc7570acd4da64a99367837628e28c0c3ab0e552cee10182828f231e4459d9180a6cb182421d5343874a4d0a8f8d1f105bd4d8e1bd828b26c50a1e2e081f685070a1c1b18282a6c708a4126535f8c6a115a59dc791167628ea9a7c20306212d1e1938321168d4cfe1d69305840649a69348280a5e31c5c958832725e12cee03f8b3aa5df196413752dd8aba143c2b74b3ba60a2a2a3cbc6a50d4e2e1a3c8c79714761e4496e8b3aa5db15549a752e587520a025b7c54922392cee527834116764b9454e933b16de0e145384b6f86824a341e3836114e22a6c9a98a9f14fe1524952882121464adc37e92ed15312cee97283a515364bbc9b0837f032a2cec59c8229251a4d045b64b3ba6c20d0499d928d074a0dfc0ca8b6f25424d04410882304521e343ca8739267e2cea5b7cb6f1656152488e880f212e19649ad535d89420442977c2bb06820d641ab8389153e15241d292ef223a29fc40790970e2e1b149ae5357871244aa993c3890e420f3296ec79114761e5c96e8a4e87970e1419e83caa5bb4a649af9357264e1c8441090a326c6185c1c18341078e0d8496e5363a6c24d3459d53618682469a9afc35906ae0ddc1c4838506822a7c30b8a710d4a0e9437d880f212e1c5c95286c514fe4d760aa830ea6b70e9438c5357a6ae0d041c4866b26b31c941e75357949e0d048d38a61269b0e8414782290ca24d3438c5355874242ba9a9c383153d4d461d490fca69f1c84895534b8a9e1bfa9a0c6cb05521e9438b47918f2228ec3cb83a52682293c9a58a9f07121c84954864f14c242b4114828f269b0324859534ba6820e0c993882121464adc9a3d1ed15314b1e84b9326a1930e141e54a29870a4aa23c8ca9d14761e5c9a087230aea37242778317268e150c2aa855126960cbc53f879114524b1c5114791862e0e9409f8a4f153e1b2c1c1879121914d2e53881330c96274c54f8a990d4a4d2608b8e62a68f28ec9a08723266d4d1637592b10e2d4d0e84c81a6a16f02f485b534193a606dc54d43558f2a0d5294ac55125294cfe154839f0d4a0c7436582c70dd20bf40ec85f103f2089299ec5e30cc14cee38f83cea6730cf41e7516b8a9e45aa99bc55d0ae54cd61058de2a6670e641dc533187321c5a3cbc79714754a361d3928c8f231e4c3ca87912146208c40186ff0e2a1bb4308864d0be21a22997c335078d4cb698a87dea6571b2c37552c9871e4b22994c5530add4c860549320a64f0e94856532588e62a5a975c2ad25d54c8e2f08602a643028c013531f855a0b8a96bc0ad0c7e4b5a98ec53108b94c6e2dd83fca1cb439437e53198d8a04ec188530f85521aa43c747978f2e4c3c8c05317901e4c5684b92a4a4df1534375926f0df94c4e86786fea61f01fc982930ea62314dc22e530f8f2e2a2a986c2a90f1d4c2e0fc82fc8f1f0e043c753098a1e15d2964c55525914c1e365871725621ba2982c1b912a94c0e2a8851523d54c0624e8110a5ff1cf440452c98e3a4b22973c71d0ae91ece407911c8f1f0b243c788150df91e5e3d992e70f2e4bf603f8954a5f707a497b92f98e06095a97bc1e905c14bd61c392a8a5e7126427252f18d4e1baa977d2a51042428c54d8549223a29c2976c12b0d3a0b8a975c1e905bd4ba60f48256a5cf)))) (q (q (ReplayFast.packedGroup 6 0x26641ae836f04aa20345ce8c53010640ba629c53f0a6a14b429d8bad048231825cec07527292636406835d06de266412a830708be0d9413f8b9d131a32445e98bff005a09046298f250eca1da43a187bb19123e2463f4c8981f216ec01e8bbd106a020c1fd843d274a2f7c01e922524c1314e5f1826319112ffe6298263179d2f4e3039218931b0d941b7827f10ea0c1c5ce80f906ca0dbc13f880d0a7e0664296819b177a11649cf898d004d2ef60cc819b07b600f40134b9d86ca0dbc13f880d060e2eb45ce8b8f01e6098c1ee8199033626349128027228e020c41c498d8a7e14b401e845900ea2634237807d131520365de93a906ca0dbc5de827f0a7e2f4c1ae899904aa0c1c22f852d101a2ffc22c93ab0882347465c82411a2e2c6268ecd1d27312ffe1b2836f04fe203407c8199033600f491280270b262ffc3348c909a3b090465cc465179d2ffe41c808311c920360cc819b081e4eac01e9225004e164c5ff921719222304120880c977b2f4c1ae836f13320954183845f177a2f1465c904b1a3a105c8bec40f19bd347607c8d1d00fa01d44aa4d1d8332066c68e8026a09706640cd803d004e2ffc68ed3a1032e1e444648241184d2ffe1ae836b081a105c20a931b18ce342425c84bb048234745ff82e7058a230a65cc45f06ba0dbc4cc82550b62490491b8681233e460a5e2c36f06ca32e25dec401173a2e645de9183178a2ed4217927724352f162ec80550336065c20b917d20952ef60cc819b23be2ea42dd803d004e164c2318645177a1a0c5e251df8bb201540cd8197081e118c5de9237176a19fc887917d8fe242fc90281fe97a70d741b7899904aa0c1c22f853f0a6a0d9429683db0b06164422c86450cd62f4c5d48b9d1732103c02a85d9006a118c5de92370d062ed488787f30fe21edc3b190bf22fa1f640ff828b08e20f342b9890e97a72f4c1ae836f1332095429f852d07b6116400983070336065c06e939523be4eb61208c5ca3bf1104207808312292f4e2c8835d06de266412a845f0b0614fc29683db08b21914335830706ca09fc9d493ad192248dc5e94999860e117c29f836f03320d94296819b03a2454401d8459244a009c9cf899904fe4ea49d68c9123be19ac3408bd3a75e11945e953af8bb2098c5ed840f22e62f8a9d6c8e708824eae2328bdaa75311945c74999833606648a8853f0a5a11640e8803b004e4e7c183819713322ea4207911f172a330604187909333066c0cc81d10076009c8a88999043a30d41ae8365078e33041da888ca73f0f745d6899919ad4e5e26484a9113d486e90d8bac8e831d0404f52778b621a04259521b88c62ef28bdc2550c8d377e3c88b9499a7090457e4cb985024e7a655c3b519a5329e1ae8365078d26d6653898312f60a3c4da498385160a4c4c14ca792ea264c14c8988993745ec04f4c798f2230fa635c0550ff9310e02391e49237181c8d04307923632ac62183070dca326a183cc43123632ac0cb8307084230bc431c0850f210c1e621891b195606640cb886302ca0c1c9cb48639886303c6358c7909de0664296853b0336327c6538bf50986129c0b6886510c6009a653c1990a5a14ec0989277025d31e6607891b1956310c635819903360f6c01386d9197221340b68bf524361b7c65a4c6b9886246c655845f042e31e4653841f18d5329e2e78ca709de0dbc1ae852d0a761b6465c8ddf0bea19ac36f8cb5197a16e4349870324261aec09682d9098609541fa86469bbf1fcc3db8ddea72f1b6465c4305860a1b426efc03d0072327c3eb8bf49887246c6558c431bbe00f420e8c9e9bbf310c5d0853f0a5a00f464f8459088201f454b4ca78b42168c64f804918ad310e6218ca6991b06640cd85951bbd310e48d8cab1742117c1b7819906ba066c621802703a2074c2c2859304aa315c63c802d0b46173c9cb8c8d275217d43f9876303ca463425d84b917ea0b1465a53a98b0a103420b83fd194612e426a8cb50da632e2646c45f123632ac0cd81991886009c2c2859306ba0dbc0e8825503a631e42e793970be6065c2168c8ca72f2e8429f852d193e116420e91730cd61912621cba10a7e14b41ed8c9f08b22666220889892372e8422f853f033214b40cd89991886009c1ed83dd193e328c22c8441081e245448d8431194d246e1ed8c9f0b2216c4296853b09de32f434386410e0632d426084a512354e4e162887c988707441ae836f04aa164c4cc922508be16c462186010c8a10bc8c14c438b62310a912c19903364892920c36f06ca066c0cb85db0bc20a040724caf8b0e19224ccc03d08be16c429f836f06ba14b44cc86810c0e00ec12a8cae933300f464f803900762662657c4590c8926665d091830882315c5fa836f06ba0d941b5819b032e01d410d82230502326c16f80db057e2f5c07689989887310c3014c8d8f2230ba621c6871979117e6468c4308be31ae01e8c9e88bf310c5d08caf191a117c124803b18ad117e296853f07c6117c6218ba1195e11141ae836f04b62942621cc8d06ba0dbc12d853f0a5a4e5c5dc803d08be338c01d9393188631ac68bc07712ff03e44bf4c6b99f211042078b1898874e5c1ae836f04b6323401e8ce300764e4c296853f08be2ee46218c6b17ce03ac92b807712ff11044bf4c6b8336065c817807701b9310e9cb8c8d0076) (ReplayFast.packedGroup 6 0xdf495b4bb986c60d5c31c825a889f18fc1e844498082094c0fb43038892113c2a0430186060d341804ba98f6e1d8c3d34b99808e4a024c6c42f247525fe01a85af07d5245e2dc9214907706dc4ad480d858a079231ec2bb0c950dae92781fe80cb01941b5862d80ae32aa1b5c04306d601943168069081a2ee4183922505aa451c31e8cf10836335a31ec40f082a336a316c06517720dac0cc85350a5a066c0cb80690ade020c3c88bcb0c5a009c1ee8c5d122d18b60cb8791185e2f2c1b281d3271623941318c2a80cb2ee402181990336203418391af08a601940e9802707ba086c3164065901a0c1c0cb8fc7101a0c1c5dc80431bbe019420691af08a6315c0cd80b1046e10f41b7819906ca09fc4bf863d17fe20e441d80268c7b01942068043177220341838ddf235e10f4229819b016208dc62b897f2306066431e8bd707ba10a466f80270cfe21224bfcbdb17ae2f3a406c07100cb0dac29a853b00ca2034183406597720dac29a853b00ca4894406c05d00b2139231ec19b016208dc8d7843d17ae32c2032c0431772066c05891af0c7a0b546ef915f06d6066429a852d131a2e6464680870c5a0f740328027044a0cfc1a0856f0d7625fc6248c3f0dbe30f2316d1af0086066c058862d046e10f46ef918306d6203462b8ba918ce337c5ebc5af193d2e665dc91af0086066c058862d2306017402d8057215632424c6c0431772460c8d7819b016218f4301497f92fe22821b5c36b00ba109c5dc8c7e91c702b432044b3810e0644112436b8966238c021819706d60c1c16a8b990f2230e42328cb917950dae5dc84b311c6010c1b7835d06ca0dac0cb805b00ae09fc5eb898d19062f7c88882630cfe03cc3b88be70f0a2e6415085bb2186463416a823718a612ec0fb821d05c5263647184b300ae065c63c8417131931e647184b317ae0d9402d836f00ae09fc0cb841701e62f9e0348be3a19a262a5ebc057194611945eb498d8f222f2a259c4b319ea238c0218cbd032e0c1c16a8be718f1238e25988e3085a2ee44c68cf5197a119465c8be2997b015c2328be2931b32f4041898c9bbf066c6ef498d8086066c4c68ddf84a602c265ec98d081a010c1b7853506ca14ec0cd8083016202cc3168c571752016c02b8059192209fc99e84ec99634eac66b4ba9833602cc21e80b1046e06649128ba9004e32c42d08c9f0cfe212c88f8bce996319fc425911f17b52ea688f8ba8993f00d46ef4c5798ae327c01a904a9753074c8558ba891c7238c4c6c071060d238e02180370106460a259c431008616c4471932311c6010c2d884b3131a01a4648c36f06ca0a048b94bdb81e62f6a5e7c0f3179d2f1601a85af03c5263618380370086238c2d892250c05238e02186810d0e32f410d8bc511c6328c658846b17ad238e5e2836f06ca0a04183819906ba066c6488037079a088c4c688e111c6009a65ec043001632f40349183833602c48bec639016532f602180e906ca1a1c1ae806904460f244a9898d197945ce0cb80e1175142ae1b783652155457e0cd80b322a318fc058512780364692825c043033602cc058843d046e094c62b85af1bbf0fa489381e29a4b06f44e34b1b8b5e2c6a68ec94f022e24ba68bc00b223d34262e685a10ebd33f62d083e899f3181c341866099c705540c9497f832e4d9c4bf4cb9a23e32ae07e830697cf45f467a4bb9801600dc1834843a36624ba080c5ad058a040222fc36f06ba066c05980b70082095a021ccab17ce010c2328cf88087210c22f8bb90086109402e8c7e80cb06640cd81d300ca009a421c8430a5a14fc22b845f17720dbc1ae819b006e095c05c4cab9086117c5dc836f06ba095c07e853f0a5a066c05b80b10086115a421c45f177214fc0cc852d03360104421915108ae46bc07e845f1772066c020819910860744655484380ba33e402b88429957009c1ee8cf9108711945f3445f90862f9c04b845e9913174c3398bbd883a45ca421c53f0a5a025c22e8199033603b423384651a4a33e41ee85e500ba2ef48a38ce3088201f4013808310852ef602e803d177a10942c283fa98ff48948a34c5d832e119423b87911871117e02b845e97d7002c0724ba580c203924bfc197174a065c4bf4bb5a13e0eea5d4cba908ce119467e4bad911221340e188a0975314fc29a852d0a762fac2318bde974b25240de895a97434a9484c916c973b3c945cad3a705412e3e13292390b3d03a65ca8307171e2e84074805717ad2e3e07a80ef00ae2e3a5cac307185e2e54075805717952e4601a85af1752457a4bfd369136520364bf880d0826107c678497f99ae337c20c8cda901b33d42088d08860f14fc296880d03a62ef422c830706de06641ae819b172203e410d821304aa2e941ee802700ea01f44aa897f083a2e744a5497f99be319c120897e974b2e9466f8c6719ea110401782410b5e078c2078ba9a24e0fa25d2c53f0a6a14b429d867f17322e947c491730f7a173439a8f2518c12e9666b8c5d0b9a14be79285a30a5d2e6620b841d19ad2e4640681d3177a2ea418381970436085c1098bb5174a2e6420e8b9100fa377a5c8c0350b4210740cc819b004e0f745d685cd0ebe1fcc3db876307d607948bb84a3057604dc5c84b9da75a2ea24c6ccab189d20364c68bc5131a203488f4999884a40ba406c98d060e)) (q (ReplayFast.packedGroup 6 0x367c9e58164a42b49240d491d1242a4382924d3bd03d20e2c9e585612492429a9dec1e9071600e401b93eaa4934e1c8d6924896ef177402d93f3043644d41c583c716ca2ccc073808516ee4dd45709175017e36dc6e18dbb1b660bcc20c8d9f030e36e22eec38b078e243448781e9044a4ffc5b282ad061a0c2c7f882df0bba4f2c02c86930b6600e4013859903364ef29ffc38b078e2ccc0f4822501ce4ffc50f83231d963aec14a826304ca2e046d98ee90d02180402b93e1280300dc04353ff87160f1c042847b16ed4ff62ee86d0a7f7003406d53f9965a2dcc56b93f187424fc29fbc03704a94fbe115827f223202f432693ef03494fd61d590948cdb3ef47dc866d1f754fce02d820ea7e3194491b93efa1324d6a9e8c3b327a10b5e16b825483eb18cc0fa53ed827e0bfa9f5d0e106d20b7a9edc13b06294f469e1829d155e4f0c9ed93d127d30eb4115838b03d20cc4101825722321a0411253db95624f6c115838b11d22764974837d0c2218e496c86ff10361cf454293e787260c7c1dd53dba7864f461488a66945f423c51753cb855e041c16f53a186d20b9a975c37d0df94a868e58c50a497084c13f4f9f84560e3431b871105b2095a474c8e9278a23a47cf831706660e6497593ca9f3f23a47cf93cf07320ef43d4909d212e4a84156924b27413e7e4748f9ea79f0dec52a4f9f94ce31e69b98a5491d30cfc7cf829d155e3e7c63c838d01ce4f4407393cf0c6e0a441c681e917b64f8412b82df27b602bc05381d5024223a403680269f3f0cfc7cf93ab8e563b727cfcc790c6e3e7c0938121071a07a40368257114a46b2975c7a9212e4a869508a849f3f31e41c692eb27ce08ac63c838d03d20b9412b870327563e7a9f3cc79071a07a416f8bdb150a0c841cc83bf0f52425c53390b9155d2f6e31b8bdaa7cb05440c953e382560b929f0c1e904b131e663c8ab0a7bf0ccc67153dd8c7209629edc22b27b30e3497d53d78e563bba9eac1ef05bd4f4e1018be6a7a30f449e7c38d03d218dc8dd8bdb279b049c16f53cb876e29521e8c63507a14f1e31c825698f30cfc63c53c38e523b720c4c18903594d2e1cb91de880f460c414411f8e521a4208dc153080e13a2001c11f0006046a63ccc7926960df41cc93c3055a0eb49e383bd052e080c641830d17ce04ec3628abf2793323484c81a2a78f0eb43d4909d212e4f1c520919d991a46740d153c78f52425c92553c398f24f0c9e2c29714a94f0e1cc837d077a1ea484b92a515094da659d82810462037296bc1d725ad31e663c93c326d131e663c934aa76f0e649db4c79871631e415681e91906060c16f50b7a6b642dc0d24c79873208ac1c5837d03d2095c30886390c4e18cc03292d90dfe203c40d873d150a0eec45288a118f2319c1d88a40a6d34d2c9e28c3126d1492e1d6814f24960c3a9e2ca8506423b2a9e1c29d155d4c76292931ca7830d8416f53bf8c7246c29b4cc2f21ad4d2e533934b26d14ef637a822f06e94d2e1ca829106fa0ef43d4909d212e4ef490c934aa77b0ab41d7814f061e1b1432c8714a7770bd413553b98c9a1a2a9b4ca850dee1ca49b453b7901e206c9dacc7923054d2e0d28a4096834d2c5a053b3817e299a9d8c69d1fe105260a49300a75f07a411253ada1461bfa869c199055e434a976c0d925d949be35184fb24dd4eae1908a84a753429c0459208a74b1ae417153a1a3be29029cfc32b0642285a9ccc55724094e561f7845aa71f427c0d25389a70e06b29b4c3211ddd4d2e05f8af4a67b0a4414e8b40a64700fc098530786d20d6c1b79280a5ef0da41ad82e0a5db035c01347558eaa1eba96cc54f15454b5e1578026a573155c1f7913109814a16049808b08b14a0687b928506e949de0608ad6a4c70e5c1c98ad6a49f0a4414b8afe9a7b0e5492740ed9a7a35440768db0a2eb45d48e790e0a49f0e4c596524981164382920c2b106e948e61ed83dd086548de05f81a4a4370dd487b822f0b3146961c591a4a433030c0608ac8a42f2ed48b65215845a037a904c1ad214e017c06f520587de115a8efc0c103492c9614e82971649469612b82cb85960dd28cfc2910d61460e39e83baa2ff18043455173872e06928afc3af06e9456e1c581e9257144c629b8456a1a318549a541f5871607d4866c22b04ad42be32d865d0b3142ae1cf9306a0f70df49c750658aaa4b5a3afc5cd0ebd118620e8460a0970e8c857483b836620ea406c5ad1019260e1488982a00707149c44ff187164bda6efc03524c534ae0198d2a99f30134904449787b2125a399c1cf0e650aae0e782aa865b00d41964cf58bc633e2678c05520f5337e019900299b70eac40f4cd786fa434265ed0650da61b6c36c8ff0889316f42244b998b7e2e6265cc38925d932c6217924899470e9484e9097194532ae1d59374994732340d186c50276139a64fc55f0a2a15c2648c80f1036427484b873d034a4d6c13386b0991b0e9438b4c838406378a63fc5530ad90ede1bd8297076d31e684e909703460bcc38b4c6798ce166437982b121a5319e103865d22312ece19583be97632ecc5d8854098bb425c38c4c5786c60d5c12b4c5385262042624c71f226130f62af87230ae530ae2b3915b0e2d2ffe1d6917e97cf053c1d7830a97bf429c3c84bdb86d20d649744bcf85020a1404592d89797) (q (ReplayFast.packedGroup 6 0x9dc11a50b786b60f1a83bc20b04fd0d3e159837484e3427484b919d06d228b2136c271069e09b263cc5b704b12e161f985c4964b1e341634a2f87260eea516c3a5216d23a6154882110461e343ca873905920bfc0b686ea917315f435d45dd8b661aea1e5c01f002202ca167d3cb0e5503a616785dd01d222e419783ca91731774167923315224f3c0748b25288a4f5c1958a2e81d30b3c1988a2d18f20b3c1d6838d0de21774073907711d24f2c35686b301d243dc9be8203075a0ab445c90af266a4da2474c0e70bba31e451682cf11d241dc5b983ad23aa512c1018d5128764df41958b84a0ef0eb4156838d0de202dc9e586b50d5a1acca289427001641dc88f8bfe91d331e45168b7311d12c8e05b8d62859f4bec2ee9425273e0b3c5928a91077e0f0494042cfa5f60b3c516838d0bba2c8c9e591d51aa24f145484b23a5f65094a1093ab273e0b3c51685dd0d3a1ad438182d928ae516c1df8d511daa3a943d682490e722c8aa10d2fb284a4e7c516838d0bba512c9e58a9128b63b2a9d5c2cf284228b2940c399215a2aba167d2fb0bba0b3c1e5cb2527550b3e97d9425273e039c2ee9453016e31e41e583b1145a0e34378819721ee4f2c31a869d0d6a1ab43599457215e516ca1882cf28ba4a02a18d42525f64e7c765542591d24bee19d8c79145a0e341e583b1078d0f2e1e5944d273e1774a18946124c60edc520942525f61ea2a30d44d15212dce1d48c48879723a45168c7907520f2c38f8b72a8bf0e64856545d8bf21a2aa2dc29716221b2c591880328b3425c9984b23962227e43658b22a8af287c5becb7d16ca13ec8c350bd87261b2c85e53d3867e4f4a8bac00b026122e68ba88b8a8ab0a1414080611f8d2dce52080c116e5514e010801301615146a1380b103360dd29e6c1ef279951261d281a2a88f0e3435a85590e2151061d281a4945b28b4558541f87ea04b489b4a2d945a507c39494491db928b65168331283e177451683172881507e19d8a2da88e507c51694471521513e6aa8d570826356aa26c33b288d2e168ba8ae0945b0a5c9e14a25944a140c27d8b84944b28b427b8a24a897039c05b91d51aa5512614b8a90a73f4e7c548544798f2469e1c291a6a88b23a487e8c79075223a2a21c5b70b660b925c0c22105c92c965928b1505362e02a20cb1516220df4a1fc399077650f61e092a4a877287c14b89f8a1430a041418231214150e632680bd050550de2848499286b0fbc89b53ffa7fe2d92a19c1d503a60a029b4c20326d14cd6105933500be0a0a95fd35b074a4afaa18c9f9157e2e84588542f8b7a190aa16c207050509d613a8de2a8571264284855707de1302a14c5870c8505760ae8157004d4f4e15693d285ef0e7c64682f7034549063799240a84f0da411880b127ab00fc9ea54258d962a12a11c00b01bd50861c685dd07a247546b1541f8bba29528ead1d514a908d60488234a83b2a145d08a40a8371a4c88986b8a833126426484c50a120b52a0bc4a10a812c8e34e86b50dd613ec591541586f60ef2a09c13b03f20c2a0bfc75b0ea605fa8cec3a5213a425c8ce540385be1704171515f855a457a927d24f28062ccaa08c54f0c2a1c02a07c383256d5036413871aa817089402d913ea8130e948ef5407807204c29e5c55b2795500e148828d16294f2e31a8710a647038c56452fba12e323263cca670bba31e2977c39907794a4e02f8164a38f433c1de51bb8746030c97750b38ca20e8c859904aa2b70e8c137c65104dd421e2b08161036120162f486d08bf70eac87e45dd8bba17ec87588050c6e471a5edc29d077d201607385fb0bba43ac0f4838b22b6501c9f045fba5f617742fd86370e062a44557829d1db917ee1c581e9219a500c2fd8331062e177435a869d279627645548a67150a13ec14890870d9620143d645fb8bba0e2c8dd844f01ce4bec9e5872b0d661ab435a81e907162f6c9f082df04ae02bc99181d5045e009400b93810bf617e48d09292a377039c0f4838b27c200dc8dd51c7a38e2abaa03c03f23755016395912aa8074bec54853ff9b762b822fbc5f70d154f4602b805b04fd4f2e97d88e991d22a42168c36905a2095a97dc38b0bba0cec97d83c68bf708942fd8086a5f70cec1c5836106c64bec1e753c98de20e2c8d282570a5a0b6438850b9873642e29acc58b0b22197a5b9d2c10d962dca0f9c38b03e64fda90cc38b0d6618ec3855175874a0ab418693eb20171b1409d93c897331c7c31b86888bbb4f442ee8b9907520ec457083ad16ca36ee36580c1258136b6365900a97334f2c19d93590bba0e9c9ff913507560d8c1b0838b046e039c0f48ff104ae0b7c31c85b917320f3c343805b22ea44fc2c492190d7236ec6db8dad1b6a128c20b8ddea7ff17741b1838b26b207a412b93f3844a1a1c1e7527781e63b2a8bac05722e917769e885dd15212dce56b8b7324ee426a2eec33b0bb94fbe1d293ee8bbb49ac2ee53eb855a0c2a2eec5dd27974f4454845dd867617728bed17d04a94ef60d6805f214d492675c8db104d23b5a90ac6b905c1367e02c816496ef17e42cc490f8d964b02486c36904a917769e8838b121a177410483c71666039c10d937d15c245d405f8dbb1b661b6c960490d87160f1c5b281e90bba2ccc486890f01ce016c5bb8a1f242a2b848ba80bf027e) (ReplayFast.packedGroup 6 0x54fe09f839d0ead54f6390870ca14b154428390a4aa770a64a0a553986fa159c61587e10fd2428c39e92eb0dae0eea96dc2ad06664b6a8c4d18925d554de1c3928caa6b0e2438f83d0aa670c641dc55238ac61caaa8cc47d12b918a62a28959105a20c4a91951908fa11dc4ae938512a9051e3148146a23f0de488f552f8e56113a3d2c2290f4a412aa39c3a5034d34fe1d18c2a81db34fc0764277867209da0a4c12302914b662a492d8a57b0e8c95e4c9f8aa2327a406c03110194d061b780650c220d7412d4977806a25da5e7d433179d31761cf8c5ca5e30e7c9a0515d87324bc27dec19928e53e1e43781b710a132461ca8c909ed745742b34dd3aa5e02e26e6cf6b1b9a37e41328dd29ed73e1c7de8f6aaa630e0c37e552f803a04c2a96c549116154ae9db916aa9c7538c44453ad86fa4eb20a1c4f3147d04860908142aa53227c35188b0aa4f16fc1ff54c7802a002c05844f189e2531aa92c38d0e2102d61b0835705c1003e00e800f0169042e0858130aa170744a8555238a92257aa90c549153d547e243848d152d54769bf89669077158c41d551b89fa546a938c49d24e1546e280893caa33151c4ab5503aa064dfc4d2515f832e457aa8bc637288d531ea63893caa2b0f842ca858b0da2138aa7ec26529f9544e24695118906255aa87c3e10b2a162ca86c6d109d9542e0ea8256a5df0df49775509961e116a278c4ff09e22502a83c61100c9050e2508142aa0b54145268291148d541614b828d14bd540e2419501a6fe269a8fdc5b923f61922a7fc5b30b6e0b82a7ec5d3233153ee2da83fca9f30cec39454f7a2521bf241dc5771076158c2bb8948907720ec49742d187160b42a7ad37f12a153ce1c693810e2153c62ad8456a9df53749ce54ed8156009a938c2af24e153ae2c285930c91050e1578142995f15f465754e98d6e0b82a73c5490a8e2a9a4e0c5490a8e2702a72ca8b038a255290dc38b2435538e0de886aa9c315242a28aac9a4b3494a708a391a4b070c69254e1836e2742a6fc5bb07ed47c61c591f0a9bb0dec1be8a58a507062c0c292828eaf1d5c0d1538f813228f2169c397271d0b2e16982caa9b7158c801870f12a5536626c81aca9af017c03093eaa9ab4d9c4a981bd1291262e27e898aa75f0cfc9d74ec384ce098c76154d3a19e0efa4dbc4f309fa26da7c3c26704c63e1a7dec2691f7953462c4857d0d7148560e881d72429533e28084f313d1471e1be91c725d548562cb85852429439e5e5837d21cd5336851916a9e773cec55a829112c13cee145829712c535ce6b982491e75532e28094ca8d630e5435894151585532e2798a1ca8070e5c9b553a5a8064e92a64c3211271531e27a89b6a98b0c8c4d14a2da12e427411583ad1459530e00b800b026d1256362849509d953068ff82a927f21e4a8e0c2ff238242e2a5fc499194552f688386fe96831a745a054bb85524fe23adc39d0eb52e2e2e086ba96bb2d745c58b5e96bb1a945ae54b5866a0cec15c54b3a91252cc2cc53fb80ae4fec0435293a96a4a4aa18d431292e2d42a11c00d284552e60c281aca96f003400580dca96b007400b80daa967449c01080daa96308940428602a95f065452054ad817a4de2a55d3150f6509de0a58276a9532a440dc8a40a94f0df418c92cf294b433c40850b1a1724ac4376426da16209b2864c33b21914e262b09388a46f0e8c91b54a38ac247da138c3ad04e12d763518b5ca92f0ecca4b42c986f20b22a50c37906f62c1aa4fc37d0dfd5276916869311711a662f48698a84f509c8b6475b8eb61e548ff549b86824ceaa13c75b27db1e549f653f984520dfc3c353ed8d9647fe154831b27d946f62be85bd2815402e2c491fe9683044c1644af5817a509a3bcc3ad04060e94641900b06190af69fc8b41121e2bd2125c7790f0e0af4125511ba236181c8de5499a2164952227c38f089d525ea18832b142152561088254a71b0aa41c98a2f271a0bf2a3fc1eb28fd524e326947aa9230e3c1ba548f84060ce45f3548d83da09625bbc5fd16ed522e12a86070b7a1902a44c01f0032036aa43c01d002e037aa42c31b05fd520e2bf86baa903155c2a0844b09912e2e3538b8a8d2f1a5c35d547f815e095234dc69b09420ae29d5d47f27562d42a3fc327063a2d9215ac2b5061951f610183ad27dd0b1e15482c6a8f7080c1d69118a1eb0e6487a54799aa603e4765547781f2358aa3ac3b10b1a164c32f9432a11f0a7484754738de60adc1ba54718b1a164c32f546f803a003c059546d803a02caa35d09d212e28b2a34c3872841519e354854d022e1e3a389c64d0e25519639292f4a8c70de4a1d532f874e4cbaa30c2911db91a263008688a8bb045c554545b822e386aa2bc1d103a60892a28c1eb015e0962a26c037016543fe1d590fea8970eaca22c387079950ee1cc911ea6171b2c98553d786864f5aa18c3270652287aa13c13b0d8a1934144530b873e0c741548195191a4b049a08823017a089c3ca930b04fd50962408aaea8430ea499753c586b20c3a9d5c3211691421e1d79086a4bb00fc92e8f64a6d31a4c9bd86d0a66b0eac62452fb84060a22934c3ad04060cd497d875d104e32349ad86c50c9a49a297dc335074a51040d180bd027647568ea8bfea5030a0419c91d586d2320a88fc327077509de1598c82846b))))) (q (q (q (ReplayFast.packedGroup 6 0xf7418990bf1992322c0278c1b0dea0dc429e83730a660d9c29581d12ab20a0468d85d304ca07f42d282f10d3234822d2cd1b19c2342c656852b0a7216f42e08d191a3e130425286710d162cfa027c6f500a227d4177859f0b8e072c8d18d1a808b0c4c8c290bf043a084c37a8c1119e21fcc3db8045009e173c3f385d50a6614e460c890b1846139437a853d06e614cc29581d107ba17a434c8d090b7a170460a8c1d0b4a3082485c5330a721b1427347e7a222173c3f38c131792242c61182f1241e07f460b8265084e40bc60f490b89aa200460b47e78b9e1bd42eac05113ea17540ff859f199633441309556809f084c0228313230a30340279563251e321214fc1ad01c10116109821d0626304467887f30f6e01142e385cf053e558a022c213043a0c4c60880450fce28642709185217e167c0ff82610dea100c4854a19862642fc2cf9185043a286466595591002331250cc313217e167c8c291a91a6255644008d028fcf01141098313230a013c2018c84809f084c10e8c7d0626304467887f30f6e013caaf429f84260f7401d86f50de614ac29c81d11a12166464085c103e2325466f8bf30306041c26b927a809f0f7437a853d06e614cc29581d10bd2135434c8d09190e16f42e08c81191e169464a40458fce13843f38001042608741898c1119e21fcc3db86f5009e0154022829f04ca242eaab8cfe853f0154595835f06ce0f1c61683b52ac205ec26c8cf2808b0dc41b382810bc6342466c84d90b420fac67984a30fae45e45fe8d0103060112027c213043a2cac3f380010626304467887f50f0a1fcc3db803b0dea0dc41b381d1190a013c5ea890b04c20a042f18d09190233f421e8c2d076a097c151829f01ea08dc8f98b9e92172864642804f17aa2cac02c835f06ce0f1c61683b52ad24a4c3c8890b010e03340ae5293809e2f54041937d01c12866642804f17aa2cac1af853306ce0f1c61683b52aca55a450c80832526559c49d55698a660d9c042807f0f2226bcab3c0f527522e7aab0cb2f010a27fa3f3c213043a1f9c59595612abd559602c816702f605d46438bf3227a55944858087019a4e1aab2c50922e1558602a86db1a0530b661d805518592cae662805518f91f9e109821d0fce2caa5f6c69d0c221be23f3c4d717da1f9aaacc367043a135c1ee82210dea1bcc1af85330a5607442f2865f0b3216f434883c71a1f15bc8e54bed89ae2fb4aac8cd097db135c17886e51a1d2cae1b683670426087418680010626304485f86f506e2558413f8b2b2aca4444132956717d9559637a8bd504ce559c6494b2b83fa2cac5ea808301e6261aab0c3dd06da0d9c109821d061a0c4c6088cf10fe61edc85f86f506e21bcc0e8956503fa31f4ab082810bca26642cc8c810b7a49e46475561aac22caaab2c213043a0c4c60886f504c2559464b82651a62559e2f28668aacb087426b9558aac3135c64385330a560214616856f0aca05ec50b55598db61b646634c11a17e304463d4fcf993a1b6c65d4c11993a487c60886db19761b9426c8ca88627087411086f10f6a0c4c6568c9d0dc232dc2e086db19761b9465490c3194244bc2d084a307d612f40198bf68b3719cc65943138fe21ed410e8213044233c46648c8b0b3633dc02a83130442084c10e87f119e2322c3da859b19ee176402a95591f9e07faaacc2211a42084c64586f504c2099468d95578bc619a2684c6f50de607441ed85c30b3116962d295568b370884109821d0dea14f41b985330a5607441ee8cf519c23424690869909aa166c2de85c11a16346468f9557894a10fc1f34d098442084c10e83dd19921bd4379836706da0744362830d1a1216642e086d71a3d468e13086689a13322c178837106ce17941408d1b04ca10145954cf587ba322c66486f506e214f437983730a660d9c295836d03a2170c21286990b32348418685e505e20a0468d8265165533c637a853d06e614cc29581d119e20f7467a85c30d32556267ac6f519ea31f466185cf248e443c665866b234533d61ee86f50a7a1bcc1b985330a56074467a86990b32179468486db19d5342692386db1a6133d62de85c119ea173c3708c9499eb1fbc3708d2899e31bd4aab95612ac633d41308d0919e23204aaf910f0bc6097a678ccf119b219fc8874cf199e23f3e3ba87c3100134266628d09198533d6ab18cf519863f3c88755638b9a173c6424cf58dea1fbcab185e30cc219ac8878ce519ea33baab1c6db19d6342468155618dea1bcc0e883db0b8616642f19558aabf1b6c64b5559aab2557637286d919a15566aac8cc719a2430c666c6d31999556637095592ab71b6c6875559a1861b6c69a5557aaae331467f92470dc21b9466c8d01218633caaabc46319961b846978d0919ce430c3728d0caa7b0e24a9e555580aa0daaaa9c24303c55546026826306d535a61218d68a74f4e9c15245bf8b7e42921b5c5cf06d550361d191550cb21d74a06553987321524a9c554f8c721a32aa6c1ad0f2128be1908a2eaa97157c1d581ac82ff04fc8b6831b02fd079e2d781e6a42305bc90847fb8ff6406420d903ca0470154132859f0edb1db414f47fb882a103c81141fb83f61feaaa4c055171d551e02b8086aa8b157497941fb8f7607eaaa1c5570981079e0f381faa2eb005c8ba5541815a09629c4c3ab2711) (ReplayFast.packedGroup 6 0x407e2aa86f107be0f8480f4ccb9996155400983df07b600848d7862f22a211628d7cccb0aaa1bc41ef83e1235e15742a051af8036004c8d78306999722ac2c8858307be0f6c66592110c5e116432180ad090220c2908c4731131332e66580830aa647be41884751131332e6659190a3531574271501f832e407a8c8d2391a113e2e8838bca91ab3e2c48f861d11a93e2e30a861711993a562ae84e49a5f0e74a134d098ff6224a666c3ab1f15219e3788726909719ac30148479f623ce41248d7090830ea48c847fb8ff6210420d8ccc90831fec20d83dd07b634bc68487fb081a088c7d088671de23a542b280fb2026210442386771b92212a433c07f07ba34bc1ed82231fb634243fd840d0b16160c778856502f6219c42f8dc90c053a561ed83dd1f42160c77880fb108204641e74d2f882a1fea684c7fb082a0f6c68483dd0ff633347d082231fb60ed47784d0988361fea666c3dd07b61054210900e8ff70f741ed8e95199a1fec697868508c634228d1c223079d333674a83db199a34ba81ec2431789407e2af85409fdf0ec49ba4f519f0e229274ac3dd07b640347a88f7d04363a527a8c3dd07b640347a88fe504463a527a8d01f07ba3fbc7d6831707ba3d440fc8225207a03ec780503d87ba0f6c80685af006a40f433586850d0e40e481b826504862e54aa9501f87ba0f6c806840d0b16160c20e860320693fbe1ee83db201a088474ac41d20693a3e1208d8e9a5f105c207901a9a13103c80f41e7806a079a681c4a9058a23ea67ec3b1214d33d61ee83db0c0210ca317c5530c5d33ce1218bd699e3224c61ac3dd186a33cc678840f187133ce1ee840f187533c666e8c3507be0f8467885690ad61502678c3dd19e130d61ee83db186e3bfc7788c35082a31f47794cf18836103c7804cdf87ba0f6c66f8ef1082e3bd266fc40f083a3c0a66ec3dd07b63bfc2078f0a999b1034665c58b0b06180a0e7c38b03d24e8487041cd839a073c3c34cc7a12e4af2661c3b1035931f62b5856921b530ce1cc83ba90c3110c77b484588fe11c4422850101022182616c47108fa247a432c50110c9308e89380de8c8b06dc4ed46218afa161c322457999f215e43104c2185e209940fe4c1f8b4617d260ec6b525b530662dc870323b52e462208b90805f169c01745ad8b5a0b041da93a703c1305660a8c1398263c3420b8f00982f16a4aa94c15982a305c2108e91033e37c260bce8f033e37ba60ac415082e3a52609c421082a3c0a608c5510add30362d1875e87d700d41f54bfd8aaa54f25fdcd310db6332a5f9c5330a56343a2d2c5a51a452f265ef8c308bcf1bd41b883670cbe19942f3827e9787179c334437397821b4c5e1402f805e0dca2f5d54d18610c1637985eb06092da669186d31a7115de2bb883b12b52d8e38794db12b52d3667b840f19c12d2e69886d31a5d2d1e33a804d171d2cae28484c08b3719fc2cd4b2985ba112250cc6d3192927d637a8668900b1bcc402490b8bca33da405cb4716c60c745a648019fde200225ec5d900aa1bcc40586d0888b193c59c4373888a0fa2189c35f06ce1bc41e38726809f1bcc9fe404584260874022840d009e0c4c1b9925309791dce210841d19b912f625e85330a72139225ec4d5097a430c20b8773198912f6ab1836d06ce0c2c4858413182a320466186f30de21b843688ce90afa1ae48f784bd17f5242eab1836d06ce0c2c37986f1198a321460b91ef17fa1b843688d010afa13ae25e86b886e7013c022821d09d60dcc4858a1913ea1b6c66249f5882627d250ccd03082633aa485d0c3121633443708d3492171b6c66647738dc23402275c3130a6614e4273805d0626013c022840d043a00ec1af853306ce0f1c0d6890b083a27d42e184eb0ee6021c28a87e68ee701fc69291ed0ee527d667586db1985242e61986db18991f9ea6a94a912b51e76692877393b2175652081b51521169666a86db1a750c4e2d284d7043a1694270804f0626169410e84e12aba013a2d2c04f008a087410985d5082e16922eac40d00761a64587879909b212ec2ea4699882e107466c45d5881a00ec1b8835f06da170c1fd90c305c607dc968841706be0db41718367061a33146528c851a062ff468082f1058619fc5a5437386e616962108cf286e71064189d55b198d013e022821d042608846648c8b009e33dc1b9831305e234842d285e308c6346a189ccc90de60d7c29983670a561bc42ea83c71a461ca418991091a4215bc36b8d1f0a0e170435c4313995a322c1b883670502346c13283128bab33dc1b3836d061a1b3c2d2cd0919c213642088d0a86e708841098c8b009e33dc10e8cc906ce0db41858c1b0fba0bbc3b9879d195a3324379835f06ce1bc41e38c41076a48445b482bb0d4a2e2c68f404f844232b41098c8b008a103410e804f06e609941318d1b205e2f921b9cc8b1992306c177836d06ce0c2c206837106e640bc140831286e7322c6648c1b05de0db41b3830b06e209fc189ccad19920d7c1b38312809f013c11082131916087466484e11a420bc41b68367061a32b41b8835f2ab20a04189c3c718820ed4594404f844232b41098c8b04ca556468d4045843a084c1108313217e01146648c8b195a013c60d85a519ee135c1b945a5808a088418982132536322a1b9c221042608740228cad19ea)) (q (ReplayFast.packedGroup 6 0x332c2b58cf100360f7c1ed8c3519ea065c94f8c7d06ce0d7c1b88045103e03f412a845907c211bc2d588cd196609045df45ab88de1964473402599e21a3c11182212a1e160c01280130b2a217c99b85250aa21ae409885ab05ca2164804485f8036211680f8cf487bb52f400d885f0e56229400d885f0e521e3c83e83dd086213bc8e5878f1ea233c400980210d161844383863700ca436c05c80ff0ace02f43ef909d2882158443743dd99e20f744228f0f08c63c0242fc8a51a26543a42cc85900360cac19488f290b3006c42f832710b1420629585330ae541f64528d138036460c4464043817a344a00dc01b008648444524fd3874e41f27c6c3a92231227e7618dd68d1b42047c682651fad006e44f83870d1a43fc00d4ec39ede09a47e9459189e64dfa00dd5290b16164487285950b0652cc00d9293227e227c3358237008622941d98cf107ba4a6c43c92491d8636dc6d790231b7d4a4e3469537113d439644f868d1f0f0e1c9b04ec3817a33c443c8d139d864922346c68d113e1fee1c3932e8d1b1fec3468043114a54b494988510a024dfc44347fb8086229434687fb1a262144280952d0ace1f7c84b92a52466221a689c7fb008622949fa8f868ff7010c44f8d1321ca1fec9d050e5914a0094009812f21ca11c444c468d913e33c431b871f0d194a4e9498850a3df0ca4377507d865e04723d2c3a30f4924560c8818509d1227e8f78085113e54a442880432526229244fd1ef122a010c45283df07b6514c22c845b22de150c2ad8611113e13cc83e8566a8a7514ca94c08323dd543e67883dd1e164d662318f2aa3df010c4528477112541f63f090a311621bfc1c18872985b1cdc37f4915808622946168914a0f314044284c2d808622946169079086233c42c885830d1e1a2c38f8648a0f30f6c1ee8433008622943008c2c87c30114299852b19e20f741ef83e118de23562318c60808733c42c8858307ba332c83c87230e4215ac2b4907d0c8618bc46a804321b633ec2318d26a0fb47bc1c38ccb20f215a42b5872326b2184403290db0626332c00d801320fa52f62868ccaa6b3555c317845f26ae436a8f7c387199641e42b4856b0e421c8c2c885832aae02b4320935718fa065c1b291ef078d4d5e1b89356a3df0f7466590790ad2009400d8191066a52f283ccccb0b160f74012801b0b2a0f8499b852520f20e1ca2583cd079e0e9c368819102ca13b283cd3370aaa160c67883dd0aa61644324868d11aa41342319078a0fb06440434d3788ce3c1a09ac1351a6d33c688388a519e2154c9ac862f0d064cda678c8992a1e47bc9ac9107114a33c43918ccb20fa144c2378892a0fb160c2ca83db0d7254a483e843f2065543e8f79359220e229467887230b22162c2c1864925ea19a2a5ec1652a1d47be9ac9107114a33c439185910b160e24a5e4cf1a3de556488388a5199633c467a85192aa5556688388a50b22162c94f866899e333c48f7555780360c1c86d835f06e2011412a4cf1a20e22940418cf0aaa71e442378898a10f0354843491588e211dc48a553d837648daa8acd410882381a275c4eb05bd22061c28880a97b4aa433453fd870e43fa9f3c2430b594e9e2d080352241441e88384772743020c449539781aa33f29afd4bd26b524b6220843f1ab9248e040879091b30e5ca9d48d591aa24b446c8619124533d667a886ea6af011412b52db9082085c93552bb808a0dc41af8256a53720c40dd886ea527070441850d186fa4342945c37d22d11fee206851b0ff549ee8b383ba9a13150c6848f50a307070c4285153a5761f820bfc11702fd441e23f8830a1cb0f6c1f084c98aae13227a8c54711313986365802a9c4f0e3c31b870a9a8f17c4377478f8ab634221a6c3270d4a0df488e878f10360d348c14d138b06165435d86bf1a07156438f863726ad33b6883935a980b18dc8664925a19e4e7247dc33b079d2206197928a90cb0df4872477786fa4f9a384c2ad065e0e9c18545ab826a16ac3bb8865004a004c098889f10a222047a888a5038622341d595290e120f32440c3db1c9616442c185550aa61924730843f0d46248a432c7770b22160c1ed889f10a221cc2548175022e3f8c440833b111a070c45285550aa622c432488990c3a40c23bbc8510eee3d44452944b038622323bbc5552a511c262ad8583002600848a9838f0e120e3443980b91102045c7138e610492351a2d5c3db1dfe00940098131113e12a470d418f87463daa09ac13521b616ac0c78c4f032e15cc7a845ab87b633b41f084c11a26129444f418f826a436c0c683db19da0f849cb8c04826b0db41af804510ca04d40c7818d008a31dc1ed8cef07c2301c2648d02831f0b9c0c782e0826b04d4251802500260f6c67784a90262301a09ac04506be0db401280130b5604d447d813105cd16ae1ed8cef008a31dc01a85ab06be0db41f084c9124a0aec170927b081a1ddc1f5527b91260f7468383db19de104c8d7c2231a4524960128013025d04d60228c77004a004c15d82c5026a301a432c3db19de0f8466584c11a2a1294492886507ba0f848d74d3787be0f8469b8d390a8148e609d86c509d1484623e88aaa35f13940aa95149a130f7c1ed935e99eb46bc4464ccb999633d468451af836a21428c8c4672581332e66591910b16160c8a8c0830c05) (q (ReplayFast.packedGroup 6 0xfae5ef91592a990f9e02286f30de216e435c86bb09460b6c8a18bf08393172420e85a10cfe1bd429983670de22e449d38c1f087a1fcc3f88763178a08dc32485b907ce4a8c5ef8c4b006a1d8c0f287b707d607241e9869f0caa1cba1f3c5a1006a1d8c0f287b707d61a9c5e04305808a31bc5c88bbe819719fc0228c5f060a08dc1208bab042e32040228c5f0b4600dc065955117ba03f48ee40cb806e320402286f10d321dcc02e84d5096633ac07380fd17ba032c1d991cb0da633a48a3850729a10c161b8835f008a0c1412a867f0a660d9c01b83e719ce085c640846319b201742d28087096606143b9954d186d169607380fd168e2f721f3c6830cca085c1f34445810e52e48e743e79902011462f85a306e20d9c130827f205e336434c9554860b19fc37a837106ce0c1434c8c3701f60f9c2f28683205e198410b827e87cf4504673804518be0dc41b38c81050209945a389750f1e2f7407e8baa860b0dc41b38b1d0d06085c6738c810502099457e40338446013c02283710a7a0d7c295825708ae00cc62f8ce119ca19fc2d48243060a2c642218bab042e0f9a182c3050afa33842058698860b33840228c5f19ca090c2d4867f0de61bc42228773060a33a461b86b90d7603ec15d81e10eca1e1415283b30a0e472a222c01319c2011462f8ce5048616a433f852b0a7a115c1b8835f04ae1bd43798b19163a110c3458bab23420f9e8f98c812aa22f72182c6990ee613543698cea806714ac29e84570446011422280330b8a0c1400983e70cf6011437a86f3087e10745c184bd12261a2c63985990bc61b4c63a43e7802601141b8835f04ae1bd43798c69048610fc33e8b191642232c207868b12161662182c0130a5614f422b804506e20d7c12b86f50de6171c2cc830518d2090c21f88ca860b107421f89128067088c222852b0a7a115c022837106be095c1f380330b96173c20e843f1632090c63a830518a90f9e34e804506e20d7c12b8223062e14cc1b38c69048610fc33e8b191642103c20d868b0dde33dc326902f1006429c84b935b157500ce20e867b0b4e12f421f80450de217d489087f300661edc5f883e705b6128c32544bd8cf6169c01a82432735111602286f118da346433f80350b5e107422284bd221e1fcc3db876307d60794251863c897b172c2e7802b060a323a222c0131a32011437a86f30b8a34a422285c70b9e16640e98c8e888b011463685af006a443c3f987b70ec60fac35381e48793091c5cd430b8cb21112184c04518de090c693404f809e1694691404f897a3454185804f060a32641e48d07061234cc25e8d150832011463b85a3110d0c261e48d07097a345437985330a7221bc64c8309097a0c2c68a486f8616106443744bd8792341c20b84bc900b099458044bd809e20141828c99008a31dc2d183c91a0e12f42f18d33110f31ac65f48798d962c32402cd3b0792341c2e68cbf100a223443c8cee900b0f2468385f10826221c67743c9809e46bc40283c91a2a494c69d888d8be2221e8618b68900b201467792531a76169469185cb197e21e60228c770a660d9c33f8b91178e4a8c5ef8c50900b33bc2d2841d1a451fbe075878e8b4b088c02743c9a4a614cc29c84ef09ce494c69d86d90096348a185c6d91a75013e1e485a5009e086c1b3836d061a136418544eb808a1bcc1af86f106da13aa027c5a5079201141af86f30de20db402784eb8b6613ac2ee404f809e34ec66a86d71a71169666a83c90b4a011463b86f105760b0415f8d39239a301a2d2cd230792169426a8d070b9a011463b85a3197e1bc440290c319de00d420981e50ed21d8c3dd87f307d60fa42fa87ef094610f433589171a5920166918cd50dc234e21e4c3c919321fb68a086f30a6614e418484e28793345466a83c9184a201468384150fd920161b3836d03f20c2c40285330a72139a1e4cd1519aa0f2427088868793335465f8d1503f20d7c1b383c906e2341c44688791a660a041328415165e0ed4628488d9a2a3354443c6dd1a7521e62f18415097921ce01c80590306021a437c5e30979217e378864b18961e5c5aa8b5690b3126428384c090a3467c84f9236908b004c12d8257011644ea418c013075a08ac15690d721a6066c9a093d5004e535c83b480786d20d6c16f478f84822e72317c013014a53b22dec039025d16ae00985bd12350f7e1ef8443087e36121efcd8f088240721edca31036e2722009c013220e22921dbd2bd21324552012c333100d008614b94148027332c287801280370ab48ce40138b56006c452802500260f7c1ed8021090211d444c912d0c5e02c431c88aa803741e400d888d1a2616ac428832b076e124445543b799e20e64a9c88b10f1e1f7c3f490970e7a4a941df83b7110e0a44439947b10f11e3e68485668b57009441845958a924a2a2c1c3790b05162e84e9097211648e49984583864a0eea241c3a307c319647b543dd87624a4209ac561272d00961ee88930b160f742c180250c06337c1f088a500362114012858307c222942d5859509061ae42ae81348b57006c3934135826a154c23c85aa89070f8424188a48b5711bc48f44838a0e332a1f0c0250ac60f84689801b0e5633721f0c3dd112500961ee8893004a22941f08d1319b90f8601288a500361ca43c78483113100961ee80251126) (ReplayFast.packedGroup 6 0x47921e4c04518d20b0415f8d1f0e9230021b9c2d51a310c261ed8a548393011462c400586e60c241118005042e07241e4804518f631646598bd90b36168c134804d06d50f261b385330bd6015c1e480fd18f632cc5d18c8908c63284652803d07ce1e4461843e78026015c066914702b2488a1e4c185010e31ec659803d006e32846448ba286e7088c0028cac8613088c0028cad000a088c18441c9995a0724184c033084210746548ca109aa430c8c941c998f6072465288010de60bac88486cb197507262998367205e2f220d8d4cd0f55028634c8b4c806732b420b8ca4800b088c02786f50de200cc065803d039216ec16a8f5f0c8610f433586830362085c29e85330a5614e40028bb704be10845d884d521860dca002c0450a7a14cc2958539061200146348421082e31941e48c60800b00b412080a1191603e41328b8f054200143a08782814309040168f250eca1d0c07c80a08613346c21084171a1a33fc26a90c31695097e5db8417175d06c60e4804f0dea00cc06586f10b76190c34182d504460dc4379853306ce085c14083e704be017402c8057224e17bcaa681b107d61b148c88ac684bf088c01981c905aa013c37a80cb0de216ec3218683007a085c1f3825f06e20d9c140830903c90fae133844517a90c26043853306ce2f7c3c880cd06110f9e0228d1b18de2efc91a8c928613004c3c883670a665534022830918aa0994472938686130c246458bb704ca334a184cd95173e099453041e5808a0794614425f832216920f2cc47188236545cb41c98066097c1f581c9042e07920e4c03d0a660d9ca5c8087214e004c01e80cb0a660d9c07e80cd039206b4464938683cb097c111803303ca032c1b883670f220c24130828104fe193405e902f07ce090c68c8cfb191e168c33f955487cf4afc55c4309844600cc0f283eb04be00f406583e708860c242b2826308ca2bf41218cfa8acb11946424309a28e16742f2868b06120c2c649444397ca2f542b285ae87cf1e4429e852b07ce11740e48b19188a110c5cb45af8f222f945ea8be917c2168c33f824300aa0dac1db8ab887d7097c1b8853306ce016c02c80572a9a06c413f8069179a03cc5f1425f844600cc0f280cb06e214cc1b3825f00b6017402c80570b8a06c413f8069060a098c1f5824308ca33ea1f5c97501822ad2182c5d717c9097e02782230066079401e80cb008a0fac10b85af0966171418285e71a3233dc2d4825f08ca2f922f3c04f044600cc06581e507d6085c2d7803d008a12cc2e2830506e20d9c2d1825f04fe175c1318a470486105c67d45d7882e2f8212fc0e7218600f437a853d0a5603f422e81c907f60fe42be84bb0bae1d943c289f504c2097c15045d79bf607845e082c517250c161b883670de21a2c14087270766175c184859b01fa0c122ebcd1919ee346c121867d204517166458417190916be1f586f30a6614ac37885390ade2fcc19a87250d16442427145a58a6614ac1a08d0e87d70794065837106ce085c1f58d191916090c33e859d205e1a2c68d82811009167668c867d0486322c1b8836717ca09fc13187c116010fae10b83eb0842321c26a90c31432325a1f5c1e5042e00f4065837106ce0fac13f8565a4ae0c26345859b088a2c04184824308ce2fa2222c53d0a6614ac29c826327450fae1b88367205e1a2c14083e70b360c121f3c53306ce03f422243058a7a14ac22e81c916422c041328d2708862efa0f2c0cb008a14f4299852b0a7231a41828c6103ca108463283c989aa430c63a86d318e5079629c853d008a14cc2958c69060a3184636859d1eae0dc41b3821718aa55445e8902f03ca1a2c184828104ca2ce2182c045082e31b42ce875f0fe211945e8805703ca072407e808b042e4a5c62a41e580ae0114636853d0a5623241f3845d1736110c58c41c9808a07241e48c6c8393090c1208bba819701141b8835f04aa0b549ab40338446032c670803306e20d7c0228255046e31a42d78035042e322c0f187610ed242fc3dd81e519ee07240c8818b1a16300420d8d2a83cb11948e98be4839300dc299836700ba021c07e8c4117ca2f7c67c841b0bae342c26a8d208067088c0658ce1008a31a4019804f0a7a14cc1b3852b0de20794207841b19ee342c0c881c9060a0fac26b81ad27f603f45db84590482110452843eb9a36119c5f243058d06446a0e4c37106ce0fac142938b0d060c140e443eb86e20d9c81782810bda0ba20f2c223019633840228c690b5e00d4019804f0dea1bcc29586f10a720fac68585650c9210f419687bd0e6a079415d86bb1a3e130425282bb0de61bc43608b870d4a347a2b2c2231a16011463485af006a14ac37885390b724e4468f91790f7a1cd43cb81e487d71bd437883eb0cd619dc321910b1a350fae1b38533188255343c880fb0de215941f58d1a8acb1a0c88d939713750fae23184d719ed072602283710a7a0d7c29586f107d5032e0198223009e01141b8853d06be14ac378867f019610740e4868312320c141f5c45922f50c1618285e707cf004c01b836d0a7203f40459283010d0c1602b85e6839310740e4830507ce343429983670a56311c2b780fb17be159407e89b887cf00dc299836707d6311a0e4c1c90b92107433f8045177a2e6c1f38c730b4a1b7c63245a5806e011429983671852)))) (q (q (ReplayFast.packedGroup 6 0x515c1e294769253004400f80e701620e142c98223124f0f3c07a859703a235747738eaf110e177446182c11e45247e76a891f078a3b7248fc5930b0a515c07783ce9237004400f80e7016203ec48d8011003e039c05885930b0a190c07b80e70b2616342c281d303aa165c00f80ed123e0a04611491f8d0635ea06ec0dd01d9246e07b8d7692331a9445649138022006400f80b1060d242e0ea81d7070e542ca83837491fb23fc352892a91f323f4352892891eb18fc1c7950a8c83538c450425d8b2616140ea81d10796190412e48f3870e00440ea81d1003e45f4a8548e78f521574a5f48e591a64dcc47548d5915a185c43848cd909202fc47548cb87324b3c86785829193045c43e48b182765122455c889037220b2452c2431aa122663a083be9127230c35288d690d3215c3528868911b479c43e42d385a60efa443c8791d5e090476a48798492091c752486f92021a9c49348678d4623e242fc2a92909077e35a81de90a311dc23e89ba9017080c8ab48058d9626aa400c47d08fe25123f6c47112d91f0614294330b5d1696022837126ae095434185a48f7b005400580b28f770eac9934797976a068a3b9ceed1dc61b6477241478466051a39bc61d0e6d1da614588108eab16cc8974741a2ce159a39bc37d26260ef239ac5450e6e4b3a2d5c22b0b551cbe11591390b5709fc87985ab04a91b062628c4309811aae0c0875507751a7e0dc88508027157c40f801303591a661c6870c8c930e64615463d85e60bbc7b7407b9cfa0bc4738406f80f601bc0134625811600fc00946238bc644ac30381388b3f01342cf42ab820a0bb4155874b028918262a285668bdf157493245ed8aa615ca2f5c5d11841179e304808f0875004e009907e8baf004c9c445cb8026486a2e2c01329e516f600992d682bb004c0ae45af80264bb22d6c013260d16960098bce8b3b004c633459b802642ba2ccc013270d04a6009812889d7004c31144b780264e12221c0130c490fae009938087b7004c990436d802646b2189c01323410c1600986aa8273004c09c429f80261662013c013004d097e12f8df908ca40e212fc46308ce37ba0f2c05d24c1032e2ec8481096e307a02dc5491856159c1a294f6809f15246164005800a0f6a019d0cb1515001601983050196110c8a085f10a660d9c02d8005030e01fcaa6825f03ca47442cd400580660c1400280cb088645042998367009e553412f829e83cb0794618429f9876118c623425f860a0db2027c36d09b245047e7859b09d6011429e85330a5614e45fd8675009e1fcc46a8763014236545d39177172600e41f5920b1755028601b9158809f011460f8c5b0db631d2019c305009e001406584430be2450405090c300660c4c335804506be0d9c1e3859d2396169414f80e701fa097c20b8cc518c6340412085ac853f00f429983670f320a7a2d2c03d00b60db4345931b05aa145407f808686db1bd45e14305809e001422180cb062619ac8a0804506be14cc1b3836d00b60c141e391cb0b4a48c416f85af0a2a061caa6885e8b5f016c02283710de60d7c0438207040600dc368880b04aa316c6688c9d174e090443c45a584c20114073929f0f2230c461d8c290f1e11945cb80fd17990c1600985f12282028418981d30dea1bcc182827b0d1616ec1038598860b45042ce83670be202848618033062619ac1b88285060a1a0c0798417008a33146318d0127ce33ea2cec4171875166e299836717be30ec623846b1799159601e83f889d7172c2e48d30888b331c40744438fda0f6a1f5c107030600e45d443db819617c4002804504490f2692984e486e70dcc1e48b050c2a2c221e4c61d0c2e2d621b9cb5b161618645b040cb81960014027804506be0d9c1b683c706e60b842758bf286e7032c027800506ce0d7c1e38bf306ce1bc4379804f0bba00141af83c70e520f6c1b985b5007a42941fe4373809e0d9c002835f078e219c1b983c887cf0cac93743db86ce0d7c1e3886706e610ac1e4c0130d0e14ac29e84570de61bd45bb88f508de23da1b9c36706be0f1c37986f1057617741e4886700260aec1b9818d00721bd437985f90bfa1664011812e87930d9c1af83c717e50dce022837318b631cc1618bf086e7300c16082c517f103d62d880ef8d0e190a065c0050792032c022836d06be0b7c6568cc906ce31041e383b514dd032e1e48045044a31a46648cad06be14cc1b3803918820f1c1da83730306063403f954d1a1603d406582431a320b5420d8ce08197310465683b501ea03bc065844319c103be620897b01de47745f240f5995a0114634837106be2edc12a824101ea25ea1b9c03900b6021c1b98ce1195a332462083b506ce0d7c1e3804518d20dc429e852b07b603f45db825508b209042208b1287b733846208cc90a660d9c1b68be517be429c050841b1a16135426b8d21061e306c1798ad486e732b46648c41076a0d9c1af83c7008a31a41b680cb0e920b8458183e704860dca1e4c04518d23324112805b05760afc60083c919c20f6c1af8367078e0fac0c68d0b088710448a08cf687d732b462083b5008a31a415f8c0100720aec2998367010e0f9c07e8be5214e16f40838c1b02de067c4f243e7995a31041da804518d20dc41af8bb704aa09048f289f302de306a1edc0390a660d9c620954d0306) (ReplayFast.packedGroup 6 0x14ce0a086f701ea03bc1d483a70b1a16142cb86d10d7614cc46d831d0d96401c1e190848a6716142cb81410dee14cc35d80f501de165c1d3858d0da2074c36590850d1a0f0c34294568a67050437b80f501de0ea41d385930b1a16142cb86610da21aec2c985850dee190c29988c111d6185c730453383a61b2c34644578a9254c2137c0ef075621aa0a0c0ef075621ac0778457028209bc06dc02301de0e9c00c83ab02ca0ea400f80db072216342cb86d10a66231441f885b051a02fc0d98db08a67074c29980bf0a7a0a3446188550366509a29ecdcb1bae0bec6d14533832a20f441a882b0d9653020a0c0ef074e220c2cb80ef074e1634368819504de14cc1d48019003e0eac06d83910766074c29e883d106a1b2c18e82a927f220843c990b90e360bfc17e864d028253f444f453d8b2e03bc1d3858d0da209bc29983a90032007c1d580db01ea02fc29e86bd052a0a34a4d88d28d7b1b2c6eb453d8b0a165c46b86bb0d960a347eb453381de0ea4476858d0b0a074c0e88341267652c2137c0ef04de115e1d4887484df0edc299819501de0e9c1c8826f0d7a115c2cb85850a791af62c28597120214f65fe8721252a1afa137c87d01de0e9c1c8807f04dd115e46b94bb120d09be0ca826f2976115a299c0ef074e2084295d2a51105115e46881b710a909be48181b710b5092e15487a481eb1a7407783a707560e441ab858d0b0a074c0e880f50496230c45988c50d4e1b2c95288cf104615643ca870d23fe1c7c1e194b110a9092e34e80f501de0d5c125826f0e21092e07a859701de0e9c2c686d10c221a741ab824b0e1a09be2ac887d0d4e226a125c3ab074e0ea41c885930b1a1c7c1e191b704de241447888b511ba0a3c825837f032a08a4125882084df074436592a5104a1dfc137831d199e115a137c1d311b623fc114828f1d8609ba22bc6cb06fe0c749788f9d04723d2207ac0ef11260eac1d383a901ea1a9443e40f5920222fc48388ed06fe065411492f081df16142cb80ef0de214ac1af853d212a1aec4298457078e0f3439280050cd614cc07a81dd10ae1af4902847112411af684a80ef0de216142cb86bb10a60d7c1e684570e4a19ac07a81dd000a14f429585390d79215e07790950b0a165c37886bb10a60d7c1e684570e4a19ac07a83c70a6615240ee80050a7a14ac29c88570d7b53ac35e916e90af1a941c186f103ba001429e852b10ae187490288f690af1a9437f880f212e4a9419a88f08d7b53ac2298b2a81eb001420686f10b26074c0e88c73192a32dc1208243178234a4a7580f5087a114c68f8ce90b9e4e9a299c5850b2e1bc435d858d11f20cd436889030d9634d222bc0ef06be0f3442990950b0a165c07786f10d7614f429585930e460014321853310de215c495845707de19f40ee8cb68a6716142cb86f10d7614cc2958d290d7a077242bc5850b2e1bc435d81d10c2e23f46398243196d214e84a85850b2e03bc37886bb0b26224c65b8d3910a61c8c32188d30cfa34a2429d0950b0a165c07786f10d76224c46b8d39000a230c46887250a92180488e9457101e0cd484b92a511890f1619d945681df03bc1c483c506760f1a2eec58d010643121e2c0ef0022007c00c81d503ae0e241ba8307017254d429680650c221c4429f858d0b0a165c35f83c5218a0fbca7843c581de004400f801903aa075c1c48375060e02e4489887103a2019448d8389078e14b430887110b0a165c35f8019060e14fc29a858d01fa2234a7883ef21862f7c8a3834103a2019448d81970032008c19a8165111e305442940ef81de177442b83c50446184434888d5114d215e43885dd01de18442c2801103aa00642cb81d7003e0dd429d852d0a7e0c1c48980b908ae0cec44686bb10ae0644040923d07f9215e0e8891b0b0a165c35d888d0032065c0118857066a059444788689237309c1218c2e911f223c1218bef02d2302a447cbf502d2303a446c0110046062c09745dd90e217741e3486f90de24ac30c892090df187430b891c8bbb03bc1c288ad0c2e165ca2b85dd111a16342c2801103a2007c47e860310de020c058488d8b2e515c2ee85f10022074400f86011b9221f4450888f123213f42a4886f2a6202c440a807f0e7247bc426486f90de09241238f3e90df35ac1218d7890cf3f641218f6690af074465a8c71048621c20eec86f0d4a219a0edc0d504fd03be03290f7123622341c280ef0446019487b83851236223407783c5105a0044011807f010646ac43e85850b2e1aec43881db123207447b341db9232076c0ee85850b2e1aec2c9858d03a6215c7e68f6d1f8a190ca7585cf0cd610f44938fab03ca3ed420b888e924f107489048578b0a165c35d81d30022075400f82411b2e03f405c827f1cc6213408b887511360a3c2ab88a728321a42077c82d079e164c2c280110046165c0e8885728ae01fc07785dd025e40047a293931c75215ea2b83cf0b2616142cb80ef0bba01fc008802303a204bc42b891f10f9215e0e8817510ae0afc1618f62923f38ec72e82c11c4522361c285850022008c2cb888d0b26074c00881d50b2e074400f9457079e249c2ee80f5016203f476a8ee71d5e3b04791827f1b7a0b0413188da911b0f148d586bb03a2223248dc06521ee246c48f49278b26249a48fc91f0022007c07380b11252)) (q (ReplayFast.packedGroup 6 0x4aa41d485a5113d075e391944a8033050400c88710a560b9c0eb888f10e9075e0eb88748a57074c0ea83570bde21d20ebd47503ad0506438852b028221ac444401f871e1f4c00f486b8526229a0a0c87102821c6e1c788b28a7b02b49ee4141828221c4295888883af22ac0a088b6803f07540eb801f117d14ae0ea81d1070e542c12a861100ca14f431c83cb0a561a1c0ea81d70cc60dd41e194568cc7020c002452b870e542c29e86370c7218441e688ad0cc60e9c29546639042428c44a854f0dfe0e0447d887c8a7b0e1c45a82e711810066438866300320e1ca85886b11420e1c29e92330b1a165c441871b0da21b2c1d58c4d117522860ea81d1070e09542c2859710ea21f446082e7015a225448c86bb118e11c445048c78e463cba460c82d11e60a54453401990e20064a85838f11370504444401990e2222444d8019028122fe3789490913718dc0a0486b8c6e0062331c66310e2074c0ea81d110d622241c388c31081223e0e98f8d11e651c2435c8710b2616340e9886b1f1a23cc32f486b9112198e331887090af02cc0a04839a75a1eaa331c1d102820e3c60280188cc30de4282c50527390976a20826726b5010ea388f2b03a251c475881d3003e0d5c0ea866107560ea403d825505ce08dca85948904ba114c6df843d1df2223c0218bd7091e20e2330c01f0e4d0b9e2c9858503aa074412a88e32a15078e0168c9b03c5036e1bd8870803f22d444480190cc2198c1b28357116a02cc37885930022008c0eb81d1003e22fc42b81db075e460406d855f11ea542c21d870300fe0d0c1738131096a304242bc8b50c81198600c88b5016619840ed86418c8223042aa92dc8cc3198c45a88bf062e19842aa872a8cc30d5c45a866110ae542a330c01910ea198c45a872b110e21c41bd88110f524b7462e88c1075e220a00cc019116a22242c9858d0166076c3308875110e229c1498ed68033164c2c681d30cbe006414180bd114e426c43548798086226a00cc019003e03942c9858d0cbe21e245fc8bf0165230e07e82548cc7232476e81d31d9202cc2c9858d0cc6076c3308f2b04ca230a331c8c90b26163400c801f118e198c0728878918f232446383ad0e35232646388b5016623240ed88c0919322242c9858d0cc6229c43a86538526194c7ea48c780fe02ca462c5190ae9230e32788ea9183222443581b5109922fe2c68585118122d645a80b30b1a161445f83c311834544a2b48bf8de222ee485807a916b0e241e692c3074e165c2c686d10b2619844439083110502ce059882c8ccf0a4c3339354916718dca8540b3816611fc45048a5871e3012449c8931141227e1d4890a913736bc6df82651b61224e0dd886a911f233445d488d85b60d0a18ac3ad0629037628793e48167223438e80b30aaa039c00c801f0ae6157c06e488d8902229a059c0e70022007c05888f50165221e43a8651114d21e64538875217621aa433c1850322139a42dc5552369215e44488a7028218fc23988948a7b0cf429e48538732439a405c16129451f4ea83950a8e8f0cc440545efa8e20a0229ec1d703a2216a0a0c14123da0e644568003109a0cac1be889b0a7a49bc0da86cb10d64df44414141915a000c42683b3175a050445045058f52427484b87928007215c44185050d96000a282c8570b1a165c368400390ce215c4418321115a0e4c0b383b303ae07447a488790576214c251850b093204ac7f982e505be38fc34e838b000621c43a387d30a0a47a42a494e320f6090c43245058946163400c88a10a0a48fc2f74853915a16142cb889b0d72214a43cc5850b2e1aec43e8919200d21be28a8551236921a698b8bca90cf22b443488a10a92219a434c86910cf0cfc42b8883064222b41c9837d076621f448c911d10ca206c39e8a2f00fe22ac416886b05224dd41d8887490af0ce4456937d10d60554433887d10ae228448c837d03a60c443628c8d1042428c37e88698a864b72433c1d303ae074419993eb06ae216e16f812b2429215e2a481bd10ab0df419389252239214e3519006909314342ba483f910e357441ec879114a353241ac2a928cd20ae2a492ea8f4b14049bf4793a88250e49ad471b909a21ac5d088828df721c4426887505162ecc374ccc70f511af627986088d1b428c5b7463d8a0217762a485668a7b226c87388ac83b7074c0ea83b103b514ce27a8608878b004400c808685f715248e3426f909a232444d41418a0254e207ac39921e250ea077c3bb25fe1bb206dc0db1182238414c88ea81b7036c463829311a5036e145828f122101ee06d833b0b2e03bc1d3858d0da203d406d83ab06ae074c0eb81d105be050413783c505f601ec73b42fb85f618f47b443c59f3a18f473e426f8032008c0c1816482830744077835701b6075c16f82e10d3a03d41c885850b2e0f142f881410d7204ac365871710461ce437483231099050606d83c501de0d5c0eb81d105c20ea499d85dd028209bc460829b107109be147829510690506472884881eb03bc1d3888281b703bc1d383a90a66237447888c504de050437b80f50b1a16140e9859703a21aec29e83c328ae1a34a5886030106036a346d4570a7a0744391890308ae1a1c407868d213a0ca4a9e885b00fe20fa346cf471f36090c800453d8706074c0e88fd91f1e219c1328ced0df5) (q (ReplayFast.packedGroup 6 0xf1c19a91ab0d7600643688bf7196e072463d8cbb058a0be4478425387322222127c6d1000d08062af91e283ff0a2c114839526e107960ea81d1245601ea0f1c22922b507864968d54834724b44304101a12e42740d19319191903ce24c850709cd02260f690cc80c31a3c303869080ab14348f5402f80760892003c1011e3a015477e841d000d003e02091b0800f00bc0158edb001e3b1c0038eb50076040478e85cf00aa3bf433f8bbd08c235846e180fd04a64772017c1011e3a003c76385cf1db6015477e85a10cf617d4aa887f31b861edc02b802f1ac203f40459279000248841b5400f9db6015477e800f005610fc67981e0801f040478e8089001e173478484271e26172479481011e3a1b7c030400f9db6040478e867f03c6022402a8efd02023c742d09121087a10fc5de802b1ac2003c2138f0908ca370c95191f304a63ad2007c0551dfa040478e81e30b4217d45de8d6122421fcc3db8763087a022478986df1a563cb470c80f31d6a02145e28237006e1e9c041800e83c7015477e803503c3084c75a409f8e06245a044c09f1d8e02247848edb02023c742e680551dfa084c75a84bd0056085c77686e11e5a3cc438181e10fe630320f0c7b70ec60cb44bf8bc5087a128c11b91fa8113027c044418585664d7204fcedb013e3c240808f1d0b9e015477e85a10ebe19fc3f88bbd03fe358204fcedb030a027c6e1418580aa3bf408084611e39027e04f8eb5030a00ac76d81011e3a173c02a8efd0b4240bc79487fd0cea491c00087f1224242fc21e859f177a35820c2c09f1d6a00ec0e881011e3a173c02a8efd0b4206142fa87f30fe21edc85f802f1ac2087476d8eed2222487c6e18e6d01fa18943cc8e190fae3c4a0c2c1011e3a19ec76d40f380aa3bf41f48d2b087e110470c802b1652358202ac0551e3a03cc02a8f1d0442078a02ac1e11d6a061420681e51e12173402a82010fe2461494784651cda370c04f8ec703a6189476d852f1ac108060f08eb503ca3c246068eda83c3061402a81e11e5a12fc16e8085026507860c2842d03c107964c68425030a3c720f1c09f1d69061602a87491e5a1b8402a87491e5a061475a8b0f097607820c2ceed042e06120f0c6df1e25061604f8ec680ab015476d4089a2823b1a02ac1011e3a02248618f2d00aa3ad410e88ac8113040402a8eb5043a078478e40619e62093c796405580aa370c0808e190062001c7638f1d01121d8c3f98061181a3c22030c0610ecd022679287d9182e358411b802b08a647ca02ac055084a061202ac1e51d6a001c76381011e3a38640188089005619ec60b87630fe6040478e82171dda08042e68c1f08320152044c1e51d6a040478e85a30b760b546b080eb011209040f1843d007a0fea259cc1704862e52100d1411e11079610980bd1d8e098c0c281011e3a07942f28283043a3bb410084d70dc908067768ec702023c7470c8e6d062205ac17786e113fa3cb4861819283c322ac789418588ca3c22080c10104423ad2080c09f01e7086c763409f800e3b6a02acf1321861b847964007800e3c2402a8efd131a3c7433f809f1b862664794826501e6039c07e878f1ac103ce02a8efd000e3c2404f8dc313323ca44c68f1d007a109402e81d903f212cc0c284211e25027e0038f0900aa3bf44c68f1d0cfe109413191110fde03cc3b88d610f0a0b5415082430055015602a8dc3000e3c2404f8f29205e10342148b911e3a35842e7867f2545027e02a8dc3000e3c242e98677013e2e446b0803701fa4a8c78e84290f7d027e0038f0900ba103420e876b1e3901560038f0900ba11842658f1c800f0784003840f1df9001e0f0840d0c1e176402a803d196216d41fe843d09461ed407384151e26430c2158f2d1c3200c440687610eca42fc3a18cf90402370c07e8d610482027c00381010446462a3dac60f0b6a0784206803d07fa128c20a8f130f32088c861842b1cda3bb47968e190062040c0b581008c1f078420b8f1c83ff42fc8e991111b8507862ec84651b86078478e85a30ebe14bc3f891d31ac107862328dc303fe358401b91d301fa1d843da89771dfa10bc16a802b044616a460b82431dda00c40f08e1905821d2479641ff88c63ca42ec805503b2025c5c882411dfa10bc3ee860f0ec242fc0ff826117a6096458e86851e61183e01685db182e183c0158f2d0d0243123eec5d90a5e3c742ed8b911dfa16d4425452f8cfe14ba3dfd23b0fba01643cc80871e26088c0c187bf1dd91f7678482231cda07e477683110fba0bbc3b789a50f6e11d419647bf8f7e38620c2c05d03b207e44c684251e3a021c2d187fd044a06140288e6c8b3f084c1298edb1d8e47cc2cf8dc2915b1b8477646e58dca3c4a455c6e51dd9229e0cc83db26811cbe1158bfe84170eb4115827f04161bc41c7872f07b60d3e0cc834e8e5f0e3c37883ad04564d047ba872e90d70de443541df8a16077a450c38724e921662a88858912b0e3460e488f8b66476a1b8c36306e1179e22685e690fb0c74474459d83ea1672435c31927191f4e0de94028e3716c48de42cb864242f2022c045059517be9b394a8873b0e748ff45ad867e4f321b8c3710b5916961d38c4880430e5c0104141a4f6159a00cc8710032007e38d801e8033050443880190b4a0e1c44d45a5913614ae008802310ea) (ReplayFast.packedGroup 6 0x5124362813b1fa5006e1d3832f00351b7e36e80068dab0cbc8d346638c4a429a320c1c9285518be36a86fc8c1f0e5c87342f385e6183a275c07904ee11b6036802687b320e42c142f385e611fc23b882f010222421ebc379145d0bce1798501109d0f560458057006e009a1e9d1530acd0d461ce879509d50d2e8b5828b29490bce1e988a305e615244578545113a151c44b847d1152076c23b889085e70f4c45183d907ae0bcc4458641115e0d2c1a8886d032a0e943d09289104e20640db8719109e196443b93510c5d0d46417888b07aa0f5c2b083ab214e04d405e846d10ed0d2e1e9847f11450bce1e988a305e611fc41742f387a6228c1a8886d07b20f5c331864925120d2c179832b109d0bce2b08151218e302417988848cc70f4c45183d507ae070c09a884f10ee4ddc05e846d8cb24af43e4846c8c830f641eb864107560e9c4368885032a1e8441392a48c83190438f88a907a611f4451464187aa19040ca8d051a2221b4268c4d109ae06b2320c38907a6228c1ec83d70f424a2441386410dbe06dc42791610cc51b7e320886d26fa198e36588848c831c5c646839f10da4df4442462fa23a21fa312c0d1019a009a311c0d126dd0d461ec83d7032a06f4944434b87b20f5c2b383510fbe0d2c3d1435187b20f5c0a083512511183e1e988a289d7208c64643d389d615741e9860f112e22442f6872308f222a2307c3d308de2242303d35b08ce5102275c4eb1115167e39185748b331554390857089d715742cc85530c0e167c30785071152227427585730e3a22ba307d3290b33166444b460788f2167a275c4f709d503ce2ae80f28bb31ad487545d78aa646d22ccd1ed0b31174e9bb815123f212642e2c4e50bd20ba22cec5550b39167e1e988908b33166444e83d309ee22422cec71d0ae1166644e855d08e622a48f184eb115d165e01e805d010d16363d49462897f143402a8dfd0ae90f4e2c68597097e157c9cb83d307aa0f5c1cc859911de4af432c8823104a20a43ca873b0e7a11b405e881f23ea0ebc09d89090d960c8417f8301068e098c1dc4599897e157c361939707a64df42cc8821257a4a9446f4599a1462f2c44e44bf897e166428688af0b3a20cc24092e7117916762cc850d10b622ba2ccc50d105e16642a891b50b2d16662cc83d306fa12fc436889d109e2f2c9ba92c510360ec4442873d10ee0c8414888108b370c84873459987a606fc1cc859907a60cac873889c8b3315741e981bf07320df419583bb0f52425c95293310d8a47dc2ce859687a7222c25f83d310da1eec45743d3897e21b4445859907a60f6466d882f01aa21dc2cf854d0b361a8c2558cc70f9d16be34e86ff0c224ae22ccc5991115168e351918e8b3f157c361889c8b3b0584442459b89f632ac42745998902165c4548c3d08ea154c44b4597897e21b22c9d08902d912fe25f858d8aaa01522c2c37d273914be19590e68a4742743ae87a9104e4e7436e9330897f143425f85230aea1c8c4454523915e148c295c55300a9148e0ca83d907ae225c454854f0a4512fe45784bf0a56150c02a452b832a0f641eb87a30f12203c41092eb0daa3232291c3a5255e42b225fc4bf115d147621b8128897f47b444e8195097d13ae1e983d90d4615348c78bca89970df497586d7273912fe2a683d307b20f5c35192ad0a4512be2b092f2895b12b428e84ae897b1a74a9844bb875a080c140850506d20c5c3bc44b793aa2a9c5398aa111962a3212ed09d212e0972252d2cf10321f54299445586420c8c18e8a0c83c33b7c77284131dc1068e0d181e088a700fca3681308887157c0aec15d03590fae2a494aa87d30eb419a930487b70e9c641934f04060da4362871305010f2e1cc837d2a7215241dd86dd0dc64ad4998420b8c72448a0e5c263009a072a001c00304150f1600188a680df000c037436b8006188a009c00300250cb60018830860b000c42242f9800618ba173c0030bad0b5600185c482bb000c0ae429f800616ba137c0030b39094e001859a83cb000c2cc4129800604a20eec00309d5076e00184b683ab000c22141d380060faa0e8c00307b5072600183048273000c09c416d80060a7a013c003004d036e0db953e816718449dc407b8256145c021d3990a6e50d2011c16d02f239da00fc4a51bbd00661d190b4802306fc355400383a60744008800300f60e1c11b950b003230c476e88bb113e0f0c1128687110e010a001c0110392000c444889b003e036c426832b07761ea484b802301b6213419583bb0f52425c38c86fb0c9a50ca011c01f254a1bec1d688828007222403f80b3000500460ed8011003e01ec444401183b6161400881d50046165c0e88253111201ec0f28387046e095c1e58455087a114c16a834106760f1409786bb081a50642c285970d760044011812f03a209bc0ee8e2517ae392216ac1db04a6222403d838703a2075412b81e507961154479858d0b0a074c11283c707560b5402a860285ab224c41642c58a2a3042129c1db1112074c0ea81d100f60e1c12b82e727e601ec1c382e70cc622ec1e1852b04c2164c2c682230cd21a3a0edc3b311360ecc0e48641003e21c406d885703b621d4145937d11060c840ed88750dd20ee20e4c1c900f6094a0e4c3991112007c11b83910b1a16140e980110046165c45d9095070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x435c23f8629112214240f3406f80f611fc1a6838b0982158ca9192a10e52545c43081270ab6029c7cf832d0616220c03789b6861718a4a7a41278716218431b95170c52130422f90d711d253d208dc527226101ee47c834d023601ec277847f0c52130409385670fbe42744a691551291049e31c856127c21f3c1b193a8823701ec277847f0c52130445d9523089e214428485110cca21fc4488f2b26fa22242b390a90fc21fa419590a30e7a0efc44384cb04ce265203dc47f069a130447c88fd061618e408d8f15024e1264095807b27be48f44c586af0cb20edc795910923d2237a093c4c102363c5423f88e882370c2c1a688fd024223e423f84c10ac61ca4a8b811b01c22284204833319c6049c036886c881318a49bf88b4823743ac356855b2a2e13040a888e911a61b14274853102361022185c8fd0ac6130447c847f069a1cac78a86651e5613cc27e830b11fe2406095943691ff19644c748fd869a23e423f81e711fa158c39484c12a2e220c31483991ed619644a648fd869a11fc47c952303cf10f415d84c1046e3c54a8d888309e650ac1f781e7286d228645088849127140444948bb88fe22ea47cc47f0ff9234e3148648823705443e285310c72046c22e88f911f9102687586b30c72234c20488fd2846037c1fe80a7224923f6090838b017621b41b190d891a718e40b691470016234a47cc0a701bd23de092943487e71adc1f941e785ba3bfc0f38eb680df048403748f588fa2aca479c4f3155923c61908a8891df4df452e48ed852229a216ac55b05a9238627e8a9e869b11fc4a988e511c223b423f84c1069a257c23e847112ba076c4ab434d8c520d3408994370ff923b623f84c111ca0de431488e9064e23ae1cc814091d313cc4ac48e588fe253a471c4f30281238623f88dc91bf11dc4b548dd88ee255246dd37d1271235e2a48a9491ab151454745c582a215842e291e891a70ff484448d189fa26ba278c5630a3613c2467c34308aa3bba466d37d14f9232601e8f5e918f0664a0b44f1826613c2460c03d03c113c627888bd1c2521b643680a7004d22f668e8958917711f423889be916f0e5c88f48b59346261c4b380c90fa522cea64893a915f0caca6248ab8c1622a6049843a88ab22ac22a88a891571154455416382c6056c01348ad86863bba455c32b064e282a454ca1306522d12453cb7f16a61a8c5a748a38a0224c2450c4f3113f0edc4c7489d89e626a244dc3990fbe4ed43f4489792de4b3c4b2489388e224fa3e2c5270f89224644185670fd21cf49bf89a3079626b2445c51b1e2922262b387df0fc242748519441110f25bc4b48bcb12e52216279896e910713cc280894090ff192469f898890db21b401348778a9215144e148758732160a438c49f09d90fce1f9954290db0db48cd486b803a12848fe483182aa00920a9c1531061218631b90f290b70acc45f48578876163c2c386d0909b0c9427a8140907315841d890a7035a056414f46eb89e62b7a260c47f0dd6158c2bb87e7109a257c260894f067a20e2260c47f109a257c2b186eb0fce0e1c2bb953706824cec4a8895d063a01e426090ab0be602144aa44c18d3a1a9c87589590932142c2ac871109824e4404283fa909f4a344a8484d88fe1bac426894f0ac61f9c2bb833d0c520e1c94690fd12a20d841b192a51042428c0f48ff117da4242426c47f0dd6158c2bb87e7070e4a34425c3eb12a1211623f89489073425494c836106c64f6241ad2011f3120ce4b283eb12cd20c60a68026905f1a8c416c323230d20ae4b181b71269203695286cb063a4aca403c31b10691bae2b086eb07624dd485381ad01ae07942b18b63100e07041c3822b03d60954057847513a9201e2b18b63070e08ac0f58255015e1ff623889568dd74df42b086eb19560e1c1d581ad212a0f1c09d8317100e07044e589cf0ffa2732403c94d12a2253c3fec2a907361fce36587d9a3864a92375c6eb29b6021424694e48dd7536c9bb80bd26ea0d8c1ab937d129a254c4a883210d964a9441188290e721cf43ec895d0fe613bc288850b0dd653944ac95130d3a1a8c9e5895e8fe74a9441187390d96254c19094db0fe60cfc4a783eb12be18dc10e82568fe7536c2b1808529ca13f47fa86eb2a261ca434e93ca8fb3194414987d918a509b632c826d25791fc640392f905c91d360f490e104b21c0c97b451d84a60a0218ad19d0fbd032e156820d062900d601a80ca80874e549cc8043298e1472004c1450e9a0022164c6a7022e0b223f7c58124d9146628c93288f631ec495247dd87061af23ecc34900311f5e3798f748f9f07a484842f38dd2467a004c2f3001115ee179857a8f9b0bcc3e647c9817a04ec8fa47c18a0617cc3764219914208647c6479ba8aa52520fac3b1032e18e41c5822b03ea1e6c92092bb015e094c86987c08c4f0884348426f871609bc0f4862721991efe18f92168b5f16bc37e47b78a021ed62a483d28f4f0ebc221808b103d1e8605e88408f134c5c95b475b8eb645b23b3c399052642348254765865605023b0c39906f64af4145908c8d7b4adc89486bc8bbb1ea43ef880f07761774371882a8ebf1a7491e42f7874a065484e909705ee1e7a3a4d3c121f91d0e365886a8e770ab419887788e270df437dd2a5078228ba372c36323391b863ac8821191a) (ReplayFast.packedGroup 6 0x1f7c1a7d097213a080c3c940a38de20eb4115838f0b2e000c05480a301a60d3c013417f836e05fa494c47d150d1ecea3587b2924f03fc01b80b8905720ac0dd81c113c11afe0db8a328a6b4f6c0d342d98e3e0e2471386371a06095c2e082d90d7e14d245dc3ab0ac206b46668159117513d630c925a82ff13d40bf491b92361a42492c3a3297524861b18c48923b19643b4491b995e018248cc5011391244604c8a30921314044e348bb80ea1892451c4fd0a02279a450ccc70fbd227e30a86191585227651380db15cd225e28084fd09e6288a449d4d91e291fce2798a0485930e7c3f9421986560b22057c6870431017e05780e700bd078e14781e288870ebc221487786f6480a31ec1b70c7921d60e18874869b0de41a6486183724d2a2cbc38f10c1109621285968e8f0eb43a348518676192a022d26b04560ea49a08387008921062d089268f2f0e5c3cb4833a57646923fac38f0c6e1c423f6c5490fd90f662a487f485a7032414582d280df0c9403783d88feb0df40a046bfa0161afa3f6c37d0ecb14043b247698a023daa3a4c47d15251cd6192837921e910ee116822f087513c61ca828b28291306a2f8a6887830c841c8d2a507820a7a1a5c1e503590a7e1bd876884230df41a541f383a203fa097c1e5035504260e8825a81671b2c50940af815e2cd414d8afa815f0a541468b1680df02cc87a405f853a260c14b8b0080b7089401d8086801f01bc02d92f500de016c7c3806f00b651a4037805b013a1304037847f00b6003c02f812f070e08ac31c82572576082c057871f075207cc0849455072209ec9f78832821312640cb8561053e0dd415b8109171652020f9c629110653d2097c387041602bc1d491c503e6210202fc06f00b611fc260805f26fa49a43f6405f898201bc23f800f0e3e270444984712a01003e037805b28d201bc02d8563001e22ec02f926a801f065c037805b070e2424007405b80de016c108812f025613c2344c3b7129913c619e838703d21d22097c4c108fe01bc097805b1a0608446558629010a1a244c583b711bd0846037812f00b6340c23f84c109e20844919889d0e6a0edc4514735913a0e442a483b72a391a262b387e121461a241db873489e301bc3fd84f08e6b26545b789848d1325945b7897289e30844037812f00b6340c23f84c1113a0e441db8832872325cc4a38ba11359084603783ab070e0f1c037856107560e1c9d49209045a268202dc06f00b613c499c847f00de13c402d812f09821a241c391611c4e37fc31b8211089e18a41c889b72a051a2623f806f09e232ac39a44f180b601bc47d805b025e01bc23f838709821a2431b8e27042213c46ff83908d1301bc02d9445075611fc26086888d93177c27146898c96220c43b87f50ace266c3ef87e11fb2428c12e86c8872319a4344405b80de016c1c3812f251a11fc655871f10ee130442890fd072222847b5937f0cb2261a428c06f00b604bc23f8cab0e3e1cd62608949074a21dc4af88a1113e1cd47b5865913091fd649a8995131e12944c246c9912e25ca02dc06f025e1c7c1c3805b067607a484a923306c602d412b869ba9a21a1ca05405b88fe04bc03788830e3e21dc260869b0ace1f7c84b866b076608dc2b1864b1222266c76c8f1100b60a9428d86c90f0a103430088510fea3c6c9238c1f1df63a7c75949119ed64d6c1d18962921732f482c469b80de04bc38f847f09820eac84a864b0d35016e69f805b13290ffe01e83fe917f04cc70b42db8ca2063a097c06f070e04bc16d806f025e11fc26083cf042e22fa44ec963130e2e8449a412f921601bc0978387122104be45d806f12161e6c1e180e100de0cec1a08561035a0564a11889d025e18fc325885092270eac44e4911878e0eac070490b917601bc1c385631216085c10983c706c6241c12b490b88fe130445fc66510f21c2a428c47f098250ac34dc8bd02661a6a3cdc47f10a10ad636682b48e1711f44c9469b9336385a16dd27d01c104bea15943705b604ba29ac3870c6e2e6410f825685730db412a4211a2561c2c2ac937a83e708ac88a820504a63ef4436405f920e448c11583a928aa0e1c12b8725221a442c87593c922121afc1088499108246547e381f300c6017c45f853509d907ce1d4822b070e0ae4886879b1f19003e0378ccd01ae20e42b083a90456158c39286f1117e003c38381f30d35003e1158387001d1c1e383862b23f92426115947f1071241e31c91c8920b1a9c5794045808a0952481c5b118f11db62c0911285df16042be950c8397098c177876d039523fe0f593f691fb1b3c18848e98d761624a0548b58932234c45a808691a700f401c84c2916b016402e92f28fe307a43f8418582b6061244ec3870ac233349de81ad02b2508c182c36d0609003e891800f04ad22462198889807a549a43fc1eb229914e61d58561032e06b4173809309a514c62be927e881314ec204410983320422265d135041e13a2030c68f00c219a222fce351f2a05ac73c44098a721a6c1ba434d87022a52196d54305ba44da037c06f03cf11fc4a941df89e62a3a093c55903bd01ee01e843280df0d3403d822b11f201bc31c87ce80df01bc47c844f069a01ec2608c51189e435c23f8851024e144478a84f31202227438989c2824f01bc47c844f069a01ec2608c51189e)) (q (ReplayFast.packedGroup 6 0x48c980423980fe08e2147c8c705f108e61258239266a0a3c55f82d316222c1ca9a8009061234ba147c449049608e4a9a83890e3e4cd453b839f00120dfc95486cb14ce08a41478a408b1b34bc520444985a62a1211cca5514ee2a4411c82d304772a149cf83910ef508e654882d30f3a4e7c1a18ecb0472498ca57837f150a0aa43cf858c847308ec11e82391aa63b9c2248ea6825f158409742d3849616941698715210e1e7238aca9105a6421c16994310ca3080c9e7850514810b4e169937d0f39188e1d78623106206a2169ca9126fa299c16983b715a10b4e16988da873b2ccc1db8ae086ab0ea4985424b84962aba147c2a9032a0d541ce424b80fe1eb412593f504961eb404e871506121eb4125833b10be276454283230d96299c1478651106a3e7242fc7ad2466092e48d8135049520c60ab82f901fd092e3d68715049627e45838aff06120eac1d187bf16220aa418d8561035a04ec36591c084971eb445d824a85cf033403a82e68f930c6c418424b94ee52bc3e4885f06fe281c1258a16923727643e48a7710bf193c52083a526b62a149f6882290bb21f438b47158f5a1c549fa885c8e2b01fc42e813513b221743d683ab12362a1432786cb073e158438a81ad104604ec3ca885f14ed246e4ec87ad14ee1994194864f066a3ba246dc3b7157d217603f8a410f92276442acba1150920c61948b488f931eb43dfc389265d1eb63d68a908e7f0d1c39f47b3872606d43df47ad955e29543be8299279e0e6485688290e7a0cac99942d394ce0b4c52047a7871a50123bec07f13b1190636288308513051c144820d0c8245023bdc13514cd1cde2e293768e3301fc00446e586660ab40aa8c8285a70c9c169461d954611cc557453586d21b92221c319058d09de13b872f01a6033c03c8026879b1b2c49c40098136276400489890e4615d42ae850d23c615cc2a1844307564df41e683850a6a28ac50a94ab141d14d623789d288871c8c2ba850d0f2211bc4ea42ab8aaa1c842b9426b87062722108c54f26bd026e4e8898913b2002404d91ed108608444eb8bcb101e425c9be92a5139d08464ee82011085026e4ea89d91312026c8f6821113960e6496489dd13ae2f2c4079097254a1c64a4989ce842347b496489dd13ae057e2228bca813726244ec815f253e272c0af8201013627720afc9c906f604144ee916b101e427484b839902be4a944e587192662273c32686c5075a080c59d8281017a271c1b48534835f08a4145844282bf0e544e389c9032a1874114828b042245ac66b880f102e427484b877d0f3e1dec99893630d8e025c07f80bd28e609ac02882aa8213207c0d791f506c6057c0ac81088b970c8485c88290e7a20943bf88230f2a1b2c6298349068e456c3e482fe888719640648018869742541b187ce85eb0bd4a3942d183d20cec84a8c5717da02d212ece27032e18dc378921905a21ab43e783630b9617e4348424d8ac20d2a004c98913b20024126825d0e464bd212ec723289651141d389b713c2278c32c86cb1e564944003424d93aa00244ec898904ba2754126929f138e09344d4872325520e141ad83a913ba27342a787b284bb1c8c4c5424d820a1c8c6e48223123504162ae91e2818b0cd46e4400993b2262400480c513a227544c9929f138e4b244ee947d018d03164ea89d1132627644c48009259203144ee8399138e041405487a7139e0c8487391ed13ad041607f8075019a110c063c713139d031696489dd0a9e1c4c42a837d139627344e78c9106620ab49d886fc801327644c4800913aa031c062893a818f2724082837b018a093414b894722d6031c40d89310e7a28bc46d424d873250543d590a322d611d44a341058e3a03144c540c7818e1ea4a318a2f126e1cec49c40c7a13a425c64687930d96080c49c40c593aa27444e4929f018a27742a7861d293e203c4e3909d212e26d43c98203139d03162aa80c5018e0e34386912b0d661ab412981dd0bf21a3a063c0c506f62734a3183270f5a43d439c855d252a19342b689d70d1e13bc3538d46818b0dec94f871d13ba153c8b589c7276e21544e7873b139900260048a1b13ee1d845014009937200242a7809b13fe27bc1be861d0dfe206c39e8a2f26fa27f204dc9c9088a45aa004c9cb13920e0c30e82290e6e21744f28195074245ac4078817213a0bdc12e879f0ef65124a20824d020a031c062809b001126e64ec89891372080451089fb0ec228224dcc9c7136f0edc4e549b586f654aa39bc54f0e6d26b6a1e9462880f101c99849a98e424b0a4d1c319139d26668869109000d262e4c58b22932711d449746d9800e43a478886d91e35263e33b8f1884f308ac10282791f7a0742044c38f0c76022242dc22b075a216a4c6c5e522820a0a4c5c92f013227224c4c9d508e6276a39bc28b072a1cda4c2c549293d260e539811715412266280832b113112f685184bc807f00fc6e9405f80be26d24bfc33127d525ee14c8a4292ef0cc498f47cd8526295a399c38b22bd18be1b4835b05c5177639987cc87970df41cc9539079617743d59097214618bc998497591f211c423b8083152d1a3634687e092db0e0c3c4493b88ea24ea1edc33507b5259e1cc876492cb1b2c4e7465d8cba50b24b1cac10c3a2be249fc0cf01a6009a49ac37d148924b61bd8a309257) (q (ReplayFast.packedGroup 6 0x19464ba85630f3a1944056863f27c119462b182cf0ca1215623e8a688ca3194452f4835948e0a6453446518e1620d432886090fd21cf452388d914d120d623e8aca90630e341e8481d8aae0fbc24c942b26da0fcc357859383aa164a3f9c47f13291c2e28087f28c3b11fc38540198c3a00649fa8a5a8033187400c8a5e9013162445c47cd871243fa3e4c21d0a7918763e488bb0c3a006453747c98f9a1f2430e801927fa29ba3e6c7cd0c3a253a3e6c61d26e629223e4c61d0efa11fc49b86290f5b0e8c48e47a7805e1e623c5d4232a8d1df64e681c1129d1dee19d82e28e3307c4a74461d8c3a08e438c474d88ee2a2a38cc61d003217ec0f346b588ea2a3230ec0190d6a4fd44e889750ac618741c682cf29961d249e5869d257a208c39c8715119918764ba8563152a1ca43a4861d149a1c6454792bd1042428c22b84770d3a50ac54547198a0220bc46646b580321ad238ac32326551ad69fa81e684bb11fc4af894b11ba0e0c22b92b70d3a50ac4ac40198032296c12e80190ca711f453c425d84ba01fc00c825d12ea0e543298635139a070c3b0865914921da4056854514ea11dc9ca8a708ca70e544e68a7b03861fb21e2c0ad0c72542429e401984ba00641e285ab88e2298a1e2c07f0789112623b8a60878b11244e581c30766158c1678a650a8a259c1bd8a470b560f12224c9cb03861122328c47d167d182e2d78a608033006412e45f988fa2aaa1e0c50123ad0ef61909186803301fc4ba83bd0766158c00c872b07da113c2fc85a4803325d400c85ab077900664ba83bd0c6a511c2fc89c9051608a41e086590032182c4e745f9838617e42a2876114a517e60e1839512390ef64ba85f9077a02b432889dd13b6412c41090a3130a18449f046518bf20e540e187ed11e90ef62d294dd0baa070c1de45f98766158c39485f912ea18761c586392a9e4b44348822f2419182e05e86228bf353742fc83bd0516296448c95388bf3070c9be89c90782273a1dec3950dd20ef22eac28b0f9916ae31b80ad27c1169623e89da823f0e2c1d985630c724b4411785a50cd2176c08f45a58e52553a11cc0730471097612e858d88fe253229ac54512cd11261638a6a84bb097447243dd8a9229ea12ec47f04ba0f7404288dc87bb003c1d994db072a0ecc314844907ba0a2c4a544498ac6220c167897487bb45a444c837b12650f162ad863f0f4d0b4e01b91dc859f0e3435a82cf07d9097612e82d3078a003c4a543c58766536c114828b0cb20f0400c94ad12a10b4e4af862907950b1e2a483ca84bb0ecc2b18729038a518204dc3a1259901de0068bea80d701dc035802681132d7480440038136000c29a8003013618fc05693e10111028e1c792d1045a02b431f90f3009303fc03480e48007026c1c786f10146000c0cb804904560f7406a83b1248216ac13f90d3040a0742024c0030146026c12e8049289509e611681e484bb026c051800304f2097413c8a670cca2a443298aae84f3026c05181e900061cac31b824b8f9e4f8462b822d01520932001c0a3000623ec00180a30136012619d8049055e092a024c33b27b20d8c84a40039482012400181670f3a2152125c74d02bb01a40e840038146026c001923302b9000e378800321ae034c1e2415d8092059c3ce84491481028e04480a316e61872051c0890146187453b871f0136389c681804902ce4da409987c90092026c681945d150a1b2c1258e3e8147026c044838f265d022604d815d0092059c16380a3150a02243ce858d14ed02262cb822b071e0f7406a83b10cb609fc13c808906250b1e0ae804902ce50c416383430e562a14169879d119d0b4e04d822b07ba44348848dac858f026c1c78003019e034c1e2885b03a221fc013415d9522057453b421982ce438a0aec09b0092057469e82c706f2299c10c85590fea1a7454286cb10fa4af210cc04902ba2a1455482a904324c543c542c780920c941bc815d155e299c14988110f52425c85c8a8482bb2a44024815d26fa17520aeca7714ce0e6402486e90b05012604d82d30c6e1c6405693e105a6026c38c853d0c6e1cc402480ad263a0e3c968822d06c643ac0ec869d21e654d403f8a1f140e525c508865906f20b1c87a8a1702ba1e72163c3790d960b1c40e933085a70b4c38c809b0a6b18fc0568259043a09121a7c007208a40ac16cc40f0f210b4e04d952f0c39092e49082d884734ddc0908624813729543be8167049608e41c6809b27961a7431a94472a6a0b4c9cf8b7d0472026c12586352a6a1df40b382d3273e0e349e5869d288e0d3c5428aa909f64cac404873d053e1dea1a7c24b013654d43be82d30baa0d3c29a85a4869f092c04d95350efa17543b042d38496026ca9a8a9126fa026c12595350efa17541bd82d30efa0cac520839907761ea41a78a6685a70b4c3be42f5874a08a432c80c90f0e0bd413945358472092c1c6809b04134f2c35686b30c6a094c0a3868b0bf20b52080d09d0a6a0404a208209017a0be48cd802688930edc533409b8136295211dc71f2671026e11c824b01361c7c47d409b95221c640b3809b26fa08ea04dca910136059c38c409b813611243ce941c8b4b2b245d08b2c8893026c224879d14ce0cac328444981360b4e37482d28613182c18942d385160dec195881085671b4c7a041238566) (ReplayFast.packedGroup 6 0xaec05183bd1dba16546278c5105ea164405985631e2a222c2ab83ed00d2151c9388125030a135c2698f0b086a169c05085ab1e3e088c110944305ca190c25c845a8b5719fc20b8b6d2a4222722d3c4651b89127624e88f68b2b020c17a45938cfe1e3a2c8c231019e10dc05280948a8f01d401344bd8a4e4c42189c21305c10a16167872884670e1432e823303aa0dc413f82850cb60c4c35b81f117090dc61b4871906e108ce1c28685254e0a0c1b482330bc253fc0b64209871a08221f8c33123a90ef62b182fb0e550d2e336834b0ce219d482a434ba0ba19ec82b40b381660bee15d809d014509768a0805a83a7442c08c418f871a18d49e586b30d5a094c0a382830d1617840e940b3816604b615d8135014502ce15d80a312ea20e4096825d016613bc17d83c08167158c15d80a30ac20ec441c937d069609ac3948893000e063c1e580b2869725d415d80a30ac60e3431a82cf27961acc3568253028e074c1a583bd112e0fc49b643bd8ac625d431a82bb01460b3c1c693cb0d661ab4129814703a60d2c787847708c611fc780840512790976400812d85ea14042b182bb014625d41de88390ac20ec40d687291e2a135c785825d0aae04b41fa91330d6e1abc129935883f7169c30281fb0c3d09764ba94e10ace1f84851800f04b90ef69be850112ea0e349e582bb01461acc3568253028e074c34e8563059e18d41a58f0f08fe11dc2318f01080a26bc1de89a4869717dc28d42fb8932507a17ac47d08fe2572135c54913b9063e23f8946814711c4051415f9496164452940a38146006c00c82f504d6057c0dd82fb0696063c4ab434b837601fca9a8385001e252c4af83830476213a17dc18f05f50cb605e806685f706ec007895d269a252a033c0ff00ce0be2135c2f50146006417d815f036e25d425e9535246627744e78549254a2084851834b13ae09ac23b879084d712641f785090b5e0cb429e826a869743ec3c48611069609aa25ec47d0c89057e0af82f485f725d4051801b001e0beca9a832f036e06ec4998947070608ec9198938865f11fc34442fb801e0edc0db81bb128a4d3449942f58146006c00c832f05ea01fc51e81212a6a291400782fb12021e4424688de85eb0bd4241c08107e711dc51d42f5947a0fcc17a84fd09e612f4480847f12d50bd6241953505a2003c17a856707061f8435e90a3097a54c424c850b02561d7a241d53514890fce51e83f312021e6a1f9c10107e6221424884f315e10fce16d8a42865f028c00d801902420cbc24189752a6a291491983f2890725d427794cf103a228a1f9c97507e6271c51b882d08ee1a74a15879087e7271c51f882f146d0e8e9198ada865f048448489752a6a0b4424142fba57a208423f90a312c2503c4b742f588fe2582163c07f001d028e05189748477065495e8821104a209c3bf875d05e9028e00c80a30ac6151a051c0a302bf0edc00d411f8a022742051c23b003600642b180a31472047c3ce8a4505a2057c24c812b0a1648f434e844525d5057e0af8a3e823f047c24c8a3901460b1c095850b120248f434e82fb065e003a17dc2d1072a0e8c17d828b09fa2ae217dc2fb08ee2ba2168c54914890b1e2ab84991472028c16384ef11460fcca1583ef0d5e4db42c942c7858e0cbc1ca859505160b422cac9df0fda2b0a163c395001e3cec168411f814628e42d582c7023e16521f0c4f315790b1e16383e08b57003c79d86b10f56428c23f88868147158c0518547a9aa1e740c7c4771245028e0c78635288e028c0808635288e151c2d58081078916ae1f0859589e61d8455e43e1872a0f822a3c395001e3cec0a18535925a45a225ec47f12dd028e0c78635288e533c05181018a8a28fa051c10101460e8e2b387e90e7a13c45184101801e3cec3a08100831f18d4a238adf0dd615141d18659097a063ca6a847701022b7225ec9e51a4a1da2163c5490a8a2bca11dc01904761d240de8120847708ec3a4847d058e2aca11dc23b00361d2423e84bd0a0213cc4ed8127155512f625e80c9154a151c3e944bda2aa032484e87d30f5215142788aab0bb2295a168c595148908ee00c812188fa290a080c395282a0efc19589de8037296c00d810102420e142a4823b251a2974952882121460b4211dc33d070a152411d812b148e397c87e8a5d06c24a9417184bd104108ee72f8a65148e25b452e41218032048411d432f83d214f211dc1010a920f2c52f410180360404535823b10a9040600c8101024328cc0de8a5e8203006c080832f14d5040600c8a3314d6297c00d81270a6a049c2c6856726fe1f7c1c6812114ba0ab419985ad020216aa29ac58d001e14d22c6c54514c914d62b387e90e7a25340108a46865f049c2798a64862b54d44ba401b8036296a080c3a50201006e00c85350036272c35f89752a6a28cc2c68a6b074e0ab419783150c79006e00c85350036020c534848b14c116365d08a5c803725d44e5861d146620ac2c6863d0fbe006c2c685010a92036c23f89868b1b54d43f94535803216344ba8a5f0ac61e7429a8651058e2822328c85f146514d62b1879d0ca2297c0518635288e0e64385853513c228142a28f6b08ce1f4a29ac635288e291c532837b0a6919462b186510e5a1e7452f89cb10b6217e1cb87ed14d5216e566832b1dde1fb41c983311589)))) (q (q (ReplayFast.packedGroup 6 0x69484e87a9004a04a41b8d11f149104a61cb81a5213a1ea4012911f072e069484e87a906f61d74413812905db4d6c32684ba851301cc23b8862841301fc47c807f03ce01fc104847f12950826039807f29aa0b8c1048021047b1ebc3ae8860841301fc03994d505c60dec0128629047a253c1048959135a0f2c19394630a1612644a8895f21ea1ea465181550c9a162c26e8288841300944a78629072e0dec10442e380e62112168c3b714c50a660398482825328bc53640bb826e0664926407388fe01cc14c87fc80e701cc14c93770176142c24c856102a213942ab85c500c6037c1f792848177142c24c856102a213941d880bb0b8a018c06b81288087145c0214129825250d214cc1f100e509c609d820c83e3142c04081f0841b0c7415482c883e3126439b407380e608347f7807f04e232ac0f842719956254a106cfef0732083211ec94b0ec22532119c339269d01ce7f78a6514a601cc3b08cab151d083600c807306f21514104c32711c507c6526937314bd01ce03f807311f107162388a5080e701fc039847f12b101ce655807281a7212c4af407380fe034c279937506ae4df401281c500e608241f581f084134f2c34e880c81a73fbc06941c5929e071453741f1952a07144af41df88fe257a069c74900320e6405188290e7a034c0c7c5d51069034e1bc90f881474af4260402585f6028c06994db0049028e15d80d301460bec0128563026a1e720afc5cd108105063658ad881a701fc01282bb05f653547f7801880e729f40e2895080d7164403540678b22019c0698073004d049e15d80a281b74cbc52540258576028c093802501b60504518837b02be0b441e58a4482bf02cc44a86fb146d050609380b301b64d4451c4127816601fc0a08127004a057c84e87a929de02cc372818f0a9223c20c7c025024e05040af909d0fbe159ca6e852282bf02cc19f812b211604ec28581928283077c05981270282235c042856708fe23420a0c0b30dca009424c850b02be0cfc093812b070a0ea493a81410a861524a7384c515121b2c35792c1017a08ca0a0c385004a1264059850b03be063c0af833f0256159c10483830282203ca9886ff0d3a18449f182e3098e48f40f882b12296094c8bf42098166049c04288e0828302cc19f8025025605020efc7df213a02cc012850b067e04ac458819282830ea41c29097213a51ac3c982070281063e0938435031e159c05981cd89fa0214527418f81661b9499681cc82bf02cc042879a82871844032830282830dc4357862e824f02cc093802581b600940a0810101660f849bf86e5156d050601284b1004a294c2a280b3074a30ac320815e804b08f406d8025020205040a180db0166082451c837b0c921bec36284568283036c012810114860ef451c82990286036c176402583be00941bd814109e6063a0a0c1df004a0dec0a0818f8df608320a0c1df004a0e5c1bd823d0a8a18243e981410fbe02f418b818f113609c42388a80804b08f4059820911aa0092104c38d067a08220efc1df072e02cc25c8aab2a761ea484b92a5191a190454141df83be0ef454741df8a8a02cc9a880258166077c1d28c2b26fe1d5c3628a7d0276009225cc54509e60e5c1bd85670ffe1f4c0a087570fd20a6405e831702761cf48ea8a2f150d08f611e94e1016612e49a883cb149912e652c823d81b608f425c42ed873214d211ec4df29c202cc2a39351070608f435e8a8e847b159c3f090a307061bfca9887df213a06541cb87ff0fa60f64845823d017a04ec3cf83f105da0e8a2a3c5670fd21cf43ef909d01664d4454a837b0fa6422c05e813b07e228bc54444dfa9c202cc47993510796077a25cca450fba28fa258c4f314a510d62a48a58877b4d4405943a38d462a0a16ac6a3151d0b3e488938f15750a16258830284131c7c93a41a190e21ae206dc3b126ea02ce4ba80b30576028c06d800f0165036e11580ad21c1032e7b58c2b26d62bd43ab40b392ea068406580b309fa036c277881d13a5036e1e080b381b6032c13580b3138e159c3ef8147a12e427430340db83420aec10480a2819714041de80cb074654e45d082bb014629f41d68a4d0576036c05140cb877a2e8406583bd0746068415d80a30ac6051c16a82cf050a3c5428484772a410b562a28ba1041b1cec541414797420e949b58f6b0eca02f432694dd06f6051c31a8a4b0506083416a40cb8746158c06582cf1529032e1de83a50746068415d80a3152a235431a87571ed630ac09d864d0d8a051c53e80cb05a90ef61de83a30869115e3a38a36886b02cca9c8a38877b0e8c05984350ac60b3c57182d1077910d60808a39077b0e644968764839b11fc4bc40db8a92159c3ef9097191a1b1c3f090a301b60e0ca98804f0d42184c0e643a38a0248cc15d80a307520e8c1de85490ace1f7c84b8c8d26b61f8485180db0d8e292c32a838308ae1a840e6d097213a06541d2946b28924d6c6468227027a17440e685dd0f3d0ef691983a30a9202cc3d28a36874748cc1d181a12a6a2e8454443a3834254d405982d10a024dfc1d141a192ea0ef42ca82f50576028c2c880b3145210d427788971146155c1f6849900d2151c9388125030a04ec26184b9017a068484e87a909fa11f45b68b7917121ddc51344b9989e31446e280ff243a137c2328f0a886b) (ReplayFast.packedGroup 6 0x77c065810117421edc5444101874a01fc00d89cf04d627742b38f6b26d60e043ef82990c9a02f417b89d1044e4a9a065c1df12ea028c06581012a6a2e84494410183be028c06581df00fe0674051897508aa13040a387a90fbe21d4263817e819725d400d845700fe273c4e4837f01960d544e840cb80fe006c4ba845713920dfc14c84c50c12275a051c1df0146032c080424580fe006c09a89c6820325d403f801b0202110c0bec7b71489032e24880ca820309ac1e989dc819705f408080a3069a077c00d85630e52421c78a82030a120fcc1d280cb11ae0c94282417d8146077c03f826b0949040605181df00fe53841ec82450acd028e0ef89750036028ca9a810108860482080c4910147077c00d908701460c2c4ba801b020205f41bc88750f52425c17681db07e505f64ba801b147224ac263410183be158c185801b12ea115c39582031dba1d241bc83250a0a25ec51840a38616006c0ef80a309be04d400d8101147e159c08b817c89bf028c248d2690035028e0ef801b210e0c2c051810107b228e2051c0a310ea051c3d440a381462a3a185c01b03be01fc18589d7210e271c24884c580fe25d400d8457139221dc4ed81db08ee274a248d26913a10c2e0ef807f0a8a0f643df89d083bf1ed40ef849108fe0c2a260c56327ad124624884bb8712508400d449188fe1242252c3d913a1124631483d912a5091612289d088930c944d14435a12e42b21ecc39906f2006c32488eb1ed61b1418b864d267d0ef63c680f482fb1f8c3a987df212e0f6c09d817c81eb50dc5a0942a81470e9400d85450406032a00dc0a3086a03d400d80190f6e29aa051c0a3062a03d442a40a3886a25d407a801b00320ef41bc8325073221d43d587af21461f542998a65014629ac2a483d909de13fc30540a381ea10d400d8019077a21d43d787d50a6629943d49097014611244ba443581ea00844e543bd94be03d623f80f4848b1fa439e8875151e129454a40f581ea25d400d801909820ef418a8491048a12ec2ab88a1257a208421a856709de122c24c8ccd02b2131221ac51f0a9210d4492937d15111316469862489770c54a7087ac892325d431484911142159c27792bd1042428c46e84bb12bd0ef626080f5003600641de84c489bb1dac34544c5898a22844ba8501098f159c46b81db0e9913164508533077a2a3a260c0f50cca1304280847d0cb211dc78785091539130607a92bd104e1f5429985f88923257c252895881eb006c00c844501ea006c010849100421692222c54907021a9422286fc89234cd44ee432f871218fc1e3821d2a8103d600d8019065e0de432c80f4865f2744010c2c70041006e00d8a330036049c51a84910f6e0cba248c01b024e28d4197801b09220ef451c44918036130409043bd8cb21cd2197c01b065e01fc4e3401b865e0edc26283bd0922006a262c4c7076e25d42628a6b09ba11260ed844889bb0edc42a44c58b1a0e9400d8a6b14ca131423e8a5f062a29a2263c3b7077a0cba262c3791099130618a8a44865f0cbc42244bb870216ba25cc02113a112c64e681b714691246346863c891b11fc497448b8756417a0bfc9d1147229f40bf8a8e87df0fbc4ee448784521e1a241c117151d11c631f873088af02b431f838f21e5110e06a862285f701fc2b1879d05f628d21f7c1b714890116056804487c3049c4e643bd80fe272a122c0ad0c721f2412243918c72189c29e43718d9629fa187c57d0afe476217ac69d0d4e1c442ac8a8e85c7191452142db864e0e42168c54d261d0a660de889a80871584021428985322aba0f3c379088504a61bc8128815f1a0405741cd912e28920e2c01b164d06ee3788706834b14e4666408187161fc2039c19910d5010e28585d28043010c0e28043004a2924010843514b20a245b788190faa07342b3402180860084040894b034a54d452b807301c628c2040c043004254d40408a56834b010c010953514ae01cc5188371010302042458a4e81b70834525404385ea23e406d82db05c60b441c185170a9216bc407909705ea008402186310dee06940398025028e06ec0f380d3191a0cdc1d386c52856055434b830e85a30bd41de81df05c6008417a81a5004a0f841f78b73090e0b421f7c71f0712253c344837f07524c2c8b0895087c306ec3fe43bd85ea0b8c010953503bd0bd604082da85c701fc17a42db80fe0b6c23f8954834b021403983f281b7069452980db05c60694010802514922964967880f212e4a946468a4b0d8a0cdc1d3928d02aa4f1206dc1a5077a00841c48021034a12c4353880d01b50ef60128a4886e306ec4a542e380e628c40d2c47f00fe256404284f300e6069416d879126a61af454f42db891a01fc46e41a580fe00840d2895505b654d4a8f42db92aa124454e41a580fe069424680212a6a54420d2c48d00420e2403f80730a8a252416d895d26fe06944a8926912990b6e2a28299034a4d844a64299948606ec4ae4209841235cc1238d6884133d747478fba83cf28d40dd894e834b0b6c2458790829716e435d4129872654ca010c02100fe079a091c14b0245008610480bd00e6009409494d505320e5c0d2909d0f520dc41bd8021273a0c9c4a7429985c604a61048289053202f41cb81a5213a1ea409483bd076e291a1dec4f128c6006a094c0bd072e)) (q (ReplayFast.packedGroup 6 0x3ae47668ea5006a3b4a17bc7e71d6e3c7c6b18edd246a3b2215ac2ed04b208741d6947b05da0bd4129820305690bd6319948c85db0b2439742e389122aca164c08b01fa5132163c2c7152e11d44aa42c788de11ec4ab42bd836a1412108ca8d042228e214fca95036a291214cc22b291643ca144c6cb0be642c2138c5b124a909ae37986f502d9093602781e3037a4df4122824d0c2218dc31c812b069a4b6435293170e0109369bb80791fde09341358015060a0d5c9ba426b80f24ddc7f7846d049b039ca434245801e2a120f1c00f009e078c074422d80f207ec115822d290e072e02b80268257003c55840a7801e2aba027c38706824404a9b92991f0e0d841b1804f03d24f6405a82df212204ac34d8724809f003c7c3953706824ff402780a7057a003c991800f052a3b2c9f88ad7063a2b42053c0e7009e4ff41448085091e1e42027cf8727fa039c10593fd039644047c383412676091403c806d014e0d8407391cf010a377400780e7239e04b40c687990a164d745ae886d009e02fc6ea4245a2020d8c94c83870489072e880929906c60e1c0e582458d0e088412b41cb801e029c9fe95371f0e0d0499d866b076608dc0738079048a01b48e780850fca1e642858b5d1dd639ac76c8dc11e36072c36d8ec5041e001a122cf8727fa039c10540a7a7fa3e1c07380a704170384076412d801e299a053c3412676192c1c3953725323e1c880836304162e2c24d858903da476c0f580e70a160214096819302a6029c1fd84c30a8608360078a85156252ac53b412d8a1621cc096420b84ae1c6c34388e883c7003c1c581e306c216b41b180e70bde4ddca1281fb8f9e4efc87041e3a2024dd42f741df801e2a42033c12300cd076e54c879121cd070e20e879083830e4496c41bd801e29da0dbca2d0f5106a6453899b037205f60be8acf0d462b4a0bec6a51209051e0a3817c82ff1b7c3b9417d921632f47fc86dd20e1051e34e87db197a416c3718ffa827b003c9ff4089801e192c044412d881613a2094c05f1f7d049e0078297160e1d0c588411f823e003c9274121801e528208fc00f1366260414589908203003c99e40db801e2644a06897081a7003c0dc80cb1b762d22065c1b90cc1028e007839c80d7003c0e289ad1659013e007847515d501161019280804b0a4c2e54021801e11d45b8401b801e509200cd3b3001f003c00c81bd0386008401289c7026a272c374800f0032070c01081bd138e009409a89cb025a27349be8449139e25d414f812913920a4c00d89da804b008400790030031006e0568639177203fca2880cd04990066007801b0042028c00c804f00d6009409a84b0804b25d4022802480d700640278135001e032c0db8019009e25d41f58b6f146e203c84b83f300d6056c1ed40cb809e006409a89c7074a00641f58b6f139e203c84b871726b61b14059c64d07d1013e00c83a9001e158c41d8197009e1df4012822b24d64bd4419890712e9013e007883b0576013c2464019801e02cc0db80cb01a6006417d40d381a611149be83eb14b9034e00780b3088a1afa065c00f0166049c41d804f801e070437b937d009d02ce4e5844507c1028e010800f0ac6536c3ce80a3026a297a051c01b0dee008400785630f3a536c0968a6f069a25d44e8937d14fa0c6c1548807151e4af4410878d01ea1d32027c0d3129d006e23f800f0036257c0278a948037006c18a801b001e158c4a9807f12ea047c3ce8635025a4df42b08a6f14fa203410682f502760d5c0d6401b8036257c54a800f009f01fc1f7812d14f64df424582711511006e3a49519009e04d400d404f8f7e006c00c804f01462a1a027c7bf003600640278a5d014709c4245404f809e412c412877f199a122c05e813b03c6036a027c3ab065e25d200dc07f001e11f4171400f801e009416380b2801f028c00d800f009e04d451a404f801e006c09080a312ea040453d83dd00fe273443d80cb14de051c5248383074a0654280863d0ed21af4615875726d6013c3ef86570caa1b1c09e84690c3615ec24b87a2828f02b410540cb801e04040654121801e194a080c00f014601fc4e689750036115c524847d14f254d4537832b06f630cc37d87a9028e29b48438a3481970f741e58a7a81472394007c0cb001e0404051406f87020e6403741018202140403f89750702152400d8121223a421c4078147138d040603f850113b9032e05180210a021232007c0a30a02028c007807f12ea006c22b891906fe032c09092690489003e01080a30202003c47c891906fe1404090c3c1139e0aa4952831d09fa20841de89d2820312ec065c0cb0242028a065c0a3020205f401083790dee006c22a834321ea1304335800f12ea18d477383c102fe20e4065417f894610f401483f503f63b7a0bec0a3001e140425c410181460404090c12100fe047c280801b12ea115c03f891909fa274c43b81db13b5048603f83c082030084007937d0197028c48c837f023e14041cc892f138e148c8ef40a38196028c0ef801b0202091409a817c820325d400d81012a6a04d40904101848a006c08082a9063605fc1d880d5035204ec164417f803625d422b8a3114720dfc37d410182021514122897514fa2a0c1cc88750f52425c8568a8708ee076c53f4101848a159c3f4873d10ea1e9453e40cb8146) (q (ReplayFast.packedGroup 6 0x27240df871289e313cc52c82f523da13c2279c4f305ea03cc518871d14ae13fc94f8481129513c6529854d09e113fe52384f303a629341cc82f501e628c438e8a57004a0e5a27ac6a30a9a4622279c4ff14b20bd40798a3109ea252c94f8a4703a629342af92bd1042428c5e584f289ff03cc51882f50abe13f62aa857289eb074c5268a4905ea03cc518855f09ea06fc4e492c5193e292c52983210d964cc4410882321461ce45e58a590aaa0e3438685710d3a4b7a27ac1d3149a0e640798a3105ea13d452c94dd0e26292c96289c906560eec87387a914a6425c99886c50a0e202a27ac48114ae2924418847514a113ce52985510ae513c60e98a4d073203cc51886a310ca0c841cbd37d1495074e52480f314620bd42af8cab13920e5c52784f114a64a54283872303a513c60798a3126fa292c65589c90756128c86444df8d960e7c351871524de1cfc40144a385ea1c849698a58872f03cc51882f50abe14349948a5109461c8c1cb44a390920bd21cbc47314ad03ce17a80f3020b47b452940f385ea0e5c2518a570e3a29640828a4d01e627244348bcb1496203c0aa90970a1e4b7464686c50f89128e25180f313920bd42a992dc872f0bd40799309139103ce17a83970a1a03cc526810505ea295c2ae9329094711cc528439781e629340828a5708f2293a0e9c50314ae293c2f982f50b324ca452c864714a2185482a90610c9e074c82e40f3836a0cac0798a491742292c1cb8a570cce1cec5234397836a0cac1cb82f509e2137c283871d14a6439c52c40f3864a0de40da839705ea160c3d9879721ea1ea4525813b0c9a427484b9441191a02f436280f314a6128c4658a590e3a295c3b392fb148d128e25181b502ce13cc524813328b513ce27986cb149606d4362832b09be295c3338747148d13ce17a8397036a0cac8738a590aaa13ec8ae93450d3a1a6452444f189e6294c0828a4d036a0e5c17a832b09e2537447383ba89e3059c17a871d09e113ce0828a4d036a0e5c17a855d0656439c2ce8a5889e3272426fc105149a06d41cb82f50aba4a548f18a530a5e2962082c2f50e464a5417a8723020a27244628a4f09be2964a9a846f14a1137e52982f50e46231452784f709be0cf46e444df94a61a8c37b82f50c96143c833410585ea1c8c0b3810509be2962082c10505e9137e52989c90dee1a8c96984de89d3157439185ec89bf292c4408a490266192c9a441799a8636040bc8d8e898f15f4a1444c594a2185c55344c3913e2aec30b8aee8983258c57643ef94ae13d455241cb8c5a345c0cc819b039509de4f583ef036a09da25dd2430df112e6010844489270e1c9e344438e52192c2368f2e8783124c197422d83be08b41908244845b077c249822d04ee0c9c1c8826d96c603a2116c1df045a0c9c0de422d83be08b4136937d07821cec1db844284db0ab418b83b50fce4de45f393d3017a07e41368442845b0ab40ef8317003603a42f7814f26f2320c05e822d096304b40ff82f4894b0fbc0f1825126e60bda24dc7e701d1125e0a791d501ae13aa051c7e70145124e19581de88af112422b83ba892319f433b867f20d112361ac890c88ff02b423f845a85b33c3481a82d9203511fe587954088fb02b431c845a885f10bc01e83fc801f003ca2e4003801e000a004c00f001111de007880488db003c5ae4469801e52ba22bc00f275503a600780e88893003c9314445801e26aa221c00f13210fce0078ac887df003c4d943eb801e124a1f4c00f16910f860078b6a87bb003c5b243db801e2dd21ecc00f14810f4e0078ad68797003c56843c1801e25c21dec00f160d0e76007899c8723003c508438b801e2d421aac00f16bd0cbe00789d8862b003c588430d801e2afa185c00f163d0bde0078b1485eb003c52a42ed801e2a6a15ec00f15450ad60078aa88533003c4ad4277801e250a138c00f138909460078b3283db003c57b40d58eda445a037d4d1218900d60da8a36803f09dc20680d505da51ec0378203046e07b4111821d0106096492a85b90b760944206801f1aa23b34752844117ad007e206867f12ba00d407c84271ab235546af801f1a9909467568ed31ab62e4477a41ed84ee01f4176947b00de0a6413b80d503da09c41108258819f033c0b141ed875a080c1ac830d1bc60e1c11590e1044a0214041825103da47948ed87271dde3c7c6b18edd1e5e3c9c70d867b01f20b0c4cf427785da51ec03782b500de51eca4c82ed00de51ec14c80d50e5e40bc1ac80bd040609648a582bd04ee0ce4a478de30f4e304c0d18b8321362b9215ec72f045651ec176806f05320af412c82f5019e0d64101821d02c6378a17ac3ad27a2021a15ed47b05da01bc0f582bc856b176c48186028423266c10840d585da51ec0378299070e1cbc15a82f501aa330217ac35905ea2d8c25f803285eb523c43142b580de0ad215ed49904b10ad623c846f1549094e54981b51485084645e8e6280df4df40078203075a0bb49a0822b28f60bd412987d7056a094434082250672002418b86830c220e1c1bb90e10e5e193417b830b00de084454a406f857a28f451a8a450a9e01ba185c79d0aea141c17dc13303090bde10182250672015c17b82fb00ea24fa17dd4b7010d0bde206808310920bda01ac2fb01f2356c6aa8d4f1aae00d46a642fb9d9e) (ReplayFast.packedGroup 6 0x2660ef824506fa1ec2010c02101320cba051c1bd06f2077a04cc12b01b6029c04c80191fde028a061c6cb0489028ea9a80a303be078c16d40a3825a01ae9b980108033036c07380a702560264a9a81eb01d218d400c80a3017a52dc06180cb089e01aa065c69d01ce52dc8ca822d01d21c1409e806b114a0c140ec820501a6048406583d281a7034c1e5412183ce43741eb406ba3ba0a1c41f831500d60ef2061c0e90ab654d49e587f506ee04f422b87a9213a45cc1e9830d052e0b2a051d53501ce08b40f580e90ab6028c9e587f506ae0d6c13f813d03f2049c10b8eca814754d4073822d03d618d406181210cba48b4003868b010a16b448a865b07c2072405141218c0217f408c821b0505030e31a83d106ae0d6c13f821b0d21028e0f088c10e8901ae4d682f68033036c07380a702560264a9a81eb01d2038400c8db1027a0a4403540198032030c1f9409981b6029c095809903d6039ca4d81210146165c1aa81df052e0042090c0a701b604ac04c949b03d60714051c0e70242028a0e2c0a701b6039c05b812b0c6e0e3c04c81c5043a43320e2d49b03d6039c0e287bd1f8e08b493b8db2838b039c0e28597041507160f5949b01ce08b40e241eba93617ba0e2c0e7016e0c2c6a940998256036c05380e701320aec0e28fef0a8907163e681de8243039c25c82cb052204b204cd49b01ce06f404c8fef09490266073822d049a0cfc14480b7052e02646b640db81b604aa010c12b01b600840e281df02ce1c3c074812105960fa2090c1670e1e03a41928218804304ac0e28021014e04840ef829106360f6409681eb10710c6e452812c8243059c38780e9073a0f6c18d81df01d20484a1f43db87160a5c1de439d87ba0a5c18a4355816e3544185c54908be0c2a13bc56119f909c60f284ec838b0714095423d81d20a620e2c0a700424cd41ec40db80060a62010c167014e067411e853504e215dc06d8021088a0e7423b875a80432dcc06d9535004234bc365940d0389036e5b9819d01d211dc06d427187b614d413881b301d209da11ec23d00062a540da8ba107b509de6978354847b172c11e83dd02ce067413b844501d20fa419288ac847b06740b385af0b9209dc2e583dd088a112407483e9047a160a2e5c167033a09dc5d045c980061ca42d7c0a70e3e04aa184c32914f109d61b48274812b08c49c1809504fe442c88683088b5b263420545aba4d608ac1c392db043a230a2d3d06d221604640fb82248b4b20fc008459da28a451a2cac6a50d4e2ab225ac133096a4a72067c3a9066a0f1c1ac835b19062ffc03a80ce8b231a943538b8c8b1b3f043378fc28b17155400145898dee51922bdcf9308ca373a0f6c29303d9117e14c809981320af21f5c4411f121ee41f541738d9629f2011c45f0046380c0b98e2e8907120c5374571953e2a2c4658a9885bf0cec16f45678d962a0a168c95f12b20b444a845638ac6105c207902a8ac7405c20e90448ab317242e685cf1f010f8636583e08a93026400841b186f606c41dd402594c2009454e45479ee640141328f9a8a8b0a6416dc1bd025a091400d824d05b60a22044c729011114e6335801a8a6b000c095429381060a4a299cf1925563c1a28cc5191479071e29381c68a53430c87545238f2212141294519836a2a3228bc62523e91426294924483873cbc83981c32065140629487ca89ff1f1496e44f395561a8c55944f189f60b4226fca79022e2aaa203c399080d12fe3d484990a0e328a173c24300210a4e23c80f2844f1c9486441d39fa219e47e440f385da074c11380f305ce29fa113c1d3000a0bb41d7881f017a4b14079829328be20a40ff90b30e7a089c1a488110512274c399832514e1074e17681d3151510d618f8a7e85cf0e5401241d385ce336a082c4db10ae1502079c0f3086a4a7c08240f3a53e074c25f80f3001223bc9698473167912fe25f8553253e015423c8b36897f074c079929f13964b4c47741d383a61eec94f8a6a886b157c36141d383a64a7c8f68a6483a703cc94f81d326fa10d400489fd0aa6175c02a84ef140217cc19086cb0dda200c251d0970fd510d60e9929f26fa19ac52e831f28be13ec36588230e721bb42f984bf14c10b4619184de83a74a7c52f40f3a53e157c0798519020b11e453040f388e64a7c5314011820a0bd400880f31462157c1448a4d0b3229641c081d313921a949be8a4b073e1b2c42e428983a6272408280f314620bd41cc8379064a0a2452b82d1253e063c1dc8397886a1ea2168c28914ae04140e989c906f2252c0df908e8513004408282f501e628c42af859d26522964528854f26fa52ac52541d38022041417a80f31462157c9628a4b03a629649948a510a9e52aa0e9c0f3146232ac5268fef148e0bd49628a4b073e00442af859d004a295a008c2f503a613cc52984f1020a03cc51882f5022e004452b87230e3a293452c832505a20e5a008c10509e6294c08b84f109de03cc51882f526fa14345258a4f073e0c7414484a3148e293494f83790022252a279d1ed05e913c617a9295020a0aec0798a3105ea294c9be850f1496272409986cb0d4e045c73293691cc5074e28789c8820b074c2798a59149a0bd40798a3109e2252c94f8a47257a20848518bcb020913c62798a5903a629340798a3109e254149be8fef1496))))) (q (q (q (ReplayFast.packedGroup 6 0x88c1d8840d04ee0364007805b0aa630f40638343032e09bc09a802905a6021c01e845b08b21a0c28440298762103400780d709a2016c2a98c3d018e0d0c28384ef0432065c137855f0cd610f409a868b000a06b441c813b099e1364269802903de0c0c2f385631ee204840a4815f1d9e3b342098ed282bf03dc14341499aea35c40af8d6e82430a240088241289d035e2eb800e818f157c0c491b4801f19ac01086f700b609dc06c840d026a0ec40a480c70eda1584a5c8087245e035c01e833b001e476c090414981b204d41d882e90b3a15841b4835b29720874917842501ae0b7c404800f0243126426440d7826a0a641368342818f19ac010805b04ee036409a80c701ae24541a140d7853203a448a870e818f0cec37b8317081a24540078087245e155c1fa80d7226613bc34e91870489016e1d8937500b604d40908553187a115410c8149039a277406389d0839b0cac0e64149847205240df81cd864629f20a4c9cf06422742090c3c1234e091418e83230721035e24c8561095e138ca4e86c0801f073428d864b026611b40078e5680b71034335813500b6008437b825d01ae494c2b081511956080c8fc808881af097409a805b053209dc206812103ea035c13f80fb03cd035e06c80d7004e0a9c13d82070d164c6c0ea82b702910a9e1d88225161e170c168814883eb00f401b82a704fd048610d825d0cd6016c01086f704ee035c06c840d026a0ec403c82210bfa009c168814907fa048416981f50456124c04442d186d20adc28e41218242116a12ec05b026a0a6413b80d9081a021ca00803d08b6097413f82a702431a1c09042a781f235fc20b8d7c84bb1dac12e405b84ee0364206813507620a9c3b5914126ea016a153c5530abe09dc2068135076246d40d6857309de1e640c380a109b204ec38e803d23da116c13f868703ce158c144c0fb050f0b441e6427f9f26103c7c842758dee008211cc8af116508661c6871d07a107ae19c8496829f1bdc14c814f0a7200820a7c14f053203a49198b62829f0e3437881eb04320ccc1d7915f26f2053c04894d704ea037a10cc6f70042082e29c829883d70a6407487e701ea0cf49b981ea840b4dcc07a4203853203a41308fef0fce0cf40f5420187ca00920f5d1a70259079e77084171dc90786281802483b719cc76b41d9873e21720b0c94f0a9229ca007c32f001e06f2019c0331c9a103c7224033882e00ca079ce0908ca3662019c41d1c8500961768161153e00943c880330e421c745458a9d01e629c41bc83270c9e43d2079c0f3004a28ec1768161153e00cc1d2871d0e422a2c3c881d914fe0c8436580072662101c06a8823068e0dec3ca82fd149e07e49d741d981e6009451d82ed02c22a7c019871d153a1e4439d8a6127e24bf2079c02514760bb40b08a9f00661c7454e89d301e64b1c3d440f3804a28ec1768161153e00cc38e8a9d0f221c84545832b0cce29845d08a7f074a160c0f0403385da058454f8555266d0096176803302c22a7c2aa92e105da058454f87bb151600cc9628a7f07261c747f7802480670bb40b08a9f01e61eec545895513a600cc0ec871d153a0a745d987a9212e517a0ecc2ed0abe058427e8a9e81e7058454f82ed01e6080454e416182c22a2c17681d90f2228ec0ed8507153215340f58a7f03ce447453886d5076e29820f5c2ed03b6143c4e981d914761e445d041e783b21e4417681db0a1e274c51d8ba114fe0584545833502c22a2c0ec879105da076c28789d314762e8453f83a70a0e2a6440790a3233a1b841538a710652519a0edc16115160bb40ed82ed0aba4ca499241db8b3e2a720ecc16115160bb49be8a7f1956274c9a3816115160bb4aa5813b09e1058637b82ed076643540ed895502c21e44019937d26ee143c7f7937514fe0e642e28a6106c24dcc95e84990522293c41088291532428c39e854d294e4bac1dc8a710d3a0c5c7f8416183b625540f581e702c229fc0ec8a3b0dee43541d8937513a60c7c20341eb85e629820f3c37102c3076451d86f703ce058453041e783b60bcc4aa416185da4b144e98161075e43541d9820312fe0cac53884070ae21b1428394a283b3076c4aa869f14c20764389829714fe51f452741d983b64bbc3d4909d03b1078639d8a7083b7078453f82ed26fa28ec3c8855d00fe274c1cc86f721aa0cac9ce84bf03b5078617687130f2207844e9886f15321534a55823914e1078617584350dee435417686cb24de4d1a0ecc86112a907260da8948838b19fc83741b1873206c209ec3fb0b7e0fe2093c4fb137904867f6840f1fc501161d6804481eb039c17a8577009f01fc027829881b7091414c80e901ea08b400d80a30cd6008406d86a5287e0e2a06dc0f50532006c33580210dee1ca409080e901b61ca42218f2f0ac20544a4e91f8824308b414c80e9115903d606d829901d206f4061839f063a0484655832f0e2e208484b887d0d4a1e344018021063a0aa41cf87eb08e61f0443e82bd05da1a9c07a82b4824303a40de8349070200843f58823104a1e543bf8121025a0a548dd412181d206f41bf80110702008433582a9073e030c17e81f913323e3206dc29901d20f6412281bd01860e944d682a9063a323496081df104602fc3ca812d05fa0ea498581f906fe4fbc00840d38e462312065c59114f1) (ReplayFast.packedGroup 6 0xbc04280d4805f0d04036820f0eda00bc04291ed07fa497c15c406f80a60d041e7872100de001c8f6941a80df014c04a80190d8a01bc1a0806d0aba0f3c39091ed29a2502c2e086b9010a127c8a384e280df0d041e7872125c647b4042806e812b02549818052812f43bc77586dd1e21025602983a906820f1c1ad926b1b924c9c87e80190176039c0808085032601b403c809505da192c0658a791dd6385c6af82bf23ba492c759409587524c9c3258dc9012a0a6c06583a5155502569358549012e0ea4993864b078e0d7c1ae835b079e372407380eb14a2009c2a9855d012a10dc2d385412142136c10d86d8820301e400c8053075249ac1e3835b21fa039c92e93270c96040405d8dc90206530c09b808501d5040e6a986e31ab103ae1d480e701d646542ce92a706ea442c1fe41018176039c6af80eb1b8201e48ca813680a703ec185805301f6040400d92690259040605d83d88113030c3ec40538036013c128401b80360a4407380db01ce08b405d806d0672014c11884ea80a7039c5ff8fc728f1006627780190a1e014c02782f5048a0a6c1468021025a02740de86a51019014e00c850f009e0cdc94682f506b20a340968187190500de54981b9148500c601b803b0919006e05d85ee8033143c05d80e70a1608b400c849b01110066073822d0322061c0c680bb02ce1bdc3f38e671c1e006408182eb030a040436784d50d9a3b8400d805303ba0514773874b0e9e1d8c3ba920f1d76084c7538031182d040603c806d01ce08cc188811f0202084c1c7863706da095a00cc0bb03be0a7400c408983220222134d0c1163505461348a8c81bf0adc6da40bb81be3fbc0738cab2a0a010e9ba93772846521c1ab836300860f544d04043a6ea0d9c1b1937702a2143c2af805701ba009c0458085012643841bc804301750ace549829514bd0946146801082030404053829504a1037e7f780df009e0a46096829103bd037e7f78011051a04b2045c08b1f8e20e406f4001856614341598001084e3ce2000c39105863cdc1598f3d01060a6418285cd0606000423a848110810c1615982c31e7a17342d087c30fee14e41824391885a0ace1618f3d05d20b6c79b8f39218613541598f3e85874aac79c843107220adc79b842b04da430c70e85151e7e3a941118f3505ca05d416189cc8723088c21892ab1e720adc79b90c31e7e10ac70e826d075a3cd417282c30a160e421d6c43125563ce41d682b71e6d0eb621590c31c3a3cfc1118f3502d639bc36b84d91e810e961798f10873b3bd412d8f0c84d328f40dc895684cf09a41ce826704c639ca1cecda104ca36a2134ce711cf609a46d1438d836628f20f6c00303da00821c1c38300210dfe2d18bca85730dfc7818f0d05723bd21c5c2e902423bca1bfc37f05be0094778437f9e020b4477943798a4e1f149298e9486eb36e46db82b91b690dc64ac860f12bd0da64a9855d00aa478c3e2895f0d8a3e2c646435583721ad21a8ca8f147e06e44ac434986920bcc51f434985e625640dc8a8e867b0cf40dc82d585aa2a5219ec9590d46257a199c33305a60adc8104333a076096c80a431fa052096c82c431b8aba071c1e482a6862b3e947d782b91f710c367d182df1f410c2e07380da861321841ec4305881a17d2181c40d0805009620f802485fb11ec01242f788de0092179c4f700490bb6247802485d3107401242df8832009216dc41700490b4e20a802485a3104c01242b98822009215bc40f00490486210802481530484054407780ee52da153c50f09fd05fe277817e8513120c4e84287883a0faa13fc38505bd07260df81c881eb03d42f7427781b253e213ac0fd05a509be8f1800284db16d4217425d81ae549212dc41b004908e627c8024845f4d0c9ad42198e561ca43358274840f09141ec81bd01860d420fac2430b52098c15087830f021fe485f857883df08ac1c383a906e9076e4768a9283a3130c26041bb88ea0af20d1c4910b1a19cc33c8fca831346cc0e48952829301d40348026826305d40b78e0c8213074431280fe806700cc04180e588f20092068c5f3004902a67fb86771f2d02060a4867f03b500ce00192c903de06ec040803311122a942c5838f0de2157499b8703034601a40e88073045e4ba46ff408183de0394004803300064b242c5838f0de2157499b82ab0e06094c08480d101fa096412d803b01520db2019c0030b1647ac2c5838f0e221844032870d037607bc0018569006600e40c6813102160622019c0030a1a0204001838f0b161c342b481bb03de1c4431d83ff0c22019431592c90de2009403a806900fe002403981d1004e03fc0e7809309be265c01940818b160e3c388863b0e1a000c0dd81ef2592039c11b92ab044610c408c807f0102086c00484df03e9080e0e882b883eb0c247148e3d1c5e552471c41ef80064194294847083cf024c07f41d594d20edc52141cd8cfa19dc7ff41bba3da000a072c0030b164b7200bc01d002e0392054c3630876437a03bc0a9229a01da0c4c01d0375057e2428024824319fc090414f83462a940a78ed50cfe3c5a0a7c6791dea3b4c33e843f154905264c78ed2824319cc7cc40d98006053a06bc58b0aaa053a063c5bb2319016e92b84dc801f003c012807d107100a642380291ace090c6c540298482091c7aa400f80b6)) (q (ReplayFast.packedGroup 6 0x1749178087023a00ec1ab928681334df40e4402f80ce0114017937d246646cc4a9402f80ce000c2a98045001215440179233013215ac2b28ef3047226c423a8b7a813300bc04c8002805f48cc00185530aa200ba04cc5510aa6159477f4067800648cc9be8553008a0264033409b947e06d4547409981120022033c0670006154c2a8800f0aca15ac04bceff056e3c2a033c0030aa61544007856b09de48cc9be804501ae150c26a84d706620c4408e836306ae1594004821304364a1c05a8113280e1a7400e8097124e095c3088095053e146437c88150fa2019c0da8a3f040212b204bc565205e03f434789170346094c0a740959dfe0ba478f400f800615442a98565001e000c2a98045001248cc9be808985ee1462007c021008a000c2a880d70a4a149c1bc92ab02b6138c00794070eaa2e02035c1b506fa0f9c51f4067805e12b4547404f82ea05dc0b48e82808b000c287815506f100861c5839c801f1494293800e8037006c77a82b71e05006e17482db1de1003e8dc84e28007006c03f800f009e0084156804507b21e7400183b7062e1de40964021837a011400781df00ce0cbc3ce83250007013c02283d90036000c09580210022003c0ef83b70b0a06dc096406780fe006a027c00f03be006c001812b06fa091402283d90f66030a022d37d003604d409692bd1042428c14980a7001e077c001812b06fa0084008804503d214f496c86ff0c22092a022c00f0432006c001812b0526029c01080110382083200dc01b01b6003c0ef8299003603a40de94630f5242749be830880370a640078b630fce011400781bd0146022400781df1fde04b41ca801b0042004418c824d014e0ee425187a8808b003c14c8b630042078c0084021801e077c11b8021048a01140de804f047a2d8c3f39379017a07ac258404f80fe003c02281bd01b204ac0108245046e077c027879d026a12c409680bd257a188c41094cd0579013e00781df009e04d43b0812c809f003c02281bd004209140ef83d9009e0a2c39d812c809f003c02281bd01b24f0a022c00f03be02541ec8045035e04b2022c00f00d602543ce8021048a0f640aa804f101e425c9ad864d0089013e007806b012a1e7402780030256008412292cf22d60ad403382bc812b0084044d37d048901ae007804f03be0e64035832f0b061ea484b8089026a4af40964089801e077c035832f0732160c3d49097213a008412283d928824d6c1db80bd0c9a2cec096406b801e077c1938021048a003c0ef804f000604ac1cc837b077606c43d487ab057a427485192cf056a07c409183d9065a45ca027c00f03be0a6414b8399004209141bd822d07721ea49be909d0532003c18481de80430bac02780210256000c105404f801e077c1bd806b07b2013c3d9832e809f013c044406b801e077c190800f03be013c14c8135025a0a2c1c982eb0131013e073800f03be0a5c1c9837b045a1ec2007c09b048a003c096839b019201ac18e8323037a0cbc06c804f0bf604ac008838308d20f6411492a510421e1c04b808980fe0a62035c095053202241ec800f025a01ac14c800f289611d448989070579025604483d90756026c00181ed017e013c1979095012902fe04d8245001e04b40088383045242540de820d0a3e4bc2044c09b048a02240ce800f025a03249528097053202fc08080c380fe0cba05fc09b048a003c0968089055206f495288270eba208c3ca80c3060251cc05e8263067639dc7ce84e10af5025e413875d104a1dfc1a9819d073602fc07a828d2776069a044c19d001e04b406480890256000c1028298811306540ce809b048a003c096839b01864a9441088230f2a0bfc080832f009e00441c18486801f033c0078097101e425c04d92a50489003e06783a9013609141a2834706ee0e0c1e3804f062e0cbc00781010111003e0678381037a0ea437b809b001e089a067c3a901360914010812b01b206f406182a9063a0e7c06790ad10461e5417f813b20bd033e064812b00060e249b08576812f033c008926b062e013c197809b048a043c061839f001e0f6408092a51046209c3ca875d0602069c0fc87a0801f04d40078096821f033c2c48010819f033c1ec809b19560cbc04e8094819f0ea404d8245032a033c19790fd037a0aa418e86a50d2a4a949788821047e2c92067c19d013a026c10340c9813609140648299021e04b409a83d9019e06f49a88ba1065d033e04d824501920a64087812d026a0f641d480030256033c1c1930a821f026c122810f037a0aa406780110736047c23483d927f21d648aa411f821e026c0648299000604ac04a8cab065d043e9fa83d9019e00440648299000604ac1c1809b04760912067c0c90532000c095809b070e013c19780cf0756512c1e382770129033e04d8245009e0cbc5d083d881930c2c04dd37d074e0f6408780cf025a1fec0088229066a4cbc1ac83a10192196495e8825104e1dfc3ae82732826026a087c7fb00220a6408793730259043e1ec829924d215dc04282fc820713ec4164101848a04fc1ec40eb89de143406886ec81ab19f40e24025862a0c3416880251f5902ee23184651bc1025e0dd8298812b030c12281bd0d4a0e040ec406f821e367a029c0fb1c2d00be54782011519006607d8053012a00640378341005e025c003402fa5c6) (q (ReplayFast.packedGroup 6 0x61c15c807f02aa245419f818b26d201e4012804306a200dc1a480d103223954254901a82a708dc0a984db035d0a9e0258085048a056e2b281e302b506a62a686f882a30d4401b815106920344100901a833305441a882010351010e41c804300bd047e58d90c10bd5012e0258085023e0c8c11181870412071c39b8237040a07ac122807f023206dc32581a91dbe3be477d84670dae06620d4c64b069206a4810411f830e0214046c299008e0b1403f808d0602069a046c187046e08140428021038e1cdc0f58299008e0b14122807900fe0d240a8847507be047ca26808d016202643e7864a8097061c04281c70e6e0a6402382c500fe0c7c0d3830100960084153830a8097061c11b807f0532011c1628085034e0c0412d81c70e6e08140f582450442088c0db80c90c9651bc7b2819300960c747804323830e071c1808144863f0214174431d86a206a472884a720750c6e33f867d20a9032612c80c8816302c405b808f05890c1609082d304b6403a153c43f02a106de9558245046e061c0e384e302b607ac3aa81b7067e2e020dbc187046e071c0c184e4814f039405341af83c6066c8764145846e043c0a786c881a70e4c2cd40a38b7244ba04cc31f02420ba48104047830e08240ad81eb03c60c740ad82450132011c0c38209038e062c0c182a72426034c05180850e6d034e0c381c7046e02640c184e5054e17a40c5815b03c607ac12481af0eda478436840a3830e01fc0ad81e301a6028c3f240d3830e01fc0ad81e303d609144ab87e506a2047c06983490289034e03f815b03c6255c15386c503d60914239895d01a6221c4b49459101d028e23a8150813302642dc80a3060a056c0f181eb048a06dc8f891fa836f026412280a302b6078c0f581e923f5026618281870326056c0f18245036e07ac104831d013210cc19140a3830e0c140c9815b03c609140db820903d6192c18e80a3049214c418d840b0647077c0d886e306650c763438531010a043a051c15b03d60914325830501ba061c0c981e3036e01fc051831b813210ca051c1eb0c9600840d480a2860b056c0f18245036e08dc0c3807f041207ac0e38867067e0214111834118321cdc01081a9069240841749058808f011c8a7411f867a047c1a841df860a0b4c0ef43199de60adc780431585a6096c7d0430d8cb228ca185d05504b64092091c1231f710c260ec840a860b3f9415b8fdc86073eb415b8fa2836306c480682db203506c615b82e92069000e0d8800281a7034c0014045808a000a180d2e300050bfeaa2800281d703ac00140438086000a17ac52b00050bb6274800285a30c6c00142c5a4e6000a09ec13d00050b0e25a800285831eec00142a7854e000a15fd33700050af628b8002856b481c00142ab9092000a154c5090005071e0e38002853314040014291858a000a062c0c500050a36155800283af075c001428b8b32000a142d3290005015602a800281bb037400142778bda000a13ad081000509ce5fe800284af31fc00142519972000a126d2c90005092e94a8002849337240014245a3da000a11fd163000508f68f1800284771b0c0014239a25a000a11bc55d000508ce2b480028463141c001422d8a26000a114c50d0005089e2a8800284331c74001420f8abe000a106c7230005082e3908002841315d400142078ae6000a102c56f000507c62b6800283db15ac00141eb8aaa000a0f1c5530005077e12d8fda83bb0b4c12d8ef0838307044ed41d98c4200cc29841d39daa19e476941c9850a4c6a0e2c00323da154c02a912d08ba01d498d41c1800600242a9805501c9035606a81d2837b46a400141a781d2069c4ab41bb88c6030a0dcc07529f500c601881ee836f16ec1ff41b189423a52069c0d306a214ac288835506d106be0428154834f057c074895c83334b040be4195833606640134037806e25720c8d02120760b4482c418da28223f48a3415582aa061e287800282b74b7400141558006055418d414f8026445a0a2c201204104fe0ba816f1ca621cc749412d84b20042095cffd1fc60b447f6412384b604847d241198026046208fc6a312e5047608e825b05a6404208ed01d056e40da087c0130c050406228828e81eb03d417482b7207d03d681282db202103a617684751549036e1248010819308240084013819217f42ff801301b30bdc55240b58afa102a009c5fd019217fc00980a785fa2572009c5b50bfa032405385b124e610dc22d843d0b6e16cc2ff857d01ce550405580b50816036406d82b700fe088c4ed801314f203a41738fb505823e4a074cf4310b205d40998e2081b717fc2fe85b50b6e032421e85b108b6029c0739541016a15f42d9840b01b202ac939843700fe088c13a89db002629e41948fdb08ca376206cc0d91de2119413a8db481b30adc7558ecf043609d475f81f51b6d02d62d885b50bfa03242db85b30bfe15f405a840b019f3bdc15b8f04816b116c05580a724e610dc03f822313b6004c53c80b50266137c48f40b590b2029a009c0a705ca033c05a801304a5035e33e866f0185033e05a9094819317fc07240c39f520adc7d940bfa5621b9a051c333013313840a3406787de004430c84c4808b108c4be813c805f0dec008400f8006154c022800900ce00bc04c8551001e15ac0518565012d028e19884d509ae) (ReplayFast.packedGroup 6 0xb5c099417b815e05a4064413f827e3fb20afd033056e414205fc2e91d3502be05780be81e700240ba80f281c303240ba801a80c70ebc03181ac80cb019474940af85d20adc7484015870e020c1108223237e011c1e74013802a004c07e80e080ef165453a86a314f5004e0e585ab0752005411594550bb6004c13581ef232a52dc8d8926b043e52d4249910c802b0e1c00a9123045602bc12a821510263e3200ac38701c2005c0248015044201da0aec237045207c2061c0c31ba1056e75e82b71d7d055e76782b71d99030e23380c282a7183434541319e9e0adc7aa40db81b6024406d82e7026105460ad82b705d23eba098cd87056e362a06dc15101b604c20a8cd6f056e35c201ec03d056e0ba47f3414d9dbe0adc770412384ca466208ec07507f900f67ef82db1fb500ae01e811d045200ac07a9259034500ae01e811d0cd608a4111814f1cd2043c01585df26f6048c098cfb1056e3e9a091c677039a1b5c83a411d823a00f613681a3045200f41fe866b221504763358229023a39a408785df01ad047633c81a3045201a433e8fa5056e495c7d740f3801205bc0bd8e0b023a109c216808301e63504a8a80f712ad03ce16480f2823b00240b7811d0262382208ec00902f605bc705804502460ba4955811c808b00f4022413185b60adc08e8cb11c0d048e703816f1c2104760988e148193032416d82e91c85032672682b71c89026671882b71c6501fe11b827701b1017e02f8237048a0a142b2405f841201fc064809901fa0ad402383df154a048c02f867d0239048e91d8122813301fc09180992556055a091c07f01320324091815101fa082415a814c82a337dc1748de6829b011c18d815e8133053411b815303f202f40a8806d0bca0a0c03f812304c603240ae8285048a07ac0ec94d10696026459f86a3168505360a8814c82bf0f7c55241518192043c03f80bd0bbe176c12f407f819201fc0a8415382a6057c12d812105a63dec9558f7682bf086c8a0806c82a7054c0af82e9031245047c24189a556054a0afc15322823de20a9c0c900da057c0a98f7882bf01b406482b702a63df20abcde7056e37ba091c12305d23e8a064c1570532082434382c500fe00240f080c882af055c0aec2370409055e104806d00ba078c023805a81930a641628209041a1a14955803702ae0884064415781fa017c10d8223050637340ef83b505ee2cc20a9c5e1021d04e60f5813882a307840e04137853e1a8c04d40ed9df23bc42358db481bb011c12c409f8bbe043a032c2b71d19012e78b82db1e09011e023804b03da1844002806509a605443cc800d26c9021e0ff8a6a80c70ebc0ab8662808f018c023800880d703b477d4063813e021c10c8687041a012c11981ed00c608c409b806b152a03745bd86a302aa16e490981a081bb018c043820d0432012c0f682330d0e027c0358a95026e006c11884ef0c22001406e883702a203340a9415582aa0ba415b904282ab405416d902881bb153c04d86a30352080440a88170fa21f1c25684ab0226148406e844680d704dc00d823109de06d40aa800d003a0af451f8519053e152c100806b092a0dfa0adcfa505b63e820aac00502a2054e4638148826f1844032800502a2265a094cee505d23b7a076c2e91e35037606e81690882054a06ec441017f3a1c16d8e8881131dbc3b887630f0a2f141508ecc80c7027c04386830d0e012c0f680bf00c6001430880650036265c8a085e710f20a0c076894c80c7001402581ed0466021c343861100ca027c05f80890036018c8a489968113022400d40bf810e012c119820d02ce010c41b81ad07621e2a04fc04b0462537a048c2410021021e0d3804b046607b40028151118e08c40c394070096061c00481ed046600140a888c7017e0374094801b010e03fc0d58145041605743234087809607b4119800502a2231c0a480bf01ba012c09480fd030e0024118809f03da08cc00281510c2201942a0801b019a0244084820b0c8e073c1c387fb08120f0c09b808702a7391416d8e4282a3179c0f3936482130514004407780ee080a06ec309034d02260cb8837035a018c1d89229132d021e26f815f1305012e025820d041614c4205804b041a082c298810f010d012e0258089034d021e464806c80970224464868704321a0c0368401009601b402e8245010e5004917803b0816450465794d101ba02640e7878b01da266a044c8c902a21a1c10c807f001201b402e81c70816494c657823709ce0084044815900ea04220a8c8c903b202fc0a6c40b00d905162918518826f0adc17481311fcd04a603a8f5e81bb45341ab9118817f1a1c0ec810e803301b411b81c7006e0814148873703d6006410681b7033101e611b8227116901b618281b080bf0c5418140438312210a01bc1dd0631009611b8205038e10cc11f876d09c5006601b8323030e0a9c0ad840100320b7c0d84019854e10040ad818702aa00dc00c8187006e08dc03f81550516257c4ac89510d461b2c95282f3017d006600c8024806f061c01b81c7028900de153840102b6061c15c807f00863fbc1a4803701a20b62021c06d00f2056c1538401030e01fc0aa80430306000c2658137004a4ebc02f404380da01e40ad8043054e10040c382b9000a01fc06e819301c205340a8886d02a604a2021c2a70802)))) (q (q (ReplayFast.packedGroup 6 0x11c0e2843702921a0c33580e71efe4104a7e826500a20a8c057878109b2056485f85eb069d012e025802d0002002c014868300ba19ac07381dd1ea60a1c7a5405d8396073a025c02d0002002c0148683039600b4000800b0052011c23e81510122073a014c02d000201a4183805f001603fc002801b03da01d4118823700321a2c22d88ab0012134c2a0810b02f50006000822300161a1c342866b005a039c01480fd009e012c17b81c700ba16a406183b504860a943c187f90ec6489c81e901280bb37cc233904880530004110800b0d0e00b412c80da800308840058687005a017c000805d01fa04b4098824700520adc6b2405d8d0a371a025c0df01da34da016c02d00be25f403a813c805b017c0168237000a01d429d81c9097a12840528148805b017c00290c3046e09dc03a806103c6017400c81af02860194587811d08fe160403f804b0cd609bc106868b018e1934130809508ba03fc29f80bd046a073449f827d044a02340c2910909da04ec0168085026e1692042c019045e28fc35189ec805b0214016409588964874080836506de4f42042c0e705b636347ac85931f6900b60738fc51ec241ac6c8802d0965012e11b800500c201d40d78065023a012c03fc23726fa0794177404b80ba001411b806100ea017c861814300ca2c3c08e807f010a08040e9804a810b0174002823700c201d402f90c302860194587811d00fe00640e0847f04a607c4025921d107a004203fc57f0afa017c00c8237035e078c0d2828d0cbe068c03f84ed0eda48cc17d814880ff006402c917102c6043413f80b10196396416d8e5080cb08c402f406180be08c405a811c80bb017c11881b8809f02ec0d48fea808b01dc02281691c920ba472c40459d320ba4745400b8412020c00584d7008a0f8c15b818b009e086c7c1404f8016136403a84d7008a0adc1f1818b04423d6c125905300c219ac7db801901ce013c8278681036210fc0fa805d1be9013e15b800b04423d6c1f1822322e2013c08f8e5280c30adc7db83e30316002c00c810f044639a42e385e1009e01d48278f8322e2099417881fd04d2394a022c0450016135c02e901908ca37b202ec24b0016028400c82a9038a159404b800900ba0ba415b904700c205d403a91711ca50176125800b0142006415481c50aca025c004805d02ea01d48b88e4a80bb406416d805d205901861f1820908620176111804f9fda0adc7f1400b810a002c0278008801701840428209008a002c032816902de01fc111809500ba48c404f4095810a05ec125818280ff39047f1922f056e017409f40658412025c04a805d044648c4777816b1c35018603080bf205e019405f82a900be03f40e2800500c218b44cb81eb00fd027e72582e91cb501fe04f807f0a62102a05fc0610032011441b823704ee002406a809f012a051412582bf03d602fc1e740d580ba495c03240bf91f6214403b81c280cb4aac347406180320114005823700c2019413b800880cb062c04b816f04463fb2030c23704960064022800500160afc1548277012e149c29681eb001205a40b784ed00ca032409592cb05860cec0af80bf0d1e178c09b813500c102fe02280970016006411b8277001205a40b782bf00ca14b400282a901920b0c125812b067601fc0f586470312051203fc0d50d2201fa032c2b704463f8a022c237049609dc2b2400b808a3a3415580650b6a002c74982d31d2e092c8c6400b80ca0aac0228e8d0ed6002c12594fa80cb0aac0228e8d1d360b6c0908e931d2e430c26a8ea10da63a8a022c045017e0f8c03240458406061c0c880bf0c02061c12d80451d2d02fe05f8e9b1a9603e473f40bf817e080c05f8209084e3a4c23282c91b5503e633f80f9050d061e10483e3030e02fc032d2ab00c9061e73f80e7084e10c47498e9b08ca19fc6d5828701fa352a022c187040a011474680bf1cfe1354751805d2802088c10d8d4b1d0a0c4473a80f908820bc44d342059d26019416d8cb11d35080e11b822904ad037e06f8db68403061c0e081f981ca094a0e9c67d03a507c661c82db187d07be33e81f483bb0adc16d8f4c80db01b40c381dc83cf134c0d341df9be20ba46f241dd88aa0d0c01e41cf9b120ba46c141cd84f62e920e5c2b708c60b6c81341c7856e118c2328dea81db100400d8685056e03b20ddc117138d06de017824d1269030e0dd80c2818f031c187918c834f05ec00d41998706537454a40b189be276a020c45b008202c20c1d175245d05c60c18085810a061c1684127841e330a08cc07702a903c608781190bc24b92045c58f2905015e10381e30331013e0f182be8073073412281cb03c2059c01c8e01038e064411b84e50cd61094214845328f2069a01cc171009e381401c81cd024e03c407b8da51a92015c0454127838e05c40278e05039a09140e58167024e08dc27281b708a611046a441cd810607820e5c2f503c106de2128e8102e23b7a03cc23100f106c682682b7206106ae00c800904520a120d4c4671bb5069e6a98ee5050e3b7a046c2cd0265006611b8187050a006404282450ac90066042808d030e017c11b92ab04120a1400c408d830e02320d0d01705d241120ccc2ab058d064e0f58054832306444ab848115490646239847512b9062e82382e920310626107905f035605ec1ab836301fa) (ReplayFast.packedGroup 6 0x17c26b876b09aa00b401480070dae01aa014c16f04ce29a200ac00100d2017c26b818d003200a40e0801501ca2d9a00ac01900520704000840b0afa01d4034876b228208940fb9257005a04a405480150056094a014c05f00160004205807500d21dac00281ed046e4894266854124ae1a2c22680ff017a08dc02f826f033201a400092570ed61a2c30884d7031a00d401e8029000201a402f84d7031a0064195832113e207fc4fe403580d2000492b876b0d16184411b826f003200a401a832b0642273a014c05f0462017c11b826f09de006416a89d1105a29f2009c05f001607b40028001046e102c2c38073003a01a403a9225099a15048a084d709aa006418b8013067616f41988111111a044c00a8611089a03fc05e802904de066401e8135008a00d401f804b02e6001a01fc05f046213bc00c803f1439012e02f823109de00fc04d403580024504022813500be08c41cc804b009a04dc01a81030135013602f823109de006401f89d6809704d402f84ef00321aac28289c6808b04d402f84ef00322a541cc80450d5614144f6404580320a7c4ee403d8332017c11884ef007a011401f80870021011600881ff14c900fe35192b70a9a205425d87d105d212b201ec05f0462006454a89d114fa4b4c547402980be002c0f68005000208dc205858700e601a403a9225099a150418b80130676006426b801d0b7a0444198888d0226005422680290057017c0058001081604d400281ed046e01a403a9225099a150422680ff017a0a4c0088a9303fe29a2014c0190382007402481f90032070402f800100d2495c8a0876b09aa13bc003808103021d4484e90970f26050200ac0690002002c02d825d0e4d004e02f800b000208dc20585870afa08c4034925709ae1dac016801905f64dec0998343041a0a340e08643008a068c065806a800300540f586f1000200a408780130b0e08dc03a8069244a00ac01e80ff1152505c312403d846e01d400980150056018c01981eb0de203f405c804b106d00ae015802900020054087801303b2094400c8108802b00a41118015005700ac0008013005a055c33e80d880570004014810f0026076401680ce802b017c0008029021e004c0ec8587003200b411b800500560f3c65381ed002a00fc07f88a90a82134c2508067007a08c4a0380f2807f004c014802b002a017c1e781ed194e0014000810f03b239a400c81c1005a03f40338927007a023c0b784d31b4e119c74e403d9fc20adc7f4402b80021c9c005401381ca00a4000802b007a088c03a823704ee03fc0168239086e14dc22d810f029e00640e08013098e082c1388252802700cc39391030756004a01ec02b0052000408785e11cd2053c01680e702ae056c003822304420534178803f056e483c7548d551df2090433b803c807f00b401480010056088c0a68221029e001c08785e102b6055c73485f101ce3aac2998d57048219dc2f5803d84ca0222015c03d0056001405580a5000200a40f1843d021e17840a7802d046e039c026806901fa052491284a10a82113401f804f056e387c7158e4703de366a027ce2d1c9e38840f78d9c809b00a4000814f005a08dc0a484a1013200fe08384ec807b00a400c8001038200b401e815702ea088c7c982b71f2100f600280ab014a078c0148001021e17842e38e6900320704016823701ce088c03480fd029248942508541089a00f406f815b10f20534026803f01ae19dc790403f8656466201ec175009d00ae1108029803200040e0802d00be08c4005807503da006c002802922e2038401e803f00560cc402581e503f1012e02f8019003a066c6cf84d3019a011e04780fe805700fc016805f04620064014807522e20324267800b000a000411b80b100da00ac0b181af008d00fe016805f003200040e08231005201d48b880e1007a08dc146833b0c960462014c02d003200040e0805f003602bc0b7803d034e01d411882370266042c19d84ed0d8a00a409a825301d6200c84b9104805300b400c80010382017c00d80af02de00f411881a702660cec0a8802904a62a4c0c4818e8053000411b802d00be002c00c81c1034e01d4118810b09da006c057816f007a04cc1989201280e007403481a300960a4c0244001805a08dc02f84ef003200040a88231001601d40348219041a006c01480fd009601440ef803f02360294097805d00c213b405786c5033e27944f489ed076a13d2030c001005a017c014803f003201d4052805d00a213640b189650341017602f8001005a002c03a802901fa00fc052812f041a086423e819900d20be402581ed2112046c02881df01ea1a2c00d823102a219ac11b84ef01ce04dc04d829f02aa4adca6888150cd21ce4130805d020e0384064803d0dde045410e821709663ccc2308f4a80bb192c27683f1283500fe0168001005203f4005800500be07b40348231046e0064004805d118e05240f9819b007e079a02ec0010052002c034804b02a50146000802d005203f416d82b708ca37a2025c00500be07b411b8047089a0a3a014c001005a002c014868303960174174802d0002012c109800b00521a0c02e855900be006c0a8821d007a0ed433580e71eee404c091826500a20a8c057878109b242fc2f5901680bb017c000802d0016006c0a8804b043a00f41da82130052)) (q (ReplayFast.packedGroup 6 0x4401f8fc4801f001c00682c105ea003a016c64b011e02446a280491c2d003e012800e801b007c003848b02763334160816726fa0034042809d14f629d42788a6c80570eac8d180a9044642da006c2f50019007e0b3802500f100360068025014100360038ccd0592059c00f8097007600ac006838701ba49f2015c007199a059c04b809d00f5007e00383ab00fa42540038ccd05920eac0068387078e08740038387091609e412a400d800e0b04325805700da024c03b8d92800f00340128006801b059c03c8007801a004401c8007008e0144022804b0656017ca69940e801b00340f18007005a0afa006c01f0096003200fc007001a0cac00f8045155a13ec0728229005a3c5200fc01f1542014486890cf0149007e0698bcb10361cf41df80a50082007c0294007805e001c006c02b1519001e195804b000e01441cc83970149001e02e804b005e00f40cb86f103d64df402986cb000e0b2c0208839024e0034044403d89f6012c01e809901c90176027832b0096010c05287a9212e013ca2f8042809f00e40278019013d013e032804f0106011a027c06100ca01ac84e87a900ba243c02992bf0c9a067404a947b009d020e030819d00ca025402e890f00a64b0436280b3257d01960308064809f2ecc04188b70e76013a04cc2291da101360f4827e8083026c01e8098806b10e4026402b88ea00d2007c00f005600d2000c001008102a600780f0814f00040078190814b2f6c01a40a1801e03a401a4079800201e204fc00f13b5026e00782b30069026600781db0069025e0009546812b003c0ea409380020582048c00f0195023e00784de811b003c0e84089846e0412043c2cf00690216000878a8107003c0c740818002500203fc00f0fdd01ee000942280eb0004439407380021092036c00f06e501aea04803480d30004a264067846e4ef2032c0e30069018e11b84e680c306cc01a405f852e00d202ec0c10069016e007865e80af003c3234053801e2a1a028c00f1555013e0078a78809b08dc2a0404b837e00d2024c0f70069011e0078a92808b003c5594043801e290a01fc29b006900f614e80348073120401a4037852a00d60078001005e25742398956806708dc142402f85ea003c00080a6805b003c3934025846e08ea010c171280d006e116849c802f07ac1b5401384620bfa007c017001e009400d8013005a006453e8a9500422a3c017803307064fa452f937d076e28e2019d2b7101e4df484e8a390e7648dc52f402f82660a2432588a71c2d009611b8001041a015a00dc01700320094017802d048a192c0078017002600640998a7d05da00245448a830746006c536402f801e004c0178a7d06760922017c01700320096062802e801f005c00c83b3004a003c017d37d2365008611b8020801f08dc007802184760082007c237001e06ac010400f805e00b400783b3002e00640f18475096d003e012833106563bbc01781e303da003c771860102fe00e43f284e1112100be00b805505f9009611b8017002600b401081ab047606fc5448a830656214a010c2fd002f00040098951000203144a98001003224bc0008019005a005c062937d073209140218021065600041b840218a5e28fa00bc001005a257a009c2370002004c1068249005a081c1138851003209d4296833b05520b0c108823700020064009820d040e078c0048249005a089c42882750a5a0cec15482c300ee005c7ec9197004a02dc08b81d7004228fa012c2370002004c1068207044e092419d801903c60024016885100ee465c05b81d7146a008607d8ba08037045c00bc0531c6d004e36582370066004c01e81bf000e091419082eb005a1db4a0d801b050a0094270801703c20fdc77182230041005e019803d002e004c0df82eb003218043f283430df600bc01a81b6804b08dc1428245006e180403d8024806f0fdc01b401b848a00b40198013007a06fc00382eb0eda005c190839309de08a426a84d9003617c4077837d069a00bc0db803514f5006e8c6801a807b08dc0198321005a0064004828509de1b2c12289d709ea2772009c237000200cc190802d0032004c0048947050a13bc36584f504622502009c001005a004c4af4017836a2e82009c24500660c84175801709f6004c27a401786fa005c37d4033803227440198245151d00d60008237035a0d8c1ab883711fe07ea019c02d25a62a52016c237047900ae01582e3154d00ae01582bb0c962a8403b8aab06521854016802b15562a8430a82bb00ee00cc3258f230a624b542b3824e80672a8415d807707022aaca0888150e7218542a783290c9600b4541930d02ee1c52016c3350ff6191c800402b805a00ac00c937d071a12248b2402d8d52045c15d864b003222fa015c80715021224543402984160fb2013c3850ef5005e0008959037e2a3a00ac1bb1469004e0009266801701f403880268003020c005800500be07b40348075000208dc20584cd244a150400981490126011a009c05f0016000420585870462135c00281ed046e0074039801300660f1439380ad091616ac024401380be002c0f68005000208dc205858700e600742be84cd046201a492b914109ae1dac03a8013044a07dc2de811102260b7400a820d051a122c04e942f002e068c0148a6909e6151a014c019038201a400092572282) (q (ReplayFast.packedGroup 4 0x848b8810b055e000c00980631fe20b842028073014e1b4403f8000800b013c0078229000a007c03880070016059c008800d070a009c4bb833b05ca18bc1b082b1021a07a411082130046051c01f803722120a0455a4013855a0c4c3844011809e001c0028a3f09f6002c139816702fa005472b400b809e00440078229004a1a4c002800702ce0cec00b80290d6e002c00e8125055e006c034804d00ae00aa005c499044e01c403e81950016004c0b6826b0069004e20286cf02ca004a014c04f004a005c8978005001e028c3aa857f29a2016c51f84fb04520d2c0064017809e001c0088385001e08a401280050052082c00b8a3f145213ec1869062802300940038011044e00b4105804f004a2024349888f0116016c0a580050346010a016c15d001d00ae043808d02f100469bd8010804b003c012800f032600ac00782290c9600b43e28054805b013c0038385000a28fc27d800f0452059c02c806f021a44f40de833b009a10a400693a51f7e01fc18d402b800e0e9c01590930c9500ae0c9800e8023192c6ff8389041604e2007c005009e0394021400d809e010c002c00702ce0b0424583ab00ce003415d800f00ea0204002802d02ce003c03c4005801e03440b38007199a025c002800d05760b040cb801f010a00ac018864b00ee) (ReplayFast.packedGroup 1 0x20064001822901ca027a001c001003200cc00440018002001400f816702650006003833b070a00140078229003e01f4005827302ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35169 : (runProg 6 (evenMask 217) (s35169,get4 s35169 0) p35169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h39 h40 h60 h63 h64 h68 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,Z7724,(R u1 Z3 1)⟩,⟨(R Z960 u20 20),Z4969,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨(R u84 Z2673 84),(R Z7173 u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u68 Z185 68),(R (R Z4140 u14 14) u78 78),Z7849,(R u68 Z185 68)⟩,⟨(R Z1196 u88 88),(R (R Z5129 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R u39 Z2040 39) 40),Z6412,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,⟨Z2867,Z7343,Z2867,Z2867⟩⟩,⟨⟨Z406,Z4462,Z406,Z406⟩,⟨Z1384,Z5427,Z1384,Z1384⟩,⟨(R u60 Z2261 60),Z6592,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3183 u61 61),(R Z7454 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z591 u4 4),Z4808,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u29 Z1507 29),Z5743,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6987,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,Z7601,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,Z7751,(R u65 Z30 65)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z5010,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u40 Z1835 40),Z6284,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2757,Z7206,Z2757,Z2757⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4170 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1224 u20 20),(R (R Z5158 u14 14) u78 78),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z6456 u88 88),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u60 Z2957 60),(R Z7396 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z488,Z4614,Z488,Z488⟩,⟨(R u60 Z1420 60),Z5477,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),Z6668,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3306,(R Z7479 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R Z746 u47 47),Z4836,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u29 Z1567 29),(R Z6054 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),Z7055,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,(R Z7643 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,Z7783,(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5068 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u40 Z1937 40),(R Z6328 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2781,(R Z7247 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u39 Z309 39),Z4314,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1322,Z5218,Z1322,Z1322⟩,⟨Z2183,Z6494,Z2183,Z2183⟩,⟨Z2997,(R Z7418 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z529,Z4744,Z529,Z529⟩,⟨(R u84 Z1456 84),Z5577,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2328 109),Z6901,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R Z7510 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z795,Z4874,Z795,Z795⟩,⟨(R Z1632 u64 64),Z6092,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2557 113),(R Z7079 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,(R Z7673 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R Z7826 u64 64),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5105 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z6366,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2835 u127 127),(R Z7286 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z350 u103 103),Z4378,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1355,Z5263,Z1355,Z1355⟩,⟨(R u107 Z2235 107),Z6548,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3067 60),(R Z7435 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u107 Z557 107),Z4769,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1489 93),Z5648,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6944 u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3488,Z7554,Z3488,Z3488⟩⟩,⟨⟨(R Z905 u20 20),Z4923,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6136,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),Z7124,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3759,Z7692,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7731 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z970 84),Z4977,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u107 Z1811 107),(R Z6233 u80 80),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u113 Z2713 113),Z7179,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4146 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,(R (R Z5136 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u40 Z2046 40),Z6426,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2888 u88 88),Z7356,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4507,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5439,Z1406,Z1406⟩,⟨(R u107 Z2270 107),Z6630,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3204,(R Z7459 u80 80),Z3204,Z3204⟩⟩,⟨⟨Z601,Z4815,Z601,Z601⟩,⟨(R u93 Z1530 93),Z5784,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),Z7003,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3559,Z7616,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z7756,Z35⟩,⟨(R u29 Z1044 29),Z5019,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u68 Z1854 68),(R Z6296 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2768,Z7216,Z2768,Z2768⟩⟩,⟨⟨Z285,(R (R Z4175 u14 14) u78 78),Z285,Z285⟩,⟨(R u29 Z1255 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z6468 u88 88),Z2156,Z2156⟩,⟨Z2965,(R Z7401 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z500,Z4702,Z500,Z500⟩,⟨(R u60 Z1429 60),Z5521,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),Z6680,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7484 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4842,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z6062,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z7064,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R Z7648 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,Z7787,(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5089 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1956,(R Z6338 u80 80),Z1956,Z1956⟩,⟨Z2785,Z7254,Z2785,Z2785⟩⟩,⟨⟨(R u39 Z320 39),Z4330,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1330,Z5230,Z1330,Z1330⟩,⟨Z2187,Z6512,Z2187,Z2187⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7422 u64 64) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z539,(R (R Z4751 u14 14) u78 78),Z539,Z539⟩,⟨(R u29 Z1470 29),Z5593,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z6921,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,Z7520,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4906 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z6108,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),Z7091,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3684,(R (R Z7677 u64 64) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4114,Z7833,(R u84 (R u68 Z173 68) 84)⟩,⟨Z1167,(R (R Z5111 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u39 Z1993 39),Z6380,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7300 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z355,Z4404,Z355,Z355⟩,⟨Z1359,Z5275,Z1359,Z1359⟩,⟨(R u107 Z2239 107),Z6560,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7440 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z566,Z4773,Z566,Z566⟩,⟨(R u93 Z1493 93),Z5661,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,Z6952,Z2467,Z2467⟩,⟨Z3495,(R Z7567 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z920 84),Z4930,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1735,Z6152,Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z7131,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3764,Z7700,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z7736,(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),Z4986,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,(R Z6248 u88 88),Z1820,Z1820⟩,⟨Z2734,(R Z7192 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4151 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1209,(R (R Z5143 u14 14) u78 78),Z1209,Z1209⟩,⟨(R u40 Z2050 40),Z6434,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7364,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z4538,Z455,Z455⟩,⟨Z1410,Z5449,Z1410,Z1410⟩,⟨(R u107 Z2277 107),(R Z6649 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3209,(R Z7471 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z611 68),Z4821,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1553,Z6034,Z1553,Z1553⟩,⟨(R u113 Z2516 113),Z7024,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,(R Z7633 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3980 u14 14) u78 78),(R Z7762 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1864 68),(R (R Z6304 u80 80) u88 88),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2772,(R Z7228 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4184 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2164,(R Z6478 u88 88),Z2164,Z2164⟩,⟨Z2989,(R Z7407 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z507 u78 78),Z4734,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u84 Z1441 84),Z5533,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),Z6696,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,(R (R Z7488 u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z776,Z4852,Z776,Z776⟩,⟨(R u93 Z1593 93),Z6074,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,(R Z7655 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4052 u14 14) u78 78),(R Z7795 u64 64),(R u1 Z102 1)⟩,⟨Z1139,(R (R Z5093 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1968,(R (R Z6348 u64 64) u80 80),Z1968,Z1968⟩,⟨(R u63 Z2796 63),Z7262,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z331,Z4350,Z331,Z331⟩,⟨Z1342,Z5242,Z1342,Z1342⟩,⟨(R u107 Z2220 107),Z6528,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7427 u80 80) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4756 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1475 29),Z5603,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),(R (R Z6934 u80 80) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3432,Z7532,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4910 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6116,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R Z7109 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3710,(R (R Z7681 u64 64) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4130 u14 14) u78 78),Z7840,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1173,(R (R Z5117 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6390,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨Z2844,(R Z7320 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u40 Z362 40),Z4422,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1369,Z5294,Z1369,Z1369⟩,⟨Z2253,Z6574,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7444 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z572,Z4779,Z572,Z572⟩,⟨(R u93 Z1497 93),Z5675,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2484 u80 80),(R Z6973 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨(R u84 Z924 84),Z4954,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1751,Z6180,Z1751,Z1751⟩,⟨Z2628,Z7139,Z2628,Z2628⟩,⟨Z3793,Z7715,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R Z7740 u64 64),(R u65 Z26 65)⟩,⟨(R u84 Z1024 84),Z5002,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1826,Z6268,Z1826,Z1826⟩,⟨Z2750,(R Z7200 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z263,(R (R Z4156 u14 14) u78 78),Z263,Z263⟩,⟨Z1216,(R (R Z5150 u14 14) u78 78),Z1216,Z1216⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u113 Z2933 113),Z7385,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z481 u14 14),Z4574,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1414,Z5464,Z1414,Z1414⟩,⟨Z2286,Z6656,Z2286,Z2286⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7475 u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4829,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6046,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2521 113),Z7037,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R Z7639 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3994,Z7778,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1096,(R (R Z5062 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u109 Z1917 109),(R Z6314 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2776,Z7239,Z2776,Z2776⟩⟩,⟨⟨(R Z298 u78 78),Z4236,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1304,Z5212,Z1304,Z1304⟩,⟨Z2176,(R Z6486 u88 88),Z2176,Z2176⟩,⟨(R Z2993 u124 124),(R (R Z7411 u80 80) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z511 u78 78),Z4739,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u84 Z1447 84),Z5547,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2323 109),(R Z6708 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,(R Z7503 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z785,Z4863,Z785,Z785⟩,⟨(R Z1628 u64 64),Z6082,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2553 113),(R Z7075 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3635,(R Z7667 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4072,Z7820,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1144 u88 88),(R (R Z5100 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6356 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7280,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z343,Z4364,Z343,Z343⟩,⟨Z1348,Z5254,Z1348,Z1348⟩,⟨(R u107 Z2225 107),Z6536,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u60 Z3060 60),(R (R Z7431 u80 80) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4761 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1485 93),Z5621,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),(R Z6939 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,Z7536,Z3462,Z3462⟩⟩,⟨⟨Z883,(R (R Z4916 u14 14) u78 78),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6124 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z7118,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3737,(R (R Z7686 u64 64) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R Z4136 u14 14) u78 78),(R Z7845 u64 64),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1192,(R (R Z5123 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u40 (R u39 Z2036 39) 40),(R Z6402 u88 88),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨(R u40 Z2852 40),(R Z7336 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u40 Z369 40),Z4442,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1378,Z5308,Z1378,Z1378⟩,⟨Z2257,Z6582,Z2257,Z2257⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7449 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4801,Z581,Z581⟩,⟨(R u29 Z1501 29),Z5713,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),(R Z6979 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3528,Z7590,Z3528,Z3528⟩⟩,⟨⟨Z936,Z4961,Z936,Z936⟩,⟨Z1760,Z6192,Z1760,Z1760⟩,⟨(R u84 Z2661 84),Z7154,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3811,Z7720,Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7725,(R u1 Z5 1)⟩,⟨(R u84 Z967 84),Z4970,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1789 u43 43),Z6224,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2675 u124 124),(R Z7176 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u84 (R u68 Z186 68) 84),(R (R Z4142 u14 14) u78 78),(R Z7851 u64 64),(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1197 u88 88),(R (R Z5131 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2041 40),Z6414,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2868,Z7346,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),Z4494,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,Z5432,Z1385,Z1385⟩,⟨(R u60 Z2262 60),Z6596,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3195,(R Z7455 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z593 68),Z4809,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1509 29),Z5757,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z6992,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,(R Z7604 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R Z7753 u64 64),(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z5014,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1846,Z6288,Z1846,Z1846⟩,⟨Z2762,Z7210,Z2762,Z2762⟩⟩,⟨⟨Z276,(R (R Z4171 u14 14) u78 78),Z276,Z276⟩,⟨(R Z1226 u20 20),(R (R Z5160 u14 14) u78 78),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2136,(R Z6458 u88 88),Z2136,Z2136⟩,⟨(R u60 Z2958 60),(R Z7397 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z489,Z4616,Z489,Z489⟩,⟨(R u60 Z1423 60),Z5489,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6672 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3310,(R Z7480 u80 80),Z3310,Z3310⟩⟩,⟨⟨(R Z747 u47 47),Z4838,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6056 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2526 49),(R Z7056 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3593,(R Z7645 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,Z7784,(R u65 Z68 65)⟩,⟨Z1108,(R (R Z5069 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u40 Z1940 40),(R Z6330 u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2782,Z7248,Z2782,Z2782⟩⟩,⟨⟨(R u39 Z310 39),Z4318,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1323,Z5220,Z1323,Z1323⟩,⟨Z2184,Z6496,Z2184,Z2184⟩,⟨(R Z2998 u124 124),(R Z7419 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z534 u43 43),Z4746,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R Z1462 u124 124),Z5582,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2329,Z6912,Z2329,Z2329⟩,⟨Z3375,Z7513,Z3375,Z3375⟩⟩,⟨⟨Z796,Z4887,Z796,Z796⟩,⟨Z1639,Z6096,Z1639,Z1639⟩,⟨(R u113 Z2558 113),(R Z7080 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3649,(R Z7674 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4094,(R Z7829 u64 64),(R u65 Z127 65)⟩,⟨Z1154,(R (R Z5106 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6368,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨(R Z2836 u103 103),(R Z7291 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z351 u103 103),Z4380,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1356,Z5266,Z1356,Z1356⟩,⟨(R u107 Z2236 107),Z6550,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z3068 60),(R Z7437 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u107 Z558 107),Z4770,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1490 93),Z5653,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R Z6945 u64 64) u80 80),Z2435,Z2435⟩,⟨Z3489,Z7558,Z3489,Z3489⟩⟩,⟨⟨(R Z906 u20 20),Z4925,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z7125,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3760,(R Z7696 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7732 u64 64),(R u65 Z19 65)⟩,⟨Z979,Z4979,Z979,Z979⟩,⟨(R Z1814 u103 103),Z6238,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2719 113),Z7181,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4147 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,(R (R Z5138 u14 14) u78 78),Z1203,Z1203⟩,⟨(R u40 Z2047 40),Z6428,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7359,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4516,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨(R u107 Z2272 107),Z6632,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3206,(R (R Z7460 u64 64) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z605 68),Z4816,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1531 93),Z5845,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z7004,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3563,Z7625,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3974,Z7757,(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z5027,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R Z6298 u80 80),Z1858,Z1858⟩,⟨Z2769,Z7217,Z2769,Z2769⟩⟩,⟨⟨Z286,(R (R Z4176 u14 14) u78 78),Z286,Z286⟩,⟨Z1278,(R (R Z5174 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2157,(R Z6470 u88 88),Z2157,Z2157⟩,⟨Z2978,(R Z7402 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z501,Z4714,Z501,Z501⟩,⟨(R u60 Z1432 60),Z5522,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),Z6681,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7485 u64 64) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4844,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z6064,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R Z7067 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R Z7649 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4036,Z7789,(R u1 Z99 1)⟩,⟨Z1117,(R (R Z5090 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1957,(R Z6340 u80 80),Z1957,Z1957⟩,⟨Z2786,(R Z7256 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z321,Z4334,Z321,Z321⟩,⟨Z1335,Z5231,Z1335,Z1335⟩,⟨Z2188,Z6520,Z2188,Z2188⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7423 u80 80) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z541,(R (R Z4753 u14 14) u78 78),Z541,Z541⟩,⟨(R u29 Z1471 29),Z5594,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),(R Z6931 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3424,Z7522,Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4907 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),(R Z6110 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R Z7095 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3691,(R Z7678 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4122 u14 14) u78 78),Z7834,(R u68 Z174 68)⟩,⟨Z1169,(R (R Z5113 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u39 Z1996 39),Z6382,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2840,(R Z7304 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z356,Z4406,Z356,Z356⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z6564,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7441 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z568,Z4774,Z568,Z568⟩,⟨(R u93 Z1494 93),Z5667,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,Z6956,Z2473,Z2473⟩,⟨Z3496,(R Z7571 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z921 84),Z4932,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1736,Z6154,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z7133,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3765,Z7701,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7737,(R u65 Z23 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z4991,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,⟨Z2743,(R Z7195 u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4152 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1210,(R (R Z5144 u14 14) u78 78),Z1210,Z1210⟩,⟨(R u40 Z2056 40),Z6436,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u113 Z2921 113),(R Z7369 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨Z1411,Z5455,Z1411,Z1411⟩,⟨Z2279,(R Z6650 u64 64),Z2279,Z2279⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7472 u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4822,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1554 29),Z6036,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z7028,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,(R Z7634 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3983,(R Z7767 u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),(R Z6308 u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2773,(R Z7229 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R Z295 u78 78),Z4194,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2165,(R Z6480 u88 88),Z2165,Z2165⟩,⟨Z2990,(R Z7408 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z508 u78 78),Z4736,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1442,Z5537,Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R Z6700 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,Z7492,Z3323,Z3323⟩⟩,⟨⟨Z782,Z4854,Z782,Z782⟩,⟨Z1606,Z6076,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R Z7071 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,(R Z7656 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R Z7796 u64 64),(R u1 Z103 1)⟩,⟨Z1140,(R (R Z5095 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1969,Z6350,Z1969,Z1969⟩,⟨(R u39 Z2797 39),(R Z7264 u64 64),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z332,Z4354,Z332,Z332⟩,⟨Z1344,Z5245,Z1344,Z1344⟩,⟨(R u107 Z2222 107),(R Z6530 u64 64),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u60 Z3054 60),(R (R Z7428 u80 80) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4757 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1477 29),Z5606,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z6935 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3434,Z7533,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4911 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6118,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7111 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3726,(R Z7683 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z4132 u14 14) u78 78),(R Z7841 u64 64),(R u68 Z178 68)⟩,⟨Z1174,(R (R Z5118 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u40 (R u39 Z2033 39) 40),Z6392,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨(R u40 Z2846 40),Z7328,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u40 Z363 40),Z4428,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1370,Z5296,Z1370,Z1370⟩,⟨(R u60 Z2254 60),Z6576,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7446 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z575,Z4782,Z575,Z575⟩,⟨(R u93 Z1498 93),Z5698,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6975 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3503,Z7585,Z3503,Z3503⟩⟩,⟨⟨Z926,Z4955,Z926,Z926⟩,⟨Z1755,Z6184,Z1755,Z1755⟩,⟨(R u60 Z2645 60),Z7140,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3794,Z7716,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,Z7748,(R u65 Z27 65)⟩,⟨(R u84 (R u68 Z1025 68) 84),Z5003,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u40 Z1829 40),Z6272,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2752,(R (R Z7201 u64 64) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z266,(R (R Z4162 u14 14) u78 78),Z266,Z266⟩,⟨Z1217,(R (R Z5152 u14 14) u78 78),Z1217,Z1217⟩,⟨(R u109 Z2115 109),(R Z6450 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),(R Z7387 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z482 u14 14),Z4596,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1416,Z5468,Z1416,Z1416⟩,⟨(R Z2294 u124 124),Z6660,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7476 u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4831,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z6048,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z7043,Z2522,Z2522⟩,⟨Z3582,(R Z7640 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3996,Z7779,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,(R (R Z5063 u14 14) u78 78),Z1098,Z1098⟩,⟨(R Z1920 u103 103),(R Z6316 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z7243,Z2778,Z2778⟩⟩,⟨⟨(R Z299 u78 78),Z4238,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1307,Z5213,Z1307,Z1307⟩,⟨Z2177,(R Z6488 u88 88),Z2177,Z2177⟩,⟨(R Z2994 u124 124),(R Z7412 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4740,Z512,Z512⟩,⟨(R u84 Z1450 84),Z5549,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2324 109),(R Z6712 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R Z7505 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z786,Z4864,Z786,Z786⟩,⟨(R Z1629 u64 64),Z6084,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2554 113),(R Z7076 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,(R Z7668 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4074,Z7821,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1145 u88 88),(R (R Z5102 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1973 u104 104),Z6360,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2817,(R Z7282 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z347,Z4370,Z347,Z347⟩,⟨Z1349,Z5256,Z1349,Z1349⟩,⟨(R u107 Z2231 107),Z6542,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u60 Z3061 60),(R (R Z7432 u80 80) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4763 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1486 93),Z5623,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R Z6940 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3463,(R Z7538 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z900,(R (R Z4917 u14 14) u78 78),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6130,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z7119,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3739,Z7688,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z4137 u14 14) u78 78),Z7846,(R u68 Z182 68)⟩,⟨Z1193,(R (R Z5125 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u40 (R u39 Z2037 39) 40),(R Z6404 u88 88),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨Z2853,(R Z7339 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u40 Z373 40),Z4444,(R u40 Z373 40),(R u40 Z373 40)⟩,⟨Z1380,Z5420,Z1380,Z1380⟩,⟨(R u60 Z2258 60),Z6584,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7450 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z584,Z4802,Z584,Z584⟩,⟨(R u29 Z1502 29),Z5718,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,Z7591,Z3531,Z3531⟩⟩,⟨⟨(R Z957 u20 20),Z4964,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1761,Z6196,Z1761,Z1761⟩,⟨(R u84 Z2664 84),Z7155,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3816,Z7721,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,Z7727,(R u1 Z8 1)⟩,⟨(R u84 Z968 84),Z4972,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u107 Z1799 107),(R Z6230 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u49 Z2682 49),Z7177,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z4143 u14 14) u78 78),(R Z7852 u64 64),(R u84 (R u68 Z187 68) 84)⟩,⟨(R Z1198 u88 88),(R (R Z5133 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2042 40),Z6416,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2871,(R Z7352 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z420 1),Z4498,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1395,Z5434,Z1395,Z1395⟩,⟨(R Z2264 u43 43),(R Z6597 u64 64),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3197,(R Z7456 u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z599 68),Z4813,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1527 93),Z5769,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6994,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,Z7612,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,Z7754,(R u65 Z32 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5016,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u68 Z1848 68),(R Z6292 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2763,Z7212,Z2763,Z2763⟩⟩,⟨⟨Z277,(R (R Z4172 u14 14) u78 78),Z277,Z277⟩,⟨(R Z1227 u20 20),(R (R Z5161 u14 14) u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2150,(R Z6460 u88 88),Z2150,Z2150⟩,⟨(R u60 Z2959 60),(R (R Z7399 u80 80) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z495,Z4656,Z495,Z495⟩,⟨Z1425,Z5499,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7481 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z748 u47 47),Z4839,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6058,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2527 49),Z7057,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3596,(R Z7646 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4016,Z7785,(R u65 Z69 65)⟩,⟨Z1109,(R (R Z5071 u14 14) u78 78),Z1109,Z1109⟩,⟨Z1943,(R Z6332 u80 80),Z1943,Z1943⟩,⟨Z2783,Z7251,Z2783,Z2783⟩⟩,⟨⟨Z314,Z4322,Z314,Z314⟩,⟨Z1327,Z5223,Z1327,Z1327⟩,⟨Z2185,Z6500,Z2185,Z2185⟩,⟨Z2999,(R Z7420 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z536 u43 43),Z4747,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u29 Z1468 29),Z5587,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6914,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,Z7517,Z3385,Z3385⟩⟩,⟨⟨Z797,Z4896,Z797,Z797⟩,⟨Z1645,(R Z6098 u64 64),Z1645,Z1645⟩,⟨Z2574,(R (R Z7081 u64 64) u80 80),Z2574,Z2574⟩,⟨Z3651,(R Z7675 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,Z7830,(R u65 Z130 65)⟩,⟨Z1155,(R (R Z5108 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6376,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7292 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4382,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1357,Z5268,Z1357,Z1357⟩,⟨(R u107 Z2237 107),Z6552,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u60 Z3072 60),(R Z7438 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z559,Z4771,Z559,Z559⟩,⟨(R u93 Z1491 93),Z5658,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u40 Z2453 40),Z6949,(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3491,Z7559,Z3491,Z3491⟩⟩,⟨⟨(R Z907 u20 20),Z4926,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,Z6148,Z1723,Z1723⟩,⟨(R u113 Z2613 113),Z7128,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3762,Z7698,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7734,(R u65 Z20 65)⟩,⟨Z980,Z4980,Z980,Z980⟩,⟨Z1818,Z6244,Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z7182,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4148 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1204,(R (R Z5139 u14 14) u78 78),Z1204,Z1204⟩,⟨(R u40 Z2048 40),Z6430,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7361 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5444,Z1408,Z1408⟩,⟨(R u107 Z2273 107),Z6640,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3207,(R Z7468 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z606 68),Z4817,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u93 Z1533 93),Z5848,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z7006,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,Z7630,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3978 u14 14) u78 78),(R Z7758 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z5037,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u68 Z1859 68),(R Z6300 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2770,Z7218,Z2770,Z2770⟩⟩,⟨⟨Z289,(R (R Z4182 u14 14) u78 78),Z289,Z289⟩,⟨(R u93 Z1281 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,(R Z6472 u88 88),Z2160,Z2160⟩,⟨Z2979,(R Z7405 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z505,Z4716,Z505,Z505⟩,⟨(R Z1434 u20 20),Z5527,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2317 109),(R Z6688 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3316 u124 124),(R Z7486 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4847,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z6066,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R Z7068 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3616,(R Z7653 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4050 u14 14) u78 78),(R Z7790 u64 64),(R u1 Z100 1)⟩,⟨Z1119,(R (R Z5091 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1960,(R Z6344 u80 80),Z1960,Z1960⟩,⟨Z2787,Z7259,Z2787,Z2787⟩⟩,⟨⟨Z328,Z4336,Z328,Z328⟩,⟨Z1336,Z5233,Z1336,Z1336⟩,⟨(R u107 Z2217 107),Z6524,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u107 Z3041 107),(R (R Z7424 u80 80) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4754 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1473 29),Z5598,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),(R Z6932 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3427,Z7525,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4908 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6112 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7100,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3704,(R Z7679 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4123 u14 14) u78 78),Z7835,(R u84 (R u68 Z175 68) 84)⟩,⟨Z1171,(R (R Z5115 u14 14) u78 78),Z1171,Z1171⟩,⟨(R (R u39 Z2003 39) u47 47),Z6384,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2841,(R Z7305 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u40 Z357 40),Z4414,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1363,Z5281,Z1363,Z1363⟩,⟨(R u107 Z2241 107),(R Z6566 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7442 u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z569,Z4775,Z569,Z569⟩,⟨(R u93 Z1495 93),Z5668,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),(R Z6971 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3498,(R Z7575 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z922 84),Z4935,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1737,Z6156,Z1737,Z1737⟩,⟨(R u113 Z2617 113),(R Z7136 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3771,(R Z7704 u64 64),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,Z7738,(R u65 Z24 65)⟩,⟨(R u84 Z1019 84),Z4993,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z1823 40),Z6256,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2748,(R Z7196 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z244,(R (R Z4154 u14 14) u78 78),Z244,Z244⟩,⟨Z1211,(R (R Z5146 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7377,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z474,Z4556,Z474,Z474⟩,⟨Z1412,Z5459,Z1412,Z1412⟩,⟨Z2281,(R Z6652 u64 64),Z2281,Z2281⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7473 u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4824,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R Z6042 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z7029,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,(R Z7636 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,Z7776,(R u1 Z45 1)⟩,⟨Z1091,(R (R Z5060 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u109 Z1905 109),(R Z6310 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,(R Z7231 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z296,Z4206,Z296,Z296⟩,⟨(R u93 Z1293 93),Z5208,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2166,(R Z6482 u88 88),Z2166,Z2166⟩,⟨Z2991,(R Z7409 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z509,Z4737,Z509,Z509⟩,⟨(R u84 Z1444 84),Z5538,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),Z6704,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z7501 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z783,Z4855,Z783,Z783⟩,⟨Z1623,Z6078,Z1623,Z1623⟩,⟨(R u113 Z2551 113),(R Z7072 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,(R Z7657 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,Z7818,(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),(R (R Z5097 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1970,Z6352,Z1970,Z1970⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7272,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z334,Z4356,Z334,Z334⟩,⟨Z1345,Z5247,Z1345,Z1345⟩,⟨(R u107 Z2223 107),(R Z6532 u64 64),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u60 Z3055 60),(R (R Z7429 u80 80) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4758 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5610,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2358 109),(R Z6936 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3437,Z7534,Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4912 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6120,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7115 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,(R (R Z7684 u64 64) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R Z4134 u14 14) u78 78),Z7843,(R u84 (R u68 Z179 68) 84)⟩,⟨Z1186,(R (R Z5120 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6396,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨Z2847,(R Z7331 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z367,Z4430,Z367,Z367⟩,⟨Z1374,Z5303,Z1374,Z1374⟩,⟨Z2255,Z6578,Z2255,Z2255⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7447 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z577,Z4799,Z577,Z577⟩,⟨(R u93 Z1499 93),Z5700,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6976 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3505,Z7586,Z3505,Z3505⟩⟩,⟨⟨Z927,Z4956,Z927,Z927⟩,⟨Z1756,(R Z6186 u88 88),Z1756,Z1756⟩,⟨(R Z2651 u20 20),(R Z7144 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3795,(R Z7717 u64 64),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,Z7749,(R u65 Z28 65)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z5005,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u40 Z1830 40),Z6276,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2754,(R Z7203 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4163 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1221,(R (R Z5153 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u109 Z2116 109),(R Z6452 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z7388,Z2946,Z2946⟩⟩,⟨⟨Z483,Z4606,Z483,Z483⟩,⟨(R u60 Z1417 60),Z5469,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),Z6662,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3304,(R Z7477 u80 80),Z3304,Z3304⟩⟩,⟨⟨Z724,Z4833,Z724,Z724⟩,⟨(R u29 Z1565 29),Z6050,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z7044,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3585,(R Z7641 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3998,(R Z7781 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,(R (R Z5064 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1924,(R Z6322 u80 80),Z1924,Z1924⟩,⟨Z2779,Z7244,Z2779,Z2779⟩⟩,⟨⟨Z300,Z4239,Z300,Z300⟩,⟨Z1316,Z5215,Z1316,Z1316⟩,⟨Z2178,(R (R Z6490 u64 64) u88 88),Z2178,Z2178⟩,⟨(R Z2995 u124 124),(R Z7413 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z513,Z4741,Z513,Z513⟩,⟨Z1451,Z5552,Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R Z6886 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R Z7506 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z787,Z4869,Z787,Z787⟩,⟨(R Z1630 u64 64),Z6086,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2555 113),(R Z7077 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R Z7669 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4077,Z7823,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R (R Z5103 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z6362,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,Z7284,Z2820,Z2820⟩⟩,⟨⟨(R Z348 u103 103),Z4374,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨(R u107 Z2232 107),Z6544,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3062 60),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z555,(R (R Z4764 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1487 93),Z5633,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6941 u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3465,Z7547,Z3465,Z3465⟩⟩,⟨⟨Z901,(R (R Z4919 u14 14) u78 78),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6132,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z7121,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3756,Z7690,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z4138 u14 14) u78 78),(R Z7847 u64 64),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1194,(R (R Z5127 u14 14) u78 78),Z1194,Z1194⟩,⟨(R u40 (R u39 Z2038 39) 40),Z6408,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨(R u40 Z2856 40),(R Z7341 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u68 Z380 68),Z4450,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1382,Z5421,Z1382,Z1382⟩,⟨(R u60 Z2259 60),Z6586,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7451 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z587 u4 4),Z4803,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u29 Z1504 29),Z5733,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z6983,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3536,Z7598,Z3536,Z3536⟩⟩,⟨⟨(R Z958 u20 20),Z4967,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1762,Z6200,Z1762,Z1762⟩,⟨(R u84 Z2667 84),Z7160,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3823,(R Z7722 u64 64),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z7730,(R u1 Z12 1)⟩,⟨(R u84 Z969 84),Z4974,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u107 Z1800 107),(R Z6232 u64 64),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2708 113),Z7178,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u68 Z189 68),(R (R Z4144 u14 14) u78 78),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨(R Z1199 u88 88),(R (R Z5134 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2045 40),Z6424,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2877,Z7353,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),Z4506,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨(R u107 Z2269 107),(R Z6600 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3198,(R Z7457 u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z600 68),Z4814,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u93 Z1528 93),Z5772,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6996,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3555,Z7614,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,Z7755,(R u65 Z34 65)⟩,⟨Z1042,Z5017,Z1042,Z1042⟩,⟨(R u68 Z1853 68),(R Z6294 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2764,(R Z7214 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z283,(R (R Z4174 u14 14) u78 78),Z283,Z283⟩,⟨Z1254,(R (R Z5163 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2151,(R Z6466 u88 88),Z2151,Z2151⟩,⟨(R u60 Z2962 60),(R Z7400 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z499,Z4666,Z499,Z499⟩,⟨(R u60 Z1426 60),Z5516,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7482 u64 64) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z750 u47 47),Z4840,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1580 93),Z6060,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z7063,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R Z7647 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R Z7786 u64 64),(R u65 Z70 65)⟩,⟨Z1111,(R (R Z5088 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1949,(R Z6336 u80 80),Z1949,Z1949⟩,⟨Z2784,Z7252,Z2784,Z2784⟩⟩,⟨⟨Z317,Z4326,Z317,Z317⟩,⟨Z1329,Z5225,Z1329,Z1329⟩,⟨Z2186,Z6508,Z2186,Z2186⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7421 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z537 u43 43),Z4749,(R Z537 u43 43),(R Z537 u43 43)⟩,⟨(R u29 Z1469 29),Z5588,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R Z6916 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,Z7519,Z3413,Z3413⟩⟩,⟨⟨Z802,(R (R Z4904 u14 14) u78 78),Z802,Z802⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6100 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,Z7086,Z2575,Z2575⟩,⟨Z3675,(R Z7676 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4104,(R Z7831 u64 64),(R u68 Z172 68)⟩,⟨Z1158,(R (R Z5110 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6378,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7296 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z353,Z4388,Z353,Z353⟩,⟨Z1358,Z5273,Z1358,Z1358⟩,⟨(R u107 Z2238 107),Z6556,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7439 u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z565,Z4772,Z565,Z565⟩,⟨(R u93 Z1492 93),Z5659,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u47 47) u64 64),Z6950,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨Z3493,(R Z7565 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z908,Z4927,Z908,Z908⟩,⟨Z1733,Z6150,Z1733,Z1733⟩,⟨(R u113 Z2614 113),Z7130,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3763,Z7699,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7735,(R u65 Z21 65)⟩,⟨Z988,Z4982,Z988,Z988⟩,⟨(R u40 Z1819 40),(R Z6246 u88 88),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2731,(R Z7191 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4150 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,(R (R Z5141 u14 14) u78 78),Z1205,Z1205⟩,⟨(R u40 Z2049 40),Z6432,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7363,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5445,Z1409,Z1409⟩,⟨(R u107 Z2275 107),Z6648,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3208,(R Z7470 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z607,Z4819,Z607,Z607⟩,⟨(R u93 Z1535 93),Z6030,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z7017,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,(R Z7631 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3979 u14 14) u78 78),Z7761,(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z5047,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u68 Z1860 68),(R (R Z6302 u80 80) u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2771,(R Z7227 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z292,(R (R Z4183 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1286 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,(R Z6474 u88 88),Z2162,Z2162⟩,⟨Z2982,(R Z7406 u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4733 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1440,Z5532,Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z6692,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,(R (R Z7487 u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z774 u80 80),Z4849,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z6068,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z7069 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3618,(R Z7654 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4051 u14 14) u78 78),(R Z7793 u64 64),(R u1 Z101 1)⟩,⟨Z1131,(R (R Z5092 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1967,(R (R Z6346 u64 64) u80 80),Z1967,Z1967⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7260,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z329,Z4342,Z329,Z329⟩,⟨Z1337,Z5240,Z1337,Z1337⟩,⟨(R u107 Z2219 107),Z6525,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u107 Z3045 107),(R (R Z7425 u80 80) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z544,(R (R Z4755 u14 14) u78 78),Z544,Z544⟩,⟨(R u29 Z1474 29),Z5601,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),(R Z6933 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3428,Z7526,Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4909 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6114,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z7107 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3707,(R Z7680 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4124 u14 14) u78 78),(R Z7836 u64 64),(R u68 Z176 68)⟩,⟨Z1172,(R (R Z5116 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6388,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨(R u40 Z2843 40),(R Z7308 u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z361,Z4415,Z361,Z361⟩,⟨Z1368,Z5283,Z1368,Z1368⟩,⟨Z2242,(R Z6568 u64 64),Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7443 u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z571,Z4777,Z571,Z571⟩,⟨(R u93 Z1496 93),Z5670,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6972 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3500,(R Z7576 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z923 84),Z4952,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1749,Z6178,Z1749,Z1749⟩,⟨Z2626,Z7138,Z2626,Z2626⟩,⟨Z3773,Z7712,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,Z7739,(R u65 Z25 65)⟩,⟨(R u84 (R u68 Z1023 68) 84),Z4997,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u40 Z1824 40),Z6260,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2749,(R Z7199 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z247,(R (R Z4155 u14 14) u78 78),Z247,Z247⟩,⟨Z1215,(R (R Z5148 u14 14) u78 78),Z1215,Z1215⟩,⟨(R Z2107 u43 43),Z6444,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R u113 Z2928 113),(R Z7382 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,Z4572,Z475,Z475⟩,⟨Z1413,Z5460,Z1413,Z1413⟩,⟨Z2283,Z6654,Z2283,Z2283⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7474 u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4828,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R Z6044 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R Z7035 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3578,(R Z7637 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3991,Z7777,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1095,(R (R Z5061 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R Z6312 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,(R Z7235 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z297 u78 78),Z4210,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1299 93),Z5210,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,(R Z6484 u88 88),Z2175,Z2175⟩,⟨Z2992,(R (R Z7410 u64 64) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z510 u78 78),Z4738,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1445,Z5544,Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R Z6706 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3331,(R Z7502 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z784,Z4861,Z784,Z784⟩,⟨Z1627,Z6080,Z1627,Z1627⟩,⟨(R u113 Z2552 113),(R Z7073 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,(R (R Z7659 u64 64) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4070,Z7819,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1143 u88 88),(R (R Z5098 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6354 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7275,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z340,Z4362,Z340,Z340⟩,⟨Z1347,Z5253,Z1347,Z1347⟩,⟨(R u107 Z2224 107),Z6534,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u60 Z3056 60),(R (R Z7430 u80 80) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z550,(R (R Z4759 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1484 93),Z5615,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R Z6937 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,Z7535,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4914 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6122 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7116 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,(R Z7685 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z4135 u14 14) u78 78),Z7844,(R u68 Z180 68)⟩,⟨Z1190,(R (R Z5122 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u40 (R u39 Z2035 39) 40),(R Z6400 u64 64),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨(R u40 Z2850 40),(R Z7332 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u40 Z368 40),Z4434,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1376,Z5305,Z1376,Z1376⟩,⟨(R u60 Z2256 60),Z6580,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3158,(R Z7448 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z578,Z4800,Z578,Z578⟩,⟨Z1500,Z5712,Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6977 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3506,Z7588,Z3506,Z3506⟩⟩,⟨⟨Z934,Z4957,Z934,Z934⟩,⟨Z1759,(R Z6188 u88 88),Z1759,Z1759⟩,⟨Z2660,Z7152,Z2660,Z2660⟩,⟨Z3799,Z7719,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,Z7750,(R u65 Z29 65)⟩,⟨(R u84 Z1030 84),Z5007,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1832,Z6280,Z1832,Z1832⟩,⟨Z2755,Z7205,Z2755,Z2755⟩⟩,⟨⟨Z270,(R (R Z4164 u14 14) u78 78),Z270,Z270⟩,⟨(R Z1223 u20 20),(R (R Z5155 u14 14) u78 78),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z6454 u88 88),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2956,Z7390,Z2956,Z2956⟩⟩,⟨⟨(R Z485 u14 14),Z4608,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1419,Z5476,Z1419,Z1419⟩,⟨(R u45 Z2301 45),Z6664,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3305,(R (R Z7478 u64 64) u80 80),Z3305,Z3305⟩⟩,⟨⟨Z729,Z4834,Z729,Z729⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6052,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2524 49),(R Z7053 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,(R (R Z7642 u64 64) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,Z7782,(R u65 Z66 65)⟩,⟨Z1102,(R (R Z5066 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u40 Z1936 40),(R Z6326 u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2780,Z7246,Z2780,Z2780⟩⟩,⟨⟨Z308,Z4246,Z308,Z308⟩,⟨Z1321,Z5217,Z1321,Z1321⟩,⟨Z2182,(R (R Z6492 u64 64) u88 88),Z2182,Z2182⟩,⟨(R Z2996 u124 124),(R Z7414 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z518,Z4742,Z518,Z518⟩,⟨(R u84 Z1453 84),Z5568,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2326 109),(R Z6889 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3341,(R Z7509 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z794,Z4872,Z794,Z794⟩,⟨(R Z1631 u64 64),Z6088,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2556 113),(R Z7078 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3642,(R Z7671 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,Z7825,(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R (R Z5104 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z6364,Z1975,Z1975⟩,⟨(R (R Z2834 u103 103) u127 127),Z7285,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),Z4375,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1354,Z5261,Z1354,Z1354⟩,⟨(R u107 Z2233 107),Z6546,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u60 Z3066 60),(R Z7434 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4766 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1488 93),Z5645,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),(R Z6943 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3470,Z7552,Z3470,Z3470⟩⟩,⟨⟨(R Z904 u20 20),Z4922,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6134,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z7122,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3758,Z7691,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R (R Z4139 u14 14) u78 78),(R Z7848 u64 64),(R u84 (R u68 Z184 68) 84)⟩,⟨(R Z1195 u88 88),(R (R Z5128 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z6410,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨(R u40 Z2859 40),(R (R Z7342 u64 64) u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4454,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1383,Z5426,Z1383,Z1383⟩,⟨Z2260,Z6588,Z2260,Z2260⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7452 u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z588,Z4804,Z588,Z588⟩,⟨(R u29 Z1505 29),Z5736,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6986,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,Z7599,Z3540,Z3540⟩⟩,⟨⟨(R Z959 u20 20),Z4968,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1763,Z6210,Z1763,Z1763⟩,⟨(R u84 Z2670 84),Z7165,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3830,Z7723,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35169 ok35169)
