import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s23600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13690830915) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 9371900862525073948744) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 6789149498030877360148) (lf 42336231399437) (lf 42336231399437)) (lf 16577880243)) (node (node (lf 9887797112474035109892) (lf 7084252369413516525592) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 1071941933532561430) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 1044943972181000224) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 115457101795695841518534718)) (node (node (lf 7822230220957885309060) (lf 7379562406379015110684) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864792845495992472) (lf 1062958374113345606) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810589) (lf 1153022670817132582) (lf 1810589) (lf 1810589)) (lf 3506485)) (node (node (lf 1466531) (lf 117661971955796) (lf 1466531) (lf 1466531)) (node (lf 1153027620096901296) (lf 1098975073886666760) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927751) (lf 9076861061328427384936) (lf 7449927751) (lf 7449927751)) (lf 3539313))) (node (node (node (lf 1597579) (lf 864785690951942188) (lf 1597579) (lf 1597579)) (node (lf 26941189349391) (lf 107762541953032) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 1153049057888632852) (lf 130306155323533) (lf 130306155323533)) (lf 16443416757)) (node (node (lf 1215997189164187654) (lf 6420241640352802766872) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 792723704772952100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 6789149506826970382372) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17248821441)) (node (node (lf 963870385950048390) (lf 98967589650476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 1108019659154571380) (lf 1564827) (lf 1564827)) (node (lf 141302345490641) (lf 1153029268558086192) (lf 141302345490641) (lf 141302345490641)) (lf 3178821)) (node (node (lf 127005875364007) (lf 7896107278036934131756) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 140750642249736) (lf 117111747289221) (lf 117111747289221)) (lf 15638257865) (lf 3473791))) (node (node (node (lf 11074183301) (lf 1008905283517022260) (lf 11074183301) (lf 11074183301)) (node (lf 8781442908838841073806) (lf 1071941932861472780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1071946878649925664) (lf 1712209) (lf 1712209)) (lf 140204310421719)) (node (node (lf 14161191059) (lf 7822284261949826400280) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 891803996086911014) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 9076626836764408348708) (lf 761931) (lf 761931)) (lf 3326217)) (node (node (lf 2214797321) (lf 123156980039726) (lf 2214797321) (lf 2214797321)) (node (lf 12685058205) (lf 91262015504392) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 1153049060304551992) (lf 1876131) (lf 1876131)) (lf 3490125)) (node (node (lf 3825606693) (lf 7896161322331974303790) (lf 3825606693) (lf 3825606693)) (node (lf 1646665) (lf 1044912086343483404) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 900827138058944536))) (node (node (node (lf 11208417415) (lf 954873085252239432) (lf 11208417415) (lf 11208417415)) (node (lf 11879702701) (lf 738675560972320788) (lf 11879702701) (lf 11879702701)) (node (lf 5704933395) (lf 1071953475719790624) (lf 5704933395) (lf 5704933395)) (lf 140753999134904)) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655833) (lf 882806692436803640) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 9076861023945032040484) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 85837127663781805736280076) (lf 139650191573046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 1098968476816801800) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 9076843027138708570180) (lf 7852564517) (lf 7852564517)) (lf 3318163)) (node (node (lf 15772016811) (lf 8265006136212335362102) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 6051207677487115059220) (lf 7047028745) (lf 7047028745)) (lf 139654017663150) (lf 11544059948)))) (node (node (node (node (lf 155659) (lf 14228676692) (lf 155659) (lf 155659)) (node (lf 103915728511117) (lf 9371909871923351961676) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 9076545763175022510100) (lf 59928820162573) (lf 59928820162573)) (lf 13724904574675183108148)) (node (node (lf 11610988683) (lf 9371648634557661675544) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740197) (lf 91269867290656) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1107999865461932064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153061708849987774)) (node (node (lf 84023517546404981246148614) (lf 7822320292945868685340) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516139) (lf 140750776918086) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 9003083055948826001446) (lf 8523620447) (lf 8523620447)) (lf 3277113)) (node (node (lf 99517413499013) (lf 139652339056726) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 936849882931986440) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1153052362329145452) (lf 16040927463) (lf 16040927463)) (lf 3252619))) (node (node (node (lf 1089541) (lf 954870334929666092) (lf 1089541) (lf 1089541)) (node (lf 61026184060943) (lf 129752774836232) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707800064226900869260) (lf 1071939182068498454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13798732086116386258998)) (node (node (lf 11879440525) (lf 7895981166252251250712) (lf 11879440525) (lf 11879440525)) (node (lf 31339772698647) (lf 936838892849070116) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272597) (lf 8781397866791225835556) (lf 6510272597) (lf 6510272597)) (lf 3219847)) (node (node (lf 18143619768329) (lf 112161729380396) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295240175770) (lf 81366008102920) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1153045214564942032) (lf 1153049059767681072) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293509)) (node (node (lf 1035927981061849222) (lf 8264952088618760306734) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 1071965570347876360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040960235) (lf 878287699444989976))) (node (node (node (lf 1105927) (lf 963870386754863158) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 698139315632504846) (lf 1450033) (lf 1450033)) (node (lf 794705) (lf 792724797103849504) (lf 794705) (lf 794705)) (lf 17249001717)) (node (node (lf 1220629) (lf 7822338305145354944536) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1098969578946330662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 1153029267752779812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244303)) (node (node (lf 10268885140) (lf 109963242962996) (lf 10268885140) (lf 10268885140)) (node (lf 1548445) (lf 108856349032456) (lf 1548445) (lf 1548445)) (node (lf 1892515) (lf 9076897063737167347768) (lf 1892515) (lf 1892515)) (lf 3457359)) (node (node (lf 7046897701) (lf 8264961099116549947444) (lf 7046897701) (lf 7046897701)) (node (lf 5436416071) (lf 7674584201973245181964) (lf 5436416071) (lf 5436416071)) (lf 1067481769849749676) (lf 1144021517937393688))) (node (node (node (lf 4899151881) (lf 954875284275494988) (lf 4899151881) (lf 4899151881)) (node (lf 1466419) (lf 1044920335634071572) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 891813885987192864) (lf 16309215443) (lf 16309215443)) (lf 1040507)) (node (node (lf 99516339658901) (lf 6420241642551826022428) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 1062950677531951160) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 7231916401692590342182) (lf 6241820749) (lf 6241820749)) (lf 3440941)) (node (node (lf 990878240020267148) (lf 117660629778496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 882796790993436680) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 9003083072441500418116) (lf 15638241477) (lf 15638241477)) (lf 3490145)) (node (node (lf 59926403964941) (lf 9371954895824997842998) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 1062930883167911956) (lf 128107132035269) (lf 128107132035269)) (lf 7449944113) (lf 13087653934)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 85221680726024) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 1153018271562596372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443662517)) (node (node (lf 11611119757) (lf 100065759117336) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447589) (lf 108862053597216) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667591) (lf 1071986461069115424) (lf 7986667591) (lf 7986667591)) (lf 17249067233)) (node (node (lf 100615582834823) (lf 7896125283639350624284) (lf 100615582834823) (lf 100615582834823)) (node (lf 1007659) (lf 1071984265065775208) (lf 1007659) (lf 1007659)) (node (lf 15101321431) (lf 7231952435987167510576) (lf 15101321431) (lf 15101321431)) (lf 3522875)) (node (node (lf 1026919682631049378) (lf 7379508371979579588652) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 1098979471933243400) (lf 1728707) (lf 1728707)) (lf 16577847527) (lf 3449251))) (node (node (node (lf 4630585349) (lf 864786796906020910) (lf 4630585349) (lf 4630585349)) (node (lf 97318524510375) (lf 17181138952) (lf 97318524510375) (lf 97318524510375)) (node (lf 7449747527) (lf 9076536757075279380502) (lf 7449747527) (lf 7449747527)) (lf 16577880279)) (node (node (lf 13959807116) (lf 9371729699350954491928) (lf 13959807116) (lf 13959807116)) (node (lf 93694038668630720082395158) (lf 1071946881670430756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272537) (lf 7674638258362913259556) (lf 6510272537) (lf 6510272537)) (lf 3318163)) (node (node (lf 1677910025) (lf 139649520484396) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 882786895388639240) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 1153052358302613552) (lf 827427) (lf 827427)) (lf 3227975)) (node (node (lf 2617548809) (lf 9371765740242601426990) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821732469624815622) (lf 1044949469739221000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1071986469458493610) (lf 774702703288090648))) (node (node (node (lf 4764803079) (lf 900825483422752832) (lf 4764803079) (lf 4764803079)) (node (lf 4362477615) (lf 828747553117241358) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 1044926379994693664) (lf 6510223433) (lf 6510223433)) (lf 17249001657)) (node (node (lf 46731190542357) (lf 9371954879332323426328) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 891809493645049904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 8560226089090658467876) (lf 1810587) (lf 1810587)) (lf 3162391)) (node (node (lf 12349284500) (lf 123157382692916) (lf 12349284500) (lf 12349284500)) (node (lf 4228309039) (lf 135247849324552) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 8707755023276515573828) (lf 1990819) (lf 1990819)) (lf 3211609)) (node (node (lf 7046832137) (lf 7822320306140008218676) (lf 7046832137) (lf 7046832137)) (node (lf 5436416069) (lf 9076861010750892507148) (lf 5436416069) (lf 5436416069)) (lf 909359) (lf 810737553593761820))) (node (node (node (lf 9597722763) (lf 963886881576763476) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 1107970730417373204) (lf 16308936883) (lf 16308936883)) (node (lf 7852433491) (lf 1107986671322202144) (lf 7852433491) (lf 7852433491)) (lf 140753864851644)) (node (node (lf 117110136316053) (lf 8264916049926136627228) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 1062957274601717828) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 1153018272770555942) (lf 15101305037) (lf 15101305037)) (lf 3359023)) (node (node (lf 35736342732825) (lf 116561655005256) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208974138999439392) (lf 1071947978161569800) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906676901) (lf 8707908146763358076998) (lf 15906676901) (lf 15906676901)) (lf 3195235)) (node (node (lf 59926403915789) (lf 9371846814931498893376) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557309112518) (lf 6125057704176870785044) (lf 127557309112518) (lf 127557309112518)) (lf 13577299093589848621104) (lf 12885426211)))) (node (node (node (node (lf 1204359) (lf 17046986878) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 90170355646472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 9002839851673342902292) (lf 114912724082829) (lf 114912724082829)) (lf 16443547861)) (node (node (lf 7527046286980775231620) (lf 116558433779736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 134150821412896) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 140753461166112) (lf 65426780905495) (lf 65426780905495)) (lf 141304358772929)) (node (node (lf 819738705199775878) (lf 9371900838335818137628) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548459) (lf 1099008061853302892) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1153022671488221232) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 1368103) (lf 7379562415175108132908) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 936856480001851400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781927) (lf 3359103))) (node (node (node (lf 4630814725) (lf 864790095440904244) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 828747552983023628) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407054918) (lf 792723697592205344) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 17114783927)) (node (node (lf 1204243) (lf 8264952076524132401176) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 792724804284579878) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510157849) (lf 7674674287159932289060) (lf 6510157849) (lf 6510157849)) (lf 3547567)) (node (node (lf 31337759285257) (lf 109962840309806) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 1107966880112607240) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 8781541992974418231352) (lf 1892581) (lf 1892581)) (lf 3375437)) (node (node (lf 7046832167) (lf 7822320302841473335342) (lf 7046832167) (lf 7046832167)) (node (lf 963880284776317062) (lf 140753058463752) (lf 963880284776317062) (lf 963880284776317062)) (lf 7315497005) (lf 819744752580083736))) (node (node (node (lf 4765048839) (lf 963875879145463872) (lf 4765048839) (lf 4765048839)) (node (lf 401453) (lf 1071941932995690510) (lf 401453) (lf 401453)) (node (lf 123159329734856) (lf 140748628738080) (lf 123159329734856) (lf 123159329734856)) (lf 16443580601)) (node (node (lf 83418980840616371656237074) (lf 100066027552796) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3825655861) (lf 1071953478740197424) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 9076734923155465437220) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 1269899) (lf 112162400469046) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 828752495148040200) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 8560226106682844512324) (lf 7047258149) (lf 7047258149)) (lf 3391835)) (node (node (lf 11745468587) (lf 7896161325630509187124) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1153018271159943182) (lf 57729259970569) (lf 57729259970569)) (lf 140203773452463) (lf 954870333855924252))) (node (node (node (lf 7453250302387237781643) (lf 1144031961552699459) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 882790749182656534) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1062957271447273504) (lf 64327135043605) (lf 64327135043605)) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 8264925057125391384604) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288703129) (lf 140750642962500) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810645) (lf 8707691956389057855526) (lf 1810645) (lf 1810645)) (lf 3375413)) (node (node (lf 319523) (lf 116561923440716) (lf 319523) (lf 319523)) (node (lf 9445602264933595545776) (lf 828759092217905160) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 9076861042636729712710) (lf 1892455) (lf 1892455)) (lf 3375473)) (node (node (lf 90673421238059478307602444) (lf 8265105220901695832128) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 8781388850795878055956) (lf 13758980235) (lf 13758980235)) (lf 1990771) (lf 13423108168))))) (node (node (node (node (node (lf 155653) (lf 13691805772) (lf 155653) (lf 155653)) (node (lf 103915728511141) (lf 9371954905720602493000) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710733) (lf 7231871355800711905300) (lf 59928551710733) (lf 59928551710733)) (lf 1108019665060905138)) (node (node (lf 9887797121270128132100) (lf 7379400274593406222360) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93089501971846011145191444) (lf 1098963531296833558) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 1107994367903711264) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304358953199)) (node (node (lf 1237015) (lf 7822284264148849655836) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 1071965573368102982) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 8781532975879558823974) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1107982273275625480) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1153051262549065832) (lf 7986798663) (lf 7986798663)) (lf 3195253))) (node (node (node (lf 1335443) (lf 918828892922937388) (lf 1335443) (lf 1335443)) (node (lf 61026184060971) (lf 108862053597192) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886822541) (lf 9076861015148939018260) (lf 130305886822541) (lf 130305886822541)) (lf 2023543)) (node (node (lf 11745222795) (lf 6641602569237720039448) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 828752501791981604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 7231871364596804927524) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162371)) (node (node (lf 1253401) (lf 100067101294636) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 140753998143606) (lf 1466539) (lf 1466539)) (node (lf 141302345474257) (lf 8560181059691454447664) (lf 141302345474257) (lf 141302345474257)) (lf 3195205)) (node (node (lf 819750800901554310) (lf 7822338316140471222316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172896167502018) (lf 936857579513495560) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241481) (lf 3506559))) (node (node (node (lf 13221666949) (lf 864791194952532022) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651726) (lf 1098963530625744908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223437) (lf 1098968476816801824) (lf 6510223437) (lf 6510223437)) (lf 140204310323415)) (node (node (lf 12013723795) (lf 7896071238244798824472) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1044926383417786406) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 1153022670682914852) (lf 778315) (lf 778315)) (lf 3195149)) (node (node (lf 3825475609) (lf 139649654702126) (lf 3825475609) (lf 3825475609)) (node (lf 1548469) (lf 96760244731912) (lf 1548469) (lf 1548469)) (node (lf 1925351) (lf 9076861034940148318264) (lf 1925351) (lf 1925351)) (lf 3539277)) (node (node (lf 3288637449) (lf 8265096203806836424750) (lf 3288637449) (lf 3288637449)) (node (lf 4899528773) (lf 1062926485121400844) (lf 4899528773) (lf 4899528773)) (lf 15906676941) (lf 918841536568459288))) (node (node (node (lf 13355901063) (lf 963880284506996808) (lf 13355901063) (lf 13355901063)) (node (lf 12953460911) (lf 747682760227078164) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 1107982273275625504) (lf 14430150867) (lf 14430150867)) (lf 135256306679992)) (node (node (lf 117108257235091) (lf 117658213859356) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543157) (lf 891813891691561016) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 9003083054849314373668) (lf 6510321749) (lf 6510321749)) (lf 3326247)) (node (node (lf 85837127663780156267462668) (lf 109964048269376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1144019871287656622) (lf 140748494503944) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6778560549) (lf 1153049061109858372) (lf 6778560549) (lf 6778560549)) (lf 3375457)) (node (node (lf 8633859947400709554314) (lf 9371810780636921724982) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 738671705165398036) (lf 114912455614661) (lf 114912455614661)) (lf 139654017630382) (lf 13087637548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812916909) (lf 9371954907919625748556) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 1153012774004375572) (lf 59928551661581) (lf 59928551661581)) (lf 2007283)) (node (node (lf 13758472331) (lf 94568200896536) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740181) (lf 96767425511456) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653250196) (lf 1062977062656868384) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1153061708313116862)) (node (node (lf 10256777044238889312262) (lf 7896107269240841109532) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 516123) (lf 1062963871671484496) (lf 516123) (lf 516123)) (node (lf 778327) (lf 9076870032243798425638) (lf 778327) (lf 778327)) (lf 3359035)) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 1044936275599491080) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 9076897092324469669996) (lf 16577798375) (lf 16577798375)) (lf 3277175))) (node (node (node (lf 872488965) (lf 1008900885470511148) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 130852286480392) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 1107967979624333334) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13798700558169410289718)) (node (node (lf 14027202703) (lf 7527055291976643887128) (lf 14027202703) (lf 14027202703)) (node (lf 65424767508519) (lf 1044925283906158628) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167561) (lf 9002758795676143108132) (lf 5839167561) (lf 5839167561)) (lf 3260675)) (node (node (lf 31338296188951) (lf 116559775957036) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362575925) (lf 738671705165299720) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668560) (lf 9076861030542101807152) (lf 140752589668560) (lf 140752589668560)) (lf 3342661)) (node (node (lf 8486322024707295297670) (lf 7084369475098456277038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 1098987168514752520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726091) (lf 10939990040))) (node (node (node (lf 1006706695) (lf 963877534855512118) (lf 1006706695) (lf 1006706695)) (node (lf 3288719405) (lf 738675560569667598) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 828753594659684384) (lf 53331750395977) (lf 53331750395977)) (lf 16577896681)) (node (node (lf 29139004465171) (lf 9371864807339775852568) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 140748629696550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 7674737337554715590692) (lf 1827037) (lf 1827037)) (lf 3178773)) (node (node (lf 101165338640532) (lf 112162266251316) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592311) (lf 127550328406024) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1153055657374416952) (lf 1990891) (lf 1990891)) (lf 3539279)) (node (node (lf 7046733833) (lf 7379562419573154644020) (lf 7046733833) (lf 7046733833)) (node (lf 7047028807) (lf 8707601870102859120652) (lf 7047028807) (lf 7047028807)) (lf 1957999) (lf 10940022812))) (node (node (node (lf 9740205143286557491204) (lf 1008918477656555596) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3691421747) (lf 1062934734143586324) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1044936275599491104) (lf 14430134419) (lf 14430134419)) (lf 17248985325)) (node (node (lf 117108525703317) (lf 7527046286976412385308) (lf 117108525703317) (lf 117108525703317)) (node (lf 11511056563710617616408) (lf 1071957876786708536) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6241820701) (lf 8560081975002093977638) (lf 6241820701) (lf 6241820701)) (lf 3457325)) (node (node (lf 990895282651873428) (lf 123158187999296) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208975238779568160) (lf 936839987327189000) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241445) (lf 1153052359644790852) (lf 15638241445) (lf 15638241445)) (lf 3514795)) (node (node (lf 26941055082509) (lf 7527172407557188288576) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362699792580) (lf 1071938082556870676) (lf 114362699792580) (lf 114362699792580)) (lf 7449747505) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 85222083428360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 7231952420594004721684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007269)) (node (node (lf 13758603405) (lf 105563317338136) (lf 13758603405) (lf 13758603405)) (node (lf 101716973625493) (lf 127553751547936) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 1108015258624950304) (lf 5839052823) (lf 5839052823)) (lf 17249067201)) (node (node (lf 118207768879239) (lf 8265060165114212745244) (lf 118207768879239) (lf 118207768879239)) (node (lf 94905178124558540946620442) (lf 1099005862830047336) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 8560118009296671146032) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 1026915284114751620) (lf 7896017206044386557996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1107986671322202120) (lf 1613893) (lf 1613893)) (lf 16040911047) (lf 3187075))) (node (node (node (lf 1409392645) (lf 954858784151855150) (lf 1409392645) (lf 1409392645)) (node (lf 105015240155303) (lf 738675560435449868) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436399631) (lf 8781478923887937257494) (lf 5436399631) (lf 5436399631)) (lf 16577880247)) (node (node (lf 114361021612172) (lf 7379508360984463310872) (lf 114361021612172) (lf 114361021612172)) (node (lf 93696104730989123407855654) (lf 1071946879522947108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839069209) (lf 8560081973902582349860) (lf 5839069209) (lf 5839069209)) (lf 3326211)) (node (node (lf 18143619751945) (lf 98967723868206) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074909) (lf 1044916484389896200) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 9002893914660080746552) (lf 942183) (lf 942183)) (lf 3260743)) (node (node (lf 7046750245) (lf 7379562416274619760686) (lf 7046750245) (lf 7046750245)) (node (lf 127008023060679) (lf 1071971067906097160) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 878296495538143256))) (node (node (node (lf 1543626759) (lf 918839882200670272) (lf 1543626759) (lf 1543626759)) (node (lf 401455) (lf 882790748645785614) (lf 401455) (lf 401455)) (node (lf 14027432137) (lf 1071947978161569824) (lf 14027432137) (lf 14027432137)) (lf 16577798329)) (node (node (lf 46732801155093) (lf 94568469331996) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 936845489918836784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 8707800041680603316260) (lf 1827027) (lf 1827027)) (lf 3277079)) (node (node (lf 237595) (lf 139650057355316) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 17180131336) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 8781541999571487998020) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277145)) (node (node (lf 7046897673) (lf 7896107282434980642868) (lf 7046897673) (lf 7046897673)) (node (lf 44535120437257) (lf 1107963581577822222) (lf 44535120437257) (lf 44535120437257)) (lf 8523735147) (lf 864780749122306076))) (node (node (node (lf 11476770955) (lf 1008922877850550356) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 85222217744406) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 140749836845088) (lf 7852433477) (lf 7852433477)) (lf 140753864720572)) (node (node (lf 117108525670533) (lf 7379481341585722294300) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719513) (lf 1071964473856475204) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843421) (lf 7231952430489609371686) (lf 1843421) (lf 1843421)) (lf 3408175)) (node (node (lf 53328528777241) (lf 117661166649416) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691389105) (lf 1098969576328445960) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547845) (lf 8781695123058330501190) (lf 16443547845) (lf 16443547845)) (lf 3309923)) (node (node (lf 90673421238059478307651620) (lf 8265060184905422045248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127557309112516) (lf 6789140490831622602772) (lf 127557309112516) (lf 127557309112516)) (lf 1657385143260282928) (lf 12886237248)))) (node (node (node (node (lf 1335431) (lf 17046683715) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 91269867290632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 9076626827968315326484) (lf 112713566560397) (lf 112713566560397)) (lf 16443547829)) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 135250333057056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1108019656671526944) (lf 122609976533143) (lf 122609976533143)) (lf 2105569)) (node (node (lf 963853893275631750) (lf 9371909845535072895004) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548443) (lf 1108015261108060268) (lf 1548443) (lf 1548443)) (node (lf 6510338081) (lf 7305793455477668479024) (lf 6510338081) (lf 6510338081)) (lf 3506497)) (node (node (lf 3691372583) (lf 8265006130714777223212) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115941660810297348) (lf 1044942872669356040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15503777959) (lf 3383707))) (node (node (node (lf 10000375941) (lf 864790088998453300) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 882790748511567884) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423588385046542) (lf 828752495148040224) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577781975)) (node (node (lf 1543675923) (lf 7822239225953552613400) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 792724802137096230) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549285556453179416) (lf 8560118002699601379364) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3178761)) (node (node (lf 1677893641) (lf 112161863598126) (lf 1677893641) (lf 1677893641)) (node (lf 12953559197) (lf 82465519747080) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 8781587028970692018232) (lf 1925349) (lf 1925349)) (lf 3391821)) (node (node (lf 3825524745) (lf 8265042160611307880494) (lf 3825524745) (lf 3825524745)) (node (lf 1035937878814244998) (lf 1108015258624950280) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13429720636300764741676) (lf 819738699561877528))) (node (node (node (lf 10134610055) (lf 963877535526600768) (lf 10134610055) (lf 10134610055)) (node (lf 4362477613) (lf 1098963530759962638) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 828759092217905184) (lf 1728595) (lf 1728595)) (lf 17248886969)) (node (node (lf 83418980840614172431630340) (lf 105563585773596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 1098975076504469552) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 1153035864822644772) (lf 1728667) (lf 1728667)) (lf 3440925)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 936838887815544840) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 1153035866970128452) (lf 7852630117) (lf 7852630117)) (lf 3473755)) (node (node (lf 11611234443) (lf 8265096207105371308084) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 9076861011850404134926) (lf 7047094345) (lf 7047094345)) (lf 139654017663206) (lf 963877533110681628))) (node (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 891797948437413910) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 1071964470836232224) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14093884496544902529118)) (node (node (lf 7822230220957885309074) (lf 7379508363183486566428) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 140750642700356) (lf 12953526453) (lf 12953526453)) (node (lf 14832803997) (lf 8781478932684030279718) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 1351843) (lf 117661435084876) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 882802288551657480) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 1153052359779008582) (lf 7986815079) (lf 7986815079)) (lf 3408241)) (node (node (lf 97318390292645) (lf 9371954901322555981888) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053954476615417994) (lf 9076536755975767752724) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986913395) (lf 13422362691))))) (node (node (node (node (node (lf 155655) (lf 14228414548) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 8265096220299510841420) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 7305658332095684329492) (lf 59928820162629) (lf 59928820162629)) (lf 2007157)) (node (node (lf 9887797121271134789636) (lf 7526974227183351070744) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 93091568025198314593337380) (lf 1107970730551590934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 140750776483872) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153061708850118878)) (node (node (lf 47832447000599) (lf 7896071240443822080028) (lf 47832447000599) (lf 47832447000599)) (node (lf 499755) (lf 1098987171132375110) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1153049059096592422) (lf 6510338135) (lf 6510338135)) (lf 3408183)) (node (node (lf 3557138469) (lf 139652204838996) (lf 3557138469) (lf 3557138469)) (node (lf 581699) (lf 140749299908616) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1153052362060709992) (lf 7986798631) (lf 7986798631)) (lf 3277173))) (node (node (node (lf 1597587) (lf 918841537910636588) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 114359611817992) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 828744798566613014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826975031351)) (node (node (lf 11745222791) (lf 6715389545532692463640) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 882795697320525860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 7674593222366639472676) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3187075)) (node (node (lf 13745439023113) (lf 105564659515436) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 747674506507681800) (lf 1466523) (lf 1466523)) (node (lf 123709958095056) (lf 1153030368069730352) (lf 123709958095056) (lf 123709958095056)) (lf 3227973)) (node (node (lf 1035927981531652258) (lf 7896161321232462676012) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7822338331541218279556) (lf 1044943972181000200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108541542600) (lf 3539327))) (node (node (node (lf 13221798021) (lf 954863182198366262) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715618958) (lf 1107970729880502284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663629) (lf 1107975676205760544) (lf 663629) (lf 663629)) (lf 140204310192311)) (node (node (lf 14161207443) (lf 8265006119719660945432) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1062940781927301158) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 7305793448880598712356) (lf 1007711) (lf 1007711)) (lf 3244301)) (node (node (lf 3825410057) (lf 100067638165556) (lf 3825410057) (lf 3825410057)) (node (lf 12684992669) (lf 101158828113928) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 1153051259327840312) (lf 1990887) (lf 1990887)) (lf 3359055)) (node (node (lf 7046832165) (lf 9371909855430677545006) (lf 7046832165) (lf 7046832165)) (node (lf 57729259987013) (lf 1071933684510359564) (lf 57729259987013) (lf 57729259987013)) (lf 15906676909) (lf 1008895936929988632))) (node (node (node (lf 13356032135) (lf 1144024264971190339) (lf 13356032135) (lf 13356032135)) (node (lf 12953460909) (lf 792718756500865044) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 140749299908640) (lf 16309199059) (lf 16309199059)) (lf 140753999036600)) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542169) (lf 936849887965347896) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 1153052357497307172) (lf 6510321741) (lf 6510321741)) (lf 3375405)) (node (node (lf 103914386137229) (lf 112163071557696) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 792724797103849480) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 9076861041537218084932) (lf 15906709733) (lf 15906709733)) (lf 3408225)) (node (node (lf 1417261) (lf 8265060179407863906358) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 747678904554356756) (lf 128106595147973) (lf 128106595147973)) (lf 7449976937) (lf 11678277678)))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 9371954912317672259668) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 6789194534027151147028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662549)) (node (node (lf 10537246853) (lf 95667712540696) (lf 10537246853) (lf 10537246853)) (node (lf 99517816152213) (lf 101165472088096) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1071984262045827104) (lf 1761367) (lf 1761367)) (lf 1148553160883421374)) (node (node (lf 100615582834835) (lf 9371846795140289593372) (lf 100615582834835) (lf 100615582834835)) (node (lf 1007679) (lf 1071971070926241872) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 1153052357631524902) (lf 8523604055) (lf 8523604055)) (lf 3391803)) (node (node (lf 125905692565637) (lf 7822203208151649861676) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 1062950674377408520) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1153055660864077932) (lf 15638257863) (lf 15638257863)) (lf 3309943))) (node (node (node (lf 1409359877) (lf 1008913530458210348) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122169894) (lf 134150821412872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 140747554947094) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13798732086115580952630)) (node (node (lf 14027202701) (lf 7895990173451506008088) (lf 14027202701) (lf 14027202701)) (node (lf 65424767508503) (lf 1062939682415673380) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167513) (lf 1153012775078117412) (lf 5839167513) (lf 5839167513)) (lf 3285391)) (node (node (lf 2214797335) (lf 117659287601196) (lf 2214797335) (lf 2214797335)) (node (lf 4362575917) (lf 747678904554258440) (lf 4362575917) (lf 4362575917)) (node (lf 140752589652176) (lf 1153051258790969392) (lf 140752589652176) (lf 140752589652176)) (lf 3162439)) (node (node (lf 3288653861) (lf 7896026214343152943150) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 1107994367903711240) (lf 1630279) (lf 1630279)) (lf 15906726059) (lf 10201096216))) (node (node (node (lf 1543577607) (lf 1008906383028650038) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 747682759824424974) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436448841) (lf 882796790993436704) (lf 5436448841) (lf 5436448841)) (lf 16577896633)) (node (node (lf 46731190509587) (lf 7896161310237346398232) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 828759098861748272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 8781541981979301953572) (lf 1810643) (lf 1810643)) (lf 3195157)) (node (node (lf 101165338640532) (lf 116560312827956) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592303) (lf 130849265942536) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 7674737355146901635140) (lf 1925315) (lf 1925315)) (lf 3391829)) (node (node (lf 3825606665) (lf 8265006135112823734324) (lf 3825606665) (lf 3825606665)) (node (lf 4899528713) (lf 9076626823570268815372) (lf 4899528713) (lf 4899528713)) (lf 1040495) (lf 10469531676))) (node (node (node (lf 1138699) (lf 1144026463994478659) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 1071941933398343700) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1062950674377408544) (lf 1744981) (lf 1744981)) (lf 16443613405)) (node (node (lf 99516071190661) (lf 7822194192156302082076) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 891820488761327684) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 9002803832771928522790) (lf 6241755165) (lf 6241755165)) (lf 3506477)) (node (node (lf 990895282651873420) (lf 139650862661696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779502624) (lf 1044926379994693640) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443613413) (lf 1153055658179723332) (lf 16443613413) (lf 16443613413)) (lf 3539297)) (node (node (lf 59926672416805) (lf 7822320312737077985344) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747652) (lf 1107966880112705556) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315726417) (lf 12215148598)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 85222217662472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 8707691946493453205524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007253)) (node (node (lf 13758734477) (lf 109961363914776) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025317) (lf 129752774836256) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667543) (lf 1099009158747635744) (lf 7986667543) (lf 7986667543)) (lf 17249067233)) (node (node (lf 118209782161559) (lf 7896161312436369653788) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 1108013062084804712) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9002839867066505691184) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 1026919682161262724) (lf 8264952087519248678956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 140749836845064) (lf 46734412161093) (lf 46734412161093)) (lf 16040911015) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1144009973803499566) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 747682759690207244) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747471) (lf 9076861016248450646038) (lf 7449747471) (lf 7449747471)) (lf 17114783975)) (node (node (lf 13960085646) (lf 7527082313574408159256) (lf 13960085646) (lf 13960085646)) (node (lf 101717107957927) (lf 1107975678689460260) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510256201) (lf 9002803831672416895012) (lf 6510256201) (lf 6510256201)) (lf 3482023)) (node (node (lf 31338296188949) (lf 100067235512366) (lf 31338296188949) (lf 31338296188949)) (node (lf 4094009373) (lf 1071938082556772360) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 9076680890955053170744) (lf 942187) (lf 942187)) (lf 3293511)) (node (node (lf 3825606695) (lf 8265006131814288850990) (lf 3825606695) (lf 3825606695)) (node (lf 118210990497927) (lf 1062977062656868360) (lf 118210990497927) (lf 118210990497927)) (lf 7315742797) (lf 783709902542848024))) (node (node (node (lf 4764852231) (lf 954868685058244672) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 1044920335231418382) (lf 4362477615) (lf 4362477615)) (node (lf 15101206733) (lf 1098969576328445984) (lf 15101206733) (lf 15101206733)) (lf 17248985321)) (node (node (lf 29139004465157) (lf 95667980976156) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 1044931880975925296) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 8781587017975575740452) (lf 1827019) (lf 1827019)) (lf 3326231)) (node (node (lf 1286299) (lf 105565330604086) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 747687700647411720) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 9076689904751377694788) (lf 1876069) (lf 1876069)) (lf 3293529)) (node (node (lf 1400875) (lf 9371846808334429126708) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 7674584203072756809742) (lf 7047028805) (lf 7047028805)) (lf 8523735087) (lf 864776894858919964))) (node (node (node (lf 13624254603) (lf 1144030866671910996) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 738675561106538518) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 936856480001851424) (lf 5704818709) (lf 5704818709)) (lf 140753327849660)) (node (node (lf 117110136348821) (lf 7527055294175667142684) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 1098986071620747332) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 7674674288259443916838) (lf 15101304989) (lf 15101304989)) (lf 3457327)) (node (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695665) (lf 1107976775717404680) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 9076843028238220197958) (lf 16443547813) (lf 16443547813)) (lf 3244397)) (node (node (lf 90673421184014633310388236) (lf 7896161332227578953792) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 630859) (lf 7674584206371291693076) (lf 630859) (lf 630859)) (lf 1657385142991847472) (lf 12885450816)))) (node (node (node (node (lf 1597575) (lf 17047249022) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 96767425511432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1153022669609173012) (lf 130306155323589) (lf 130306155323589)) (lf 16443416757)) (node (node (lf 3154239499) (lf 123155503644696) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759972) (lf 17180876832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 140753998102560) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105537)) (node (node (lf 963870386017198226) (lf 9371954881531346681884) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564851) (lf 1099009161364930670) (lf 1564851) (lf 1564851)) (node (lf 6510223393) (lf 8560172052492199690288) (lf 6510223393) (lf 6510223393)) (lf 3522881)) (node (node (lf 88859811120685952352403462) (lf 7527172396562072010796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 1062957271447273480) (lf 117111747322053) (lf 117111747322053)) (lf 1908841) (lf 3408255))) (node (node (node (lf 11074117765) (lf 954862082686738484) (lf 11074117765) (lf 11074117765)) (node (lf 7010555477762724118670) (lf 1044920335097200652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407054862) (lf 882795691481792544) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577781943)) (node (node (lf 10134659219) (lf 7896026202248525037592) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 828753601303609382) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054145536024) (lf 8781478931584518651940) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3211529)) (node (node (lf 3825410069) (lf 116559910174766) (lf 3825410069) (lf 3825410069)) (node (lf 1581245) (lf 1071939182068416520) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 1153035866164822072) (lf 1990885) (lf 1990885)) (lf 3440973)) (node (node (lf 7046897703) (lf 9371846805035894243374) (lf 7046897703) (lf 7046897703)) (node (lf 8486466154191170060422) (lf 1108019656671526920) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726093) (lf 864780748853870616))) (node (node (node (lf 11208351879) (lf 1008911880586788928) (lf 11208351879) (lf 11208351879)) (node (lf 532529) (lf 140747891392526) (lf 532529) (lf 532529)) (node (lf 5839167571) (lf 891809487940616224) (lf 5839167571) (lf 5839167571)) (lf 140753999134952)) (node (node (lf 83418980840616371656237060) (lf 109961632350236) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543159) (lf 1107982275759226928) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 8781695104366632828964) (lf 1663131) (lf 1663131)) (lf 3473693)) (node (node (lf 18143888187405) (lf 117659958689846) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292335) (lf 1044925280483049480) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 8707908145663846449220) (lf 7315693637) (lf 7315693637)) (lf 3490139)) (node (node (lf 15772000427) (lf 8265105214304626065460) (lf 15772000427) (lf 15772000427)) (node (lf 5436416009) (lf 1153052356020912142) (lf 5436416009) (lf 5436416009)) (lf 1144045712696983726) (lf 1008895937198424092))) (node (node (node (lf 42333143932933) (lf 6346382606463792283672) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412517) (lf 1044920335768289302) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 1107993268392067104) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902398014)) (node (node (lf 7822230218758660702340) (lf 8264952078723155656732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 936857584546742342) (lf 12416622745) (lf 12416622745)) (node (lf 1810637) (lf 9002839861568947552294) (lf 1810637) (lf 1810637)) (lf 3424565)) (node (node (lf 1368227) (lf 123158993305676) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151792) (lf 891809487940616200) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 9076861048134287851600) (lf 7047274567) (lf 7047274567)) (lf 3457393)) (node (node (lf 97318390292621) (lf 7822338331533634011208) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1153011674492731412) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 13423370312))))) (node (node (node (node (node (lf 548871) (lf 14227767363) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 9371900864724097204300) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 9002758786880050085908) (lf 44535388872717) (lf 44535388872717)) (lf 1675403390463279188)) (node (node (lf 10537246859) (lf 7895909108658213191704) (lf 10537246859) (lf 10537246859)) (node (lf 93091568025198314593337364) (lf 90170355646496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 1071971067906097184) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153061708850118846)) (node (node (lf 10256777027746147745798) (lf 7527172387765978988572) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516147) (lf 140750777180230) (lf 516147) (lf 516147)) (node (lf 794719) (lf 9076861025044543668262) (lf 794719) (lf 794719)) (lf 3424567)) (node (node (lf 3557072901) (lf 123159664394326) (lf 3557072901) (lf 3557072901)) (node (lf 614467) (lf 882806686598234120) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 9076870070726705397868) (lf 6912794663) (lf 6912794663)) (lf 3309941))) (node (node (node (lf 7158066364012550996100) (lf 954857684640227372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 127553751547912) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 891795194289324054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13798732086116386390102)) (node (node (lf 95667109314694) (lf 7822194189957278826520) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 891802896575283236) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8560036937906308562980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 1677910037) (lf 109962706092076) (lf 1677910037) (lf 1677910037)) (node (lf 1400987) (lf 675621309442588680) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 8781587024572645507120) (lf 140752589668572) (lf 140752589668572)) (lf 3260741)) (node (node (lf 1035923583015338118) (lf 9371954890327439704108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 1062958370958917640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925227) (lf 734172511369134104))) (node (node (node (lf 882795696851353733) (lf 954870335600754742) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8781505959233624260750) (lf 140747891376140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663625) (lf 140748494503968) (lf 663625) (lf 663625)) (lf 9372058511608756486326)) (node (node (lf 7748434236364146507923) (lf 7822320290746845429784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1071947981182058534) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 7674728330355460833316) (lf 778267) (lf 778267)) (lf 3260685)) (node (node (lf 101715094462613) (lf 105565196386356) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548461) (lf 107756703186952) (lf 1548461) (lf 1548461)) (node (lf 1892547) (lf 1153052358839484472) (lf 1892547) (lf 1892547)) (lf 3408207)) (node (node (lf 3825508361) (lf 9371954891426951331886) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 1107962482066194444) (lf 40136939708425) (lf 40136939708425)) (lf 15906480301) (lf 1143997876692082712))) (node (node (node (lf 891803995751956615) (lf 954875276826345507) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 105564995961004) (lf 882790749048438804) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 882806686598234144) (lf 14295916691) (lf 14295916691)) (lf 140753864818872)) (node (node (lf 117110136283283) (lf 139648446742556) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639449) (lf 1044936279022436408) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 6789194543922755797030) (lf 6510321693) (lf 6510321693)) (lf 3391789)) (node (node (lf 846763051944411276) (lf 116561118134336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96716463925156082222497824) (lf 828753594659684360) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443580645) (lf 1153051260133146692) (lf 16443580645) (lf 16443580645)) (lf 3473761)) (node (node (lf 26941055131661) (lf 9371909859828724056118) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 828743699054985236) (lf 128107132035271) (lf 128107132035271)) (lf 7449976881) (lf 11677491246)))) (node (node (node (node (lf 1138821) (lf 14362001475) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 85221546491912) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 8781442893991406600212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662517)) (node (node (lf 11610988677) (lf 98966247473176) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573461) (lf 107762541953056) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839151175) (lf 1108013059601661984) (lf 5839151175) (lf 5839151175)) (lf 2105599)) (node (node (lf 118207768879251) (lf 7822338307344378200092) (lf 118207768879251) (lf 118207768879251)) (node (lf 417835) (lf 1062977065811017832) (lf 417835) (lf 417835)) (node (lf 1040479) (lf 9076897053841562697766) (lf 1040479) (lf 1040479)) (lf 3473723)) (node (node (lf 810742502000967812) (lf 8264925065921484406828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 1071957873766367240) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1153056760375722092) (lf 15638257831) (lf 15638257831)) (lf 3342711))) (node (node (node (lf 2483101701) (lf 1144021519279570988) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 135250333057032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 7674584207470803320854) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114783987)) (node (node (lf 11812323468) (lf 8264925054926368129048) (lf 11812323468) (lf 11812323468)) (node (lf 65424633159703) (lf 1071946878649925659) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272585) (lf 6789194542823244169252) (lf 6510272585) (lf 6510272585)) (lf 3293443)) (node (node (lf 31337759301641) (lf 123156845821996) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 828743699054886920) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 9003083061446384140336) (lf 942181) (lf 942181)) (lf 3211591)) (node (node (lf 3825524773) (lf 8264961095818015064110) (lf 3825524773) (lf 3825524773)) (node (lf 5839069255) (lf 140750776483848) (lf 5839069255) (lf 5839069255)) (lf 16040943819) (lf 13087473688))) (node (node (node (lf 2617319431) (lf 1144014371850010678) (lf 2617319431) (lf 2617319431)) (node (lf 3288719405) (lf 792718756098211854) (lf 3288719405) (lf 3288719405)) (node (lf 6510223437) (lf 891803990382395424) (lf 6510223437) (lf 6510223437)) (lf 17249001705)) (node (node (lf 29139004497941) (lf 9371909843336049639448) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 882802294390292528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 9076689887159191650340) (lf 1810635) (lf 1810635)) (lf 3277077)) (node (node (lf 12349284502) (lf 117659824472116) (lf 12349284502) (lf 12349284502)) (node (lf 8523358271) (lf 134148203479048) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 8560181070686570725444) (lf 1925283) (lf 1925283)) (lf 3424597)) (node (node (lf 7046897713) (lf 7527172400960118521908) (lf 7046897713) (lf 7046897713)) (node (lf 57729259986953) (lf 1153022669072302092) (lf 57729259986953) (lf 57729259986953)) (lf 8523735087) (lf 13087506460))) (node (node (node (lf 1006739467) (lf 963886874261880867) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 1098963531162615828) (lf 12148170899) (lf 12148170899)) (node (lf 5704933445) (lf 1071957873766367264) (lf 5704933445) (lf 5704933445)) (lf 140753864851676)) (node (node (lf 117108257235077) (lf 7895981168451274506268) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 1044942876092203076) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305045) (lf 9076590809066900946982) (lf 15101305045) (lf 15101305045)) (lf 3522861)) (node (node (lf 8117414155484147122316) (lf 112163608428616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806208975238511067168) (lf 1062940778772611080) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906676933) (lf 8560226107782356140102) (lf 15906676933) (lf 15906676933)) (lf 3162467)) (node (node (lf 59926672416781) (lf 7896107289032050409536) (lf 59926672416781) (lf 59926672416781)) (node (lf 127556839325892) (lf 140747420729364) (lf 127556839325892) (lf 127556839325892)) (lf 7315726385) (lf 12214362166)))) (node (node (node (node (lf 1138823) (lf 15033983072) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 10402136072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 8781478922788425629716) (lf 114912724082885) (lf 114912724082885)) (lf 2007221)) (node (node (lf 112711552966797) (lf 112160387203096) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 130852286480416) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 1108016358136594464) (lf 65426781003847) (lf 65426781003847)) (lf 17249067201)) (node (node (lf 118209782145159) (lf 8265096193911231774748) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 1071986464089030764) (lf 1548467) (lf 1548467)) (node (lf 139653010940118) (lf 9076626843361478115376) (lf 139653010940118) (lf 139653010940118)) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 8264961094718503436332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 891820483057057800) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577781959) (lf 3416479))) (node (node (node (lf 4630683653) (lf 819754099167117364) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 792718755963994124) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449665551) (lf 747687700647411744) (lf 7449665551) (lf 7449665551)) (lf 17114783959)) (node (node (lf 13960085644) (lf 7896017195049270280216) (lf 13960085644) (lf 13960085644)) (node (lf 101717107957911) (lf 140748495478820) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510256153) (lf 1153018272636338212) (lf 6510256153) (lf 6510256153)) (lf 3514795)) (node (node (lf 2214797333) (lf 105564793733166) (lf 2214797333) (lf 2214797333)) (node (lf 12953559221) (lf 1098959680723648520) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1153029269094957112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663)) (node (node (lf 3288653833) (lf 9371810776238875213870) (lf 3288653833) (lf 3288653833)) (node (lf 1035945575462789314) (lf 1071984262045827080) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7315693645) (lf 810731500307120152))) (node (node (node (lf 4764917767) (lf 954868679756505152) (lf 4764917767) (lf 4764917767)) (node (lf 4362477613) (lf 1062934733740933134) (lf 4362477613) (lf 4362477613)) (node (lf 15101206729) (lf 1107976775717404704) (lf 15101206729) (lf 15101206729)) (lf 17248985273)) (node (node (lf 46732801187861) (lf 98966515908636) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 1062946279485440048) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 9002947946860493013028) (lf 1826971) (lf 1826971)) (lf 3375389)) (node (node (lf 1269907) (lf 109963377180726) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 792723697592205320) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 1153030369411907652) (lf 7047258181) (lf 7047258181)) (lf 3359067)) (node (node (lf 3154485291) (lf 8265060178308352278580) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 1153012773601722382) (lf 4899512329) (lf 4899512329)) (lf 140203773485231) (lf 918841536836894748))) (node (node (node (lf 13624270987) (lf 1008923977362178134) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 792718756635082774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 1044942872669356064) (lf 7852433429) (lf 7852433429)) (lf 134156258083004)) (node (node (lf 6641530511650192507012) (lf 7822203199355556839452) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639129) (lf 1107993270875504708) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 8560118003799113007142) (lf 14832804045) (lf 14832804045)) (lf 3522863)) (node (node (lf 53330676293657) (lf 139651399532616) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118384) (lf 140748628738056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 1153049061244076102) (lf 15369543845) (lf 15369543845)) (lf 3285391)) (node (node (lf 90673421238059478307651596) (lf 8265096213702441074752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 8707601874500905631764) (lf 15772262603) (lf 15772262603)) (lf 1657384043480219696) (lf 13087801408)))) (node (node (node (node (lf 1204363) (lf 864785697394393132) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 101165472088072) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 9076843000750429503508) (lf 114912724033677) (lf 114912724033677)) (lf 16443547829)) (node (node (lf 3154239495) (lf 139648178307096) (lf 3154239495) (lf 3154239495)) (node (lf 9002857885867424759956) (lf 747687708499165220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 6494001601647080685604) (lf 999917328870719638) (lf 999917328870719638)) (lf 17248821441)) (node (node (lf 963870386017198214) (lf 95669054717996) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564843) (lf 1108016360619688046) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600452128) (lf 8781532981377116962864) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3547567)) (node (node (lf 100617059360903) (lf 7822320301741961707564) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 1071964470836232200) (lf 112713432342661) (lf 112713432342661)) (lf 860233) (lf 3441023))) (node (node (node (lf 13221601413) (lf 963877534721294388) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 1062934733606715404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879407022094) (lf 1044925280483049504) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577650871)) (node (node (lf 12013707411) (lf 8264961083723387158552) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 882796796832153638) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 9002839860469435924516) (lf 778333) (lf 778333)) (lf 3260681)) (node (node (lf 31338296188937) (lf 117659421818926) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685058221) (lf 90162369658888) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 8781695115361749106744) (lf 1876163) (lf 1876163)) (lf 3457357)) (node (node (lf 7046750217) (lf 8265060175009817395246) (lf 7046750217) (lf 7046750217)) (node (lf 1035945575395639430) (lf 828739301008474124) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726061) (lf 864774695835664408))) (node (node (node (lf 13355835527) (lf 1144019866924638272) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783085) (lf 698140415546802196) (lf 106114751783085) (lf 106114751783085)) (node (lf 7718215763) (lf 1044931877552914464) (lf 7718215763) (lf 7718215763)) (lf 1153056760913526968)) (node (node (lf 86321931657363) (lf 112160655638556) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 140749300785200) (lf 35737953558553) (lf 35737953558553)) (node (lf 999920077649821850) (lf 1153049058962374692) (lf 999920077649821850) (lf 999920077649821850)) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 123157516910646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325175) (lf 1071946878649925640) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 8781695121958818873412) (lf 7852564549) (lf 7852564549)) (lf 3539291)) (node (node (lf 11745452171) (lf 9371954894725486215220) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 675621310113693716) (lf 57729796874249) (lf 57729796874249)) (lf 131407344877742) (lf 1144021518205829148))) (node (node (node (lf 42334217805837) (lf 6420169582758764707864) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 1062934734277804054) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 140750642249760) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544365527102)) (node (node (lf 7822230220957683957892) (lf 8264961085922410414108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 1044943975603830854) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 9076626837863919976486) (lf 14832738461) (lf 14832738461)) (lf 3473717)) (node (node (lf 1400995) (lf 139651667968076) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119024) (lf 1044931877552914440) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986864231) (lf 1153055658985029712) (lf 7986864231) (lf 7986864231)) (lf 3482023)) (node (node (lf 130304007577771) (lf 9371864833728054919240) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921869) (lf 6494001592850987663380) (lf 44535388921869) (lf 44535388921869)) (lf 16443662515) (lf 13691543628))))))
set_option maxRecDepth 524288 in
private def p23600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc10547298e6a1ca43154cd3846a38125e4c5470a92009a105c423074d02e666880b91792082c6694bc98ab6335c32c8cb9037632942c78bc91cda332a739c115029d336e2d48bf58bb618be317855297ab014473340b981723342554c3e50b4902e605c820b841639ca369c1310b061b4a105c565037607346528cb102fa163c0d382350b4a2f5402581451cda332c1f28aa9198d07fe10581fe8ee31e543b885368e531d843c646b182fa06a205cc0b91cfd0efe0188473094a181c1ddc6b10e5102e673e83bf19b216341c68cd302fa06a40d382a706ba2f2465c8e0b056a30bc24a80b907752f262c6817d034e07340a28cb1046a2f540258aa90f0e331a554c03100d61af43ca8723094a336a1dfc58d071a194c65c81bb194a05f40d483998c7e0efa05cc131009a2aa41c1803100d61af435d87950f261c8c36884a507320e6c0848cd7081611b423a80b917922fd401d8297004e03fc0398165065118b6316806a9cfb332c73e858f1cff32940dd8e729cfb39cc736c1bb039a3294658817d1cda069a369c051070a124c1d8872d0e661e4c3bb86bb0da601ac00181089cf7007c04c4cdb99ae195466d4e798b52172273bc2c3035139d62d485de9ce732e4738c65b19b538e60f083288777331c1f283ba8c5b38e4391462982ca03fa299c62d0a6618a2737c031094939b610482351cd7335421b8bd49cd3163c7054e659cca3362733c3850b0612441d84e658c9e336a104c2371c0907f610481fd0651398e6e9872e894b0e0c2af84730735128e25184d30949378e0328de29cc3118c2504e5b88ea0e6a083c3850762041c72d873285a3160c24c83b0859f0b3c18e82d09cbf004400681189cbb003408d43b7871a0eda72dc7770da50a9602f83ba85430a9418b82a09cb314442924dd180ca374272bc4cb1cab0d7c344411f828a04ec5f3411d823e006408e4e078c72381a729c17b007a063a728c0bd01ed393e27785248dd71dfc37546ef8e3e1bba15fc1d7045d0ae615f82b9065139361ae82c89c9702f408d4da78e761e5c3a3479f845e19a46d346e78f3e1b9a724c0bd01f91e7e3cb879c835716640d5452d8d4214aa20ac359082914ae29684cb0a551c463d283130e3e1c42383c79f0f221c1a0b6c15502d9391e39787838f2a1e0a145c28b01ed1a0e34185da9c8b05fc0ed80269c870d641bb4e41870a01641d847858eee1e1271fc26d065138f602180f89c7705f42ca85529c731e5435e4e378e5a1e4c35d474f8f221d3a71ac34d06d138ce1c183989c631e4c3964e2f9c5e38c462881ad187d38c60e281b9186d38be61c8c5f03663122716c4d109ba109a0ffc1ff065138ae31086729c5302f407c4e2787ea13942074e2589ee0e742134e238a2a19143444e218a3e0db470fc7690ed61c6a70dc35b0a261a643448591067a13cc33a85a9020113062898e1a882b076412f82428823104426084149c3b13e430a86769c371a6470cc35b0d150e0627e8674820319cc33a85fd0ada154a07dc0fb002204021bfc381062a0dfa354c04307491a9e00586a90d4d16be2d783fa9bd718bc34484d30c05001e28f867f1b3e1d8a000c007000237aa70bc3610d1938562b483a29c2715ac2d24e119bd21afa705c17d1c15383e11a8e0d82fa166c0d34e0b858206a2704c2f70cc9381e1af86869c0b05f42c781a69c0709d41944e0189ee10aa6ffc38d07ce16341de475384da0b2a356c6ad0ea612ea384c7770e1137f60be81a29bf70e2c0bd8045004d37e623684ba8f0f0f946f846cd83b2084a002c00500021b32358c6b10f0d296652c84de9bef15dc02283a68d9b036c36684ba9beb123425d4df387ce37c62c68de69bdf02fc194407982b201e26f6c23304620ca26f5c4bb1b920e6a6f4c7770ea50ee61c683b89bcf0e341dd4de58b3608fa6d2c17d1b49378e1c68de29b4b06a42c7859b07dd10fe28486690b9a10fc33f87499b4a1d226f1c59b077537862cc81a89bbf05f40d540c381860462079c0bd0231039607980e5004d038e07180ef004d05ae27d816a9bbb13dc2414ddb871a0efa6ecc38d0b360efa6e6c1551b99375e0be859b03551b1639287890d89375619e837c8e8b1e6c3a24dc78e4e1b3e3bb86ce8eeb1e243ba46cd9b8e1b326e9c7950e4537462cd81a88d6b1ad43a44dcf8f2e1b9a6e1c1551b85373627f833b02d9372e27e842c9b931c8c6e3c7950ea1025e27f80969b8b1bf43c886da9b8714041a4816c93670d3c1aa89b28f331e642f94dc183b208fa6dfc5390a76176a3ccc7990f361de23bec6b50ef919ee334850f0b9a19ea6dec2f91b3936ee1698323048d36e60bf8181065136de0ec82189b3319a42e68d989b6b0d1c2e386769b671c5c36cc7970db136c638b86fb8f2e1bea6d7c38f0722137a6d6c26d1b57076419f83289b53237444a89490edf0d0407483708bc703c40a845e18bc2150c2f1471d8f4a0da435cc6b90e391bde35c86f68d4b1a943b785369b4f368c33f4da58efe1e826d1c7a10deb1dfc37a46f18f361bc26d0c4630909367e3cd87989b3b0cdc1bb4d9b867e08526ccc34f0a1e19fc6cbc36d0dbf1e643cd8714812f055404b834502d91ade35b86de9b2b1124283851e82d70554075816a86e305540b5436f86e20c0c1b74d9382a6139c197817502bd364616f834b06dd) (q (ReplayFast.packedGroup 6 0xac58d8e951af23a4c5ed804b00d61af43618e9f1b0206fc0e981d10396341c6a18d2b19c23a8e032859b03523a861018291031d3a7e5dd806f1d3e33840d88d0700ca3a1621a8e849d3f16345dd802b0ad6064c0f2808307fa3a6c6b284071afa3a761f385a49d370f941d34e939776383c6c08e931a56334468381bb1a86363e32d8d8e9c1f017c5dd81bf03a2341c7078d2a9d2b2eec58d84311afa10dc5ed8e951b0206fc0e981d10396341c6a18d2b19c2017411a8dfd034e0ad415d85391d3306540c982911d2f07ec1944e959d2602ac6954e9397762c6c0db81c31a0e338402e8e80841f2eec1078ce10362341c0e18d2b039636046688bdb1b0e02b421a8d7c992704a4649420f97763a546a1820f1a0e06fc0db8e929d2b2eec0e681d31d2734ac6c082051d0d083e6c38bbb1636083c69581d11b023a04748c06500ba35e421b8bda841f083c10281931ca614e429d8289035237b400b81a503c60aec194420f8522083a747c26d06ba0b32746c4cb09413a2e19f8db69d1303c46d040c7821e031a743c56b03253a166f98d7c9d0711d41cd420f841e063a740c58f0ad639fe35881a7032a1e3c0c94e7d825a324a713c57703291ab62bb8192885f049c02b8493020f1ab43994033817601bc0198385020e015a005c037070602ec00580da885310a4267842e99af00dc713476184761d82618c4931861015e02b8cd69cef182c2a942018bf61294315875b0e4d01ce10085ad00e539c60f085529cd311fc1d5407380e6078a732c5891ce91b162ae806f006a07bc04186c51c65396e23a81270975389e23a8396897b399c24884bc9c4713cc3374e1b852e120270ac35906f5382e2af839a9bef25cc08289569bc30cec1b84c31892230c225ec7331bd212f23b5c76b197632840dc8cae9baf13542924dd184b636626ddc58f0b4930be55384de8f370d746dd47978aca16923cac56f074d1e4e2c485a50d2a36fa3c8cdbf0f111e2e04380268eff1a841bf47778d2a14aa3b9c4d309091dae3b58cb3036a329a3b5c1bd039e327a3b4c2370ec316540d3400b8d9e002a3afc65506fd0ef62cd83bc877f0f5c1df443f889210fa20fc38b083d0b461c282d0851702fc14544c19c3613023aec4431c4d057e0a9815e82c3054c0b0416382a6058a1cbc383072d06760bc819c87630e141d846818cd21a0233ec6690cf919fe334867e8e3f0f5461746e18e3e1b82387c76b0e1d1d063b587688e271dac3a046b38e261aca360c7130d811abe3b086ae8e7f1dfc39f46fd8f221bf2386c7970e191aae3cb86aa8e771e5c39d47578f361d5a381c79b0e051d6e3bb878a8d871e5436146a38f261a8a29bc7730a6d13263af84c88eb31d6c26447578eae1322387c75d09911c363ac84c886271c3c18946ab8e1a0c4a005c6ab00151a8e351800a8d5f1abc00546b38d66002a6dac593076d2f561e68bd4854b0e3415245af871e16ba354c38b0d5136b61c58e1499b301847054cd58b1e384a063c157018d078e0bf81e2834f05f40d341a582fa06921fdc38f07f5059e0aa816682d305540b4416f82aa05ba0cbc17b032d06560bd8194832305ec0c8419382f6064a1d2c38b07490eae1c583aa877b0e341de4277830209da0c7c17b031d0e9e1c583a687470e2c1d1410b80c2042a669c0611cd1334602e8cd299970d7c7114cb980ca375a658c38b1bed329627e8db4883f107c1d345fd86460c7c165421d8bfa191a10bc217063208721ccc38d073130be01b8e5a96b7164c6f3420b8ade082a3c7c35d1b591b8e38986e28e5b133424e46d5856a0ca2163c5151c2d001e2848006821705f41638de0820f1a9c397404980922d6c0e98cb9020e01446688cca820f01245ad81bf194a05f40e98cb91cca32c4083875500ca166c6e88c2f0e16069c1538cd9046e335424a813102161b5438985cd0f1e14ca0d1c72d0f261aec035410780922d6c66581bf194a05f40e98cb91cca32c40d1804916b6332c1e7857d070a30bc098849307621cb43c986bb020e000c03542c382fa0b0c2cc81a4835305f40d481a7056a37b2385c17d0e151d363cb874c9cb70e0c2ab8e5a9cdb36cc1b34cd7870a335a735c47907370e0c1cd41a38582018473581a2835701840be82c7035539ae11a82371cd5399602481d116b51d560be875499af124c1d84cd1809e33440be8ca499a3013c0268ca5185e1d561608dd08e17166473b46838b521a0a024cb5b19a21d542c6804907820f5c3854cc78176049c084478d89ee12123c4c5890b491c2e3858cc68eab332c02483cd16b51c2e2b485a4855b157c23c860881731e6c38583128093334405c8049055a01940318ca5185e2d6c3aa86530cb2336466b8131055e161424a85fb0c561e3c38986d502151d560328ca516b606ec65c4009825a002206dc0bb024e11d401b80da855b334405c8e7105591c8e09d8477097507f60fe80b0855b32e45ad8723197201846178ccb16b60ab473247518bf61ca2398c5651cf11c8e0dd8ca48da7152c2ef42ad855a1b4a297c383027a14ba05cc0b916b51b260be8dd0891718fc1674487890e1334245452f88ea00dc25d87510eaa1e543b087230f1a0e6c297862a814318fc251400980aa0e1424983b1020e1cc400487890d9202821d4c38b07511cd629d85de8da31e4c368420b8716) (ReplayFast.packedGroup 6 0x3b3e6e786fb1e21063e787897502ea3b3c04b818e9e3b0d240b54f1b81d20bf40a8418f924e25d446e81230a02370c6d48093011a09e40c2896f031e113c22c80489e330fd42094f0f89e63c3a78bc1d712713c3e34d8097124e14ac220845512de096c2dc8f0912ee3ba628985269d9f025c1b28ecf112a05dc4ba8ee9112a13d41a48f0f124e0cb478b869112ee0d3c7264f17912a19cc75486151e2b25cc789c4ad12e13c460fb830f050d3c3e17289491e1b1a6c75a4f0b8ada39e2784c34f0b9a143c3cc4ee9812e096c4934e4d86d21c546cf84008cfb067c726442b869e19f204bc09708563ba44ba442b88563c1e4bb8f058a261a5427985268857025c1a78f0512ea3c1c27986690a1e100421587a29e0f3c144ba8ee711b93c1604b8ee982ea3b8c46e442b9dd210ac4b74ee982a613b41fa870f0d363bd4754861512e611744b844018a1e3ba204bc963012e2374200897502e62254781c2650e9b0bfc34e837e88033c0c4bb809711ba258c19c869f09e63ab433a89391d96173c2e3896f09da1a7c27986730c0a19a40a986171d9a3aa430a894912ae25cc4b883330a1a117431280d70d021e7436c874d0e1a058c200847a8eff0bfc3bf4f0392c63b4e1ad833904ca3b4a04bc09712c53c0625b8894812f025c1328ee70122116405b4eff80c6053a77ec08f1df93be61718ef89dfb0224013442b88aa02542e3842a9df715bc1d44ef984ba0da277bc5cd0f313bd61a3869b09e619ca779c3f508193bc607884849ddf144c34885269ddb16540d24ee7868a3b9a775c1b119d53ba62e6867e9dcf13d47054ee586b6144c1bd864d0d113ab619c825f1d593b8e0488dc29dc3066c1594edf89e63aa26ebc3f5087910ae6eb842a9dbb03c414f4edb80ba009a76cc5cf0f313b5e17f837e9dab025410c4ed38d2e0df23ccc7990cfd3b461ab82f506ed3b3e46e896302e22252189c26b03360c4c37ac6f504593ac6334862504d63ac2766c35705ea0dea765c35512713b264b18ec7867a3aba2cbc597076d1d263a484389d8b143c1fa8ebe9d87175433f4ec1819e057a75fc67f0e9210f275ec46309013aee3508eb68987130c2094eb981ea0dc275bc2fb06fd3ad630b86729d2301fc7484eb38c2a19ca758c7110d013abe1318ead86b20df26f0c4f51bc13aae312867c9d5314442934e91872a3a9474884109d4b0cc4274807f1d47035c0b1474b89de149a37bc6f70e953a4639f86dc9cfb0fec26f4e0b812205b26cec4851b1f12046c5c0430f29361e1ab82ed1b393606020818e9af315ac0c84d6589ea05b26a1c06307710bce1ab82f306f5341e05f82769847144c3444bdb80be2d6a5ddc29301f51b4e23c8e0a82132f6c08487610da6341a3b0c05d0ec11b4e5dd81bb037e350c6c78d808a8b15143694bdb97b6341c5dd8c230376350a695c02d07ae3a0a670c57503212aa62b48aa89847363c6118d80986b15dc73e4c2397b6341c0df8bba97b72eec5ed804b1d2234ac7518d811af2350c6c38cd30cb230d46c58ea5184604940e18ce119aa0f0403586bd0d7e11dc6e98de9097612942498d649d4b3a8c6c08d791a863a446958bbb1afa070c6704d7d808235f26bccbbb1d22073469545ff8bfe09da6b2cd6507ca35e2751cbbb1d2207446954629807618a273fc577008a39fa74fc0410aea0a640ca4e9b807e0e9224dc49b1bb53a662bb8045075516be03a85ae9d23042411b85950e6a042411b8595034e00340d28bbb16363a446c081d30396350c67082bb056a3a62748cbbb02122c6c6c78d43038e33840c98195040607ec136832906be1782742c295032939f602283a89cd715a41f4841e9c1f0114740441f807e107a3acc4130e7e1d626ffc5691d35361e5dd8029005e00b46708c231afb15ac66bc2930329324e032878697a3018c6f845b18b1a39aa2b1c3e90b49083e1fb85b08213361c5dd820f0052324c6c08e9f02122f4401f803d007635946708c230362070c0e385631a0e34ac6a18cd119a62f6c61a804b1cfa01ac35e8dd31d0504266498d81005200345dd8e0f1a5606dc0e681c31a0e350c670858f19a6011402086b1186a359461182a7009a049405d806b0d7a1aec6e986d10212123466b8d7d1bfe124c6bc4cd78862335c6bc4e0f99263604014800d1776383c68381b1037633846a18045008235946118e0f1a0e2eec027813b00d61af46e984a50cb2362a735c3e70549335e6f98d7d080e335a707ccd117b610dc7428d78992700a40068bbb03a2072c6958ce1008a01046b28c23192635e421884371afa02ac5ed4c938aae2eec1ec81cb19c2074469581d31a8606fc6838b1b1c1e1d542cd8bdb186a06a4025812504060a4403581910d7a15d46e98e6b1b15083e6c38bbb1636083c5e88c931d22338474f8d81037e074c0e883cf1a0e350c6958ea31af13a7e7488ce10ad60f045dd83cd1af23a4e2c685a49d232eec1e081cb036236046838e911af201946f84e91879a2eea649cbbb1d263a446c08e9f19c206c40e38d071a86334c6498c349d3f2eec58d856b032a3a7c61a8ea71a0e06ec7528d429d4f01847404ea597760a4c09d8c229d3f2eec09781251a860a4c6114e9197762c6c0df81d303a2072c6838d431a5633847488e959d4206a429c819503260a240fd8ded06520aec6fe4e939776))) (q (ReplayFast.packedGroup 6 0x3da436285ef14aa209411d81b715851b162f786c515de01147b5c1c315551b161e386c49ed33da42f78afe9ed307bc26e84d10b26379c1f1842d1482074457749a38386268a570c3fd1b5a0c6c70e4ab58cb62ada4d1cab51ec607bc0f6831b064e086426e815709a2136c0ac8dfb008215ac21681cd15c23d7c24481b7157e298c564840b08f2268a570c1b715792ad60e688eb0b1207bc18d83270432055c0ac87610d622ad46fd8d7919aa0bc41e08a5115c21b1620586c4956b1624358831b064e086426b84db1546334c3858a75156a128424a813105ee22a27b2c32509b61c2c7b24f6782ba2a4a7b2cf5f0c053d86510804514312be61608e5e91d723ac2f38ab1038628aa520c40b125123ae0f6831b064e086426e815702aa13440ac8dfb008210b42f38af3148229b420581ef11d6057454b482582b2029a411c0a7149d07b618d8327043213740ab84d102b207b456b8a37104a2a840f888231ec210b2411caa103e2055c0ac882308162b3c1c5802702fa2ae4523c1b11439209618d832704321f8e0ab8159104907b6523831b064e08640ab81590fc607b40f78a33104b064c0bd853f004d1f8e18d832704321f8a411c15702b2208c41280268fc7055c0ac87e315f13d8e7b181ad0386286a7b1ca9f036e28627b0c38b15f31f840134a4786360c9c10c8a4702ae05645628af9004e05ec7b04af986360c9c10c8a47158a2be47b0c1ad15592be629f8192948f055c0ac817d004e14fc5238aa503262ab2552c1c31451291e26884dd071610b455281ed104a2be47b084d109ba0e2c21681ed104a2be418d8f63148d2be61c5831b09a2102c2f78aef15f23d8e32a8676954b14fc1c58f6303de2094205819315493d8e0c98a329ec317bc51e41078922041c7334e7f8b36019473f4f5f852a06427aec07f02c13d6e2738ec09eb3370c01d8f3a9ea31424334815309ce1c3214cc2991ea1187e2728f1883f3184430f855283eb07e418281f49eaf14244b64f5589f61a6c30a8f528b5716ac1fd4f53869219ca78fc5011e3d3cee2808f3a9e9f0cb41268f4e9ea315d40cb42458c6e14543444241848a0c7c1204ecf86823b3a7a7c1d703ed3d3622e87569e97044c0a74f0984b616e47844f4984b63d1e2dc8f45888a3c227a1c3610d153d0634d86749e7f024c6e14f3d8d3614aa79dc34906e11a661ad86991e553b262798ec88b3316640d24f3984961ba279bc2ff1e6b1a741bd4ee58d320cf42798ee50ce50bce19e869f05e53cce17f86a106f53cc619e86749e5f1a842934f2d830a0a0a795c33705f20dea794c24f03ae16e403f81f69e43066c1164f0186b61a4c1bd437786b2098c1bb4ecf81d2059a765c44f0f311bde2b88192887b061416c8cbc845f08bc37b843c9b7b0d646de4ec98d3e19d2758c24f1db118063008d069c5702e437281f29c2b0bec1bd46e9866209ac16c818505061ba40fc4da98ae206423fcc6390d1113062778ea8850b09640c281f3061e0a120c7c3530801025e04b892709820cd446e8331129214040c789631b5238ac4ba87f91c2a25bc17d833d06fe0ddc1ac8f289c570cf434f8eb49c2b025c49384c1066a237419889490a02063c4b1833d1b521fe44b782631e523ad2260c18f12c61a742604dcd832215d42b886768ff3063c4b1817311ba1bfe0498dcc898313044ba86ff031e258c19e84fd0ce61854766861712e2255c4a4826b1c5625dc1a984b70ff2225449c82ff1c2938ae1ad837b05fe3c023fcc097124e075c26089750dfe063c4b1833d070216cc27e86730cd214242e7867f0f3a3b3c355807b02a63c82260c6ff031e258c19e838109fa19cc2d98097124e1ff43fc84c112ee3b2449c8ecb03ae17547668ea90c2e255c4b989490a1a18947588f2b02a61e7446e8dcf1b9a01ec78b46ff831e258c19e87fd0ff225bc715879d0dfe25d4260869f09e625dc7668ea912ae25cc28686251d923cae49c8ecb0baa1a0237fc6ff12ee3cac4b88e2b0de6063c4b1833d012e249c34e8ecd12ae0d4c25b889505fe0dfc1bd824906b224e4792c1d70336173c11646ff9e5625c404b89271e4a063c4b1833d06b61a4c1bd82d51d9a0bfc17d8957112a2524135817301a6061446e82830a023abc37f867512721bac2d98f169e5713e404b8927031e258c19e8f271d663ca649c869312ee16e4227824f0b9e142476587989e4f0cf434e8eae9c57025c4938f25031e258c39d8e2b0d3e25d4791c4e50b72113c78c4dbd84c636f278bc1d7049e07da715c097124e16e46e786d9012e249c792818f12c60cf478b8e2b0ce613cc28084f912ea23744b881731d4a225417c89489c57025c493818f12c60cf46e78f251e2e1bec3028f23112a38ac279850112ea05cc46e4e2b812e249c792818f12c60cf47158ecf12e93c9603d807f1e43370c46e4ecf8c0a1bec6e7818f12c6025c4938f1705aa3c8c44a817311ba0dc406482971d9e2522715c6050df6373c36c833d0d3e16e479088dd00fe13b40b18f171e46225406780d1129238ac4b84f2385aa0bcc17c8957129209ac0c282849e2f0dfc1bd824906b23c5c0fb4f218b721a7c6e1807b1e413b3e7678287049209ac1be835712ad3c8639d861512e213a429584411e313c7e1a486749e230cb4767871706d20c2418381f71e1f0a1c374c6fd0dd1) (q (ReplayFast.packedGroup 6 0x134426d841d07d2362c0f883a2891307bc02a81ed144228ac2b283270642134426d82eb0da2286c11f82270cd63d7c6be8a2d1426122423c8259131919ae518866b0fc70c6c1928d790fc6010414f46d186360c942c78d790fc61ac430b804105e20a7a175c31b09a228640e08a1f0cb61964339405583da16a417580548d8b00bc0158a3285d7162418d84d7064213442ed868f0ce6192c344405583da01540e781ef05d6289a14cc04105310bae2d481b7038607345618aab15ce05f42ca85710fc63d9400a855280ab073c0f7832702ae0c6c0ac82131bf61b1402a82eb147a2bbc01581b7039a24545618ae7162a16543b086b119b229541538a7d009604c424a806b0d7a1aec6e986d1094a331c5898e9f14d1264e1f78097152524560db81cd15861c2c57342eb8b1207b42d484d706420bac4c9858903da16a434785da85d716240f685a906360c9c109857102b2055c6fd84d1064a136c329864b09020bac0ca829f0af6176c0a786370c720482175c58902f600545fa405583de073c0f685a906360c9c10985710d8a05640ab8dfb02f6134426d8a21144e16246f98a2305d6009c2a980410312284c241847500aa286c02c87091446055426b84db145e127448a40559446055426b84db0d621d843198a11145e127402a89158922041c4ec80cf12290bae6f98a230b1215c400a89a314361ac40ca876105e209e4508805505d61c263278a3085d7287c1538a2302ae135c190832509b628bc24e82cd1cce046c399812304ba1c2417549a3802a288c2b884d709b606544d18a2f093a124412e81b510b60bec50f49a38ca606d450f46c582b2055c6fd83c116b60f7c51183c314410f7e1eb83cd15d9073e0f6832702ae0c6c0ac81cf13460f7c5208dfb04261b12520c3c116b60f8451bca23078a28821efc1cf07be0f6c51243df839e268c1e083df079e2bf45ed80b29347073c1f089a2854b0c9c1908159014e379415246c58ade1b124d2c097150d268e51585e903dd264e34485da839f07bc0ab8159039e264c5108dfb133b071450c499383a207ba454c0431ca11b1620e8e78839f073c0f743b180a20ec20e7c1d1039d15ee0ab8155008203e20e7c1cf141e287c01a81c50372286450d857b0e3e12945098e9f145915ee3858a2f0af6135c26d87211c6217a4515859519b2285425080571bb6288a2acc5a91c7507be0f78ad50ab22b340e98a1c8d4b11d43ec455983da07bc56a85590d8a2a2c04b815702b21a9401381ef15aa05ec0be8aa103662ae2352c38b071a0fba2acc1ef15aa135c26d86a515721c2c56e88a914ee12842ac83c107960ef45684559892a28742ac815702b2072c5508dfb00822b3c5328d2b1b92396a454c15709ae136c433c2c102421d5424e482382ae055426884db01f2386c07b46c587820f541ed8acf15a60efe2b783be8d4b06fc50e45f98e16169e2508dda8aff150c2e445598aae15645678045154110b60c48212877f10741d341ef946e05640ab81ef077e009c1c68ad1143a01441c58acf078600d4216857f159a0514035457f871a2b441c58acf09ae134426d86590ca62b6c2408add093a11cc2488870877f28740bd8aa102fa06c455c439f82ae05645e441ef83da1594193831b005207bc5678a1d07ae0efc1cf857f0a86163c2c6858b0b922ae45688add0426013c5ea80410e6e2994360813b00d515fe50e8acf07ae15942d283e715a2014421686c500d510b61eb86bd0d76374c7188e6f17aa2b6c3258adc873f15941cf84530b490efe0f78acf143a0f5c0148013002a07b42b28a3715a638b4203842d0afe16a42a985f90c162b6c2af83be8aff2b3c1c1856509a20c9426d8ad915be19543278adb0902180c56e855f08e612942fd85530afe219c39085a70d4910b62c68823085a2b42411c327064205642c4858f047e029a362c141151507be0f683270636011410981ee885b2b4c2198a4e873f0c9c19081590b12163c2c68ad9047e2b4421b882283df07bc2b2839f07d20f945698ad1086239e456c41ef943a010c26884db03de10746d681f18c2a12120f7cad307ba025c54541ed864e0c6c10c81ed03de2b5c51b842d159e28740218a650276011455081f102aa135c26d81cb038e06c43628ad5159a2ae43858cd30b1e2b742508a770d62125447788a9134a035c17789928d8b28740228aa10086134426d84850396071c56a8659159910b60f78a3715ae07b401484dd09a2136c1c9855d081610b436281f11542010450e8a6509060f5c09d8d2b08ea232439589fd0d8201ac028804f009a2b4455c8a771bb20ecc08a86b08d8b134426e8393085a07bc51b8ad706360c9c10c8a4083df07bc3628a2891d7025c54a46c583de0c6c19382190d8a074458746c583862ab42b581b7039a06445628ae90b1e0bc4358423b954a2ab20f7c6c5141e268c0f7840b14422b847b441ef8d8a23ac0f6831b064e086450789a316b6288c0f7899d04763d824cec4dd09a20e4c1e1842d1339268e3628a0f016e13742688f6d0726102c21689a29edb28841f48f698bde289a4d1c6c506360c9c10c8a0f03de24a211dc183015e209411d8f628d8b1b1447585ef147a16244d14a398aba34aa4d1ca3d06360c9c10c81b70386073451a8a3314721ac42b582f103211b1647581ed06360c9c10c89a3016e) (ReplayFast.packedGroup 6 0x564424884b004d07b62b28e928067081c37b402b945200cc5788761078200ac35e8dd30d7638c411a8b0104760fba015c235160201440198af100562ab401c8761078207b4035423b9cde2f542124235805608ea0f6c141152900ae0198af10ec20f040158b0b07c60034014803d008207b45148a6b0aea2c041f38b0f02761c7c39586c1037e01ac562804b1c1a08d452b457587c628a4028804114d600a43b083c1027601ac1f18761075a00cc1f78af1008229ac23a8a290276014401483c10d7a374c369857b16310f8e2ba8e9f0ec20f041f18b0f00562c2c1f38b01145201442ba8a6b027600cc57884750af7192c08381088aeb00ac585876107c62c3c51483e7160200cc578856b07820c6c1928b191cde1c847188bd5163615d40ca8653053d15d63b0802b16160f9c5808a29078200cc5788b191cde1c847188bd516361c9c6f4847309b613442408d7d0af62ba409181bb09762b14249857487c70f8c5144575821629fa1f1c59d07c62c041c682d1152d0f8e019859d0ec20eb41f742938aea3a12019c76100562c2c1f48b0f145200cc51f80ad03a22b5a019c02b16161d841f18b01145201441f48b0f0afa0f040ab84d709a2136c0ac88eb155a37ec0228577052629ac54b81d300ba01845748a5714fe127c742849300662c64242847710dd0a4e4758aad0aee01140158b0b0ec228a41f48b0f03a606541498ae891d700ac585876114520fa45694761953223ac5528a5700be1d82552c8eb15322a9453f80630ec12a965148aa902062a6404d8067154a2bc40e78a96955323ac54c80650ec31d845804aa591d60f5c5144a9995322c3c5148a9507c2025a54cc02b161637cc5808a95012e1d861e68a28884b2c643258b1a85a3055c0ac817d00ca009a015c02b14ae2a9451482d104772ab40d881cb038e2b1458785f915d100ae0158a3f084a0b4411d442581522b5a168ca2905a22b140158a3f0882109410281b715ad0b46168805d00ca2a9452b462d8c5a1b4a212c03d09ba0554268815901321ab421242d1805628fc01e817b02ae0564013838d16020b442198a5685a300ac51f8159007a055c0bd8027071a2c043b08431162d00ae03d8a9914ae2aa40158acf158900ae514804f03322b1c0158a9914ae06ec54b8ae91afa29ac56d805f00b62c0453f812500d61aec71882d10ca62c6a56dcac71afa29ac2b58a290056055c0ac8dfb15e2101c54a815d026601ac35e8dd30d861b4c0428b1903ca3d7a563ca29155a2b1c569c1cb161d2b3e02e81ed152308d45484ac79532295c03d8ac7158a334402e8054958f2ab40d88a2895530f7451445f999a6163c26b84db00ca17e2552c43316012a6604d807b088202c254bcac5037e2c3a549c00d014d2a460ac805d014d2a3656f81b715952a2e56c81b7158d2a1e54387d30f4e05dc3ee4a878fe605c43d54a8180ca383253dc6eb0e3129de26b84db0eab01942cd87550bf129ce55881cb162129065208ab903a22b0a520c1b7037e2b52519c1cd1579129e02a800d143a268c508805d14660c6c19384a704323a1c7b144a7946601544d18a1100be017450d805b143a0c9c1908a41145608fc1138709094d29065198055134628442d48589014a177a0f7c01b003a16240f74a3380aa268c508805d143628740dc8a26935b0f2c51144a7942a286c51184d706420c9426d8a2f05a6129c24c82af1359268e04d80ae891316a42ca8321064a15942448e3b0c660b324c9c6370939245634e837c904b163c3cb46a78d1e19ca1cbccd3150103366e986a7019a0e5a2d3c60b0ce516063058602891305f40f7c565064a136c2d485530cb2194c301405580aa02da0e7c58d1551015624481cf00aa289c0f784d709b606dc0e6891515862b9c2cd87550b4d12260e78055144e07bc0ab8159091237ec7b5448995fe289c57783c713250e7e0e68ae680ab01540f781ed064e0c6c2b284890426268c507839f1d3a288c515858102b2055c6fd8a21006a0c9c19084371422209411f86b1054e28cc3848a2e946716941e08491040228b432c8e9f143e14bc509439f945605640ab8dfb064e0c842c7858d0b160e7c50d823f0082089c5098a2f1446288426b84d109b612742418475092227024d1c1ef13460154520858f0b1a28ca520c1ef13460c9c02a8321048607b42b28e9d034e28ce0db8ac7158210dc52649d99c3e36524d1c31b064e122410980550642268c1e08cd5047e20924d1c5b102b2055c18d83270912084c6fd8a3300aa07bc19089a3104a08fc2c78a4113b201440268a7b19b229960e68ae293b3276435d8e3114ca2bcc57685811cce015c57b810b14f129964ec86bb1c621af46e98e6f160a39bc7338b1d164216040858057150529062c786b102ae135c190832509b619643258e9f059a12740a8811a946700ac0188a3a93b3050403549a382b2055c18d83270912084c6fd805503de2a3c4d189d90e5e374c0e68a8d0cb239bc54c49d9952e16c4548858102ae0ec4246811b092629ca4d1c5b1152201440ac81571bf62a3c01883270642048c03586bd1ba6029c11f8cd51b4a0bdc73781511d3e2a62335c475020d122618d84d1134619cc32d89a303da19ac24481ef0fc626324d1c1ed0cd6122402a81ef064e0c840578825047e1b4432c898d83860734551466b8aca)))) (q (q (ReplayFast.packedGroup 6 0xa40bd802f00aa0074029858b19b600a401784a701b600e456c81cd15d500e6014802f094e036c02a803900ca042c02e843701e5042e5328ad081e729440e68a4e81b7194c029c053005200bc253805500c2018c02d803903de2a2c06d843715a206dc56040db949e06dc52640bb85e20bf408e405380a600a401784a70b1e00e432d8a8c80a700a40178055001a15940ca84a700a6196c0f782f1151a0c9c190805d04860692029c565005200bc02a800d032a0074253817b064e0c8419284db059a00e402e81a5048616a42a9860f0c0500e601c8a33157100e60db81bb159900be01e8210805300a41758a1c805300a45508ab5131900a60e381c3159a196c56f400b9ec62ae45238aa0801300ac004800b005200bc390865b0ded00be014831b09a200cc0208039005e196c33940398aca081c30b81908053002c01c80f30052014c03285f915d6071c3688ab0805303cc01c800b0c46194c32580290066081c00687e280a700e40798b03104a036c26e8a9109a2135c26d8a590782002c02986c5156202ec0e38131072e2baa079c58f0ed208dc00e80610912069205dc04b163e068c73340538aca163c41283c11522137426b84d109b600cc103804100ae00340c882090d620bc452c8b03163e29b45798aeb009605143354039807200cc00686d08073163c548800b0072194c029806507321b22029c4dd09ae134426d80ba8073209454884dd09ae134426d80391496014c52583e7086a012201cc4d70b1e2094548800b09b6071c01c838d00ca1b241f38ddb05a2128408a8af914a210d457240398016071c54880390cb62c1c0058a91038e00e432d843714b9036e0aa8159041a02b41f5803f0846026205dc039038e292c029c437185d00e6528843715c500a65588b1f038e194c575400b8176002c4128a911422135c26d8029142a01840858209145600e424e83e7086a289201cca110b1e376c1048a2b086e288a014c00b0b1e2a4450880290d9206942bd8a228053040c19083250e120b32005c32109a20c9426d8a1b007228540058a13024e00a450f8721059205340d782a90066015c7b0848308ea22ea014ca151426049c50d84d706420c9426d865309420b4c51782af092a052445e400b8072285450d84d706420c9426d80db0e42194c25082d3145e16141578495001608d40f78a2b0d1a17344f3400b8ca628bc01480431442002c0f640399436014c01c872101b70104019403982ae194c6be8147145e28642c280db054e03cc5108823001600e4006811b091a07b632c8201145903ce0ab815500860bc407b40db89ae136c079811d00c61272029c05300ae1c8405dc65b1461015e022803280a7284c510800b00a619643908033001a192c50f8a1b02ae0c8419282cb145e04841558585091a14ba029c00b142611d401b8a2d0abe12943938785005e194c51785fb0c0d00be18d83250e420a7c1038d7880170f041e181ed14450026015815707c600240c185710066081c020803d1ebe00340148045032209e4005802f1ec2289c5098a2d0aae0f5474184750e4e1b3c6f4878501b60ab450a85fb145e0b1408c8121024637d2017c02f14d228f45898aef027611d42af8d2b0e4e1b3c7b380dc805f06fc1f08a3514c62b2455f8e6f027611d439386cf01ba0574544400b805600242b88207032209e41f18f5f0066011402084870052003401e818309ae136c2128a910e1612840178053001629545248a5b14a60f8402b8e6e80a729f453c8a5f150a014c541400b8016125458a8af714e2155c69580579b8e036a005c80b00ae29c40058a4480af121c02b8a6f14ce11cc4c04057801628f45218a3b00a70f8473785fb0775002e098804b00de002c5778af507c21c8c708806a805f135c26d84a100523d845098a0f142a2844517838301b611d405d806f00a61254365886f0d4500261f18575005e289c0048425142a1c2c517849509ae136c250817d02ae056450b812d113620440a4802705ee010c6d286c9146e025a004c3e30aea00bc5138a911422109450a8065144626b42be8a170012087c3b0402f87c615d4212884900ae00bc0328aff00ba23aa017c3e30aea10944248057155600bc098804d09ae136c3858b1509421c7c35d806b07820f341de8afe8e3f38c45ea8dd915fd10960ab84d709b60184085886680af072c2ba83e300ae00343b48a73084a29dc5534425886210dc02480ab1495015e02681cb0aea0f8c212871f14c204ec016838b07c2137426b84d109b60b44617857d0346015a38fc56f07160f840be84dd02ae135c26884db02b2010c1688027185e01842be8a750262124c02b87331bd237e477d83ab083a0fc2212c1cb07c215d426b84db0eaa0fbc4d243e3945210941f1871e884b287c2128a26945315c401982070082064418d83250c2e0a7a368c2070da11c863908a19143606bc50f46f7956e06c456545758dee15d451343bb87760ab2475c84b14e610dc52a81cb1495212e2ca82371ce9212653e81cb14e915ee11b857a8ec3288c21b8a2b0b2a39d2390c721038e06ec54f4721957a06c4551471f95ce072c55143e383a60f8a37bc6f7158606c455546f7837e072c54f457b886e28aa2baca1b03662862212c1c903a628621f1ca27038e2aaa108c5710422064a11dc7f70f9e05d440b423582ae) (q (ReplayFast.packedGroup 6 0x3c2c78f4ae18ada172255bc35304b20cc43348ab695bf09647924add83ae08b2214c39f1b52394c2144adb81c60542541c4d11506002256cc18504b232da56bc111033e0b3a0b3ce531b02059a56ac5650ada197a082c95f020a2272569c4fb09052b4606889da959f17143098670959b33846d4866e949b16cc104470786a6189452687071dc113ae19984eb1d452b2e0a988e4959313e42404ac78f3a117438649e793ce0da2562c3951ab52b0e38e829495831bec1414917819e245a55fcce11b5219c255ec63f02352ae619e8ed0956f173c0eb8312956b0cf4548422b845633c2558c32b050d2ab64d482d7135d2aae38a8aa99b3e2982553c1d706621aaa16dc2db050d2a9679d8f5901f909f66e786ab04fa07ca085c3470215169e1a385a695470d1c1944a69866629a45374aa18c6e3982346c6390d1919163228e60953f09246cc40dd869e037210ec665043a199a30cc483090a18641d34a4d8a1a293254cc6151949245e0698916952f36cc5374a9585ca28cc24d4a9189f23aca359c30f04d21aca546c6050ce12a2e2e685d1138d29a606b8a68859b09cc16649e986960d3c4f44a7f89fa29fa544c6150cc12a162d986050ced2a0e2d98f3094ff170c309866e94fb13f41c086730b7a170c73b4a798c2a199a53bc6150cdd0b4e78b86eb05a51ace16580d5833208b2065c0cb01aa1aca53ac19f047929ce1398328832b15ac0ca4231846217f2538c63f022a122c54084a28c1b1864306866a94df0ccc27580d702bd29b61a5836a94d718d42d249dd852a27724f0c0451c4d27364e689c905c627824e6c2d905ba2732534cdc5050d296e136861714b528d61a18eb4853700f401d829a86f70d0c51a837a94cf0d64532c34305f63cd2531c359099129861a7840094bf0cb40f9466b8bae19aa0fbc32d03ed297600680f894b70d0c51e867694b30a7c020829c94af28f43384a558686188427c8676931b26344f082e11189294e1708c2494a306f45bb4105820a261a527c463073a377206ec0dd0cfd08fe0bf817d047d293631286809497118c27b839d0901292627b8da0948f13f4353c3430c2e1a9a522cb4b168206cc59f4a35946a0e5a521c6170d1e0e5a520c46b09bd28fe196836c81eb187427d80f48ff30d7c3fc40f581ea368251ec29d0ae21c7a51dc6eb03ed07260e48cea946f2d9c5aa81c916d9286650c8b45189606fc6354a35852e3cea519cdb306d528ae2758a2a944f289c6598eeb16fd289e51381bf0396327a518c50f1d7d28be2808dc3041a19da516c4eb065e28ae068815e8cfb044433e4a29970a33c40d88cb6944f2d5c0d98b64944b0eac74c803f04251c860da8b6888d311a4318860f0e41287e2e68c98943b09b416449a5934a2dda50dca1b038e06ec61b4a1b968206bc59f4a19943206f40dd8b4a943331440e98b40942f34045bb81c71959285613686390595284e030876894233bb42cc86868da70d843694a0f88e634da341c4fb0d05279e38a8d9f0c5d26b62cc8cb91bfa018425149a596c606cc5dc499d865e36624c6c2e905ba22fa475c32f065a23c2150c50d09b503c630e80f1054122ee2c8864690df1cc433346d38bb2175c36948678d1e18e472b86728c5f143c76140dd8c5e1e9206cc113076a128a001c0dd0006036230dc33f0316186c14e484982ae09bc6d5482d831203b415048239e9e1bae37586dc901736cc1b647358a721cd20d3c061034d1f8e0cd82dd19cd1d861918319064e1b2a3aac5410a7e0c8c18c81df053e0a7402080e1004d1c8613886028def168c37b471f853a0a7c385c04103251c26415882d0aa50b1e31b82c68def186c33146d3867e36ac6dc82710aa51b460ef82468d9736e473883288d930d2c4af46c5807a3a1a35dc34d069626ba356c33f05123a5a351c03f07551a0e07a816e8cd717642a9463d83ba083a317c6b906d518a62e585f2851f0d04147461f81e2121a2fcc39d090d1656174836e8b0b0a3410d457b8c6618f42a945758826158e38986ec8aaf0d5475840078cd2001a152c0ab0549136e1aa8ec289930cf479b44a78886187a252c1731eb5126e1998ec0891315a42b14435866a0b4a14ac3530529068e1a181a2884b0cf478043e387ae39ba1dfc0370da50ef62c9849a87770d14705428f89f63ae205fc28f017d014e2b9805285a30e34168439f808a1ab21ccc33d1d910e5e2808f52864b01941de432189ca0bae227851e85a713b47ae42af8a12112477b42ad86860aa60788621053d0a562868eaa846b144c72a421f81223b3a108c2dd06dd05ae1a0816a84130d3c2e782550f3107be1fa84e9099107b630e8ef08347185c3384071847e090c0388eda82cb18dc330414d89fe05b2085c5c7070103ce31a862e81b700ec0b28e7b0c5102fe05f85fe80a7010c734403987d20efa015c17510f500a620e8cb0801300ac004802900a6290406d802f00aa0194014805301b615c40178055001a00e40ca82951482017400e810b03a2295457f85710636134419284db086e03cc588410b8052014c52080db005e015402e8571001a00e40ca8295003a0c6c268832509b62b44527843715b203ce2d485951c76180c341867281b7036c56a81cb1541036e0e88f6a80a700a42538a1d144e00bc4ce40398072074c0e88acc80730e7c56a40298aca) (ReplayFast.packedGroup 6 0x331e30b869d072d31ae2e48b148c3f187430f4ad3829a3b8c63540eb81d62b4a65ac093084d32ce77185c89687111478c4b038b923092341c0930d052886012801514410e461c68025003a0e445a18b0298d7172478f4ad387160e44569429f86860a7a5b0ccb5195606dc5b04c2f871e0e2c2e380951b95309e0aa85011b5d21a66d9815e85930d5c16447c38f86034403f87b28f8721a406887c296a72d4c0d88c5894373c7c2a6853f1b860eec04985c881b7286c06d4bf79446205a431c863071a0e2c28f844107d52f3e16e8a6c939f140c2848505139d28561af8a1497971c6c3a08bab8892147a215c5090855288e34d852b08ae288a5b1c457012d2b261c6838b07d6288e1ef87fc94431ac407f49938f9e205a1efc3c10a8e14fc1c6838b07be169443bc3cd07c20f5c6a7487387860f2c5cd46b18c2a1ac2438c4211b850f7e1ef887307160e341e183d513262e92358c38b07222b221efc3df07160e443588ac910e11ac61c6887307860f545d28bab07160e4443b848109961ac424e487790e611cc404487387160e341e085470a7e2e5c1e585a5173521c64388877095621ca4c9c6550b0d264628a899287bf0e2c1c6899107be0f0c1e68a2116c5285e1ea8ba487bf26441c5838d07be288c5b143df93220e2c1c683df07ae285c6ab4b63942e161a5a1c38d07222d0a58fc869096e1f0a50bc38f07221484507c52309bd27ae3ad8582932326441c6838b13d62e5c1e48b9893d70f441e18ba293230f5c4c84993871a0e444c949cf871a0e44408899310390df619b837c93970d3c1b541ef8dc207ba4ccc721163d26461c6838b07ba0f346a646d585761b522bfc5390afd12563108c2e8927124c61384951905124e249849118551dc62198bd28e4b094c76c46cf89e61c92363cc3508da041a304c5fb1cce391c304415d810a1e32002c13d0922001408340018922000408340858082335a001c15d0266021400186cf0d8d174e2e987708f0b17344de477580562274393c96b02e22392392c33d18d518ae239855f0c11160e24885830c550dd61ba82668d8b29140e581bf186d15562e78006809301242aa45bb868613cc78645878b0e16ec5d746b18782194e0c385548c0f285c0dd81af16c516ee1eb8d568b0f0f0c1e68ba0897704c424984ba8ad7081436245558b16169229ac5871c81061e02485690ad6168c329858b0c9e061c66483d7078633545b1863f035e285c5d780650d61061e02485690ca6193c66c8d3681b730ec62581b11689012665985650ad6168c325864f00923c7c0d18a77159e19c453f8901139627b44cc89eb01ae061403f85b917ee036c5e540498c9e192c32985a30aca15a44c882e3141e193c32586530b4615ac2b2856913220b8c661864f0c96168c2b2856913220b8c12e8187030a15a42b2856b0aaa194c325864f1a9634dc6a28d1907361c9439387750f0a181c29a85bb0816101402480ad179d26460d18a77159e29fc4e88991139e16e46634cf183622e52405cd9302ea202a675c6d919d31d946ca4cdb89e23aa2507ca0f1a9533661eb8b9495e72bcc2154a97952e0d9a659c64f0c9615946594cc999922e8266accd516c606bc5ca4cd5942e2e8419283c3175d331e6638d8c999333240e38d36809301246bf827f1a79297600c8a5c998f11cc6b34cbb96263caa65bc4ef0902134c2934cb3867a19c2653c69b072d31ae34f867298bf13bc6d04c3984b628fa617c26d05de3b72612c69d1e612c5630b8b1497eb16cc1574bdb84b60da25e4c2d706d12ad634e8ab497170d843434b85830a01225bbc58d076d083e2de820e8e2319a40eb871109b528be1a38a2e942b0bc450a42a597b60a92567c347159d18be1aa862e894b0ccc25243bd80c60ef2189c327001216cc18d8218819b0e0c066423f86a20c4a038c23f00e10a16198828496db016c72549ab86a626aa3e7c7cf02e61eba5aec8e702e6227a5a1c63f093926c61a7834d069626c259fc89102e62362050c11501412bf657e87f290c721c443184a910c103c617e80f0802f005c006809890e312bc25a8870818f03840634b218fee05d43e747218e4233cc0db8b868e4307343904b1f96f633a40dd8d10963b1424282898896371d9428f46a392d212a44b3442388461a8a58cc32f1c412c5e26c84cf09092c561a1867695e72bcc3d14b13863a0c5414e4b118a120d3c7104b0182f62c02587c5010ced2c2e1a78006960f0cdc721468386821a0a582cb4318be06fc6244b038232127a0b0c32f02c12c060bf821493eb16cc00440c788d6031a48cc5670ad60a72461c919096e2222460c8c3118212c44fa48c3896e12a44614aff89ca138c43441f9868607e433b426f924a10d446d40c784de031a57ec1750f952be636c843495ef25940ba88de805700ac449817311b500ae0bb802a946f15bc1d146a38ade1a8a0decaf7037a2be40d981cb146d06f657b81d3037a28da57ccb59037e328257bcaf715f206bc0e38a3695f333dc0d88b8a95ef32ec65381bb16b9287602d805d14392bd60d78c3895e71d0428f414d81260532159c34b05652bc616e893495df2de409d8c0c95db13ec1dd4aeb8032003407f4ae9886a36cc51f46e79e2e1b9c26d4a7789f229da573c34f13150b4e03f85b905a52b962dc86e895bb092c56e4ae3872e))) (q (q (ReplayFast.packedGroup 6 0x19cc40280ff01ae052c17b815082972064406854902fa15440bd87ed0296191c312865917f6307c0d98c0891830b543f588c11326245434d84f306ae3aa40a54993922a0cf4799491585c61fca460c69b046a3b94421c2d905c6210a0a5c5490026006c01185510242191c0a58a8901fd122e08a848a8f471e8c20048a98d3613cc00980230c2a3d5407b877290eb1a6c76f48718c2a3682434c33302e22a52423c4b70fb920be28a8aa09053035c60e48099012205a40ecabd0595205e0be817b1876312c0d68c5a901305f40bd8af51891200e2228dd68aa7188474442438486154c11e455b8ab61822107c873172d07860f0820e8ffb093471a47d78d2a1f5a321c5110c831a6c29345918b221a221efc6430c82105a1c8c1d90722098411e8db707be084a3fbc5b31c391056197886908291fa624288a90901103628f8cd508191f7e2808f1f072e1ecc57047db8b6630923ecc51309e61a242c8868a8faf13d477447cf88ae14aa3e4c5130bc11f0e33984cb09a21a246dc80f28f830d0c30b8a568f670d1c2d38acf0cea16fc20b45918b2219d42d48100846b18e411a47af80be0ee23d4c5a90b26105a3c7c6391c1114a627884550a511e3619e89148ee71dcc3a5403f807e108c1d581f98ae619da00ac01503f11d8600a8ada8da7005453e466b802a19aa306c0150c191b2e00a86d28af700543654559802a1d82038c01500e103ce00a80f28aa700542ac44dd802a15ea071c01501c5039600a80e489b3005477e441b802a3912080c0150201105e00a8552804f005401343f79bce150c1fd415d8a2a18dc34240e781ce0fdc658841b082e057405b80b119a2313a073ccb107f2105c20d84dd008a30d44f084d901ce37ec3c78cb1082e106c02f80b089b330d465884d913c218743c6478f969232040e881d3037e31746348c4f1d2a0174058415d833232c426c8045186a15dc0ae83f7169206ec6348d7d05261e321fbc01519620fdc4f0857702f616342a98469076d057650c829302b91e2e0208e808f0b10746c546b18d72177e16b8a6c8bb7195414e44bd80a20f3425e454d804a24ba29fcaa70e2d145e2e885cd138913862e88784853700541ae81d904da1e3c424815906260a6c0138a1d14e90bbe177892e83eb06140fa408d802a02343c5438b91820e2a1efc0150ae215621ddc0111cb90e360a882b702910e2e4fb89f9095a23121b7caf712f906e658281b9169606dc62841b983a206e45a042ef91a605d4492402591a605cc445401d85c6095c1b740159446205c012801d002903ae1778e8e802b00941c587151446205c1c683bb09c61ac43ec8c27002a028428b4015802a03ac423825d04210eee1c587631446205c2ed801517550e2e0758aa9103908ee1958ef8802b288c0128817002a007440e4015902e03ac00a8f3f071a0e2c1a789cf14360fbc2ce84010b9a1e843be825d0be9005600a8a2304750e460ec826104850e3e19582e506d500961ef802517ed0c0e2898684804b0094075c0150fed009629f87fd0d62153407585db06060e44265838f0ec6367c5308024871f15345d5430381d6146428b8c2707762072012c0eb0d6221d43e487650db20c0c0128a2d0fbd0c0e3b286d90ec6367c617838f06061f7a1ddc4490b9a1ea2012c02507761384552454d95fe0e3c3ec453f802a288c2ef881689c3153429f8c6a871f114c1c74415865e272a00ac4e1082a0054511881713261ebc57688088a8f0fbc04b44e19e06005220acb5909c2288c40b87db0bb6147c3b187451b3e00542a38c2f103a200c26d87e9082a026c3d944e1802a288c40b84e109ce13941dd8c2f0fad1ece2e68dd68ea71a7408542ed85da1d4a352c50909b515561aa855484572f641158d3083270d6412f8dc082bf03240af40218d26386200ac8710326288c40b87cf156a288c40b8193159200542298020860728ac1818335080220ba04cc335145500861ef87c0802b21c40c98a23102e2c7c00a80210132153429f85c9004a03e41c587b30f862fa43528c788f87153429f85c90f662fa45e187c300fe20a23d9c7b3096e16e441447b38b721eca510c69d034521c62a6853f0a022c0c2808c2510e22b22404c4b7101121864d281b1039634123b5cb53188d07263b581c9038207140d68cf6839321840d781c88e23054c19a83550e21064e34e8ac90e9a02b40c982ff1b8628840a8419385fe005429f81930c2e32ea66bc35b0d0d32d62dc855696b3288c2248816884f02542134b21994232bc0db8b5890c3339c0d98d128f83218425b87c08f531ea45854a1b87be025a4e7c4431005264607e816e90c70d4c003485b9742216c5d744ff8d2637521c7c38f071613fa42dc3c517710b4e19a82d28bb7142440e45478a9a151c3ed85da90231a7476644ff89fe32d23edca2301d6205a2efc7af02ee1fda075c01d1322335a00ec7db1322204407589910a9a151c012801d05fe0dfc131814f0bbe3362408c7db13221a5c075cb2101d6204425488088fb71f6c41fc35b09911f6e358880914361ac43ec868f132212a43ed885b107e1b643b289cf10c520fe1c58a6f1b2620fc23b84750c2e35b250dc68f0a02286a3ecc4e709c61f62679c68f02153366703812099af1ebc258881099ab1cfc3b34cc980f6129a57ccaf90ec91ea60bb81750f51) (ReplayFast.packedGroup 6 0x13c63e865907c6326a119c6591935020e04181cf8cb63272041cb5118e2020c641805b1501039e64d86551939020e5a88c710b1e0eb404181a7185604bc0a784a31135020e5a8806d98e2016e54d81c7039a311463180411d0e0654119828d1b55013e5a8804f0106323c0368c451afa31c454d804300b630ac75380a680b7013c0418c8f00da31146be8c711536040c0dd8c570f16017402d81cd18c5029e0dd8c5680db020c647806d039e320a036c083191e070c0d88c6318ae33442c78bd3091201b2042c1d10ed2318a041c04f014e31c404180e71889020e2bb8084809f013c6478a9b16a2020c6418239188a39fc0df8c568473013c64780e783962d42053c1d316a1020e5a8804f191e020c0e98c708107013c647857d17da2d441f0808318c62a6c0e58c45008a0a4c64d8477085e06fc6158c5700c23a52041cb51009e0744647404f8106318c0278c8316a2324c42a404f809e2f4c07380a71911039e027877081072d44027808317a615a407383e90f12073c64b84371905039e5e98c8908662132041c04f17a6020c6158063190601b4053c56907d21e2421b8c968107013c081805b188a020c0d88c5681072f4c2c780650912320c036c4331911016e006856b00b6019c2c784890161016e2b58033075a16341f28dff091230d40738e00809f2fb4036805b00be01746158b511906315c092802d108e0f340278e370a6901b654d884f188a1e1c6418e0f18ae01145f68b51005a04ec1e6885d18c600cc2b58e8702122f1c0f2804f0d7a1b0c0558c890862102464b8083047201b4053404f809e01aa42ec84f188a2d4454d8e0f10ab06dc62b484f909e315c6688c6303862d42427c1b116a121363c38c82908f016c02f8492906b0d2458748318ace1594337481f9cc60efa1c8c15709b20c4a11ec35d03b208f40cf8347072213640ab8a7287230d1c1ae81d90626380c1c848178a2a18dc34783610d11191628a86448f7309243dc4809879a21ca322c1150c89122e17b848a8d6713e4438435782e228b2176c35705d918f62778ebc892b0d0c24a4559863e1562152c05f054908d634a82348b83170431e427d866209f2183c3070d65033601b80cc8fcb0d4456f42a985fa0aa23ecc51507be1a222c8c515067a0d6c010c6930b220082348c68f1521187e1ad869704891776078839f0c3d089e34887d8844b0d1c2e38ed482ff09241138bdd044a3432011c2531061006e00d8249002705fc0c08347160216cc00480130651006e124822304ba207a009c31506e605f40bd85dd108600e40098a8718b2311c0d68c6480272a44421837302fa06040bd8a290fca004c30b82fd0539004e009802300351f9612e88548bbb0c542a785410bba1f942808ee3029a172432b86768fcb17741b9817d02f600e432d88131c5d17761b9817d02f6072432a80390bba204c40b8809038206d461b47b982fa05ec59081ad03862d9a2eec5011dc61ee21b9c69d06e506ce0d9822286e70cf40bf818106e62a0c19443739d8e153c2a4835b0bba0d5c0be8373106a213c0cd85d11a190dce2a7854906b617740be817b0fca173c1298ce51a1a34c40d783731a8d006e07f801a9087153c2a08ad290830b5c1358ab0906f0bc414e47db8c2e32923ccc7db0f31202e197880a90571b643b283208fdb210c41c82dd106d00e62dd80388fbb0bdc53847d382fa05ec362865b01b51f162e88c6e845f174411747bd867e086a3dcc54f0a820d2433b814d0b911eae12683668ebf0cbc5198a2c8843142433f42298d220e5a0b4c50102d1088e2108229062a05f40c0817b05f60a743af81c88173367c05c82230cfd08a621083590fca1f843f583570fda05f40bd824b0336061464f42278b9608ac114822717ad1e9e22b8e4e884305fc0c0833d065213443ed8008854f0a9c5ab42f596c21f7467681b117010a9e0dd8c9e836705fc0c08339160227d4194401b803605440be817b01b60b243d5401b836600e40be817b0cb21f4c3d386c505ea0a9c180801b0f550bd63dc817308420bd442647b98f8a1ee40ba82f50f791e9e01c81b30cb21f4c42387a68fa705f40bd88410d8906ce01c81b30fa620ac3d5884185fe204e57e8812905705443d547dd838606b45b947d38fa605ec3ee847718851f760be847718aa06c45a747d382fa05ec4608be4884310840bb81730fa510863ee817110b906ce21080390a82004c0bd89151182050459b8b2b036606bc5998b2f0cb612dc2398841166206141d5810b105524560be8be502822cb2460cbe303622ca2454c13702822cac59981b316590b2609b814102862cba00dc8290036008c16482f502310b2600d802305920464414c137028204b4593481d88ae14b2362c6c5148a31440d88c3e901b301c2398c02900b05f40bd8caf0fa3339c0d88b78859305f400d802303020d5c40e817d03020b22210c0d101a61f4201cc69b09e600e41a48f1f0a5605b4210869b1e3e153c2a08cb2807300e434d84f31d5222a43d58805095a20320a5c25d1b3100e600d869b09e63aa42a485271bb6135c77787eb02fe008c2a8818102f6203440c814b06520d1c3f0803905ee1fb40908647030a18946188cce80731a6c3f588c10a56004c4148a770c2a29e401c8cb690531f2c0098023100a03fc414414b8f96004c01183151522)) (q (ReplayFast.packedGroup 6 0x964129819519fa300467d84770bd6179c67a8cf90326121c0148b67038632820c9c9ed1372064c4cf4195806a07345b980051659034632d858b01a2065468b81bb170506560db81b5172503461448059005e195432d85a10b1e16240688195036e06b4733872f1ba62c845c78b91165e17ac2f383bf17122e340148720832b01646068d1508ee2bbc08340d1851219542c48579036a0aac02c84911cce1ccc39b875b0dc6160c299819d0bf6173c697400588ee0a04002402f851219542bc8211005e01640e08195037606d415580d1170108063948e66832b0704144802f00b2084432a865b0b42163c2c4819516f234540d88bd516421cbc6e983e31a2230d423681070282316a0cac059036e06b45c78b911642399c2f585e70bf606543978b89171a09e43c180290c561c820e0c02f0422196c2c581c11a2e06dc5c941c18b1606ec0da8b82805f084432d858b0b1e00bc01accef19fe07345ba402f84220a2432a865b0b42162c2c785890a7215e414d8223051a2dcc5b28491038217ac2f38b5516d62dbc0208029005e0a443908b250abe00d410082e100010a36028828d039a33b40a2810708da11cc61a89988537339c67e8cfb0bd6179c67a8cf916ce070c5ea8ca10e5e00a46e983e30e410a360a2828c844733ec6858d0904462dc40288145020e11b42398c351a050a4e5c981b1198105e60bc81b1171e2e442fd85610ba6189a108c53904221c2c32d85a10b1e025c06d429188da11cc1d48b68851b01440e38107195611b42398ca300860ea213fc0970061084614486550cb616842c5858f0b12084404b803118a6325463780591cce17ec15589eb0e65088e67d8b71038e32a2108c24901920a242d0858b0b1e162404b828d04fe173414889770cb6163c1088223142a036c0cac04103290a4601889f1058e12444f7427f849219542d0869b0d1e28bc13f89f1137a280c486834d101509fe2d085cf136609fc4dd880b11e50a36119819309c10a262d0858f0b1a0a2404b8c4e85130a242c6865b037631a42d08096851316342d08097169109fe2d08962847b0d841308dc08473138464c42379dc63cfc2bf8f1e84671a5c66b42278d2a0c0a108c5a10b3a195434d868f044e280c22482110e321c6c3be87410bee36542d984e7106a2432113ca610f4a1ae410842238b42255a068c4910ea2399a02ec05d01a2220c06b88c681a3033c069890880bb23ec45980d113a1002e005805c83c7002c11e41d180160e42010c00b0041073e00585908393002c3ec41b380161ea20d4c00b07bd064600587b28303002c3ef417d8016089a0bdc00b05350236005808c802b002c00a413980161d82097c00b0da50406005866a81e7002c30640e5801603ca071c00b09b901ae00580e28073002c072402780161362011c00b0201006e00584168027009c005c139025e002c12e803902fa05ec00d81c90302201432a82e3053a1faa005c0390016004c111400b832204e401c817d02f6006c0e4812f1072195401c817d02f6002c03582f51b721fb413f835d00460a9a0c8c139007205f40bd801b039204bc0c085da82730d0c18a8039036605ec0be801b039204bc0c0864f05961fb4035402384ba008a00dc01b025e00e40be817b0cb6289a097c12f0037096400d412f807205f40bd8a28824b0d543cf40b788a602da084c341029900e61b9803881cf1124710408586921a42037c9d906d900e6037803901ce204c347808481cf1fcc07387cb065e00e440c8813153d039e01c80e71dc62064124854f0a9215042a887091e7e3d1c43540e790320d3c77182490fc20abc2dc8f3f0ffd033630a8a4a816b0bf43e040a780fe208c21a40858692210a041c6071a0233c4661408190c2269465681bf19bd01be0be817b0fa61daa035c17d02f62c843dc87d080bb1a7419e86d280b713f433b404f9dda1664342404d869e100412e871c80671a6c711403196a22a6c0188c8f03a2318c0e98c71037e315c0e58c45006604242f28c9d192e021411b8eed001a0dd415a82bb1d423a5a019c571040e00cc0c8800f001a0a4414481a91bda150c0f186d51bf9012e2a585c880632d4404180a7009a016c5a8804f18fa00c45f680370b1e01746688bd3009601ac35e86bf1ba637a411c8c71038e311470983c107ce320c23a84bb086e30ac5098c9680d7013c0358c7c80bb016c5a8804f18fa00c45f6803700ba2f4c025806f0e561b04035c3d700d501be02e8b5100de042411c8c71038e311401780ae80df2d440188bed009e28e463e406d80ca3a0202ec04d00b62d440278c7d00622fb401b85b119060f1c028806b0d7a374c1df80e6809b2d4454d8c89009a31c40e38c4500da01bc02e8e81007a02da037c0b500db00c45f6804f18fa2d4464483d3009a31c40e38c4500b600dc668856b17a62f1c025806f080e01ac35e8dd30d8638cc0408531019901365a88cd3185601340278c7d07a6016c0188bed006e01ac35e8dd3077e08ca02dcb5100622fb409c812518e2334c615403196a201b4644804f18fa00c41e9805b185601340e78c451afa3a7c6388c9b025e157c03586bd1ba638cc2028407021200bc5e341cf838e020e0e78c7080b7334c638858f00b6069a036c0830b1e2d4414683e700d90a365a88083091a0c942c7806d8926334c03681a68473) (ReplayFast.packedGroup 6 0xca214fc637053e128a05fc3550619012e05f8d07106a14f402540fd8032003407e44098b9a233a071ca77151216f407143e9868e2a421f3cacf01c90f960728b8a83231a3c56781910b4e040431a8b8a87c71a3c0c843df8fee17ca1e9c34914861a4407e43bf8d1e31921d8c4e505210ea62e285bf0035079619581e4873f142417343918ba2200a1c4c76d06561ac21c2c6610ca6199a024c0490ccd0e0e1c18384870f074c52840cb94c2262202bc05701950e1602b85368707015c35743758bc2145c64c437386b61a5c70a437180fe3d3a140c34f05010d161ad84fe86830d643c6430d8baa110c76242f595d216e403f843506121bac0fb42e7869e09546cb84da85770cb46e842b584aa0d3471042a78baa2c2a148c4490b9a2c2a110c79d04421aaa12fc69f1d59088e57c8320832b097c17d8b0681d31a847664057856a03a411184e702a60e241c3881b032a203c28280570e2a0aec3ab405781d20a443fa832f054e015c5e787ee80af088c0ca880f095e1fec15a881b0c720b9c02b4195856a206c28a8637056a206c15380e90446139c0ca85cb0ba2385c3f342e781d20a443fa832f056a206c1538383070a0c341b5868f05aa2c2457d83e50cc90a4617382230c3e2ad41484057854e03a411184e702a6141c02b42e7856a206a170c34702160e8c51b85730ce10aee153868f15390ad611180e909ce0a9c1c483871ea233a2153c2a701d2088c0b9817507120e1c3fa881b0f5a14247a8879d09b6298c3f342a781d2088c0b981750fea20fc3d6427584ea160214dc63b0cc10a3631d863100350a262b18f1682db171433b40e982da03a440a416f868a02440b74281955600b20cecdb1108103a607487cc832b112414040e985360a240748195033a215c25b87be832b3b8c6e1807b1e7603241a48501184a331c34e85b31d5e3b340ca84b7107a21144138f39106506563da87b70f763ce43d840e985120a9c79d8dc3032a03a401a869d05fe3bfc1464195854e14043b78dc31e76048c1448383070a3b8c79f8035007e044c0a782ff1b02065441d8821096a061442883b51989015e02b82ab88922c6a153c19d0537206c144829b05220a7e347815d1e3e164c1a4868f02ba04bc2d4818085371a3c146cf1f07060e146e184231aad0a2614483490d222ad430a8e1d10be16cc78e87c7097212c40bb886510f2292c436850705190a262368ab5051206740ca428d87060e1c272844f08190a2655a828d096212e430a8ab509f60a24231848105360e743fd429b833a214c22185cd09ca0a061408d9485273d2c0094291901e12a440340e990b212a442b408d81d2031c767808d02260522092c1d702490a360bb87f48513067442c42818ec61d141c283870a0e10e2088c10d022202320cec449033900fe1a48501007e05a40218053075615bc41a405985e20162111c81502db088c0b681c709561fea111c223101d05b60b68ab5100d09fe1328d8682db05b43fa42298e861b8421a422382da1fd4108c51109e63cba100c06b00260e84241416d84023cf40b6844108aa0674436420182da144c34a8529100106762878385070e06720c9c3b7077214e400683a682db064c3e6816d1eaa201a0b6c1930f9a0d2427a8371019205b403d81c70ff611341c18389070e13a420787390e7a367c3a78a6108f6206c3028228832713b40a98f0510360d3c3348389070e064a0f2c2551b31064e287819283c70cbc1728e6d093507361a38f4082fb0d840be41c788ae3cf20e1c1710ebd07062228a30836f115c3bb41b58b6620d20d6c26103c5067653085cd0e9106563df88571e3a1f520c9c70f0f4505e61a1861710cd041e6a08bb903763412068c0d11ac60f1c6bb40d187b20f3c6ab405984da0a7a02bc38707121c32028c4f30ced00d606f808c805f107451b402d865a2f6a014c509130900861968b10800b0d6c19e84fd0041000e17d8ab501f500060178289070a195432d85a10b16163c2c485790002000c0028cfd1a9201642488e670e5e1ccc3ad802902f232fa014c059172204ec083846d08ea30d46994005800219542c5858f000a343c0dd8bbc800b196c32a802f0002000c14485a10b1e16242bc8005012e3152002c491027a01640d782ab0a6a041c29787330e6e11b43ad86e30a6606742e78ce3186a35a2001c58f1832301c0dd8b36800300a401782890cb616842c5858f0af2000c00080051802306c597805903622fcc4f08057186a09e460a846d0ab500160028c0903762ce2002c005165a01440e381450d8e2fc2002c059092217ec15582008003000c01782890caa196c2c5858f000a30044068c0918062cb42af81450001001602c802d08e6001401a8c1b165e399c73183e2806b01640dd82e7020e2ce2016cb310376304a002c059005a06ec59c8005166100b660d8c13000b157c304400385120014144803500b211dc32d858b01a2000c083813b026e2d12001c58b0b42196c0148293172615ac65889e1073e00b45e683fd04f20794001803081a3016423b80d1027600b4083862d1a6903465c98b87103e399a01ac2890cb600d42c7858b19fe124406887331bd21c8c5b340d18b1e15e41d88b66806b0a24002c0050b42162c13f4029805e0a2432a865b0b42162c2c7858901a200d40148ced19ce00145ff402984ba))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c22784e507ea063c157879d0df61cec14181eb0825019e2b08067022f05dc2d3406784de11ec0488f3b1b86021c25c84b712c6259c01c80a5033e045c03345618eda1ae425382a782ee0a9a253c7650e7609bc23d8ee31b86249403d8f228913028c052801288d70e547794273813606b2137c47b005609cc13785a709ca1d943b686d90d72113c23588d3065a096c6c88b1111b214dc473446b86ae364c21a80c90d6624aa137c5db04dd09ce23d82730056169a139c091102e1db435c847b005611ac139854f0912236412e8d9089131db435c87650db20cbc1ab8d9306d6032416f86b312b509ce048826103b20d741a381ad013602942b081d10b962a8c7018dc104e60684013446b8eca1b643b18d9f0122098423d802b09ca25b42358313031e2552189c2f102f506a61a3836104c2076442481a909a2002418985b3011e366c33b80710316184408041a986c209840ec81a91d16366c047818b091111ee793809084fb026c25d41978df6373c12c827d050902460cb861f012108be227850707ea08ba0bfc35108f5024604884a702fe24ea253c09112fd11ee0cd8adc82ff05fc048889682ff065c048847b02e6237c22485cf1dc624a41aa824f0a0214243cc40918122250c048888d032e11ec048844f02e623546e18ee300f6247c2dc85a3094e1ce439d8d9f0ef6063c2f9893504922ae2048c5fb113e17ec22786a50b9e1e843be8169111605fc0cb82650122268c05f45fb8c1205fc0cb8ee30d3a331c2fd460982fe065c771844f0d4a173c3d0877d02d212dc55a892a82ff11ec0cb85190c12227c2e7844f0d4a1e843be81690a9a099428486b5067a1784401809b0d3a3b340bf460982e612dc55a88e082ff26b40bf46078e7e129a2fdc33d1e3e3b3479d8dc312a6258449885b3019201ec79c45eb886a01fc51d45df81f62faa19cc33904ca3b4223dc5df08f6065c30f897e8bbf11ec49d819704562ad421840078892001a2edc507105515863b187450975106e44684b91271086614788e6831b0c7451e4027804e0ea410c821703ba106c0c6801a876b0ed424e447b888611ec0cb8561156a176c27285550ad5176e55a85610ba712dc4c245af8b9a174445845618ac21d8c2d3c5070641168e2e689428ac3367c446862f113d11ee30f819687a711141e941e382e2078a164c5611359047e164811e85b70ccc16d43e78d1e0f9a1b9c33f08f5000e17f800284eb18cc13a42d1866e0dca036c2d100d9166634787c28b2b0d54392458d89de1dca0bdc33f02f516061a6893a897f0d341a78942860b0b7c2c041978892065a175c2e506560372153c25d0b2906d627384e511e9065e15381b5060a065c49d83b112850a9e49b81b5860a16340da82a709ca139c25f843111be18545268834854f13944bf41b58b1a0c140cb82a712fe095428382eb0ba20ad43b3832b065e1df44a988e70be6185c0da458d8b1a13944b2458d832e0c147ab851f0ec6367c2c2c62f12d90c1618288970d1e091418a8691096e25e2182c305111a1a3c12283150d2215aa182c305032e14dc28384e50a3e16343b686b90b0916460ed81dd07f5163628f876d0d721d9c3be8891089a09542e882b5111e17cc19785b310f6140458a4305860a24da2c5c68f02b90c160cb830512ca141c272851f0ece1df41e98924860b14dc182446b91b6126c4a3430592ca065c28384e50a3e1d8c3a283f50ba210e41d683470a2a0c1428080910c6e1a9c23543058a0e139428f8763112625542e883510ece1df43b286d90de2236c24d894704a617cc2d98a5512ce28ac1828f208b0b09442ca424d869a09322c1c8a1086a21fa126c24d147d16061978a6c87a717440b4c5b902d1065e1e98177005622340bb8897032e370c771889f00f6222c31781d7049a1e746e785b903ed137619687fc87a7065c0158f571dc624dc4b2896d196a24920cbc68f0a2a057401585011b863cec7ac85af09ba0f4a0b4c24f0be500f60cb8041007a05a22bcc5cd10c515de3ee89ac8ae31454665804e8ac32a0416182c10945127e2728560845711242aa417f82fe08aa235c4a3093a397c231846a88e7076c03c43b58356127a033c3b500cd0e1e33884730cc1041e0838387172a06fc680411f823e2ca409e8b4482af055c6f7456b896e24f216dc26b019e0b6a2b1c3e107aa2e622b0c44f0aa9154e27c85528527031c17e8292835314542df85c50d9606a470b455f9cbe38a22adc3a903451546231849d00c639822a7c34f069625822a4c4fd002910ee28383f5088610ea2a0c29111cd14de28a868f0ff114d64b3894714de236a299c46309f20d1c30a86b31c3a32946c7453189ce138c481452f89ce138c4704517894212740898b5a89ff142457944dd82ae290226cc04301fd05b61a3861302d912ee2838802883b10744b344938bca321a244c6cb00e101de03b83fa890702846f1848a89031334746447b864616121c3c387020d11de1a78355135511ae266846b132111d62d085a3003511ce31883a881a3034442d446d803e11ac73e40eb822a03aa226c32b0bbd103e089840e886f09cc5514433896e259a218c4e309ca25e2217c64d072d108e17c8a650c2e28843a68207162507b623184f703d9107625a8962882f004c06c86510525103e0878012881b0ed41f5430d8836) (q (ReplayFast.packedGroup 6 0x13b41f4898304aa2b2c1a380d705ae09ac0cd81f10df21de455886050ce216cc2df85f107ce167432e41f18de21564188822c83031a3c1a386391c0e395c33a8e650f1d045e00181170302056c0f882ef05e907c619784ed02a611141fa85b900fe104c3a186e102c603244c5825b0b7211141fa84130e861bbc0fb83110e72205c4c3850b0ab21d644c1845b09f207c20c0c117030223c44d383610a7d060608b844507ea096c2dc8181123a14046e1876f1e3a01ec4ef8a0d09d2104c3a186ef03e906061b0868f04ea23940aa85011e761dbc1a48237072e060406f8434822f11141fa8117138e269c19685b9050e2474276807f0512104a143c5b91b863c7403d8a0d1e2e13a42ba4117822e24bc19784ed00fe16e45a1874312821bbc78b4117925e0cb42dc868f022e23942808dc31e761dbc1d4839700f603244a8895f0c0a3d3c16b826b1e1d045e47c85011b863cec3b78f1d07520e5c03d80c91352270c4d78aad0c0a13a41358287022e2d0a29fc1550a023cec3b7834901be1a3c13a8237072e060421ac5ff1c71102613582ef03ae099c027818503362aec71540e181c203b400943a9846e3c7c73a8e06832306442658f430d12175c1f3433982ae24ba17ac26f125d09d63fc86391c0e0bdc26984cb0bb2175c13a801b0c262b54337421188d2185c17e829b0ab5034626685bf075219b41f38602807b0cbc16b8a971305000e44e8003042210d2001c435113a14fc01e82651dce19e435083391d5a1784350837f05aa3aec55a80030b9a0344446889105ea223a068c887115a22dc20488cc807b10d444e803d103a025c350881d07322ad42bf8797146e0edc068453f886a2274772889e886b227429f843483830fd42e681c08ab3142c7a6453f9126225c78284f31dce1a6c75483e910f6054c276889f113622641fa8a610a1e19a456344998b723a4221ac897113a224c21a888b04b6224c7a3888a886b3c1444f440984a6035c607437b89da0cd403f8f170dda1c4c5a142b98d260ae21b3c77d07a50bd6135870684a30d3412882dd06cd090612083b683df11740f78a6e84bf0d3416b826b0a7e0dea0abc4ed0b7210d207ec2611b6d01765608716807b227402e803d04be1a7c77285ae807b0e64367856d0b9216a42bf8ee50b762ad40ab803d01f603f445588cb110a22d446485cf01ae2faa07ec5bb156a03ec19e8811034a0bd4450887d1146229c2f580d717c900f60ab8ab50b760e64367856d0afe0cf46f0803d01fa20446ef881d0f2e1b120abc69f1d8d017602e815685eb0bd4169887a85eb16e443f84990b05055e34d81571e0a16ba0bec0ad190d055e449889702ae096c445415782ae0bd4445415790f61a6c6538f1f0c2615fc2e485a9194e184c3058559069205f47aa869b0b7613cc79d8f591d522a9472480fd02ae376c1ae86470062326461684091909126636e84ed00fe176a02ec8970d360172204c4990811180674c821a8bf735641eb8bb084831ebc120405d9dce017221bc1d906ba10da02ecf050b5e07642798347152216ec33a86730ada098451287cf01f62fbc63f805d072a22622d7c5e10b5e3262107c877041d09062c98de3048117ae0cd88a4886b10d403f86dd0bb71cfc5a142b3848e066415944c38c6e089a236c4b10122019c4bd42bf8e2a1bc415f437b865a0d343d542b986b60dec0394169866e3b320b3c25b123d046622784c30445024604881770a0e0464190409180ce024424b806702d212c4168807308d902462b085eb0962176c048816700ce25a20b3c33b02d217ec19d835b0d2e3b3450881670ed501ce19d835b02aa1a4c78f8f3b1b863b1c21282371cea01cc66b8329057218022fdc6971d5d130e2dc84c28123019c25885070121166619f868f0c2e068c56785bf0b3117ae16881688bb7019c2ed84968123139419087650db202422edced302d115460ef8136871f12fc1c7416982d21542187c931049a250a153cd9f0d4905a6153816885070cac12b818514be0c3c14140598c2e01622d3c33d10210c2e272830a82d305a42a8c0670aa105a60b4856180ce125e258896884e709640fa416984e612c403381691e4e24fa0b4c44f0d4a173c3d0877d02d224b425b8aed13010c2e33483f50b9a19ec2008439092e0c2c386427380ce09cc2a8c4b113110dd655a89c084e7019c58e84e506ea00ac46d84490a3e1d8c3b28d9f0e8a1b6421a8969052a24944aa86a50b9a24dc139880286eb12c4033846d1e4e1a741ba449b985204c45a6446d82e6238a1d8cc6f028a2d32048c8e30936253a033c067112e024440b806712fe019c1d8846d02ee0aec49444fb869e25fa236cee308d9129e1a5895888f733ac252446d8122019c236881712fd11b603388df07621464033847b06de139c14843b188f6019c4b243898d3a28d2137c5b904b609ba184c25b15d10a9e27281770521019e0338817012109be1968ae9061217aa0f5c50707120c82033c06708f6224c44f844f03d600ac7718f09111507ae033847b11260ec444f419f8b9a09f209bc35d1c7d045e389870080cf019c2b0811682331db435c82a681eb0a444b0406780ce09bc0aa847b0122255425385a701ea145416386370bae12dc4b384fb105e1544236811881eb25b425b8143026e259c07a8aed128e24942dc833104d6) (ReplayFast.packedGroup 6 0x2542e380fd0a1e08fc10d89410b9a0d5426d8da301a908fe74f8150845b00b41a3804d012a171c07e818d02161a743ed88c5115e22e40e7c34f0c5e06f63d286b90475013601680031e0601320c6c1bd031a00b44688f0313f506f6016868f02163b4c026418d805a0634085868f131506361b2804c829b3b8c016412b829a1c9a094c45f070504166d1817e816b03ec48b8be6807f0b940b888fc805b073c0168a63005a073c05a802d039e0bfc01681cf0e9a073c212802d067a041455a869d10222afc4978a8b0bc200fc4d4843d135d00fe54586690492075c01f8acb045a0cd44a8823f12bd00fe79f8f3b1b8600fc1cb8237006a02b430981a5037a169477f83ea820b073c212898a805b00b40e780d385f60cf40c6407380e604fc0958b3c80e72e3c0948c32805b073c79381cf005a1bfc069854d039e00b437f8951159601cc27e833d1b9a2ad407d81050c3e262c2f08a8b048a22bc55b88be820b0474082889d122e06145f04197832e1bca016c1cf1e4e00b2122c917030a2fe2016c02d039e0cf44978951128225f44c58331049e075c2dc818503e61b9437887e51022257a116c8f911fa247455b88fe80e7169c0e7402d839e034c01682b90a9a01cc4a0897d0b720dea0bec2f71ce504de19a8f2881a700b4069813713360cf40be82f9031b185c510818d14c905f6016813713360cf406989950d3a204426482ff1d8e265c1ad85e1131e0b643e2413781a600b409b8f1b12d623946de894105a607dc4be40b58d3a299418e80b4826f034c016896b12a20cf434e82ff1d8e2afc21285e1128206142e88c40822f185424340d3925e073c79381cf1282034c34e8cc7146a239427e82d312f9034e08b898b1282173c127889d039e254455a898301a6178409b86ff0bbd04de4be8137088a23946e1817d18c107de27e8388822f045c52381cf06b61a4c08b86a714420df4265857f04c639d470c41cf805a25aa08bc117005a13f44b5833d039e0a6c44e4117822e04de19c897c822f00b4039c96b00e62392071c6f50f4100b6016892e807b1884525402d807a00b417a8117026e038a0ccc2f114b504de097897c807b00b417a803d01c70d943938136807b0bd412d802d06ca1c9c13383be805b00b412d82f511d6262c573803d08021e9435c81f706d100f617a802d15ce262c1b2804d08021e9435c825b11d60da4171895105aa13f452d402d86ca01340978365009a13f435382f511d6096c4a0802d0a6e257c28a834d159600f41b2804d09fa25443478245062a19d42d98408805b0d9402684fd0d4e038c4a0895f12a20b5c1a6802d0e2a1bc42e8817e81c70d9402684fd0d4e25444a0834d047625441af89871282075c1a682f51596227412d87150e2e1bc42e8822d03321a3c31c8e0705ee1fe418382cf077a2a9c5848491164500f609b8365009a04bc1b2804d09fa1a9c1b2804d04b60bd447280e30d760b2c4a8803d12bd0b2e3478a7f0d22185453b8317062a37ac2de80e500361a1c2c4865c81c7227417a88e506ca013427e825b06be25044a8834d03ae1a3c31c8e0705ee038c2e5898314de1b5c378822d03320b2c18b86751cca1992071c2f714fe038a0f0ca4b0a2d04be1b0868f14fe0c240978317062204040f0801a86231a3c3058dea8613150c2ec83e485eb0d240a6811712f90a6e4c384ad0d22260a138c5c30a9105ee0eb824d14f6297a08bc117125d057627681e2822f045c12d85b902f5045e1b283fd009a05741fe82710536045a0aec3fd06ca0134347834915c62a440ae8987095a260a14dc68f1c0e2b8c472427182e209ba0bdcf451315045e1b287270d92045a09bc2bb1315022618e832304e2090a026c04d12f901c6044840f029d01364b58071000604dc14d8261009a0b540fb82e302f6254214dc1371dc6013447282e3065e13b40a98669128207dc4a887dd00b212544c380c913060a84286845d0f3a1b64386816307fe100c104404d9dc62394197804c84eb0d3c5614137869e09d412e829b11d62aac1b482d503ee24bc2dc823b001204dc4a8429b84ba370c79d8f1b00f6032414489cd053624bc5728950826f0d0c30b826d026e1c7c33e87548537265c14d8a7b00590a6e4cb89c90b7209ca144c1111b8509d612e829b11d609d414482dd00990a6e1a78dc31e3601ec4a0892f12a20cb42dc823b14f63c5a088c2f7022109d6475834f128224bc47282550b9e16e40eb807f04ea1b9c372850d0de2261c116819909150a267a3899684eb16e41b8423d8bc2287a088c111029d07d61a381f483171acc4c34117925e0c244724071822e25aa00ac34703b208546db83611092062c03885d90bae1b2c268801483ab1a3c13a40d583aa03542fe41f785ba257a0c0c35f0d19045e08b8181131507d614d838683e30bf42f14181830206461b0868f032106ce1b0826103b20d1c0d680a503a210dc70180270342176411e41819dc6000c0c089410d761a3c1f48acf068e000c12a895f11ca260c22281f512a2035c16b826b03e2261c2c582450c6e151418f8571033607dc1438103028e0ac46048b2d0e0a12f437d8c05156206cc5464287894612040d9867483ef19843328c0119ea339c74f8e65015a086a0fac95f0d1e1a9c2cc861705fa068c2658b13040e013c3f141f18d1e174422283f511ca))) (q (ReplayFast.packedGroup 6 0x242053c16b0122029c1088893045a21ea108c28f02c9029e05382018fb611b2053c09102d6029c1008505096221ec44f81d111250806048828f096205962548898814f0d0c0b58a43148e185c347846d0ce216cc44b88931116029c43d409992ce026446d409182ca01b40b581f712f602441008211084624b2108c2f9089e16e428d8557084a2622100c1f712f6127c168898883eb234c473835504fd07b6132837e82cb01b40b282f90d3a185c0fa80d2820b0d54082842083bb12d4470416580da07dc03340918122226a084ccb9076902360ba88e280db01b40b5808d12d225ec06382fd089e139412a834d1e36238c0ba82d3048a24b40688b1c818f11b444d408d80da05ac4b48109045a238a036c16b00da07b4224806705fa031c12a834d0a32185c2a981650862141c04681dd048a080447388df04fe3d140e082ef0b66026c25a8211105a2c5404b841700e2133c239420184aa0d342aa824511cd0236046806683db080408481750a320ba40f688e105fa11242bb87dd11b20b740cd81b519e9080610c81ed04aa0d341a186170fb6291c02d85070b6608fc4c289310892080210cc3430c2e291c02d85b3047e08ac1168218845726140edc4b7113d01b60b5806d045506d625a8453012d01b60da802b05fa01b44aa83510a3209741b7861702ca25b413f8925105a01c4352879d0e7619a4227855312ce236c27381530686141c2e883f50bc21c34238846f05263bcc6b481db0b6618020b2c68f02c9097630b83430fb6291c02d817917ea25b2115c1b511b6139c115806712ca0bf422782d30aaa2494068896c845706d446d84e7148e08ac4b6424f865e0e7a10fc8e1130a00a40e841dd845a23820dacf1b0212019a0bcc255049e24920b5c93301cb077405080e50846034a072c93702ea23540b5808d01ca24f2050c1dd014205e4211891f1286331c0fb850911aa088c49d417985a20282072c4a9127d02860ee80a1043e05e2068c6170d1e1a9c2cc81a3159e132c18e85bf01a2039432f85890d0905e63ed81b5126e235449d832f089e05e44a1825d162105e617e868f02f22bc463940a183ba02841a186910aa6125449b891f128624fc49a89b1052a1b7c61c40a186220bd2036c61706860bf413680a10c7e122c52c829d00da198a000c0010cc50bd617a893711aa247c137893b148e0c5e148894286233c6c0ee42f589ce138c47b41dd85ea24ca0afc33502be077217ac2f5111a0c1e0fb846c85eb223417a846d0fb6185c523846d126e23542b584bf02ce202c06485f908350bd623686830ad50ba6084877485bf096c4744107810635e4083425384a6167c2fa427f849e09fa167c4e704550b361fa8f51091e10e2003c5d5000d0a6e312844f09fd08be0eb822e85331124122427f8a12173c2dc8eca84eb138c148425189ce33aa122c175163108b61978175045908fe1a68255055d01be19784e700dd08b627382178a0e0782100c32d09c638820f0c4490569077630e8a48837313f451a403b807602ba079c515058e18dc07981e0831b054414c8666831713dc100410d821a0b320b7cba9176e0f145cf415d80220034090414d829a158c2fd414d87a20f6c1ee8b9a827b2f7c0988b2882572ec41e58ba2809b010c1d3403f801e2a4a016c02d007e1d4c02640b5817a38f2026c02d007e171c27e8ca5009a048c58a861502ba00b401f8ca5021601340a68657068e02542e380fd09fa2a2c30a85e1162a04ac0b780b5027a2faa0aecee301f505360168cf3007f00b40a68265007e3adc34e814d82ba0134091898d02ba06e40a681dd009a048c3ba896b11ca25f44c5895f031a0cbc276825d031507760c8802c8373057401f804d005a06e40918617072e1dd41f4895f11ca25ac4a08983065e0d5c6d98250837306e4026812302ba2634347814d0eea25ac472897d1316257c0c684ed065e062e20a82750192062a0e4c31f03ba07220aec03f005a079413f815c83cb0984189415d805a00fc0dc8617068e09b4178829d0c362964026814d02ba0ba44b541d1865e0b9a0aec1230eea057462d41b984ba06e20aec1230eea0d1c10382051c3a31b45df83ab18ce102c0ae89128373094c4da418d92d623944c18ae7038505764f98581031900fe016803f04ca0d04016803f1dc609940268123156a03ec4a88ab5122e0d142f0898b1282173c1298c0e807f25ac01f804d005a05340c881b913d2074416f815d13ae277c47e817109da0c140e184150e2a276c0648d9f0d6627720aec04d029a00b401f8191037227a40ae41d193d207920dcc02d04c207640268123068e06b41ae80a50eea074421b8e03004e06846e08589037107964e488ff01aa27920f1c59109bd05764be80d511c900fe4b5815d009a05341a781e304aa07940b8803f11fa0cac4f341e584aa07944ce88fc83c7085c4df415d92d60134016834702ba1a444c1897d12a225042748255069a078c77188e482bb01340168a0b13be271c1a682551dc6057448e421791f203544d4418d8386281205ac12301f602d45f38ad111f903562768868809b00b402680950b8e32940858657045a035411f821681ab0634026822d005a0d1c04a85c701fa19e42f08ca50216195434e86570fb603544e6823f0b9a34fc65e81cb171d0356124802d194a042c3248657068e) (q (ReplayFast.packedGroup 6 0xd4c0c7879d0db21aac35980c902c6079c0f482ae8203188c009861501dd03b60ac810080df03b4063806f02ce09340fa8271049a07d412fc26f045a24ea0fac001047e0cac13f88d311be235422781f5056a1314263850504be238c32288d8849b0934273821f0cf20962138c22d123d09661388d94843f139c10f424d91a6235412687151b3e1a94141406f81da0004037823f04fe096413ac2751b2a0a443b689310d7211340ea892284eb09bc146827509f50a3612d826993b228fa12cc27f0002066411f406f818e03b403740f388c603ca037c28d04b201bc27382691b290966273825880df0004490806f069e0b2c4a9406f84b601ba147c949095e253a146c28d069e0a0a146c8d304b6000446b832b06da1c546cf840105070b2c47340ed8a320bbc0ba828315ee0a3446a80ed069a000411d810c851b146417785b904b61474000810d018e0a3411d87150e32367c3be85f7051e0a4c21581d5014d0a4e2ce862305ee1854331428f8a3a096c11d87190efa17cc2e587150e06367c075826b05ae0a3c1b0868f0d222e2c18c862305650a3e20080a6851b0d3c1a580a7050b075407542838a3605d4000810d018e0a0c46a82850e2a367c26d81f6850b0d3411d42838a320bbc12d832d0a3a000408680c702f6025c257808d08c6120c07980eb0a9e029c16b8e4c84ff139c27288de84eb075425342718eda1ae4165830e84d31db435c801c84b30a44165893083ef0b2c0534119924a259403f8118818f031c0fb80010a6233ac29a41f783ee039c000810d0a320bbc28e84b5012e05ec57b807f0b723a9430386dc83ef031c46d4195857623b2063c1950a5e031c000823f03ee000411f852f033108fe490894b04de235a0cac0c70329087e25f8507053106560ca82018a5e06640fbc1a31b2906664698d950576066447341958002235c0af822d0329059e0bc816683bf08b40b540c78a5e039c0ef8af70952147404681750002043428c82ef03ee23540ba81f50002043428c82ef07a614dc3c080c701d507de2dc825b1e1207dc053877b0c520b1a0fbc73b0df6373c22785b91de60b8c14284790505077e0738001096a14740dcc09702f7114c0bd41a38eca1db436c86b914de0074495419991a61db435c844d049a23640ea88d4832b04bc0b5418391b613ac073417b821a146417784291709057e49082bb12a504360af894680270bdc56b835d021a004a0afc17511ad011e6708046820313dc26f83f9031503be07783a1090d03c628282cc81db0d9c38c40e182ea1132063c6b9018d034e36c82aa818f0b5c26e405984aa0b7a000c05901c2019c23680d3000214643ba828f018d038600080590a32034c17440599e3609e402c800101a6024425485dd01cd01660008059012e034c2ee84b501cd016602c80d300020bf42ee80e101e2039a075c95502ea236202cc00101a61774073805901d603c202cc00101a6146417785dd01ce0bf402c80ed00f20a4c078c4a9011903b612c80a715ee16e41578f4506a62552053c0a712d9039e470817512cd029e0ba88e68143053c05780a3081d0236046896880b303b40a840018002008417e8058800309e400080910952008478d80d3014e0bf428280a102f2039c0788a55055a060c2d9826902f625b438888da81cf087c4b340a784f2000404880210bba016e254892a80b3185c1a1868f148e1a9c0d1866709961cc4345831d162629647434001804217740108f1b00b6000408089308003016c495852f00420bf402c8923095212d449680011252113c2bc405b8a5e008402d88e1014e236c196825b095212d417e810111c6000447388df089e2c4202dc52f00420cd4080805900b6153c0af8195163a008402c854f066a096c073419580420bf4000826f057625fa0afc4b50052096c2288e2080b7008417e815f03ee016c351415f8202029c7ab822312c9029e531802080b707dc02d841c80b30bf41a180a700b1016e2348617068608fc02d85bd051a11d4331400188d2185c1a181b9047e016c2de801b051a0002080c36100421a3c17e86170d4e04bc0d184cb10de1a2a075c63f01d503862348637058e1bdc08040a784da19f407081590aa100860108279014e0984189802104f2029c13081d9044a06540af819103320a3c045c16501150666045822b112e227c449829b112106560108279032a029a0afc2010041031e44c84a9113500f644b887b0446222a010c279014e299c01e80c7148611b444b88931116227c272844f04b60082063c279014e299c01e846d112e224c43d826f111500f652381f7007a224c44582bb113d00f60fb8a47007a0a3c21980c7126209d449540c78576174a01ec1f7148e00f424b84b1013324b415d8988807b141c27e819903ee291c04c80c7007a112428f84b909ce2372063c52f1b2902663b686b90132248c492830511a502663b686b90eca1b6406388db0132139c0af40c78a9e30e2045c067018d01e60ef80a307f2022c03c425d88a6389211fc5390a7609c2115c4e709ca2212107c20f10ee202450b41a38d1e068a108c26103b20cfc21641ed812205ac053823f04560b4444f82fb05421e746e7821110f607dc44b813711161a740f6423f84560844015422b860e05dc28c82e90ac1086629e85390c8d029e04880a704322ad40b242198962) (ReplayFast.packedGroup 6 0x147c12287630eca1db436c86b91b2629bc1b5893d130a09ec025405783ca052c4a9403783b20d740d68aa301460294035838c8027005419983c109ce056c0ba80130fe224dc1c8809b013e0274057807b0eba058c5a180370aba015c1cd407182b6251c086824f12a501b6000801502b605d40098955033e06b2025c3550cd202e200ac0011e06000477188db002a139446f8001194a1854297401580960054036832b042e2352036c00104c20764036822504fd01b600081d904c2089446f829111ce06cc0f588d8802b012c46b801500b600043ed88df093e02844734015800207641308225002a09fc2a0404b80023b8c46d80710096238c31b808711aa09541a6806d00020d1c2c5868f0a6e151456780eb050e09ac16b808d02061c54381819b0561021e038804b102e238a036c8e30002235c0d4806c809701c42468001068e1a44025401584c20d840438849002a12242d985c5011200246d540a185fa0342038c8db11ce0d3c53087a50d7208ec00088d701be238c0368261010e0bf403880a081bf12340f8804a814f1454231882f021e044c076818a806b168401a4091905204f2046c32b0231021e0478210810700a4115406f84f207b202ec2790121016e13c80e48053048c23640138a32004c1b7800102161a3c00dc1750002171c04a84fd068e03f40858ca50c2a17840b686550c16039c2e084a9096a006c0468963036a0ecc1f840138a32004c1b78001012a0d1c2e380fd11aa1744224810b194a387434786550cae182c32481dd0bc2025c025845302a20fcc739814f01b200a458680bd00860d8c186401380021f6c57b400180262ad40004029821e045413b40018052004c19d82ff06ee000434e82371022069408340298052004c19e800105fe05f434e8377157e26b404140298026000419e88110051012e07988e280530bfc0a88aeb029e02f409040138052004c492403587660fba009c0131b8601ec037803509ca00a40008947066204444aa85b916861ce43a18d9f0dde063c78b896d009624da01ac02900de2592014c0130052016c4968f1d1e763d646e1892b010e00d425a840f124e037c0a7405b9e3a016a014c0131e76370c01a8101010e3c7402e80011eb2103c6e1807b1e7603241a4850109ca0cb414f814f05aa0bdc2a780df014e0dac38b871b0df61d0408b8125089612d4014851e824b255c1358f2c822f253425a8948814f0bdc2a782d5065a029c04b84b512b6095c3748a85022d037e79d80df1eb2036420b842e814f0cb44a9894d04ae0da438a8d9f085612d4053405d80de00044a5801302023cec6e180c9006a044c02e4117833a046202ec32d029e0b5417b895904ae0614135805d023104060098101010a045a025c5010d1e0d2433986130c1605540ea8361061215ec0258f3a822f0004037811700260404218894f12f614041a48f3b0d1e370c33980c91e3e01ec302844307ea16cc209873d0e861bf437788411e9e25740ea893e822f045c080411986962f2208bc06f00263cec6e1807b0d1e3c7c2d98501069219cc3098605019205540008ae30b92381c2d6804b06520d840b384a9129a256c16b8f108203040478e8012820301bc224810112f23c244c24101889212a44bd8f091311029e31180d9012d01be79f8012808f17442d140138026141c037804709ce000449284490446147c4b287650db2040429a406f808e0004086851905de139c0ac806f0026112400080a7037103be0a780c7817a03fa053c2cb00ff12d44b3406f808e146417784e7002601bc04d896d0b9a029c57b807f0b7212ec6d38b42814f01bc04d80130a320bbc283896d0b9a031c0538936818f05e409240a780261124037809b0002028c052817b012e029c4aa8483095e0232053c353087e0ebc04684b5018e259a023c8db0027004c0238175000208fc0538271008e004c0008175047e097c053c17509ce09d2009c04700de004c0b382710026077c053867902ea08040ba84e704b1029e0ba84e7097e09a2009c17509ce000405180a5014e24841488d9512621d943b681a30db21ae4035816101c201ec0098922814f04bc283800102ea057c2738bcb02ea0072023c04704fe000446b8199008e237c469825b04fe000446b806f0136029c07788d5069a08ba077c5b904b6026c08b80ef0475045e22787150e2e1c643a2873b0efa10ec77985f7075a0e4c1e1859d0a8d03be1a58284814f113c4698f09014d011e07780470002235c0cc82cb0a5d03be08b806f013603bc473851905de096c000810d065a14dc40b858b01d623542e5834b05ae0afc71a411781de239c04682cb01e712a447040ef8002043403cc34f037a2982023c8e70576234a009c0790c72004c1d0804701dd015e02b872a818f01ac359406f80de031c46d892509ce03cc080896504520462080c101126e0b3c165896c820304bc03c896d09ce11246ca85cd10c61d8c4aa8d9f020219ea079c06f11b600044a3833309ce2494063851d01e624dc0f38af70b7201fc09b86ed0d6e1c4c0b1841101920e4c08b41e780de03cc49b851d018e07dc00085cf0d4a1e843be8253037103ce03788db09ce2494000894701e6056657b85b900fe2d0c57b807f0b721d0c377827281e7147419984e702a6031c000817b012e12bc04680f30906029c075866904d6)))) (q (q (ReplayFast.packedGroup 6 0x19c44084b70972002c48140298052139c23d80388053006c00280011186222401484b10972246c066890c80b70aec47740598036000443d4057857621f2025c00512a500e60008005113d005606984a4801703344804007800a0004003816b111a002c46a84a50db21c5c1c784b7126e2ad449e400b800a001c4a18509000222340b5804b126e0cac17280dd000a011a003c00b00ae00e4284800100de001c46b8ab503a2251a003c00b000e00e4284805b002a016202dcab500ad016602e88da8017012c000806f0016251c02b80390a120024173832d15322482005c057000e00e428480150096002425884b912d2002c4b14057800e00e4000806f00ae016c02c805d894a0a9c36b405b896e238202bc00700720004037805700b312dc4a640578096142425b8967002b17541754007800200e4037888f06aa000400a887b09ce001a00ac5090002012c00a88928073001402b89850002016447384e7156a00e202cc00500ae2614000806f12a6227c025834912da011c1c7825508921c643be83de80af000400281da8017024c229800a807301bc002889f12a625b425f8868800b015c01c80050a32000417480088073000401c805b02ee223a02bc05900ad016e01c8005128d0166097800880af00e40b58057000201bc12a8009069a33cc490844903be0cb428388d71c420214271894c80af00e4002800100de251a01cc0390246006c00285190eea00e402b82510949015e01c8029025e00e400d800500ae00a43478cf300b2099c6324057800a006c46d4039803600040048057025e00e202bc005008b0004449403990f608b4446400b84ba0fe4527839d081a00e2002c00504c60d12002c00b0002002403780050a2a016c447400b808a00a4002851500160ae425888e2808b002c00082b910f5002e2738057156a187c0ad8693067a0004004875300160e0431a85b30466172c0b2804480b712c44a7405782e611ea025c6ff001101160228375096e22b2022c8e30b4e24b412581d7066606140f986e50dda1bc435b817f094a22f201ec26b05b229a201bc15d018d00d61dc802b80be02ba013c3f50ab21ce4235401d812a171c1a380fc80373cfc004401586560b9a004c00100ce00a4004801b1136141400a801d113e0ae40c8803c803b000401488970012019c44d850506421d943b187451b3e113c1854015800200a400488970036223400a849f0572227a00ac0010052019c44d8505112e0024010888f003621ec19087650db229bc00a401b8002002401080670052006c44b889b1126223c28283210eda1ae4771801d1115006e00080090042019c0148083112e226c449888f0a0a006c446803d06421db435c844d112206cc148889e8037000400480210052223c19580671136141444b8083089e0ad200acab51131004e000802a80130004014808b156a00040148519112e1dd4449800915da3d244454009810a227a000c0011e0600040098cf30002002412482610026009c49b8449002a139c0ad896d00361552013c04b043e0052009c0010012098412480150026259428389370892000428c8347004e25b405086910d1e251c4b38acf00e2035c02d84a912aa25a416c819b0c6e15dc2c58d01181615140a38286804f24dc2e883f50fe2139c0ad81530cd2127c26d80bf06aa0abc046879d0f42027c04e85b30b6e16d402e86d90e1a1ad43be8e1d128e060c21c85f512ce01f42be84610251004e000800904c200540258088801300040098035004e000400989650a0e112400a84e7032225b42e680090a3e218c3b189550e8a09f40d64009804e0004009819112da19a44b283f50a0e005427381530012259c01b873b0e1a11744b4817d12aa0d4c0e0809b015e01ec237875c806f1e743a3818f00d900260138001002606444b6834712ca38742d98009006e25541a9818f03821e7404d873b199202ba013c013004e000401ac1d90449009e00980350002064400a832f02ea139c6ca80270eca1db436c86b914de015c2a780f505ba0daa01ac001068e38742d984f902da18540c8801502ea07642738d950eca1db436c873b0d7205846c9807b0192084c2438485008a0e4c23384650912090c0d680b3063a03d422082a901c23bcc4a5402785222612009c0010026012c0138095006a02dc4b1403580fe029c04340278026012c22480010a320d1c3478691159e259c03884a912d218dc2c581c901b215145128287006a043c013407192ce259422c896305c22b12025c507002a0cbc0ba84e700020784025405b8d1e18e43c78e570b420f8a025c4e702d6112428f87650db20d1c53786911279004e0008013012a141c0258449126e25b42e883550cfe1e8405b877d04a6258a025c0890029004e00a801300ba016c2e8808908922594046896c802700542838071009602244b2893712da17441aa80bf093e026c33f80af0f3a1e8403d86d90e761ad42758012811b02e4150408989ce05d411683168097005403883330bc2054c28c845908920224241804b12ca24dc4b6808d12aa174433480bf0c5e09ac1108d268097141c00a80010a66012a038c07102d502262248507002a139c044828f02ea0cbc25f851f0eda1ae4171836a81731e743d086b501e1023623b89b706a2278a044c963010f12bc4b4404b897e0cbc0ba84e702a6) (q (ReplayFast.packedGroup 6 0x7c130801518f631d439a84570f122d1c63b8a8f0396074c0df8c3d18ce00b46264015800e1ddc00a845508ae098439a8ee7015a009c1ea8265049200a2016c1fb04061b54776402988ae019a013c78916962f041eb878912de102c645820710961b1200acc87015a115422b8b4d178a0f5c4b7840b1922081c62081b10396314c4128c8c800f007c03f82610bc2014c26584d50a06016c003801500c2009c643845709360ec4016896e804f007c02984d5000e09842f0807f0996140c00a8b4d0882009c6208207192201ec0148c8c804f009c0e58c8c80c301fc02984cb0a06007c26a8007002a016c13085e100c2321c2028407192208345e2406180fe014c26585030a22007c26a8007002a016c26b82610bc201b40568bc509360ec4205811d056e324415e81fe802b3b9c0368265002a0182003c455000d01861328ee704c201840b8826512da098449b85950b660732030c8d511b6239c0e785bb11ad017646f817112c9005600a844511bd016e13085e1003e01fc02e8c7a80a7016c02982610bc2007c03f805d82822e7a02dc05304c2178400f805b088201741e880970a56196c1f9405d87a201fc0398441003e3b9c0368261012e1e9c02e8a8100c238141f6405d80e60174099813f182e33ec05e80f901f606240d88cbc80bb01cc5b88b8f026a2cd405e80f901f606240d78b5e80b7014c13085e100fe017402d8b6300e60f040378bd100c6050c5c74063827e0f1c69c405d84c201fc2f0805300ba05045d9405d80a609842f0801f00fe115c02e8097005b01bc32d802c80bb025c034805c80b72ecc09f8d3a80a709842f0807f076209842f0806d1dce01fc00f8053169a04ec5f5805b1ca203ec1dd874b0cae18f202dc0bb05e20a5c31e855e80a709842f0849b00fd007e00f805309e61492029c0530086007c03f8ee700da098426b85130a221f2402d828b00f2018c023849a80c7011c031407980da04745b682bd03f9018e0a0805d825a2cf202dc2610f9214442898053003e01fc773805d00b6011c1d8405d808601b408e80b516da394423f80b1067e09b4102829c80b7011c0394053803e14ac03f806d04c20994038811f00a60cfc32b8695017619441788e590a220d8c26684d10d5a127415180630185014e08f80710a562784180865b058201e200fc45508ae32c4056807f1dce01b4130805d00e2014c02186a91b1611f41d384ef0a7615a4040852100b6086c18d833f09be03dc00f83fa8103199c32e82c30101017622a8457196202b403f8ee700da098402e8795074a0e9c27785730106149c26084d3023a12143f48373067e20da041c3a70ad214e41d284ef0f2a32c42908083034e01e408f408388fa394402d87bc80bb32c402183bb1cbe047c16482c500ba0e8c6d685730cba01e603c86c480ff01b4001807d88aa3cf203dc5ed092501e632d88a880e320a4048813b024e2cea036c001038e0004036826104ca111c03889370ba2094c3bc8d9f1e0a161200ccdf117a20064006814f02920bf407f40719dce0022028c57300a1002627985bb0c860022037c3d507ae2eda036cee704ca0924033c09712c623741978d991e0d017e79e800080bb317c32b84c080b70c9c0f1405989de000202bc3b70b2e164c113404b8d362a42022c33b01d100f60b7803d079e0f1c6af403d9ae60f646a940398d2a1d2a016cbd10b0d00a601380291881009e0d8802718a500a60138c53037631bc6be813b17d5009e0a2813118de334c6144001800200b2001c0010005009600084bc804300044c140158002000c0b8844512c9004e1b08c22801700042dd802c801300040168f05001213cc34d852b0a4e110422a845709a6004c00580150042025c4a9897f09322612010c1571412281c25589fe802b14ac22b84551e9225bc4bc84ab12f5002e473800b1e922442005cf49120e12ac4874009801226240658015129d002600484f30d3614ac293845508ae134c2818013003a002c010893105c2161a010c15313aa025c4ff8a01153a07ba005c4f30d3614ac22a852709a6115c0098503001624ac2558926803b350c1dc8aeb0291002e220832f068e0b8433a85b30412002c13082410b0e006e04b814a801719a411e80971276002c49e4015869e06f2009c6151b3a29da005c15309da009a004c8e700f2235a003c4f1084d00164ba8001801600040ad8005000e14647938774800b002c0008009000e05cc0ad80050a321dd4446889f0b4e1d4c2e78015167d002e00d80131e4e002c2d380010012001c46a85cf11b21d4c00ac1050049004e00d8013000d002e0008007000a006c5ae4007800e0004010400780160074003802904c6005427384490b9a218c55c89448053002c00a804b09ce0a444a3401d8016012a00ac00b0036235a005c01b000e002c1ac833d0002002400e826309fa1a7455a8ab906f219cc55f80fb0cb2181400a84b70052033c5fe8c11038a3082014cad911d9005600d802915b20052014cad910f90056452803d114d002e00a800b09ce0a4401440158016139c0148509002a0112005c0290036001c0008009003a00e402c86150016015c25c805b1496237202dc01b0012001c00e805a8017002c4824059800e002400e80010036016402e84b703290176000801b00ad016628c800b071500e625880588017) (ReplayFast.packedGroup 6 0x12c0028d62803734940308d20802716242d287910f26061c003400b8016019c0028d5680172ebc02e8ba0800f0c0c00987348007020c005801b12d2000478280830016001c01e8003003602644b4817111c500562608000801700040e3806f0007000c03e800080070004001801d001600cc00a8457015605f4016801b00760004782801f064a0094004401f86ba00c400483a700f6007a018c5971b6a350c3cd402d801a0ee4004804305ee010200ac0330512006c17b803b06ba005405880a3014a04e401840158002001c0548017006200540a7804100d6393c1de802d0da100ce02f80010036115c055865300760d7411a82f70f2208c412381a1104a16942b38032808f354c0338b9e803b007401ec05f015a370a00ec00110ea007201bc079011500760448001003a009602b804e803b00040038003006e022400e8f0509e61a6c03f808d007a0094032804b008d0096047802500ba2e6a047cd4f000a2e92046c65910621694024866e807b00f46ba8bad00e6355200ec2fd00ae0072045cbb500ce35c2044c1c70001021e0438b9d00e22ed2043c00500963572042c085174e01745ce4085800a019c6a84037806e020e43a8000806f00dc001407b863236fc123403780021a6c005852b0f9e02b402b814f0082370c01b4031829e010401880bd09b101d6033805d16f501b6038807a80c72ee40388ba0808f2e5c0388ba4804301d4010403d80ca01746b040398d2a004a010c41907f5006e003803900022074772887504c6178400586cf19c20e642d980570b4e0084124801b007a1744023806d010e24b2023c3511262075c0c2817f05b22abc5598196807b254c4a7803d1241006e67085d1128a248c4ae801b00f206146668b7719b900e60008ee500720004350833b008e359201cc263000200e42968455127500e61fe8038808f02b429540398002207402b800b10ea169c03180fb0072000a01ec1d7033600f2010c08512ce00842d3895a804302144b38f2701061784023893d00421a7c2798985004e24ac005894d159a021e55b8185155d0216013892b01062614140800b05c62532041cf05004100f628585d50c4a00f2040c4ef0c3101fe10c864d006615fc2e4854b0c8d016e267805a80f7019468d400587ae001203cc59f000901ce1ec800480e30f54002406f89660012036c4ab000901a61e7800480cf0f34002406587960012030c3c5000901761e1800480970f8400240498a8614e401385c88077001c133402d8b3601942888dda804f0d1c000804b004e000402f84551dce0d1c020803b0b7603bc016404182a2047c00140278002009c77a403f81820314022402780020d1c02580268077001c020803f0075009e014800100be115c1a38455004e3b9c0248511000a16ec32c820f0772350c00e805394ba0172028c69b0001012600080290c8101160a4805c807f001c04786cd007d00c60a683f30009007e3ca8051074d006e1d78004802b0fc400a80048013083c002c01b012e0014279800907122522004c01f001223745378ab512e1007e00f889500922524002804500a60bec350803080a7187478940458092014c00286a100c20cdc17d804512ae18fc136866505da24646dd406180922522022c61f008a1b5a029c0050d42007c4e9833705f63b346fb80608093012400f8ab51e2a2252024c0050d42169c4ab80050012237436d86fd003e012400182db0c0a1b3a022cd9f0089012666d8004808b063c4bb401f812e011417f801f00630124330401f808a3b5c0038031003e0bfc67085670b4a163c06d4031808a3b5c13182ff008a199476b8007029e06340d586c4803f011417f8385008a05a44ab8f2b06b2001434c860f003e25dc4b98625006222ec11c401f808a3cac0b48359000a14b417f85111d5213340848053003e128433281131be5014e3258a18808b1a84002400980361bfc00280090d42006e00d896280131f5c27a801b0c8625dc004800312c6025c19d8eaf008a1784270811d1bee30a200dc01b12ee3c14002401b80a60cbc00d405391ba001479f84f30d36019c0018ea9001319e434d809700c600240ad8f1f072e3b9c2bf860b1b8604444ab8647006218944f7806900a50026004867912c6018e34d877f05fe0e6436782f3000e15fc30985a50439002602b88dd00c600240014063869e018c06a82e5038627f2034c25b00d1019e033806280d3025c34d8dc30a5602b46324067869e0cac04b82e515560daa031c5bb129101860b48957023a294a027c3a3146e013a02ec0710005016e26a852680af1a6c30a8a770b1a32dc3c2852a80a7242c77389a0809f184c019403d86aa038c340402d805a000a01cc11d00e100b607d811e805313cc0004027874628dc0fc401f8e5a149a00ac01507ba0f6c1e48ba4802b04ac1f083cd1add001e000826104ca3b9c03f8007002a001c1308047000e172c03f8ee700da098428986950302130c01c8227036e013c08e865300e228645dd86c4802b00542e888d4802b05c42e88936800f001c0db807f002a025c003802904c21cd40138513003e1a5401c85291dce099402e8069005a0e542cf8b9a805b259c0b888e080530054003801f0052130c0db809700ae00f2014c007005206dc53582268053001c0c38226804f06dc3c44015800e00542208776802b))) (q (q (ReplayFast.packedGroup 4 0x1846bd4021804217942f78d30804336142f38d28803f01442b2856700f9001e29d853900ea007c02b80070d160c540148022803f007400f87350072061c018401f80d601bc6d683a5001a2d6c012401d802a01bc01540198032019c00f401996fa01945bf401780f201642318016802b01bc00a801900f2010c00e8b770015007600c804300390066010804b00b200f400a806b00de01740058df117a20064029405d8096007600a806f003a018a009c0131aee355c0398bae808f02142f38046809f01bc04183b6808f01ec02e80468027004c030806917410086028804e802f01fc027401580de01ac7358003004a107c29d80210a72082c6588e9b1bce064c03c801508c601fc0aa831b064e085400b402580d601bc0124033806634740028b7e80f7011c0028ba8807f057409083a5007e01ea01bc0370bde179c6b98067176d00960128030802701746b140018026000203fca0f0001001e003800080fb388c0004025804a000203dc081000100e601c800080b7016c00040798a22000203ac513000101be22b800080d7115400040578d2a0002027c5270001012e291800080871484000403d89ea000201dc0490f2d00ce025807116f500c61f780088057164c6f38003005500b601680751a3500b603a800516f9007e0258d22803b) (ReplayFast.packedGroup 3 0x14004806f00d6001c1d1804700de01ac00383a3000600b2004c015000616c4057400580de01ac00383a3000600cc0128009002601bc03580070746007404385e71abe00145db400980d60124027806f00d6001c1d18008802701bc03580070746000c00980510092007c027801b0bd2008a00fc06b004e39e2009c06f0026021c2f7806f00060074036401380de000c00985e50bde01c468f401380de021a003c003000e36fc028801f004214e403780291b0600bc02780128053000c0038dbf00a2007c010853900de00a42f48d2d005e013c00d40298006001c6df8051003e008429c806f1b1200bc02780239ad6)) (q (ReplayFast.packedGroup 2 0x1e0008003000a01ac037804d074e003c006800707ee16ac02d8b170caa002601b8018800f0054001806f00d60e9c0068055009a001400b8041008a001c17b803e800f01ac037804d000a005400183a7001a0154008801702360112000c06f003a0004012400580de0014000806b000e01bc01d8004800f) (ReplayFast.packedGroup 1 0x2f801500de000c0578001000a01440054005800a0054035806f0006013c01a82a50a8601dc00b4001800201bc00180070a7215a42b7804f0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23600 : (runProg 6 (evenMask 217) (s23600,get4 s23600 0) p23600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h20 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s23600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4219 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,Z5773,Z1131,Z1131⟩,⟨Z1931,Z7216,Z1931,Z1931⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z269 u8 8),Z4910,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1323,Z6278,Z1323,Z1323⟩,⟨(R Z2183 u108 108),(R Z7455 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3237⟩,⟨⟨Z511,Z5138,Z511,Z511⟩,⟨(R Z1460 u84 84),Z6582,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7587 u64 64),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5292 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1658 u80 80),(R Z6826 u68 68),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2587 49),Z7835,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4327,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,(R Z5990 u68 68),Z1151,Z1151⟩,⟨Z1966,(R Z7282 u64 64),Z1966,Z1966⟩,(R u126 Z2991 126)⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4952,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1357,Z6354,Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z7490,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z564 u79 79),(R (R Z5209 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1491 93),Z6702,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2469,(R Z7651 u64 64),Z2469,Z2469⟩,Z3632⟩,⟨⟨Z980,Z5467,Z980,Z980⟩,⟨Z1756,(R (R Z6847 u64 64) u68 68),Z1756,Z1756⟩,(R u124 Z2662 124),Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4450,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,Z6086,Z1197,Z1197⟩,⟨Z2030,(R Z7407 u80 80),Z2030,Z2030⟩,Z3037⟩,⟨⟨(R u65 Z441 65),Z5005,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z6414,Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z7520,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3359⟩,⟨⟨(R u44 Z583 44),(R (R Z5230 u15 15) u79 79),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1532 93),(R (R Z6780 u68 68) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),(R Z7722 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3677⟩,⟨⟨(R u20 Z1000 20),Z5566,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1818,(R Z6940 u80 80),Z1818,Z1818⟩,Z2770,Z4084⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4564,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u72 Z1230 72),Z6178,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u45 Z2090 45),(R Z7430 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z488,(R (R Z5066 u15 15) u79 79),Z488,Z488⟩,⟨(R u20 Z1421 20),Z6494,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2329,Z7559,Z2329,Z2329⟩,Z3458⟩,⟨⟨Z695,(R (R Z5257 u15 15) u79 79),Z695,Z695⟩,⟨(R u93 Z1594 93),(R Z6803 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z7757,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3756⟩,⟨⟨(R u93 Z1083 93),Z5658,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1838 44),Z7174,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4194 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4228 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1135,Z5806,Z1135,Z1135⟩,⟨Z1940,Z7225,Z1940,Z1940⟩,(R Z2970 u60 60)⟩,⟨⟨(R u72 Z276 72),Z4920,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1335,(R Z6298 u80 80),Z1335,Z1335⟩,⟨Z2187,(R Z7466 u80 80),Z2187,Z2187⟩,(R Z3260 u125 125)⟩,⟨⟨Z536,Z5150,Z536,Z536⟩,⟨(R u29 Z1474 29),(R Z6599 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z7627,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3585⟩,⟨⟨Z926,(R (R Z5302 u15 15) u79 79),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6831 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7845 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3854⟩⟩,⟨⟨⟨Z35,Z4344,Z35,Z35⟩,⟨Z1158,(R Z6010 u68 68),Z1158,Z1158⟩,⟨Z1973,(R Z7303 u80 80),Z1973,Z1973⟩,(R Z3022 u60 60)⟩,⟨⟨(R u72 Z382 72),Z4960,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1368,Z6370,Z1368,Z1368⟩,⟨(R u44 Z2243 44),Z7497,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3320⟩,⟨⟨Z570,(R (R Z5213 u15 15) u79 79),Z570,Z570⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6749 u68 68) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2485 u80 80),(R Z7677 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3639⟩,⟨⟨(R Z986 u84 84),Z5516,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1762,(R Z6852 u68 68),Z1762,Z1762⟩,(R u113 Z2708 113),Z4052⟩⟩,⟨⟨⟨Z88,Z4490,Z88,Z88⟩,⟨Z1201,Z6102,Z1201,Z1201⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7411 u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3079 124)⟩,⟨⟨Z459,Z5022,Z459,Z459⟩,⟨Z1407,Z6438,Z1407,Z1407⟩,⟨(R u45 Z2312 45),(R Z7530 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3385⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5237 u15 15) u79 79),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6784 u68 68) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2514 113),Z7730,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3684⟩,⟨⟨(R u20 Z1004 20),Z5593,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u44 Z1823 44),Z6951,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z2783 u120 120),Z4120⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4596,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1254,Z6210,Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R Z7435 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z497,Z5088,Z497,Z497⟩,⟨(R u20 Z1430 20),Z6514,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2334 45),Z7568,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3530⟩,⟨⟨(R Z719 u80 80),(R (R Z5262 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1628 u64 64),(R Z6808 u68 68),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),Z7763,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩,⟨⟨Z1105,Z5701,Z1105,Z1105⟩,⟨Z1856,(R Z7197 u80 80),Z1856,Z1856⟩,(R u56 Z2847 56),(R (R Z4200 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4232 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R Z5958 u68 68),Z1140,Z1140⟩,⟨Z1947,(R Z7237 u64 64),Z1947,Z1947⟩,(R u126 Z2979 126)⟩,⟨⟨(R u72 Z287 72),(R (R Z4925 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1344,(R Z6314 u80 80),Z1344,Z1344⟩,⟨(R u44 Z2197 44),(R Z7479 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u126 Z3293 126)⟩,⟨⟨Z546,Z5159,Z546,Z546⟩,⟨(R u29 Z1481 29),Z6658,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2409 109),Z7633,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3596⟩,⟨⟨(R Z931 u84 84),Z5433,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6836 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2612 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4378,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1175,(R (R Z6026 u64 64) u68 68),Z1175,Z1175⟩,⟨(R u39 Z1983 39),Z7318,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4978,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1381,Z6386,Z1381,Z1381⟩,⟨(R u44 Z2249 44),Z7504,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3326⟩,⟨⟨(R u44 Z574 44),(R (R Z5221 u15 15) u79 79),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1505 29),(R Z6754 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R Z7684 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3645⟩,⟨⟨(R u20 Z992 20),Z5531,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1789,(R Z6857 u68 68),Z1789,Z1789⟩,(R Z2731 u125 125),Z4063⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4515,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1206 20),Z6126,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u56 Z2047 56),(R Z7417 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3085 124)⟩,⟨⟨Z472,Z5050,Z472,Z472⟩,⟨Z1411,Z6458,Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z7540,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3422⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z5242 u15 15) u79 79),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1564 29),(R (R Z6791 u68 68) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z7736,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3726⟩,⟨⟨(R u20 Z1008 20),Z5610,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1829 44),Z7029,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u56 (R u39 Z2797 39) 56),Z4138⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z6226,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2139 44),(R Z7442 u80 80),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z501,Z5097,Z501,Z501⟩,⟨(R u124 Z1443 124),Z6550,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2357 109),(R Z7577 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3536⟩,⟨⟨Z789,(R (R Z5270 u15 15) u79 79),Z789,Z789⟩,⟨(R Z1632 u64 64),(R Z6814 u68 68),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2555 113),Z7782,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3767⟩,⟨⟨Z1114,Z5716,Z1114,Z1114⟩,⟨(R (R Z1869 u68 68) u108 108),Z7202,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u56 Z2863 56),(R (R Z4209 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4250 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,(R Z5974 u68 68),Z1145,Z1145⟩,⟨Z1954,Z7245,Z1954,Z1954⟩,(R u124 Z2986 124)⟩,⟨⟨Z298,(R (R Z4930 u15 15) u79 79),Z298,Z298⟩,⟨Z1353,(R Z6338 u80 80),Z1353,Z1353⟩,⟨Z2209,(R (R Z7485 u64 64) u80 80),Z2209,Z2209⟩,Z3300⟩,⟨⟨(R Z559 u79 79),Z5177,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1486 93),Z6678,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,(R Z7642 u64 64),Z2435,Z2435⟩,Z3617⟩,⟨⟨Z936,Z5454,Z936,Z936⟩,⟨Z1735,(R Z6840 u68 68),Z1735,Z1735⟩,(R u113 Z2616 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4426,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z6058,Z1184,Z1184⟩,⟨(R u39 Z1998 39),(R Z7399 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3032 124)⟩,⟨⟨Z406,Z4986,Z406,Z406⟩,⟨Z1390,Z6402,Z1390,Z1390⟩,⟨(R u44 Z2260 44),Z7514,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3339⟩,⟨⟨Z579,(R (R Z5225 u15 15) u79 79),Z579,Z579⟩,⟨(R u93 Z1528 93),(R Z6762 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z7701,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩,⟨⟨(R u20 Z996 20),Z5544,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1813 u103 103),(R (R Z6873 u64 64) u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2750 56),Z4074⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4531,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z6154,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7422 u64 64) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3093 124)⟩,⟨⟨Z482,(R (R Z5061 u15 15) u79 79),Z482,Z482⟩,⟨(R u20 Z1415 20),Z6478,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2322 109),Z7544,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5249 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z6795 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z7742,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3735⟩,⟨⟨(R u93 Z1070 93),Z5632,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z7117 u64 64),Z1834,Z1834⟩,Z2831,Z4164⟩⟩,⟨⟨⟨Z244,Z4691,Z244,Z244⟩,⟨Z1307,Z6254,Z1307,Z1307⟩,⟨Z2156,(R Z7448 u80 80),Z2156,Z2156⟩,Z3211⟩,⟨⟨Z507,Z5110,Z507,Z507⟩,⟨Z1451,(R Z6566 u64 64),Z1451,Z1451⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7583,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5278 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1654,(R Z6818 u68 68),Z1654,Z1654⟩,⟨Z2575,Z7789,Z2575,Z2575⟩,Z3826⟩,⟨⟨Z1121,Z5738,Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z7211,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2893,(R (R Z4214 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4220 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1132,Z5782,Z1132,Z1132⟩,⟨Z1934,Z7217,Z1934,Z1934⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z270 u8 8),Z4911,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1328,Z6282,Z1328,Z1328⟩,⟨(R Z2184 u108 108),(R Z7459 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3242⟩,⟨⟨Z512,Z5141,Z512,Z512⟩,⟨(R u29 Z1468 29),Z6586,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z7593,Z2382,Z2382⟩,Z3572⟩,⟨⟨Z883,(R (R Z5293 u15 15) u79 79),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6827 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7836 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1152,(R Z5994 u68 68),Z1152,Z1152⟩,⟨Z1969,Z7285,Z1969,Z1969⟩,Z2999⟩,⟨⟨(R u72 Z329 72),Z4953,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1358,Z6358,Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z7491,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3317⟩,⟨⟨Z565,(R (R Z5210 u15 15) u79 79),Z565,Z565⟩,⟨(R u93 Z1493 93),(R Z6711 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2475,Z7654,Z2475,Z2475⟩,Z3633⟩,⟨⟨(R Z983 u84 84),Z5474,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1759,(R Z6848 u68 68),Z1759,Z1759⟩,(R u124 Z2668 124),Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4470,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1198,Z6090,Z1198,Z1198⟩,⟨(R u39 Z2032 39),(R Z7408 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3042⟩,⟨⟨(R u65 Z446 65),Z5006,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z6426,Z1395,Z1395⟩,⟨(R u45 Z2303 45),(R Z7521 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3373⟩,⟨⟨(R u44 Z584 44),(R (R Z5234 u15 15) u79 79),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6781 u68 68) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2511 113),Z7725,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3679⟩,⟨⟨(R u20 Z1001 20),Z5567,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u44 Z1820 44),(R Z6941 u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u126 Z2777 126),Z4088⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4568,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1235 72),Z6182,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2110 109),(R Z7432 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z489,(R (R Z5067 u15 15) u79 79),Z489,Z489⟩,⟨(R u20 Z1424 20),Z6498,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2330 45),Z7561,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3506⟩,⟨⟨Z696,(R (R Z5258 u15 15) u79 79),Z696,Z696⟩,⟨(R Z1604 u79 79),(R (R Z6805 u64 64) u68 68),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2532 49),(R Z7758 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3758⟩,⟨⟨Z1091,Z5662,Z1091,Z1091⟩,⟨Z1845,(R Z7188 u80 80),Z1845,Z1845⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4196 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4229 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1136,Z5810,Z1136,Z1136⟩,⟨Z1943,(R Z7226 u64 64),Z1943,Z1943⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R u72 Z277 72),(R (R Z4922 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1336,(R Z6302 u80 80),Z1336,Z1336⟩,⟨(R Z2188 u108 108),(R Z7474 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3261 u125 125)⟩,⟨⟨(R Z537 u15 15),Z5151,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1475 29),Z6610,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7628,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3589⟩,⟨⟨Z927,(R (R Z5306 u15 15) u79 79),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6833 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z7846,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4350,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R Z6014 u68 68),Z1167,Z1167⟩,⟨Z1974,(R Z7305 u80 80),Z1974,Z1974⟩,(R Z3023 u60 60)⟩,⟨⟨(R u72 Z389 72),Z4970,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1369,Z6378,Z1369,Z1369⟩,⟨(R u44 Z2244 44),Z7498,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3323⟩,⟨⟨Z571,(R (R Z5215 u15 15) u79 79),Z571,Z571⟩,⟨(R u29 Z1501 29),(R Z6750 u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7680,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3641⟩,⟨⟨Z988,Z5521,Z988,Z988⟩,⟨Z1763,(R Z6853 u68 68),Z1763,Z1763⟩,(R u113 Z2713 113),(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4492,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1202 20),Z6114,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2041,(R Z7412 u80 80),Z2041,Z2041⟩,(R u124 Z3080 124)⟩,⟨⟨Z465,Z5028,Z465,Z465⟩,⟨Z1408,(R Z6446 u64 64),Z1408,Z1408⟩,⟨(R u109 Z2313 109),Z7531,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3412⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5238 u15 15) u79 79),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1554 29),(R (R Z6787 u68 68) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R Z7731 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩,⟨⟨(R u20 Z1005 20),Z5598,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1826 44),Z6954,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2787,(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4602,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1255 29),Z6214,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R Z7438 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z3195 126)⟩,⟨⟨Z498,Z5093,Z498,Z498⟩,⟨(R Z1436 u60 60),Z6518,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2336 45),Z7572,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3531⟩,⟨⟨(R Z720 u80 80),(R (R Z5263 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1629 u64 64),(R Z6810 u68 68),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2552 113),(R Z7765 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩,⟨⟨Z1107,Z5708,Z1107,Z1107⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z7198 u80 80),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u56 Z2850 56),(R (R Z4202 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4234 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,(R Z5962 u68 68),Z1142,Z1142⟩,⟨Z1948,Z7238,Z1948,Z1948⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨(R u72 Z288 72),(R (R Z4926 u15 15) u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1347,(R Z6326 u80 80),Z1347,Z1347⟩,⟨(R u44 Z2198 44),(R Z7481 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u126 Z3294 126)⟩,⟨⟨Z547,Z5160,Z547,Z547⟩,⟨(R u29 Z1483 29),Z6662,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),Z7637,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3613⟩,⟨⟨(R Z932 u84 84),Z5437,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,(R Z6837 u68 68),Z1712,Z1712⟩,(R u113 Z2613 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4395,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1179,Z6046,Z1179,Z1179⟩,⟨(R u39 Z1984 39),Z7349,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z4981,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1382,Z6387,Z1382,Z1382⟩,⟨(R u44 Z2251 44),Z7506,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3327⟩,⟨⟨Z576,(R (R Z5222 u15 15) u79 79),Z576,Z576⟩,⟨(R u29 Z1506 29),(R Z6758 u68 68),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z7694,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3647⟩,⟨⟨(R u20 Z993 20),Z5532,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1799,(R Z6859 u68 68),Z1799,Z1799⟩,Z2734,Z4064⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4519,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z6130,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u72 Z2069 72),(R Z7419 u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u124 Z3087 124)⟩,⟨⟨Z475,(R (R Z5058 u15 15) u79 79),Z475,Z475⟩,⟨Z1412,Z6462,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z7541,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3427⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5246 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),Z7737,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3729⟩,⟨⟨(R u20 Z1009 20),Z5611,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1831,(R Z7080 u80 80),Z1831,Z1831⟩,(R u39 Z2801 39),Z4146⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4656,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R Z6234 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),(R (R Z7443 u64 64) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z503,Z5105,Z503,Z503⟩,⟨Z1445,Z6554,Z1445,Z1445⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7578,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3538⟩,⟨⟨Z790,(R (R Z5271 u15 15) u79 79),Z790,Z790⟩,⟨Z1637,(R Z6815 u68 68),Z1637,Z1637⟩,⟨(R u113 Z2556 113),Z7783,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3773⟩,⟨⟨Z1117,Z5720,Z1117,Z1117⟩,⟨(R (R Z1870 u68 68) u108 108),Z7204,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4210 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4251 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,(R Z5978 u68 68),Z1146,Z1146⟩,⟨Z1957,Z7246,Z1957,Z1957⟩,(R u124 Z2987 124)⟩,⟨⟨Z300,(R (R Z4931 u15 15) u79 79),Z300,Z300⟩,⟨Z1354,(R Z6342 u80 80),Z1354,Z1354⟩,⟨Z2233,(R Z7486 u80 80),Z2233,Z2233⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R Z560 u79 79),Z5182,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1487 93),Z6682,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2442 44),Z7643,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3618⟩,⟨⟨(R u20 Z941 20),Z5459,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1736,(R Z6842 u68 68),Z1736,Z1736⟩,(R u113 Z2617 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,Z6062,Z1193,Z1193⟩,⟨(R u39 Z1999 39),(R Z7400 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u1 Z408 1),Z4995,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1391,Z6403,Z1391,Z1391⟩,⟨(R (R u44 Z2266 44) u60 60),Z7516,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3351⟩,⟨⟨(R u44 Z580 44),(R (R Z5226 u15 15) u79 79),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1529 93),(R (R Z6764 u68 68) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),Z7708,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩,⟨⟨(R u20 Z997 20),Z5546,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1814 u103 103),(R Z6876 u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2759 u62 62),Z4075⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4532,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1216 56),Z6158,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2083,(R Z7423 u80 80),Z2083,Z2083⟩,(R u124 Z3096 124)⟩,⟨⟨Z483,(R (R Z5062 u15 15) u79 79),Z483,Z483⟩,⟨Z1416,Z6482,Z1416,Z1416⟩,⟨(R u109 Z2324 109),(R Z7545 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3454⟩,⟨⟨Z671,(R (R Z5251 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1583 93),(R Z6798 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),(R Z7747 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3738⟩,⟨⟨(R u93 Z1076 93),Z5633,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1835 44),Z7165,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z2834 u103 103) u120 120),Z4168⟩⟩,⟨⟨⟨Z247,(R (R Z4904 u15 15) u79 79),Z247,Z247⟩,⟨Z1310,Z6258,Z1310,Z1310⟩,⟨Z2161,(R Z7449 u80 80),Z2161,Z2161⟩,(R Z3232 u64 64)⟩,⟨⟨Z508,Z5117,Z508,Z508⟩,⟨(R u124 Z1452 124),(R Z6567 u64 64),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2362 109),Z7584,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5279 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R Z6819 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R Z7793 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3827⟩,⟨⟨Z1122,Z5746,Z1122,Z1122⟩,⟨(R Z1920 u103 103),Z7213,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2895 49),(R (R Z4215 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4226 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1133,Z5797,Z1133,Z1133⟩,⟨Z1936,Z7218,Z1936,Z1936⟩,Z2946⟩,⟨⟨(R Z273 u8 8),Z4912,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1329,Z6286,Z1329,Z1329⟩,⟨(R Z2185 u108 108),(R (R Z7460 u64 64) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3258 u125 125)⟩,⟨⟨Z522,Z5142,Z522,Z522⟩,⟨(R u29 Z1470 29),Z6590,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R Z7622 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3574⟩,⟨⟨(R u20 Z894 20),(R (R Z5297 u15 15) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6828 u64 64) u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7839 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4336,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,(R Z5998 u68 68),Z1154,Z1154⟩,⟨Z1971,(R Z7296 u80 80),Z1971,Z1971⟩,Z3018⟩,⟨⟨(R u72 Z332 72),Z4954,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1359,Z6362,Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z7493,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3318⟩,⟨⟨Z567,(R (R Z5211 u15 15) u79 79),Z567,Z567⟩,⟨(R u93 Z1494 93),(R Z6718 u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7659 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3635⟩,⟨⟨(R Z984 u84 84),Z5488,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1760,(R Z6850 u68 68),Z1760,Z1760⟩,(R (R Z2677 u84 84) u120 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4487,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1199,Z6094,Z1199,Z1199⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7409 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z3044⟩,⟨⟨(R u65 Z447 65),Z5007,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6430,Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z7522,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3375⟩,⟨⟨(R u44 Z585 44),(R (R Z5235 u15 15) u79 79),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1534 93),(R (R Z6782 u68 68) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),(R Z7726 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3680⟩,⟨⟨(R u20 Z1002 20),Z5576,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1821,(R Z6942 u80 80),Z1821,Z1821⟩,(R u126 Z2778 126),Z4102⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4587,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1241 72),Z6186,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2115 109),(R (R Z7433 u64 64) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z492,(R (R Z5068 u15 15) u79 79),Z492,Z492⟩,⟨Z1425,Z6502,Z1425,Z1425⟩,⟨(R u45 Z2331 45),(R Z7563 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3527⟩,⟨⟨Z714,(R (R Z5259 u15 15) u79 79),Z714,Z714⟩,⟨Z1606,(R Z6806 u68 68),Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z7761,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3759⟩,⟨⟨Z1095,Z5675,Z1095,Z1095⟩,⟨Z1847,(R Z7189 u80 80),Z1847,Z1847⟩,(R u56 Z2841 56),(R (R Z4198 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4230 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,Z5846,Z1137,Z1137⟩,⟨Z1945,Z7227,Z1945,Z1945⟩,(R u124 Z2975 124)⟩,⟨⟨(R u72 Z284 72),(R (R Z4923 u15 15) u79 79),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1341,(R Z6306 u80 80),Z1341,Z1341⟩,⟨Z2189,(R Z7475 u80 80),Z2189,Z2189⟩,(R Z3263 u125 125)⟩,⟨⟨Z541,Z5156,Z541,Z541⟩,⟨(R u29 Z1476 29),Z6614,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),(R Z7629 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3591⟩,⟨⟨Z928,Z5424,Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6834 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7847 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4352,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1170,(R Z6018 u68 68),Z1170,Z1170⟩,⟨Z1975,(R (R Z7306 u64 64) u80 80),Z1975,Z1975⟩,(R Z3024 u60 60)⟩,⟨⟨(R u72 Z395 72),Z4973,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1370,Z6382,Z1370,Z1370⟩,⟨(R u44 Z2246 44),(R Z7500 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3324⟩,⟨⟨(R u44 Z572 44),(R (R Z5216 u15 15) u79 79),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1502 29),(R Z6751 u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7681 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3642⟩,⟨⟨(R u20 Z990 20),Z5526,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1765,(R Z6854 u68 68),Z1765,Z1765⟩,(R u113 Z2714 113),(R (R Z4055 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4494,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,Z6118,Z1203,Z1203⟩,⟨(R u56 Z2042 56),(R Z7413 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3082 124)⟩,⟨⟨Z466,Z5036,Z466,Z466⟩,⟨Z1409,Z6450,Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z7535,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3413⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z5240 u15 15) u79 79),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1555 29),(R (R Z6789 u68 68) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z7733,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩,⟨⟨(R u20 Z1006 20),Z5603,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u44 Z1827 44),Z6990,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u56 (R u39 Z2795 39) 56),(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨Z194,Z4619,Z194,Z194⟩,⟨(R u93 Z1281 93),Z6218,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R Z7439 u80 80),Z2136,Z2136⟩,(R u126 Z3201 126)⟩,⟨⟨Z499,Z5095,Z499,Z499⟩,⟨Z1440,Z6534,Z1440,Z1440⟩,⟨(R u45 Z2338 45),Z7575,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3533⟩,⟨⟨(R Z721 u80 80),(R (R Z5267 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1630 u64 64),(R Z6812 u68 68),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2553 113),(R Z7767 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩,⟨⟨Z1108,Z5710,Z1108,Z1108⟩,⟨(R Z1867 u68 68),(R Z7200 u80 80),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u56 Z2852 56),(R (R Z4206 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4235 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1143,(R Z5966 u68 68),Z1143,Z1143⟩,⟨Z1950,Z7243,Z1950,Z1950⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R u72 Z289 72),(R (R Z4927 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1348,(R Z6330 u80 80),Z1348,Z1348⟩,⟨(R u44 Z2199 44),(R Z7483 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3296 124)⟩,⟨⟨Z548,Z5172,Z548,Z548⟩,⟨(R u93 Z1484 93),Z6666,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z7640,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3614⟩,⟨⟨(R Z933 u84 84),Z5438,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,(R (R Z6838 u64 64) u68 68),Z1723,Z1723⟩,(R u113 Z2614 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4418,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,Z6050,Z1180,Z1180⟩,⟨(R u39 Z1987 39),Z7390,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z4982,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1388,Z6394,Z1388,Z1388⟩,⟨(R u44 Z2253 44),Z7509,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3335⟩,⟨⟨Z577,(R (R Z5223 u15 15) u79 79),Z577,Z577⟩,⟨(R u29 Z1508 29),(R Z6760 u68 68),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2499 49),Z7695,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3649⟩,⟨⟨(R u20 Z994 20),Z5537,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1800,(R Z6869 u68 68),Z1800,Z1800⟩,(R u56 Z2737 56),Z4067⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4526,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 Z1210 56),Z6146,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u72 Z2071 72),(R Z7420 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u124 Z3089 124)⟩,⟨⟨Z476,(R (R Z5059 u15 15) u79 79),Z476,Z476⟩,⟨Z1413,Z6470,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z7542,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3430⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5247 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),(R Z6793 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z7739,Z2522,Z2522⟩,Z3730⟩,⟨⟨Z1042,Z5616,Z1042,Z1042⟩,⟨(R u44 Z1832 44),Z7087,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u39 Z2807 39),Z4147⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z6238,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),(R Z7445 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z504,Z5106,Z504,Z504⟩,⟨(R u124 Z1446 124),Z6558,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2359 109),Z7580,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3540⟩,⟨⟨Z793,(R (R Z5272 u15 15) u79 79),Z793,Z793⟩,⟨Z1650,(R Z6816 u68 68),Z1650,Z1650⟩,⟨(R u113 Z2557 113),Z7785,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3813⟩,⟨⟨Z1118,Z5732,Z1118,Z1118⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7207,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R u56 Z2865 56) u64 64),(R (R Z4211 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4252 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1147,(R Z5982 u68 68),Z1147,Z1147⟩,⟨Z1962,(R Z7247 u64 64),Z1962,Z1962⟩,(R u124 Z2988 124)⟩,⟨⟨(R u39 Z316 39),(R (R Z4932 u15 15) u79 79),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1355,(R (R Z6347 u64 64) u80 80),Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R (R Z7488 u64 64) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨(R Z561 u79 79),Z5186,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1489 93),Z6690,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2453 44),Z7646,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3619⟩,⟨⟨Z962,Z5464,Z962,Z962⟩,⟨Z1749,(R Z6843 u68 68),Z1749,Z1749⟩,Z2628,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1195,Z6078,Z1195,Z1195⟩,⟨(R u39 Z2001 39),(R Z7401 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z434 65),Z4996,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z6406,Z1392,Z1392⟩,⟨(R (R u44 Z2267 44) u60 60),Z7518,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3352⟩,⟨⟨(R u44 Z581 44),(R (R Z5228 u15 15) u79 79),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6775 u68 68),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2508 113),(R Z7711 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3674⟩,⟨⟨(R u20 Z998 20),Z5550,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1815,(R Z6881 u68 68),Z1815,Z1815⟩,(R u126 Z2768 126),Z4078⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4534,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z6166 u64 64),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u45 Z2084 45),(R Z7425 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z485,(R (R Z5063 u15 15) u79 79),Z485,Z485⟩,⟨(R u20 Z1418 20),Z6486,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2326 109),Z7553,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3455⟩,⟨⟨Z682,(R (R Z5252 u15 15) u79 79),Z682,Z682⟩,⟨(R u93 Z1590 93),(R Z6800 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z7754,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3739⟩,⟨⟨(R u93 Z1077 93),Z5638,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1836 44),(R Z7169 u64 64),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2835 u120 120),Z4170⟩⟩,⟨⟨⟨Z265,Z4906,Z265,Z265⟩,⟨Z1316,Z6270,Z1316,Z1316⟩,⟨Z2171,(R Z7451 u80 80),Z2171,Z2171⟩,(R Z3234 u64 64)⟩,⟨⟨Z509,Z5122,Z509,Z509⟩,⟨(R u124 Z1455 124),Z6570,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7585,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5280 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1656 u80 80),(R Z6820 u68 68),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),Z7810,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3829⟩,⟨⟨Z1124,Z5754,Z1124,Z1124⟩,⟨Z1924,(R Z7214 u64 64),Z1924,Z1924⟩,(R u113 Z2921 113),(R (R Z4216 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4227 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,Z5801,Z1134,Z1134⟩,⟨Z1937,Z7224,Z1937,Z1937⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R u72 Z275 72),Z4915,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1330,(R Z6294 u80 80),Z1330,Z1330⟩,⟨(R Z2186 u108 108),(R Z7464 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z534 u15 15),Z5148,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1473 29),(R Z6598 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7625,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3575⟩,⟨⟨(R u20 Z897 20),(R (R Z5298 u15 15) u79 79),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6829 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z7844,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4343,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,(R Z6006 u68 68),Z1155,Z1155⟩,⟨Z1972,(R Z7298 u80 80),Z1972,Z1972⟩,(R Z3020 u60 60)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4959,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1360,Z6366,Z1360,Z1360⟩,⟨Z2241,Z7495,Z2241,Z2241⟩,Z3319⟩,⟨⟨(R u44 Z569 44),(R (R Z5212 u15 15) u79 79),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1496 93),(R Z6748 u68 68),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7663,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3637⟩,⟨⟨(R Z985 u84 84),Z5502,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1761,(R Z6851 u68 68),Z1761,Z1761⟩,Z2681,Z4050⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4488,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1200,(R Z6098 u64 64),Z1200,Z1200⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z7410 u64 64) u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z3051⟩,⟨⟨Z455,Z5014,Z455,Z455⟩,⟨Z1406,Z6434,Z1406,Z1406⟩,⟨(R u45 Z2305 45),Z7523,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3376⟩,⟨⟨Z594,(R (R Z5236 u15 15) u79 79),Z594,Z594⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6783 u68 68) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2513 113),(R Z7729 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3682⟩,⟨⟨(R u20 Z1003 20),Z5580,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1822,(R Z6944 u80 80),Z1822,Z1822⟩,(R u126 Z2780 126),Z4119⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4593,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6194,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2116 109),(R Z7434 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z495,(R (R Z5072 u15 15) u79 79),Z495,Z495⟩,⟨(R u20 Z1427 20),Z6510,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2333 45),Z7567,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3528⟩,⟨⟨(R Z718 u80 80),(R (R Z5261 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1627,(R Z6807 u68 68),Z1627,Z1627⟩,⟨(R u113 Z2550 113),(R Z7762 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3761⟩,⟨⟨Z1098,Z5697,Z1098,Z1098⟩,⟨Z1850,(R Z7191 u80 80),Z1850,Z1850⟩,(R u56 Z2844 56),(R (R Z4199 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4231 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1138,(R Z5954 u68 68),Z1138,Z1138⟩,⟨Z1946,Z7234,Z1946,Z1946⟩,(R u124 Z2976 124)⟩,⟨⟨(R u72 Z285 72),(R (R Z4924 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1343,(R Z6310 u80 80),Z1343,Z1343⟩,⟨(R u44 Z2191 44),(R Z7477 u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨Z542,Z5158,Z542,Z542⟩,⟨(R u29 Z1477 29),Z6654,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7630,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3594⟩,⟨⟨(R Z930 u84 84),Z5426,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6835 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7848 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4368,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1172,(R Z6022 u68 68),Z1172,Z1172⟩,⟨Z1976,Z7312,Z1976,Z1976⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4974,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1380,Z6385,Z1380,Z1380⟩,⟨(R u44 Z2247 44),Z7501,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3325⟩,⟨⟨Z573,(R (R Z5217 u15 15) u79 79),Z573,Z573⟩,⟨(R u29 Z1503 29),(R Z6753 u68 68),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2492 49),Z7682,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3644⟩,⟨⟨(R u20 Z991 20),Z5527,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u39 Z1770 39),(R (R Z6855 u64 64) u68 68),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2719 113),(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4510,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u56 Z1205 56),Z6122,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2044 56),(R Z7414 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3083 124)⟩,⟨⟨Z471,Z5046,Z471,Z471⟩,⟨Z1410,Z6454,Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z7537,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3417⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z5241 u15 15) u79 79),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1557 29),(R (R Z6790 u68 68) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),Z7735,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩,⟨⟨(R u20 Z1007 20),Z5608,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1828,(R Z6991 u64 64),Z1828,Z1828⟩,(R u56 Z2796 56),(R (R Z4124 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4649,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z6222,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2138 44),(R Z7440 u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z500,Z5096,Z500,Z500⟩,⟨Z1442,Z6546,Z1442,Z1442⟩,⟨(R u109 Z2356 109),Z7576,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3534⟩,⟨⟨Z722,(R (R Z5268 u15 15) u79 79),Z722,Z722⟩,⟨(R Z1631 u64 64),(R Z6813 u68 68),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2554 113),Z7770,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3765⟩,⟨⟨Z1111,Z5711,Z1111,Z1111⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z7201 u64 64) u80 80),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u56 Z2853 56),(R (R Z4207 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4236 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,(R (R Z5970 u68 68) u80 80),Z1144,Z1144⟩,⟨Z1951,Z7244,Z1951,Z1951⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z293,(R (R Z4928 u15 15) u79 79),Z293,Z293⟩,⟨Z1349,(R Z6334 u80 80),Z1349,Z1349⟩,⟨Z2203,(R Z7484 u80 80),Z2203,Z2203⟩,(R u124 Z3297 124)⟩,⟨⟨Z558,Z5173,Z558,Z558⟩,⟨(R u93 Z1485 93),Z6674,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z7641,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3615⟩,⟨⟨Z934,Z5449,Z934,Z934⟩,⟨Z1734,(R Z6839 u68 68),Z1734,Z1734⟩,(R u113 Z2615 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,Z6054,Z1181,Z1181⟩,⟨(R u39 Z1996 39),(R Z7398 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z4985,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1389,(R Z6398 u64 64),Z1389,Z1389⟩,⟨(R u44 Z2255 44),(R Z7511 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3337⟩,⟨⟨(R u44 Z578 44),(R (R Z5224 u15 15) u79 79),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1527 93),(R Z6761 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z7696 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3651⟩,⟨⟨(R u20 Z995 20),Z5541,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1812 u103 103),(R Z6870 u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2746 56),Z4071⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4527,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1212 20),Z6150,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u72 Z2074 72),(R Z7421 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u124 Z3091 124)⟩,⟨⟨Z478,(R (R Z5060 u15 15) u79 79),Z478,Z478⟩,⟨Z1414,Z6474,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z7543,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5248 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R Z6794 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z7740 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3733⟩,⟨⟨(R u29 Z1044 29),Z5620,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1833 44),(R Z7106 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2828,Z4156⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4676,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,Z6246,Z1304,Z1304⟩,⟨(R u44 Z2152 44),(R Z7447 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z506,Z5108,Z506,Z506⟩,⟨(R u124 Z1449 124),Z6562,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2360 109),Z7582,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3543⟩,⟨⟨Z796,(R (R Z5276 u15 15) u79 79),Z796,Z796⟩,⟨(R Z1653 u80 80),(R (R Z6817 u64 64) u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),(R Z7786 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩,⟨⟨Z1119,Z5733,Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z7210,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R u56 Z2866 56) u64 64),(R (R Z4212 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R Z5986 u68 68),Z1148,Z1148⟩,⟨Z1963,Z7281,Z1963,Z1963⟩,(R u126 Z2990 126)⟩,⟨⟨(R u39 Z319 39),(R (R Z4936 u15 15) u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1356,Z6350,Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z7489,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z563 u79 79),(R (R Z5208 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1490 93),Z6694,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2459 u64 64),Z7648,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3620⟩,⟨⟨Z979,Z5466,Z979,Z979⟩,⟨Z1751,(R Z6844 u68 68),Z1751,Z1751⟩,(R u56 (R u20 Z2647 20) 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4448,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1196,Z6082,Z1196,Z1196⟩,⟨(R u39 Z2002 39),(R Z7405 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z440 65),Z4997,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z6410,Z1393,Z1393⟩,⟨(R u45 Z2297 45),Z7519,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3355⟩,⟨⟨Z582,(R (R Z5229 u15 15) u79 79),Z582,Z582⟩,⟨(R u93 Z1531 93),(R (R Z6779 u68 68) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z7719,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩,⟨⟨(R u20 Z999 20),Z5554,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1817 u103 103),(R Z6935 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u126 Z2769 126),Z4079⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4551,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1229,Z6170,Z1229,Z1229⟩,⟨(R u45 Z2089 45),(R Z7428 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u124 Z3100 124)⟩,⟨⟨Z486,(R (R Z5064 u15 15) u79 79),Z486,Z486⟩,⟨Z1419,(R Z6490 u64 64),Z1419,Z1419⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7556 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3456⟩,⟨⟨Z694,(R (R Z5253 u15 15) u79 79),Z694,Z694⟩,⟨(R u93 Z1592 93),(R Z6802 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z7755,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3741⟩,⟨⟨(R u93 Z1082 93),Z5646,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z7173 u80 80),Z1837,Z1837⟩,(R (R Z2836 u103 103) u120 120),Z4188⟩⟩,⟨⟨⟨Z267,Z4907,Z267,Z267⟩,⟨Z1322,Z6274,Z1322,Z1322⟩,⟨Z2182,(R (R Z7452 u64 64) u80 80),Z2182,Z2182⟩,(R Z3235 u64 64)⟩,⟨⟨Z510,Z5133,Z510,Z510⟩,⟨(R u124 Z1458 124),Z6578,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2364 109),Z7586,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3568⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5284 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1657 u80 80),(R Z6823 u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2586 49),(R Z7816 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3830⟩,⟨⟨Z1125,Z5760,Z1125,Z1125⟩,⟨Z1928,Z7215,Z1928,Z1928⟩,(R u113 Z2928 113),(R (R Z4218 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23600 ok23600)
