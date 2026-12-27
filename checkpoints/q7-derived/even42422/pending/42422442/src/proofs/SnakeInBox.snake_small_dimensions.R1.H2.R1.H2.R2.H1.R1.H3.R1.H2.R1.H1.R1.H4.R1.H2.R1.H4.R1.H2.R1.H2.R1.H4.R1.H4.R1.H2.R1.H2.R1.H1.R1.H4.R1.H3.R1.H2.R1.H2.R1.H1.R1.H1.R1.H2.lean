import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8781623047872106397734) (lf 57349)) (node (lf 1286173) (lf 7084324422609508073488) (lf 1286173) (lf 1286173)) (node (lf 70922862534705) (lf 123156980039726) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876131) (lf 1130534361507938372) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432583) (lf 3178869) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168335497) (lf 7895990173451506008088) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947140) (lf 1130533257969762312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 828737101985349640) (lf 7315742763) (lf 7315742763))) (node (node (lf 783713206245908614) (lf 954852741669879836) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071961176664227982) (lf 123155772080156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 747682760227078164) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896665) (lf 9445705820233207054348) (lf 16577896665) (lf 16577896665))) (node (node (lf 7822122132367603810436) (lf 963877535526600768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 1008905283852566580) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 107763145932836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3457357) (lf 8560172056890246201400) (lf 1597587)) (node (lf 10551960982613777399822) (lf 8264952072126085890064) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1044953871208480856) (lf 7852630117) (lf 7852630117))) (node (node (lf 80396297311661228071944203) (lf 3383707) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90068884478223274941366282) (lf 8265105198911463276568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1130494775330652172) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8560262102494514708488) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750796) (lf 107214062026798) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 7084333437505344225310) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1130538756333289492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248755897) (lf 140747018862606) (lf 17248755897) (lf 17248755897))) (node (node (lf 118207768879239) (lf 123158389325900) (lf 118207768879239) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 1376332) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761941) (lf 1130537657895387172) (lf 761941) (lf 761941)) (node (lf 3359007) (lf 13153894448) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 8707908156658962727000) (lf 13221568645)) (node (lf 1466531) (lf 117657408552976) (lf 1466531) (lf 1466531)) (node (lf 1468229559387750406) (lf 14227767368) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 9003074085041038983332) (lf 1130537662861443182) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 80999653353768227677749252) (lf 1008913528579162128) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 92369446338588) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5704933395) (lf 1071941932861472780) (lf 5704933395) (lf 5704933395)) (node (lf 1153052362330144976) (lf 9445399575458545303564) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 12013707411) (lf 94568939323436) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 8265006123018195828766) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332425) (lf 1130533258909286422) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105473) (lf 135249863294996) (lf 2105473) (lf 2105473))) (node (node (lf 31337759285257) (lf 6641512492847125954576) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 7896017206044386557996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 138001057775664) (lf 15101321431) (lf 15101321431)) (node (lf 3326251) (lf 127556503011396) (lf 3326251) (lf 3326251)))) (node (node (node (lf 188423) (lf 3195235) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 7822131139562495524888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333810761) (lf 698139315229851656) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365787996326) (lf 82472499068936) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 25840603766799) (lf 107212584878104) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349391) (lf 8264952078723155656732) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327403610133) (lf 1130504671069667342) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679221) (lf 8707601870102859120652) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516071190675) (lf 11678277678) (lf 99516071190675) (lf 99516071190675)) (node (lf 7986421783) (lf 864785697729937452) (lf 7986421783) (lf 7986421783)) (node (lf 15101272217) (lf 13959913552) (lf 15101272217) (lf 15101272217)) (node (lf 3449251) (lf 114359276273686) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007049) (lf 7084261372214724771856) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 8264952088618760306734) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 936849887965347896) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506485) (lf 129757942218856) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1044936275599491120) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 8264916043329066860560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601584) (lf 105565196386356) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892515) (lf 972891879123910736) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3211639) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160357) (lf 810731500642664472) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939107644646129676) (lf 1130538755527983112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943819) (lf 1152996279987863560) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 13087506460) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 92369580556318) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 1130511268542185492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001657) (lf 6789077437138304417806) (lf 17249001657) (lf 17249001657))) (node (node (lf 7822230220957885309060) (lf 13087801408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526441) (lf 954868685393788992) (lf 12953526441) (lf 12953526441)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 129753378816036) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 9445669815625443835960) (lf 1409359877)) (node (lf 855771350710796430) (lf 7822284257551779889168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953868503918762827780) (lf 954868679756578880) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852564517) (lf 1130538760896692312) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 734172510832263184) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 6420178592157042720796) (lf 11745452171) (lf 11745452171)) (node (lf 6510223433) (lf 1130504670935449612) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 9445705818034183798792) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059469) (lf 13087604808) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864357) (lf 8264925058224903012382) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917878962176150) (lf 1130493676490096662) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1153056760913395896) (lf 8560172033800502018062) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 7895918115861830975622) (lf 1008922877850550356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 1008923975550238806) (lf 1548443) (lf 1548443)) (node (lf 761885) (lf 882796796832153638) (lf 761885) (lf 761885)) (node (lf 3490079) (lf 15838576688) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 7084252369413516525592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899512329) (lf 14227767372) (lf 4899512329) (lf 4899512329)) (node (lf 860263) (lf 6789032397843495747592) (lf 860263) (lf 860263))) (node (node (lf 95118293049483) (lf 734173610880778264) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307602444) (lf 6420241642551826022428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916691) (lf 1107970729880502284) (lf 14295916691) (lf 14295916691)) (node (lf 140753462165712) (lf 90169349013516) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 7748434236364146507923) (lf 954857689941966892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 963857187447832606) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691760790363645214744) (lf 1130538756467507222) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248821441) (lf 7231952420594004721684) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428896601853558792) (lf 7822104113566684741648) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 70925010280529) (lf 138002668585008) (lf 70925010280529) (lf 70925010280529)) (node (lf 3506477) (lf 135253084520516) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 11208302727) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 810740302104395800) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 630859) (lf 1130493675550572552) (lf 630859) (lf 630859)) (node (lf 1621353597059760200) (lf 90169080578056) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154370575) (lf 10200834072) (lf 3154370575) (lf 3154370575)) (node (lf 61026184060943) (lf 7896071240443822080028) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762089264516544363790356) (lf 1130522263255973902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662517) (lf 9445480640251838119948) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136283283) (lf 107214463926324) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579666500304918) (lf 963864889532268588) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 761931) (lf 15570526312) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 135249997512726) (lf 3178761) (lf 3178761))) (node (node (lf 7969822186296669536392) (lf 8264852992934283558928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 1130534360702631992) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424567) (lf 134156257230956) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1062957271447273520) (lf 1138823)) (node (lf 990878240020267148) (lf 783705505100316688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 12080185396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 1062963871671484496) (lf 1990851) (lf 1990851))) (node (node (lf 684626317392527492) (lf 3219847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1044936279962468516) (lf 8265006119719660945432) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 909393) (lf 1130484879725854732) (lf 909393) (lf 909393)) (node (lf 7315742797) (lf 8560117987306438590472) (lf 7315742797) (lf 7315742797))) (node (node (lf 44533509398543) (lf 89620801454110) (lf 44533509398543) (lf 44533509398543)) (node (lf 417811) (lf 6420241643651337650206) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 1044920335634071572) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 101164599672846) (lf 17248985321) (lf 17248985321))) (node (node (lf 47830433718279) (lf 116559171977288) (lf 47830433718279) (lf 47830433718279)) (node (lf 499763) (lf 11274911816) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 1130522264732368932) (lf 1663131) (lf 1663131)) (node (lf 3424537) (lf 101166210285606) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 8560262135479863541828) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 954842291477479440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125358554259650) (lf 7896161332227578953792) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638241477) (lf 1130534363923857512) (lf 15638241477) (lf 15638241477))) (node (node (lf 42332338626571) (lf 810737552788455440) (lf 42332338626571) (lf 42332338626571)) (node (lf 26941055131685) (lf 711654508132024348) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388905489) (lf 1130517865075179532) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040960209) (lf 9445831918823750402056) (lf 16040960209) (lf 16040960209))) (node (node (lf 936828446616682632) (lf 1376419) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337380) (lf 810734799445983262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 1130504671606538262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056435) (lf 9932505108) (lf 2056435) (lf 2056435))) (node (node (lf 963857191810515078) (lf 1008923977362178134) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564827) (lf 7084333445201925619756) (lf 1564827) (lf 1564827)) (node (lf 123160135106716) (lf 1130522264866586662) (lf 123160135106716) (lf 123160135106716)) (node (lf 3227941) (lf 107764488110136) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 125905692598437) (lf 85772107743256) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159881) (lf 123159530176596) (lf 7047159881) (lf 7047159881)) (node (lf 974951) (lf 639585917098639368) (lf 974951) (lf 974951))) (node (node (lf 95118293049477) (lf 783715955561054232) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 774704902915325980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929188018558074372242) (lf 1130485979371716622) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 1008893184392658974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 16845684774) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 8560262109091584475156) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560971784) (lf 7084252365015470014480) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499765) (lf 963864884029227052) (lf 499765) (lf 499765)) (node (lf 12987084341976450695248) (lf 138004279394352) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178801) (lf 129756331606096) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3506539) (lf 1122313) (lf 1122313)) (node (lf 783718705347707014) (lf 1008898685709058072) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15772246155) (lf 882790748243132424) (lf 15772246155) (lf 15772246155)) (node (lf 1908967) (lf 114358336749576) (lf 1908967) (lf 1908967))) (node (node (lf 96216999387271) (lf 783715955829489692) (lf 96216999387271) (lf 96216999387271)) (node (lf 91276186993368266130636814) (lf 954848888547246108) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400518164) (lf 1130533258372415502) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1103514964915290292) (lf 8707691942095406694412) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190661) (lf 1008913530995081268) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 95668786495534) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 15973179502) (lf 679963) (lf 679963)) (node (lf 3293449) (lf 7969822184643240591382) (lf 3293449) (lf 3293449))) (node (node (lf 237595) (lf 810740301567524880) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 95662612480046) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 1130517868833275972) (lf 843877) (lf 843877)) (node (lf 3473723) (lf 135256305746036) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1062968266563715120) (lf 1204363)) (node (lf 1302559) (lf 7084360451406527102992) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 12080218164) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1098992668690514000) (lf 7315726437) (lf 7315726437))) (node (node (lf 756688309946753156) (lf 3441021) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1044936279962452104) (lf 10201137176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 909407) (lf 16845471756) (lf 909407) (lf 909407)) (node (lf 13429720636300764741676) (lf 9445615746041636225032) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44533509398537) (lf 13087522846) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308920467) (lf 7822194193255813709854) (lf 16308920467) (lf 16308920467)) (node (lf 5973401623) (lf 1071941933398343700) (lf 5973401623) (lf 5973401623)) (node (lf 16443580601) (lf 127552879132686) (lf 16443580601) (lf 16443580601))) (node (node (lf 87421443301523) (lf 116559171977292) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 1376328) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1130533259848810532) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 130853024677926) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 9445831951809099235396) (lf 4630814725)) (node (lf 417827) (lf 1008885487811264528) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 117660629778496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 1130534364192292972) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 107212048007184) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 774711505353801756) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097808) (lf 1130531059214909452) (lf 15034097808) (lf 15034097808)) (node (lf 17248919785) (lf 7969633027961332547596) (lf 17248919785) (lf 17248919785))) (node (node (lf 1204243) (lf 810742501865848876) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 864777994706092062) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 972862741730230294) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711438234930479164) (lf 118757188632596) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 48929945346069) (lf 15033983072) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056371) (lf 95669054717996) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1130533259983028262) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 135252279214136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 6641539518842936737816) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 138005084799003) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907479523466) (lf 878307490654584856) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 95667980976156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135158341) (lf 1130493675953225742) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 129751768203276) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509573) (lf 107214061240366) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825623079) (lf 117658348077086) (lf 3825623079) (lf 3825623079)) (node (lf 14564384921) (lf 12349300792) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 90170020102166) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 756691608480759824) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 11543347244) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 138004682096688) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375413) (lf 127557845188696) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3309933) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 7822194189957278826520) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 1130522262853320712) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 135249057988616) (lf 15638241449) (lf 15638241449))) (node (node (lf 6420178585566483398790) (lf 878307490923020316) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 1008892084881031196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510599237781) (lf 10403086356) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 8707745985290935238668) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 107215269199936) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 11678318638) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 16510050422) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 8707745990788493377558) (lf 3195149) (lf 3195149))) (node (node (lf 1286299) (lf 954855489643642896) (lf 1286299) (lf 1286299)) (node (lf 105565935485086) (lf 11677564974) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 9445480653445977653284) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 882806686598234160) (lf 90119)) (node (lf 10478164980977407000588) (lf 774698305577123856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11806208975238779568176) (lf 864790089333997620) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 1130537660042870852) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454791) (lf 3277173) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160359) (lf 8264925054926368129048) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13355938164705535279146) (lf 882780298319101960) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 783713206178758790) (lf 963877533110681628) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622125) (lf 783718704742776862) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470204565) (lf 137998641790996) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 9445795892225754628108) (lf 16577896633) (lf 16577896633))) (node (node (lf 7822230220957885309074) (lf 1008911880586788928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973658265) (lf 12080971828) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827019) (lf 1130494776941264932) (lf 1827019) (lf 1827019)) (node (lf 3490065) (lf 114360215797796) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 9445615772429915291704) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 98965710602256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042086981) (lf 105558217130048) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1130531064315183192) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 123158389325859) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 117657945423896) (lf 11745468587) (lf 11745468587)) (node (lf 5436448841) (lf 85221546786828) (lf 5436448841) (lf 5436448841)) (node (lf 7449960495) (lf 8707836055084459556872) (lf 7449960495) (lf 7449960495))) (node (node (lf 10035389090457605750792) (lf 98967322124340) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 783713201413275678) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 10403102742) (lf 119311441748119) (lf 119311441748119)) (node (lf 15638143161) (lf 828740400520232974) (lf 15638143161) (lf 15638143161))) (node (node (lf 118208171532435) (lf 1335372) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 963886879764824148) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1130538757407031332) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 13959299120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 9445795934007196483672) (lf 10000375941)) (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 14362001480) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 10939924496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421184014633310388236) (lf 954855490448949276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839151123) (lf 1130534357749841932) (lf 5839151123) (lf 5839151123)) (node (lf 140753462198504) (lf 82472767504396) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14161191059) (lf 107213927022636) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 105563719991326) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 1071941933532561430) (lf 53332287332377) (lf 53332287332377)) (node (lf 8657838145) (lf 140747421515796) (lf 8657838145) (lf 8657838145))) (node (node (lf 48929945329673) (lf 7084234350616960499728) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 98967589650476) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 107762541953072) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 129755526299716) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3309923) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 7895918115857467949080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 10402988040) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 7674521149379438624776) (lf 1908841) (lf 1908841))) (node (node (lf 2080514063) (lf 954852741401444376) (lf 2080514063) (lf 2080514063)) (node (lf 61026184060971) (lf 98966515908636) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327672045637) (lf 882790748645785614) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 7231871351402665394188) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235091) (lf 864790095440904244) (lf 117108257235091) (lf 117108257235091)) (node (lf 3422871575) (lf 94569274867756) (lf 3422871575) (lf 3422871575)) (node (lf 1008925627905638552) (lf 16846028880) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3482023) (lf 118757322850326) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 711647910793822224) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 98967723868206) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 1130522266074546232) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522869) (lf 130857453863016) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 936856480001851440) (lf 1204357)) (node (lf 103914386137229) (lf 94567664025616) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705568816) (lf 98961147363380) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990891) (lf 1130522267685158992) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 8264952076524132401176) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 698136016963354636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 7231952413996934955016) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 774708756708950046) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369121227842879504) (lf 963862689837924382) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9002984002601856041108) (lf 936833944576983060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798361) (lf 90169483231246) (lf 16577798361) (lf 16577798361))) (node (node (lf 1237015) (lf 5100863523) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 963875884648546368) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 1130504672546062372) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 135250937036836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 9076770962947600744504) (lf 2483101701)) (node (lf 999886538786652302) (lf 8265006115321614434320) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940561512800755716) (lf 963875879145537600) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6778560549) (lf 1062977065811017832) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 734173610343907344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 6641539521041959993372) (lf 15772016811) (lf 15772016811)) (node (lf 5436416017) (lf 882790748511567884) (lf 5436416017) (lf 5436416017)) (node (lf 131407344877742) (lf 8707908112678497615880) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059465) (lf 11275624524) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 747682760361295894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1108019664322756792) (lf 8560262105793049591822) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 963857191877664914) (lf 14227767331) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2056381) (lf 14362673238) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1130511269750145062) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 15972810800) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 702645109585575960) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973352521) (lf 14362001484) (lf 5973352521) (lf 5973352521)) (node (lf 7047274535) (lf 7969624018563054534664) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720901) (lf 92369916723224) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 6641602571436743295004) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 1130538755796418572) (lf 16309215443) (lf 16309215443)) (node (lf 140753327947984) (lf 91268860657676) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 10603790366) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210438467608) (lf 11007123492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248821441) (lf 7674674278363839266836) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573011789929414664) (lf 83572547584016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532541) (lf 105564659515436) (lf 532541) (lf 532541)) (node (lf 106390194929471084095537232) (lf 118757658394672) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522861) (lf 140750642741316) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10134610055) (lf 3260777) (lf 10134610055) (lf 10134610055)) (node (lf 96218610196615) (lf 864783497632940056) (lf 96218610196615) (lf 96218610196615)) (node (lf 7181279307) (lf 85221278351368) (lf 7181279307) (lf 7181279307)) (node (lf 1621353597059760200) (lf 9127198728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365067) (lf 10939990040) (lf 87420906365067) (lf 87420906365067)) (node (lf 25841409253391) (lf 8265006121918684200988) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 1044920335231418382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 828739301008605196) (lf 16443547861) (lf 16443547861))) (node (node (lf 86321931657349) (lf 954862087988478004) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544570687526) (lf 1008900885806055468) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 778323) (lf 16846225512) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 140747555733526) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850667656) (lf 86871082516496) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592287) (lf 7896071250339426730030) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 1130537659237564472) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277113) (lf 135255768875116) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1098986069003108400) (lf 1204359)) (node (lf 990895282651873428) (lf 7895990169053459496976) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441922748) (lf 954862082686812212) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1130533262801600592) (lf 1990819) (lf 1990819))) (node (node (lf 756683911430455428) (lf 3375485) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044928033423917192) (lf 105563317338136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 663567) (lf 698140415009931276) (lf 663567) (lf 663567)) (node (lf 7315693645) (lf 7674728314962298044424) (lf 7315693645) (lf 7315693645))) (node (node (lf 26939175837705) (lf 89620801486878) (lf 26939175837705) (lf 26939175837705)) (node (lf 942131) (lf 6641602572536254922782) (lf 942131) (lf 942131)) (node (lf 5973401683) (lf 1130531059751780372) (lf 5973401683) (lf 5973401683)) (node (lf 17248985305) (lf 107761669537806) (lf 17248985305) (lf 17248985305))) (node (node (lf 5838675991) (lf 116561319460936) (lf 5838675991) (lf 5838675991)) (node (lf 499755) (lf 116559507521608) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 1044925283906158628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522841) (lf 107763280150566) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 9445705851019532632132) (lf 4630618117)) (node (lf 303139) (lf 963849490866438160) (lf 303139) (lf 303139)) (node (lf 116561454579844) (lf 8265096213702441074752) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638241445) (lf 1099005862830047336) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 864780748316999696) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416811) (lf 7822131141761518780444) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395921) (lf 972862741059141644) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248936169) (lf 78074720927756) (lf 17248936169) (lf 17248936169))) (node (node (lf 114358941237388) (lf 1597608) (lf 114358941237388) (lf 114358941237388)) (node (lf 93091568025198314593337364) (lf 7896017198347805163550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 882790749182656534) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 101165002326036) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 783720898263105580) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1044926383417786406) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 114361557975096) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 99517145063557) (lf 756691609017630744) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973286921) (lf 123159664394326) (lf 5973286921) (lf 5973286921)) (node (lf 843815) (lf 7969633025762309292040) (lf 843815) (lf 843815))) (node (node (lf 6346382602072256233604) (lf 810737553325326360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 94568469331996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 10403037198) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 114358605185036) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 864786796906020910) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 10603823134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764505) (lf 393243) (lf 119311441764505) (lf 119311441764505)) (node (lf 3219847) (lf 9002983966861419020308) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 702640711539064848) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 11543314476) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450662480) (lf 129752774836272) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3211569) (lf 130855843250256) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035923583082487970) (lf 11275534360) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 128656485138570) (lf 1130511267736879112) (lf 128656485138570) (lf 128656485138570)) (node (lf 15638257833) (lf 118756383326216) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938927759) (lf 878297595318222876) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 10469572636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530437) (lf 1071941932995690510) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 9445561705045130936332) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 12080930868) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543157) (lf 95668786528302) (lf 4362543157) (lf 4362543157)) (node (lf 614427) (lf 16846274670) (lf 614427) (lf 614427)) (node (lf 3326217) (lf 9076626829067826954262) (lf 3326217) (lf 3326217))) (node (node (lf 253979) (lf 864783497096069136) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 11677532206) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 972885282054144068) (lf 827427) (lf 827427)) (node (lf 3506491) (lf 140753863966836) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 1098997064119550000) (lf 1335435)) (node (lf 10551816850382935736334) (lf 810727102596153360) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1663171) (lf 7896161325630509187124) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1130537660848177232) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 963853888912982040) (lf 1400875) (lf 1400875)) (node (lf 778255) (lf 738675560435449868) (lf 778255) (lf 778255)) (node (lf 15906726061) (lf 7969930263337716285448) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035244958226898321416) (lf 94569275613228) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1089970077883973778) (lf 7895981169550786134046) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 7986667603) (lf 1130534358286712852) (lf 7986667603) (lf 7986667603)) (node (lf 16443449529) (lf 129751902421006) (lf 16443449529) (lf 16443449529))) (node (node (lf 118207768879251) (lf 117653516156963) (lf 118207768879251) (lf 118207768879251)) (node (lf 417835) (lf 116559507521612) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1071946881670430756) (lf 794717) (lf 794717)) (node (lf 3473693) (lf 135251071254566) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 8560262142076933308496) (lf 9463472261)) (node (lf 1351843) (lf 9664299024) (lf 1351843) (lf 1351843)) (node (lf 712777) (lf 123158187999296) (lf 712777) (lf 712777)) (node (lf 16443547845) (lf 1099008061853302892) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 954852740864573456) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 783718704608559132) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 1062926485121359884) (lf 1728595) (lf 1728595)) (node (lf 15906709713) (lf 8707502790911056789516) (lf 15906709713) (lf 15906709713))) (node (node (lf 1543675923) (lf 878300894926897196) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 864777994974527518) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348809) (lf 1130522263792844822) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711438234930348092) (lf 127553281785876) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 31337759301641) (lf 5756068777307456864272) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 810742495758942252) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 1071947981182058534) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 140749837434936) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 7084261376612771282968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745221) (lf 698134917183275016) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 7674512142180183867400) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907278172292) (lf 89620398800920) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763625100) (lf 7084360458003596869660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135158293) (lf 747682759824424974) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 135249326424076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 95668450983982) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825623063) (lf 123155906297886) (lf 3825623063) (lf 3825623063)) (node (lf 15101272277) (lf 16845832248) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 10066722838) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507017) (lf 6346391609265000529936) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559213) (lf 116559775957036) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 138005084799024) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 130856380121176) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143286557491204) (lf 3342701) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716168335525) (lf 7895981166252251250712) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 1044920334828765192) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 140746616209416) (lf 15638241449) (lf 15638241449))) (node (node (lf 711647915559436422) (lf 89620667236380) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1071961176664260774) (lf 10469605404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 16845537300) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928259798) (lf 9445615748240659480588) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117110136348821) (lf 105564055633984) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937314840) (lf 864790095776448564) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810635) (lf 16846340214) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 7969930271034297679894) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 11275468816) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 8265096203806836424750) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1062957274601717828) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 9445615761434799013924) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3178821) (lf 936849882931986480) (lf 9518673074317735018500)) (node (lf 10478164998020038606868) (lf 774698305845559312) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 96718788228421268288241712) (lf 7822284277342989189172) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990887) (lf 1107993270875504708) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325703) (lf 3309941) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 95667712540696) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827885064449117683724) (lf 1130534357481406472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 972852292208689160) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 1008895937198424092) (lf 1187857) (lf 1187857)) (node (lf 26941189365777) (lf 864783498035593246) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406084) (lf 1130504671472320532) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001705) (lf 82472901722126) (lf 17249001705) (lf 17249001705))) (node (node (lf 7822230218758660702340) (lf 1008913531800387648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 105564391145536) (lf 12416622761) (lf 12416622761)) (node (lf 2056415) (lf 90170355744804) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 118758262374436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3539277) (lf 7969930289725995352120) (lf 1089541)) (node (lf 105014031999119) (lf 864770298124697616) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412128261) (lf 963875879145504832) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 1130533263338471512) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 1597475) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 123155503644696) (lf 11611234443) (lf 11611234443)) (node (lf 6510223437) (lf 137998104920076) (lf 6510223437) (lf 6510223437)) (node (lf 7449927727) (lf 9002983960264349253640) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389090457605734408) (lf 105564391891008) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987412501) (lf 7822203200455068467230) (lf 64324987412501) (lf 64324987412501)) (node (lf 122610110881943) (lf 16845553686) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153056760913527000) (lf 882783596853985294) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 118208171532423) (lf 1597516) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 1008922876038611028) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 1153011674963247140) (lf 761933) (lf 761933)) (node (lf 3440927) (lf 14496235568) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 9445831962804215513176) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 5829873772398985314328) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973286981) (lf 15033172040) (lf 5973286981) (lf 5973286981)) (node (lf 7449944167) (lf 5460866824533992112136) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720907) (lf 13087408144) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307651596) (lf 963862689703706652) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12470512451469814947858) (lf 1098963530625744908) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 130857723298000) (lf 7231799293808627335180) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013723795) (lf 94568939356204) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 86866519457822) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972287513) (lf 1130534358420930582) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105569) (lf 738671705970737172) (lf 2105569) (lf 2105569))) (node (node (lf 48932092846101) (lf 684626313029550096) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575925) (lf 864785691287486508) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 138001863180336) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 130855037943876) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 8264852997332330070040) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 16845438984) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 7969669054559328321544) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154255887) (lf 1008895936929988632) (lf 3154255887) (lf 3154255887)) (node (lf 26941189316623) (lf 864776895194464284) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 1130511268139532302) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 7969741114352389636108) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626131) (lf 98966985834548) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228177943) (lf 94569274900524) (lf 4228177943) (lf 4228177943)) (node (lf 778333) (lf 14496784472) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 127553416003606) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 711647911062257680) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 864786790799114286) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191888) (lf 1130531062167699512) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359031) (lf 135255500439656) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 972885277557686320) (lf 1335429)) (node (lf 121506572181645) (lf 7084333429808762830864) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624304824) (lf 954862082686779444) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 1044949473161969744) (lf 1925315) (lf 1925315))) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160329) (lf 98966247473176) (lf 128105521160329) (lf 128105521160329)) (node (lf 663627) (lf 1130481581190922252) (lf 663627) (lf 663627)) (node (lf 9224444023324234301610) (lf 7674674271766769500168) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 878296495940796446) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 1008898686111711262) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 972862741596012564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 91268994875406) (lf 16577798329) (lf 16577798329))) (node (node (lf 2080579607) (lf 10939367496) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 1008911880922333248) (lf 12416524441) (lf 12416524441)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 3375385) (lf 140748495257636) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 8560226106682844512324) (lf 4630585349)) (node (lf 999903581552459926) (lf 105562780467216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940565910847266820) (lf 1008911876090331200) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906709733) (lf 1130533264412213352) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 92369916657680) (lf 1155085) (lf 1155085)) (node (lf 15771984011) (lf 7084261378811794538524) (lf 15771984011) (lf 15771984011)) (node (lf 6510223377) (lf 1130511268005314572) (lf 6510223377) (lf 6510223377)) (node (lf 16040960233) (lf 9445777875628221857800) (lf 16040960233) (lf 16040960233))) (node (node (lf 114908697043081) (lf 116559508168788) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 7084360459103108497438) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108004270019068054) (lf 85222217875478) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153056760108089528) (lf 82473304375316) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 963853893275631750) (lf 14228414548) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564851) (lf 15033761888) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 936839992360697894) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 16509747248) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 702645109854011416) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094345) (lf 15033172044) (lf 7047094345) (lf 7047094345)) (node (lf 909415) (lf 8559919828922833928200) (lf 909415) (lf 909415))) (node (node (lf 95117487743109) (lf 774708756306296856) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 7084324429206577840156) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 698139315632504846) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 9395634188) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496403) (lf 1008913530458210348) (lf 15944596496403) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 954849988058906654) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210304249880) (lf 16845668388) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988180) (lf 756690508969115664) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074925) (lf 94563100852268) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 138003205521456) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359023) (lf 118761215164496) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 92369177870360) (lf 127005338443943) (lf 127005338443943)) (node (lf 876619) (lf 137997836484616) (lf 876619) (lf 876619)) (node (lf 197919140266056) (lf 101164197019656) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 96216999387275) (lf 13087473688) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810471) (lf 105563585773596) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974708232082422267924) (lf 1130531059349127182) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 7231952416195958210572) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 1008905279020367907) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512784544570687510) (lf 11544100908) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 778315) (lf 15838961772) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 828744798566744086) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850651272) (lf 774711504548495376) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516143) (lf 8265006131814288850990) (lf 516143) (lf 516143)) (node (lf 1153045214564909264) (lf 1130538758749208632) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359035) (lf 140753327095916) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1153029265336860720) (lf 1335431)) (node (lf 990895282651873420) (lf 8264925050528321617936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922744) (lf 963869282075770932) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 1071971070926241872) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756688309476966532) (lf 3391869) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118005452542083208) (lf 83567984574488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 909387) (lf 1130485979237498892) (lf 909387) (lf 909387)) (node (lf 7315693613) (lf 7969876220142187741192) (lf 7315693613) (lf 7315693613))) (node (node (lf 44531361882121) (lf 1008895937332641822) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170899) (lf 7084324430306089467934) (lf 12148170899) (lf 12148170899)) (node (lf 6376071255) (lf 1062934734143586324) (lf 6376071255) (lf 6376071255)) (node (lf 17248985273) (lf 114358739402766) (lf 17248985273) (lf 17248985273))) (node (node (lf 5838659603) (lf 589859) (lf 5838659603) (lf 5838659603)) (node (lf 499739) (lf 117659019165768) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 1130531060825522212) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 118758396592166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 9445777908613570691140) (lf 2483200005)) (node (lf 319523) (lf 9664266256) (lf 319523) (lf 319523)) (node (lf 125357547602052) (lf 116561118134336) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443613413) (lf 1108013062084804712) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 89619861930000) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 8264852999531353325596) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 1130522263121756172) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040927441) (lf 6051171644292049518604) (lf 16040927441) (lf 16040927441))) (node (node (lf 114358941237384) (lf 783720904101576748) (lf 114358941237384) (lf 114358941237384)) (node (lf 93091568025196665124454420) (lf 8264952079822667284510) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 1130511268676403222) (lf 53332287348821) (lf 53332287348821)) (node (lf 8658002029) (lf 107762072190996) (lf 8658002029) (lf 8658002029))) (node (node (lf 13745439023113) (lf 15033172003) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 7895990184446622285868) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130531060959739942) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 118759604551736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 125906229469349) (lf 6346391613663047041048) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028745) (lf 137998641618964) (lf 7047028745) (lf 7047028745)) (node (lf 16040927463) (lf 8559928836122088685576) (lf 16040927463) (lf 16040927463))) (node (node (lf 702640716170477700) (lf 878300893584719896) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062944631225090188) (lf 7084333436405832597532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369477) (lf 16845488142) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 118756651761676) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 878307492130979886) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 116558836432926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 1269808) (lf 15101272279) (lf 15101272279)) (node (lf 3227907) (lf 9445705824631253565460) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 7822122127965194256400) (lf 101715094462613) (lf 101715094462613)) (node (lf 499757) (lf 954857684640301100) (lf 499757) (lf 499757)) (node (lf 12987084341976316444752) (lf 138004547862576) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3244337) (lf 135253889826896) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3195245) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 6420241640352802766872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710789) (lf 936833943771676680) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257833) (lf 127552476479496) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458746023) (lf 954848888547278876) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311307530389) (lf 1130534357884059662) (lf 119311307530389) (lf 119311307530389)) (node (lf 1684411689229664342) (lf 7674728317161321299980) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 117110136316053) (lf 13087703092) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 954858789789138990) (lf 3825639449) (lf 3825639449)) (node (lf 12765570287955020955674) (lf 16846323828) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3358987) (lf 9445561710542689075222) (lf 3358987) (lf 3358987))) (node (node (lf 221203) (lf 92368640999440) (lf 221203) (lf 221203)) (node (lf 12953575583) (lf 963865983540887598) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 1130522266879852612) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 140753998184566) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1153040260453302320) (lf 1597579)) (node (lf 10551960965571011592206) (lf 810727102864588816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1728707) (lf 116560312827956) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1107999867945271376) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 10201169944) (lf 3154485291) (lf 3154485291)) (node (lf 909327) (lf 1130493675819008012) (lf 909327) (lf 909327)) (node (lf 15906676909) (lf 8560226073697495678984) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389073414974177288) (lf 107213927809068) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 94568603549726) (lf 1482805) (lf 1482805)) (node (lf 5839151127) (lf 1098963531162615828) (lf 5839151127) (lf 5839151127)) (node (lf 17248887001) (lf 130851414065166) (lf 17248887001) (lf 17248887001))) (node (node (lf 87421443301511) (lf 117660831105100) (lf 87421443301511) (lf 87421443301511)) (node (lf 417819) (lf 117659019165772) (lf 417819) (lf 417819)) (node (lf 6510321693) (lf 1130534359360454692) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 140748629475366) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 9445705857616602398800) (lf 10000343173)) (node (lf 1368227) (lf 8265096187314162008080) (lf 1368227) (lf 1368227)) (node (lf 843863) (lf 116553870311496) (lf 843863) (lf 843863)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 963859940119330832) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 864783497901375516) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 1062934733606715404) (lf 5839167571) (lf 5839167571)) (node (lf 17248919761) (lf 81373255860236) (lf 17248919761) (lf 17248919761))) (node (node (lf 82814444134824463330082835) (lf 864785697394393132) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 7822284265248361283614) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 1044920335768289302) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711438234393477180) (lf 129752305074196) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 48929945346057) (lf 756688309945827344) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056363) (lf 810742496027377708) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 114362363281476) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3539297) (lf 122887) (lf 122887)) (node (lf 8412526040113757855906) (lf 711652308840333336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 1130480481410842632) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 7969660047360073564168) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523460) (lf 107212584845336) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 810733699665920028) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 1130494775464869902) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 140746884644876) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 107214061273134) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825524759) (lf 783720904437121068) (lf 3825524759) (lf 3825524759)) (node (lf 123709622493337) (lf 13154607172) (lf 123709622493337) (lf 123709622493337)) (node (lf 3350935) (lf 101165136543766) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 6420178585559972954128) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 117659287601196) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961617) (lf 882806692436803640) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424565) (lf 135254426697816) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143287027277830) (lf 3285391) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 92919941079177) (lf 94568200896536) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 1130531058946473992) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908905) (lf 7969732104954111623176) (lf 1908905) (lf 1908905))) (node (node (lf 783705509597364358) (lf 107212853280796) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1071952929991475342) (lf 116558702215196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307415701) (lf 738675560972320788) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001717) (lf 8560226075896518934540) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136283269) (lf 107215269232704) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703145) (lf 98967321378868) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 17181139072) (lf 2056413) (lf 2056413)) (node (lf 3408145) (lf 8560226081394077073430) (lf 3408145) (lf 3408145))) (node (node (lf 1269907) (lf 6420241635954756255760) (lf 1269907) (lf 1269907)) (node (lf 35738222010417) (lf 116559910174766) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 9445705833427346587684) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 972878680487821360) (lf 1106053)) (node (lf 10478164998020038606860) (lf 7822194185559232315408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705601592) (lf 8265006135112823734324) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 1130538759554515012) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3162487) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168319113) (lf 7084360455804573614104) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947084) (lf 1130537656016338952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1044909887320358920) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 10940022812) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622097) (lf 92369580523550) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117540287063797563540) (lf 882790749048438804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249001689) (lf 675618012652552206) (lf 17249001689) (lf 17249001689))) (node (node (lf 7822230220957683957892) (lf 12886237248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 105564391178304) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 137999715532836) (lf 1826971) (lf 1826971)) (node (lf 3522835) (lf 127554355527716) (lf 3522835) (lf 3522835)))) (node (node (node (lf 872488965) (lf 3359055) (lf 8560226100085774745656) (lf 872488965)) (node (lf 122606218043535) (lf 864770298393133072) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565911115726917) (lf 12885491776) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852564549) (lf 1130537661385048152) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 734170311808974864) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 6346391615862070296604) (lf 15772000427) (lf 15772000427)) (node (lf 5436448785) (lf 828747552983023628) (lf 5436448785) (lf 5436448785)) (node (lf 16040943791) (lf 9076770936559321677832) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 11275624520) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 7895990176750040891422) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568621101266) (lf 738675561106538518) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153056760913526968) (lf 7969876223440722624526) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 711652314142883974) (lf 963886881576763476) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548459) (lf 14228455508) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1130504672680280102) (lf 6241755165) (lf 6241755165)) (node (lf 3473695) (lf 15570108464) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 9445831973799331790956) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 6420169582758764707864) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7047028805) (lf 963886874261880908) (lf 7047028805) (lf 7047028805)) (node (lf 7986815079) (lf 76974940848136) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 734172511369134104) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 11275567132) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 1130537656284774412) (lf 14430150867) (lf 14430150867)) (node (lf 140753462198480) (lf 9445408582657800060940) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14161207443) (lf 107213927055404) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 954849988058873886) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287234073) (lf 1130537656955863062) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105537) (lf 1062930883168043028) (lf 2105537) (lf 2105537))) (node (node (lf 48932092846089) (lf 684626313297985552) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 7896071249239915102252) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 114359611818032) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 134153572876356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 3154436103) (lf 86871619387416) (lf 3154436103) (lf 3154436103)) (node (lf 57730333745161) (lf 738675560167014408) (lf 57730333745161) (lf 57730333745161)) (node (lf 197919140266084) (lf 8559964864919107715080) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3154239499) (lf 1008913529116033048) (lf 3154239499) (lf 3154239499)) (node (lf 61026184060967) (lf 7822284264148849655836) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632900) (lf 936833944174329870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662549) (lf 8707610877302113878028) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670547) (lf 98966985867316) (lf 117108525670547) (lf 117108525670547)) (node (lf 7986274327) (lf 954857690277511212) (lf 7986274327) (lf 7986274327)) (node (lf 761939) (lf 16846094424) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 134150485868566) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850667668) (lf 7822131135164449013776) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532543) (lf 864786791067549742) (lf 532543) (lf 532543)) (node (lf 1013431976714764496) (lf 1130533261190987832) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408183) (lf 140753058660456) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1044942872669356080) (lf 1597573)) (node (lf 846763051944411276) (lf 783705504831881232) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 963869282075738164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130531063778312272) (lf 1925283) (lf 1925283))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 828755251310133384) (lf 7822284261949826400280) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449747531) (lf 698139315498287116) (lf 7449747531) (lf 7449747531)) (node (lf 1941613) (lf 7969822176946659196936) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 878307491057238046) (lf 44531361898505) (lf 44531361898505)) (node (lf 434227) (lf 11275583518) (lf 434227) (lf 434227)) (node (lf 9003002018649834291348) (lf 1130522263658627092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577667257) (lf 9529851918) (lf 16577667257) (lf 16577667257))) (node (node (lf 47830836387863) (lf 13086851144) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845361676440) (lf 12886278208) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056395) (lf 1130511269615927332) (lf 2056395) (lf 2056395)) (node (lf 3408153) (lf 11140464678) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 9445669822222513602628) (lf 1409392645)) (node (lf 999903581552459918) (lf 79169938063376) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940565911115702276) (lf 12885524544) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443580645) (lf 1071984265065775208) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 783715955024183312) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 711654507863588892) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 936833944040112140) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936173) (lf 9445795890026731372552) (lf 17248936173) (lf 17248936173))) (node (node (lf 79724123619464) (lf 123158389915744) (lf 79724123619464) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 810734799177547806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568621101206) (lf 828744798566572054) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153055660596461752) (lf 7674521155976508391444) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 963857191877664902) (lf 14228676692) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564843) (lf 6641611587432091074604) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 1130517866820010022) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 17180917808) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 95119098552453) (lf 7895909108658213191704) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436416009) (lf 117661971955796) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 78074452492296) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293082253) (lf 878296495538143256) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884109) (lf 774704902646890524) (lf 130304812884109) (lf 130304812884109)) (node (lf 16309182611) (lf 698140415144149006) (lf 16309182611) (lf 16309182611)) (node (lf 7852679251) (lf 101164465455116) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465171) (lf 11544059948) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 963857187447865374) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 11141341222) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 7969876226739257507860) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560988168) (lf 6641530507245635469328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094074909) (lf 954857684640268332) (lf 4094074909) (lf 4094074909)) (node (lf 12987084341976450695256) (lf 127553751547952) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3457327) (lf 127557308317776) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 127004935774343) (lf 963862689435271192) (lf 127004935774343) (lf 127004935774343)) (node (lf 614411) (lf 1130504670667014152) (lf 614411) (lf 614411)) (node (lf 197919140249672) (lf 107761266884616) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 87420906365063) (lf 734173611149213724) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 85767007830044) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726246480931749908) (lf 1062934733740933134) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 7674674273965792755724) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525703317) (lf 1008905283517022260) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544167936022) (lf 864786797241565230) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 680011) (lf 16846258284) (lf 680011) (lf 680011)) (node (lf 3260681) (lf 7674674279463350894614) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 783718703803252752) (lf 1269787) (lf 1269787)) (node (lf 516127) (lf 105564793733166) (lf 516127) (lf 516127)) (node (lf 1153045214430691536) (lf 936856485035114564) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391803) (lf 135255903092846) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1044953867785797680) (lf 1597575)) (node (lf 8117414155484147122316) (lf 95667175669776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441906360) (lf 1008905279020564532) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069))) (node (node (lf 756688309946753158) (lf 3416479) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1044936279962468488) (lf 954846689523990552) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 614415) (lf 10403020812) (lf 614415) (lf 614415)) (node (lf 7315497005) (lf 8560172030501967134728) (lf 7315497005) (lf 7315497005))) (node (node (lf 44533509398541) (lf 10940039198) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308936883) (lf 774706002158518302) (lf 16308936883) (lf 16308936883)) (node (lf 7986683991) (lf 1130533258775068692) (lf 7986683991) (lf 7986683991)) (node (lf 16443580633) (lf 118756785979406) (lf 16443580633) (lf 16443580633))) (node (node (lf 5838725143) (lf 1597512) (lf 5838725143) (lf 5838725143)) (node (lf 516147) (lf 123156577386568) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 1062939682415673380) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 127554489745446) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 9445795923012080205892) (lf 4630683653)) (node (lf 352291) (lf 954842291477512208) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 8265105220901695832128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 1071986464089030764) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559941) (lf 89619861962768) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538393350181) (lf 86871887822876) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206673) (lf 1044920335097200652) (lf 15101206673) (lf 15101206673)) (node (lf 17248936145) (lf 7231763265011608305676) (lf 17248936145) (lf 17248936145))) (node (node (lf 114358941221000) (lf 878297596391964716) (lf 114358941221000) (lf 114358941221000)) (node (lf 93091568025198314593222676) (lf 98966650126366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106603593) (lf 936833944711200790) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711438234930479196) (lf 114359142055956) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 31337759301653) (lf 15033720928) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 8264925065921484406828) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 1062940781927301158) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 127555697705016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 73735) (lf 3473761) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 6420178589958019465240) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 2056219) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 81372987424776) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 864780748853870616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763674252) (lf 8264925057125391384604) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972369429) (lf 738675560569667598) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 127552744914956) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 95668450951214) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 8265105202209998159902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 2056240) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 9445831925420820168724) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507029) (lf 85771570872336) (lf 119307280507029) (lf 119307280507029)) (node (lf 499741) (lf 963864884029259820) (lf 499741) (lf 499741)) (node (lf 123710025179345) (lf 130852286480432) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 140751448047696) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3244397) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035920284480454790) (lf 774702703892070424) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 1130517864806744072) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908965) (lf 134149546344456) (lf 1908965) (lf 1908965))) (node (node (lf 96217938911367) (lf 864780749122306076) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 963856087936237596) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 1130538755930636302) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 7969876222341210996748) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 105564055601216) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543129) (lf 1008901985317683246) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 16509747227) (lf 1827037) (lf 1827037)) (node (lf 3457291) (lf 7674728322658879438870) (lf 3457291) (lf 3457291))) (node (node (lf 221195) (lf 92368641032208) (lf 221195) (lf 221195)) (node (lf 12819226783) (lf 1008901980485681198) (lf 12819226783) (lf 12819226783)) (node (lf 13060808272824844976162) (lf 1044942876092203076) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3375425) (lf 8781397866791225835556) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335443) (lf 3440973) (lf 7674728341350577111096) (lf 1335443)) (node (lf 10551960982613777399830) (lf 7822230214356251344912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 117659824472116) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1130538760359821392) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 3154468875) (lf 116558433779736) (lf 3154468875) (lf 3154468875)) (node (lf 12322920488879407054862) (lf 747682759690207244) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 130307833233580) (lf 9445669789237164769288) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 82209907429028706310520840) (lf 95668787241006) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339638579221) (lf 6641611579735509680158) (lf 31339638579221) (lf 31339638579221)) (node (lf 7986667543) (lf 1130537656821645332) (lf 7986667543) (lf 7986667543)) (node (lf 17248886969) (lf 135249460641806) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171548823) (lf 123156241842252) (lf 118208171548823) (lf 118208171548823)) (node (lf 352283) (lf 123156577386572) (lf 352283) (lf 352283)) (node (lf 6241820749) (lf 1098968479434702884) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 12348489776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 9445777915210640457808) (lf 11074084997)) (node (lf 1400995) (lf 116557896908816) (lf 1400995) (lf 1400995)) (node (lf 712711) (lf 622664) (lf 712711) (lf 712711)) (node (lf 15369543845) (lf 1099009161364930670) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 1008895936393117712) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 92369446305820) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718215763) (lf 1130533258238197772) (lf 7718215763) (lf 7718215763)) (node (lf 17248886993) (lf 666609713886167052) (lf 17248886993) (lf 17248886993))) (node (node (lf 10134659219) (lf 878307491996762156) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 7896071241543333707806) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106505241) (lf 1130531059885998102) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711431637323710524) (lf 134150351650836) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 48932092846103) (lf 6420151563962208682000) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056347) (lf 7822230229749414133804) (lf 2056347) (lf 2056347)) (node (lf 778271) (lf 1130538757541249062) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 118760409858116) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 2617434119) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 711652309108768792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 1130481580922486792) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 9445399573259522048008) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 89620398833688) (lf 1171471) (lf 1171471)) (node (lf 26941189349415) (lf 810733699934355484) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972254741) (lf 85221681004558) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679253) (lf 6125057699778824273932) (lf 7852679253) (lf 7852679253))) (node (node (lf 86321931657363) (lf 1008901984982138926) (lf 86321931657363) (lf 86321931657363)) (node (lf 7986421799) (lf 810742502201393196) (lf 7986421799) (lf 7986421799)) (node (lf 14564368537) (lf 16845930564) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 107762206408726) (lf 3416479) (lf 3416479))) (node (node (lf 119307280490633) (lf 6641539514444890226704) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058221) (lf 123156845821996) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 1130511270958104632) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473717) (lf 140751984918616) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205143287027277828) (lf 3482023) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 128104447402149) (lf 7084333434206809341976) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 1062934733338279944) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 9445471630853560107016) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206245908618) (lf 89620667269148) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1071961176664260750) (lf 117658213859356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 1130493676355878932) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896681) (lf 8707836057283482812428) (lf 16577896681) (lf 16577896681))) (node (node (lf 6641530511650192507012) (lf 954870336271843392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 954862088324022324) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 17181925504) (lf 1810587) (lf 1810587)) (node (lf 3440913) (lf 11006246948) (lf 3440913) (lf 3440913))) (node (node (lf 1269899) (lf 6641602564839673528336) (lf 1269899) (lf 1269899)) (node (lf 70922862567473) (lf 117659421818926) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876163) (lf 1071964473856475204) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 7969930279830390702118) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p34608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5a27ac4f50b2521d64488874a33f010431888950abe02528cec62709ca1b928c2c2bd0c4611fc8c2519b8f720c2a8ccc10305ba0c2a8cbc019020546560ef9193807a02528c8c63109fa45ea3f6c8a10fda0e828c7c13b0372137c01b815ca2f308d48bc518d83be00f4048450f83a60252285c50b0af2143a8c5c0ed004510de20c8436a31316bc10851878b12160c29347d1876a0be23dcc7d10f71460620c9180a30b19fc34c518385ba03f28c0c0470869221e02b865090c3224443085f6901b08f413b475b8eb6203203fc88f110d01f603e800100fd45fe016842ca2fb0754865517b883245ea445c7970f45201e44588068417082c0c3517b809610da86ac65921a945e61728268a2ef0b7408146518ca2145c220486f90ca19a23dfc86f0f7d45d68518812a2e7196c37d85258c161aaa291c5250a46164a8b8d0fb10c945be17382688a5f189c26e842c8a5b14b42c0852ea2db131c295516b8da218ec30a516989be10b28b3c63b09f62252834c41920d121be3fa886f0ccd4596328851f0881458e8a1916180ae21b48afc07b22bb213c3b8515b83b6019c04a51598076049c89450f1846643c28abc00b000e069a8aac00703510d5e146809686a70d5c1d28352a2a716ac2e085e6a2a305bc2d78508911317dc37a8861112222228a7c743175906be0d78f3303863ed20d7c1c1038e3ce20d5c1af002606aa8a6ce571cee0cb4734514b8476011412d514987d616e42b451478b4a02f48718697058a451644d87c790fe1f1a3e5c8030f95450e324866aa28318fc131513f89ee164a89ec0a301a508be1d483a30b8608ba89dc13f035144e63a285eca26f1fd44374249846600c415f8248a26b04fc0c247b78cd608cc15f80310f6d44ce1c491318e8e0262897c6ab0d8944b605180fca257028c07c51298146035a840c1fb2102164a13cc23d0cbe09e2893c3f3215510e620c85ab087117be1c480988bdb17bc2bb85ec8fd322343f45125883218ec21c85af0a06412a891c2d305b60a9406a421583f20852890c3890819447e2e185e6a23b028c06a511b83fe07e406a5119814603ea88bc23f054a008a88ac3f30819444e00a86149107018c220487d90fa220a888c23d0cba1852268c1010ed1051e0a3852309a1443e140865d00d209d2886c0650265442e03c87af8f5e222e448876a90d321a43eac88b0fa944263348269220f040443247d1911e1f42408c811111e1da2882cdeb064e347a881c899106b223441a48958832010421b440587d210123afc8950ebe214c2e751018792101a87fc59b0e6d43f63d690fb911e204287cc233049143de0338090a1eb0a4414c826b012143ce30e8457085543c6193861f006a092a877c61d08b619aa876c13f030143ae2348599090503760cf85c50461036606c800901b943a625981208ad315a42e750e783e60fbc0c6821ea1cb07cc1f880e9044143361f490cca1c70f5434b873ca1c30f2c2cd85b521bf17442b4c4090917216442d87fe845b07ec1164485890a15a424544178b2e15042e5418983e2173c27082048307060c0058188882b08ec01f863d068a0a1c1304099882e0e8c20a40978132001c04b50dd809610ca3a9c76b0ea300143a98750a1b71a2423950d9814a035a3c8c88d0f21435e3188430a1ab08f41418276a1a7187c12450d18c8a19b2867c6ef0e5543361e58408a19704fc0d647eb90fa1faa864c4190476013401150c7a18a19aa442c2a305a11e2644887888eb71d6c4424cf399ea33cc2c950c5a17e219a861c63f009a10d2860c84f101942fe44887ae94d30dcc53450bd827e42ee024834b03091ede43782490ebb1d743db40ab83fe02aa420c87d108142be12780228ecf1eac2e8876710b91e8685787a0a1731d8c3d350b78cbe09da85ac23d04f142ce09f81a6a0a716b482950b187c6084a857c8a110a142b60bc8167004505ce0b18173004542ae15182fe842716bc10950a987ba104a853c8090ef7222c3bd50a587120e2c539509f83f2427a413c8a1104d202e0ae880b0f1721f43c54877911621da3f1c7670fc5428e448880690571e5c42947638ec620aa3e2c8970f89428683088528ec31d8441e509f87ba085284ec80d109e1ed241fc807112220fa84dc7dd111a1e6284cc8071122219a84bc1fb03fe03ea84ac7dd111a2262849c2a305f542463ce889ca0af02b4347908c86ff0dfc82b508f847e09041e0508d85460b5a837c3e720dd422e83b8406a1131d8c3c08120a10f1fe43cbc8970f2d1e0e83b84048ecb1d943c15085849a420e1ef82d0a103051c11647db912e1f6a83fc41b083a164a83ec4bd0a4141ee15183df078141e60f885a9040941de83087f8a0eb0f840b6904aa0e703a44f15071842a08441f08184a0df0c3c1b6506d8b521cea835c17503d941a631d843690bf1eb4080c88f0f7103fe07f8011020120063b388008e9f1d3c42f85f68f9f21fc3e747cd91421f32833c13f004541960fd822ea0c7131c2845061912e225282fc7f720bb22843d047a990b61ea282dc0ad05ad41661be905787b2103282ac3df05a5414e1f182148f3b1d943ce505183e202e4103904f82421e5c44b877ca09b16dc2e8421383f205bc109504b83f2084a2eac1f10b3a0f2410245d383e616e41f5821e8acb17542b285d2a0930ddc205c3e70815) (ReplayFast.packedGroup 6 0x11bc2cf849f0ec61fc2946c63f23012236036888ca517192c335420b8086082c0c3908f20a11f0e3f687c305894a26014845d22d14a1e022825e848b0c9c12252858c520cb403a92838f5e092a92bc04924ad472e31591caa503171483246d38da60c6a93fc40106f5082e021820aa4fb01bc406527b809218f41a58260a4f3011c21952778c3e4912936c63f24d949d68f7807ca4e747bc03c52718c921154015861f24d549be016807aa3df45748f751bb8c3e19148639244a26f44dc0138051237549b60268436a4d744dc03c50d1a2ba21b486852698c3a4982933c4fd21b9499631590f9055e44a2931c6312301140e0258502a4c310b4215925f8b3e12f492ec48724b720843f8525984fe48828b7c64f22dd495e144863324ab0d0c130525186524942929c62b08554946314824aa36318ac8d8524f80f21344134524d80de4882925c44d0cd143de0ed90f6a49311ec5c8524780ca049c0519182a48b00c415c90f8a48700dc193824aa48300fc145915aa47f13ac91ec8350fe54316862866ca45b00e4223922d049521a618588690cd948ee2bb852aa4730f7c84652378336052291ac2e516e148ce03381d9012948c60349220a45f18cc12f522da17e219c8a1522b807218ac8b483272453203c3ae824aa44f1bbc28552258c5643e484e842ca447431c42152218cb2203290fc63f04c1278e51989c5031e278a90ec3af05ad486e31f825ea433019c0ec808ea42f43c490ac61f218d484e8789211a17e219c333520f8082024a906c37103cd482e27f8184a4130abc8ac52078c3e19aa8e5c039085a092c26991caa20f192c88351b780aa46da902d183240700640d651838ca6018c080918304d1480617b91ff8cba42d2446c2f7111945ae8b590e089f3219c85184a721e513d627c84f4a36b01848da51fd855618528fdc149004547e61fa8412a3ef1bbc28250a78c46027401982bd0186429c215454b8ca2145c2a551f5874e0852332c8670cc947ce1f98410a20f441c8a351f190ca450a8f7c86d0cd943be851886721dd47b630d866aa1c300cc87051eb8c4e10b28f4c193031a2d228f3c193088147965368b95031e2c1a8f1c04123c318c421a481587ba412a2a5c8151082152a8efc315029147662af84369e174764785466f886a10cc31d85088cdb19bc2f8866ca3bb170c11551db827600bc04e8750a3b3124c7c145038a0641a28ebc7590f7946c623d842aa2d742648755107a20e43aa86dc0a521b5458e875861d006e219c851842ca28f016c8d851098c9609a2875c61d0cd1438623d90f2a1a71cbc368872ca0e318dc21a506f8cf61c2c38b86db0c29414606280229143170c83248978e920262448c5ad0421223e2c08508911b197413a478b8c3a450a002c78b000906262ce818890ff11548b148718e864382431c1f920e1216e1e9905090b3192c884484f8c3219a2426c64b0cd9212e1ea9146909311448d4484780aa45e2422c41922d5210e11990d290731294875420583e2081210dc1f3043508860f98220848f08cc123424584660912125c2330495081e0f88206841307c4104420383e2080a401c37320dd088e0f98222843f07cc10f421d83e60872134c23504d104f6401813c8f57200c3d5479f90061e7a3c9c8030f251e1640187848f83216c3e0482f90b62162411c85b10711fd642d882285431fd415047738fea1dca3acc84f0eb1205e42788168eaf21fc3ab482190fe20823c0c87f0f011f7644687dc8f0f225c3c34775912e1dd240ec89710391fbe45087ee8143228405047e591421f923bcc8910ef1131644784c48e9b223c3a6468390e21a0a2fbc8630bed15d642685748fe7211c2ba47f1909215d23f7c8430ae91f0642585748f0f21142ba44c5905e13121d0c7f307411dde3f883a08eeb1fbc1d042a18f820a8209ec787027902863ba80a08eaf1ddc05040058eae00123aac75500091d363a680048eb31d64002518983f2462288fc5ad223d454e2a7915286af07841ab488788a6221a8a0c23b2281443e11e910e849318941244147883a051a06ec1fb01b9436e20d90daa1cb16fc87250dd8832437286bc41921ad414e0fc9052829307f40a446db8e621b6a13ac23d04e911ce20d8472841f07e4107421183f2084210bc1f9042d098e11d826284c308ec130425d8476097212fc23b04bd09c611e827088671064219468d8e661a3218dc2410635096e11d825a845707ec115423183f608c2114c1fb045141b61eb906c886b106421a4431883210c286ac06f21a9430e20c90c2a3ab066401151bd88b646f216dc6d10df50b5616a83a705b5474e0a581e6907f14bc41f854ca3a305fc00c80d2a39f18dc8c051cd80d209de11e865d04ed472e18e8184a393214c2e651c78af2149a884c23505ce44228e2c04122b546f601b90ef213246f241ec575107a14828e1d1070cd5470600480fc84e708f432f8272a16f08f485b51bf90a620ce44b8832a37b18748b4513fa10e100a0a1c1430b251406280913ea377041c03c51b980de09e28dbc029038601ea8dac519088145be11a916ea36715d441ec83d111a211a8d8c64b22f146be0528592a35b18743228668a357044c03c51a98c36450a8d3d099228544de3b991370cd1469689b8772a347201c03d519383ba464a8d0c4d100e91dc63b8830b109e)) (q (ReplayFast.packedGroup 6 0x98c23b8e2b051631fc089844900f21da4677c101126f45e4134917719dd11de6db80630ca610646fd8033077607bc0fc83b1088e187468a8e112182205c216842b21c211042cf8477097a16ec3c38829093e037c17282f911e602fc49b4e1180c6194c0ff81fb0f7a21b48a38269249633bc16e8e111c7704ac07c4d15883237ec22386631b6e018c0198c7f052e044c1a1834500f2345471d876b214647aa9dbc1fd03fe08f401184190bfe4edc65e8dfb00664ef46cb825f04fa09fc63f8e2b0226117c02b864924d7187493553bd883237ec15c894708f638449d586b51c554ee620c8dfb0c560ae4019891d050a31fc22493b8a75710649d58dfaa76f10649d982bb0c4a251c9db8cab00724ef465b93bf8c92111c91153bd88320aec4a393b7195611e435a8caea76f1064018847f08fa37bc9db93bb8d6a37da9dcc057253d4ede15d86250c924ed69088842a76717fc20c93b3057a251c23f8d8d04be09f413f8c711bee11544a153b383fa07e46558c9b0c46097c13d827d04fe329c62d8cb7005a117c02b86490cd2219c43690a322ba10b403d84d3036607040c08c8ea763330465e861907520eec16b8ca303fa0ec40ff8c9f05f60b9c49a82bb193643246558063088e216249ac1fd03fe24dc49a8022a75f0aec64d425d83fe07f48648cab0c8a08f412e80230bfe097c223849d04fa19a46458c5b10da00b402b915d00f24eb6082909684bb07fc0fe90c91956009401f804918b6323c22f91630cd213944368cc522ba18f49d681c1194e09ec12e53ad83fe07ec03e8777020a03ec64553ab888e250a12ec34504b94ea605f8206a74f05d41c181e8a74b0e3433e81e900920a629d1c4a50b3202fc10392bb27294e863a1859b21161cf29cfc7e90ff54e762d780a90146164c1d58214a7371674971522782fa489a0d2c1a3034a008a9ccc34b26e14e5e15482fea72b166499e53938b6a30e29c8c5c5033e08aa9c7c5c5033e08b29c6c59d27054e2e2ce93831056173a9c4c4ad0b6e4e1e2ce9383270b20ac2e8439384420b263d085ce85870b241c982c2a6d3154c9b4538387a602e410353818b722d0a9bfd02d08923a72756c45908ae3ab281ad02f1d32119481a537d89b212229bdc0ad01be04ca9bcc5a10dc61cfc88193748d0f1a1c23953778b8215542f35375897a14e427553738b4a4ad49a4536d878e0c0c9b653718c7a098a180c26b051d0bf618083af05f94dbe0b79188a6af0f849ab50e38b324bac871536d853a0b129b5c4bd0fdd4da60b78506a6cf167c92e53658b5a41d29b1c7450bd14d861f982faa6bf0a74182884aa6bb1b8c199535b87e60f741c5874908214d660368270a66f4cdc44c535782da083a980c14b26014d561f9837ea5970f4c96586e30f3e227c9a453538b4a1cf2158c2b1065d4d4603790b2a69f0e04208534d87220da29a5c7750fce0da2190c3210411425684a8330a58316ac960457186661f643f087ed104615c427553498d2e169439f53478b4a438a9a2c6e326394d0e1cb8332a68302341c6933f8cfa0a6299ec469090d4cee2b085e8a67312dc2f55337906a13aa2fbc7590bed4cd634e869b0c294cce2ad92f8a5b31d1c96c533187a21b8c39d532f849a0c541a6530f87c6033c107815f02d602040469117261d474e0c591d2a6570334995532d8ac24be2995c0c700454ca625b8136a64f18dc21b47c18f822272992d0770e794be63a292f8a64711a4240532182ea142298fc5ad20a6412c02180c902be008a98ec3d125c21cea98dc7e90f494c6631d8434a62f16b4825531187c64c4298ac4c902914c4e3cf883aa62316b4959530f819e083c16b82d102d64c32974c5bf25d14c3631c8260a6170f5c2d4868f0e794c260b68350a60f09341a7530587b64b52981c4c70a514c0636e8350a5ff033c10752fd8e8e4bb297dc38b112d4be625b85eca5ef17042ab85e8a5eb11a424f52f382ea0d42978c14b06a14bbe0428298a5db0e2c04c52eb913a20bc2e552e981d2088a85cd0b9093d4b1e1fb92c6a5cf02b4972c68f05ad4b8e0a98204a5c3425419952df876a0b4a96ec74925b14b6e0bd904aa5b30e0404c52d78b8215542f452d587e6104a969c5ad10294b463a492c886470c8c16352c18b824b02967c5bb097a496c24052cda576120a965c3cd0b3e02fc0ad8208a593156c96252c781e62282962c5ab0bd14b0e95d8208a583153c2f452bf8e9217ba95ec0f305fd4aee410879aa5731fd444e52b788e6164a95ac89b1042121a959c0cf04294ac63cb878ea55f142428292ad809641c2955c04904b5427e2d6909ea55316b410a50e9817a0384182822121d24a9e3c087a690230154229865300f6204422052a58c564912951c633241700fc12f477780a2043403a446f8382490c3d7807c86cb04fc0eb804324150d8e01c9251213a14ba106c043030e07e41068592856f08cc3b58769217e43ec87c8441056e0ac41b28363032a1ddc3a8846f0ead419e0359066a543194c134529fa48a044c885529da2ba01f20a0c141063548060369200a17713fc85d519780d6465c0d8529b8056044c8859276a533015c03d52978c96481a94ac07922ba21b48a15293880202645c251a3a34614ba8ecc633009a47628f5c4e523d54a46016887ea51f428c02a8235005a18743a8842d0856) (q (ReplayFast.packedGroup 6 0x4574060814d00e921a6089844910d12b2e30c84550c9244da3ebcdf71b520154325890c816b1ed48ae92988007044c15e825d08ee00941d483bb05ae07e41db87d7048608cc31292450f5a1ed48ae800318c2015c94f80750892113c6f78e1900960d54685832d15962ef405a814d0e99318635a825c8007189492287b10ef6044c15e802518c2030c001929f0d6a1c5c65ec44f08a63822630c02518c2012c23e8625248a1ed48ae90d709f61ad46858e090386114c94c47d784ba0af423b83a907760b5c0fe81ff0fae32f467e90c90092094c1448d011a0e11fc6ee8da906be1bfc7024d0783f22b445de857f0b1a341c0ad8bd50e2e141a683cd070e2e2f3422e8d0c9a0315fc0fc858d0a1a31845de8ad117aa1b8c0ad8d1c99fb01c4147871919fa367a65ec2bd04ba0ea41dd82d7197a1ad47c1847d16c933f639a86b31b4932f615e825d07520eec16b81fd03fe43245b28c618d6a38423ebc113057a01c412e83a907760b5c3eb888d13da1ad409847d784ba09fc3eb81ff03f621d617b81028faf097408982bd00e21ad43eb486988fe429a3ebc3a907760b5c0988f8308fa28123dcc4e5065a2efa12ec3bb07621ee417f82dd08ee0ea416b81ff03f609743eb802510d221d462d8041007e32ac6778c9b0c460c2c87c87d3a17e1f4a43ac2bd06161f4c43a90bf230a0924485c90b009a0104633490b98e200fc6c648699982320c15e80411bfe11fc5b28089140909763dc82dd08ee009412e8cef1216189487c87b10faa0c2c1dd83b1275a0bfa12ec3bb07621ee417d82ff08ee0ea416b81ff03f609743ebc10501f5097602481ff03fa432416e802503f6015c434825d18c20af418587d30fae21d48ae918500ea341c0d981b522ae34ca630c449195509760ff81fd219201e43b5876d21461f5418582bd1956323c311928923d632cc662825d0e2e32da434c2dd198237fc15e847f16ca09fc717845f10d1242e0128cef1936366c089830b0fa61f5c43a915d230a36340258cfd1216015c03a490b83fa07ec0d981b5034e349a3dcc7b91216352a49bc5b90725242e48587b91ae233bc12487b10faa24dc0ff81fb0206334a485c90b08ee1ee46b88cef004a326c62d862521f21eb40808c61193e31fe02a916e98c3326c312802521f242fc4338c61196e196485a4c618c8a1154334490b9216325a5d9c1ff03f638ea485c47700820ea41dd82d70f7235c433f8cef03fe07ec485862504921ec443b87d5230a1a6470889371c76338a49bc2e902120c2a485c04103fe07ec6c6847f17662d94174808901f2335a43cc14d0eb120b60818cf28f7335c40ff81fd219211dc01f83a907760b5c3dc882d057a21e423f8bd890f30af463888791b5209d432c8df708aa2d8a43cc2e716b91ee6024803f03fe07f4864802504a620b415e887918e2341c089890b1b520b9c327805506161ee4134490b83fe07f4864827b04fe37746fb81c10c8a11548b0884e90f30af40fc847f0c4646145d98ad1177a21e417390c1085610bc0ad8d0118c209fc22f8d10905b07fc0fd8103093a322a23bc3a907760b5c0fe83b103fe11dc49b823b04864324416890b0046365c63f82bd276633046558c9f27620bec1738cb70516316c224895898ff0eec0fc83b1197a38dc6fd8c7f05f636dc173895d017e23ca63fc64d006609f413f8c7f1c56044c2248dd380ae49aa6cbcd6d07520eec16b81ff03fa24dc11d80231216090c23b83b127660bec82c493788ee0ea41dd82d703fa0ec40ff893719de365c17d823d12a2008a6cbccef03fa07fc49a8dd320b238dc6cb82e71b6e08f401193ab277238aa82cc93503fe07ec08181fd03fe336c11e802308324ef26e9c93503fe07ec66082e90206322a677ccef275e32f2677c2b9057a365a66dccdb05d20b946dd4cdb8b22161c2bf858d19b60b9c679494783fe07ec081493787520eec16b8dd3126e328a23bc3a907760b5c23b8dd31946242c49bcd85057e07f40ff894708fe33bc6e1490b9946374c1d483bb05ae07f40ff823b219220b40118dc308fe263c22384491b9e0a2c635482d83fa07fc485447788ee0ea41dd82d7276e07f40ff882d05760af464d823b2192008c65589371c2232bc68ac443131d24de15e81ff03fa0aec64d90c91956327c1dd83b1126e0be464582e50d2e257249bc0630ca624dc62d802d089224360ff81fb0206425c16e8105249d242e12f823b0bfe008a416c3a907760b5c9db84771a2a242c4a38e110942037c35081fd076207fc0fd8943278608ec01185ff121a247413185bf08d2416424f893f105a0fac3d58220a78707f40ff93c500464f0c48e53c592364f0e35a8292a7830fac203494783fa07fc4a2894700453846708847d08f232aa708ccaf08fe37ba4a1c1fd03fe24dc9e08023128e38444a153c1928a2504708c4a31ac1242e1dd81fd076207fc0fd82f9126a4ef4011890b1c2225129dec1fb128e2434708c0e919c611fc6454d1583fe07f4677c4190046180421a49378256425a23bc3a907760b5c9db81fd03fe11dc0118601126e10d46fd49379b6e08ec6cb8cbd254a1eb408081ff03f6194c031893688ef0ea41dd82d7276e36dc65e86a103fe07ec20c8dfb0066194c03184771b2e0ae431590f919de1eb223bcdb700c6194c20c8dfb006617fc0ff81fb04be) (ReplayFast.packedGroup 6 0x326c2148151196d10a6329806303fe07ec226929710ca04048bb826881830ea40988d611aaa000c2c383b10afe10640608cab193e326c22180630ca600e42488cc10d5a1abc65b90eb10ce219485190bf020243cc42182690606129420985eb1309030621483a9077604c41688419001e35840598d55128603042f8c2b91b1910a61dd8003083235846aa83b105f210a42f88cdb0d5a1dc46d98da90c9231823b8c65305ca338c221916b19d517c64ae847b0926338a214c493191504c66b080b3192e07fc0fe823b007e008c8648d5d018311ec68a40b387760ec40ff81fb1c1202cc2f88e1501820bec081849d19cd030670480b318ea015c3ea8d551b8e32bc3eb8429077607f41d481ff047a03041688f8305721dc41418de10ef204c401184191bde1124638413180ae04c402584491bdd1de66f08d0b1c56097612e82448ee33e0c15c823d03fa161c2c681ff123a008c3b890d5216e14c469b8e1d0a3e2da23b8cf830572015c1d483b71bc204c465e87171c320d3c3b6c32916bd04c615c8079253e1dac31590bf1bde091471b40c19aaa38243eb84290cb217c41dd83b104fe09d469982fe81671de43ea80b31aaa1f5c70484290006128c3b8813108f603043b6477181661de43ea84a31aaa38246e387d70852000c0fe81ff21921ab43b685910b0e15fc2c681ff03f6015c24884931b3633cc15c810300f20b743b847d583fa07fc63390c91bb902ce05987798be2124464145f19aaa000c3eb8e090d5a10a2059c44f1aaa38243eb8429016617c23b6c4911981030624980c1191517c6001815189224162098c6ad0be102ce059813107520eec12182d1179904c66aa8e090fae10a40018131092205422f9cdff105a338a098c0571c1202cc0138d551b8e1f5c214800300f212443b5876d0ef21f54061813104fe17ca098ce091aaa07fc0fd89f7233204c2416c88d1b5117ce35685910776161c1d8857f0b1a07fc0fd82fb105917c62488dfe8167262c3b58d550572382400187d70852015c24880b302a31ab46cd40b38922428c15780270b2207f40fc85870afe16340ff90c90d5a37fc21585f10be6189c71f849318b633cc68c890d1b7609fc56080b302a1262e02b8d55004e38246e38078885307f40fc81ff03f632dc63d8e0d004e371c2278057214e302c15c8d93047643246fb8aef1316263c0598023009234440a8876b00ee06cc0da8e0482a3428c3a881510851302e65b8c7b1c1a371c8538057089e009c0fe81f903fe43146c9823b219237dc5778bcd131e008c02482571a22302c0a9815b00ee201c21450c5a14e015c227802703fe07ec2488079253e38bc3b585f10ef2030c675890d02060bdc6d950a780ae113c01381fd03fe07ec23d8df72192364c15c80790eda1f54249919919d541663568cc089a301e4268916e9c771ab40014e378096342a715cd0b03823782708c055234245ba704c7d70f7235a2702d1571a79251e17d89469bbb009c0168caa9b2f11246ae4c718c564a7a633c02b004e326a62dc04927311f5e0018c5b0d62000c62d86850fae0eec0fe83a903fe319c31b90c905a21a7a633cc6708be11946f74c6798ea115c6384c5b8fae11546cb8d5518b6320c63386450c3e484493b4d978fae07f40ff90c908aa111c6384d1d893a338a3ebcd5518c607fc0fd8d1d1b8e377401387d70c92015c6cf8f830922124c6cd8cd7121a040c17b8d8090eb367c6c647d7804e371c33181fd03fe07ec8648d971bde12442498dff19c621d43eb4dfb8c9245aa6eecdc703fa07fc6db864900ae43246558dd3805a49aa6e3c119022632ba68ecc631aaa34740898c969a3b000c3588d1d1b6e009c02b8d9f00f243446cd4db79936367e02b92709a3b000c35881fd03fe43246cf8cab198200b468e91ac9b3f07fc0fe90c91b3e37fc6cbc6491b2d367e0ff81fd219219146ae8d97804e374a699c137212d349e641849118e9216603188589a3b21b48ae8d009a1b431493b4d0780ae1102680c05700f133f630e861f1b8601346c24c8f8c8e19aa630c45722d52b4602b8a77838e01ea485ccdf093a375a434c49d19bd180e301869e8f731aec00147b78922371a23bcdc70926337a12ec7af00e902d605a8248800735546b6847707520eec16b825d000621a4568858d0afe010401e85070f720af43db847f17aa242c6308d0c9217137c6b247b78b1a15fc020803d0a0e0af44858df30f6e37bc7088117179a2f545028545010e29da3dbd3bb0c4a192422887b68187027408480c298c311145e64ad18006318a434c3a907760b5c23b825d0006318c3dc80411aba010401e803f057a11fc434847f07520edc5e684471a221c5c1aa8d0090d32f344348acb888e35a2434c041007e00f438b81f915a20ea42bf83b70b1a0d542868bbd02b62f523dcc02518b6010401f803d195633bc64d8869196e1ee435a8e110e2e323c655857f0b1a32cc28384df17a91ee66478c9b19560ea42bf83b70b1a33141aa850d0f7121a631193be8007000c64b40c180ae07fc0fd810305ee327c329890c8007097423b80250226000c02b80c10f6233ac4a382dd05ee36cc3298269121a1eec22490bf1bee09240268d928f63015c30c84552529030602b8113057a009404e8acb10d237dc026804b1b26344411982490f5a1ec43da874d0ef6)))) (q (q (ReplayFast.packedGroup 6 0x41424a802501a9125608281f903fe03540828649015a07bc0fc8047008a33f46e18d8501b20abc42187ad0f6a43ec8608441085611a42dd84a724d10ede0ca83b7020a12646eb80572236009432480ad03de07e402380451b86361424880d9055e210c3d687b521f6430424a4499820a16442c3857f0b1a043408c849919e6446c28ec007212d126632481f90932446c06c8025008e01141578d8d0c3e488a24cc64900ae02b40f7802d235a219c43290a321f612562208499092a49a21dbc195076e14746b681f903fe015c32480790ed61da48ae90a3217e43ec43684410da231c43db8843055e036a494c5bb0c9218749258929085531c62dd8649015a07bc02380451bfe366c30e9253249624a623492608da335b424e8491235a367c3688047008a21d2368c1f903fe1b4406a80db02520b347c1451d847a35b40fe81f903fe0094016802b0f6e1274368806d0046106428e88748f6f07e40ff851d1b351b460fc81ff0a3a335a268c0250da10ede0ca83bb07620bec1db8dd7093a134466f46d18056361428ec2cd01b513460fd87b7025203fa1dbc3b7032a35c402a81f903fe45bc0ae87bd055e457403c802501b50ede0ca8d6d03f207fc6cf8d81059a011406d41959ada000c0608007009e31c403683b71906065464f802700f24574436907118e906560018c7100da0edc6b68c8309a201ac0ca80271946324c6458cc110b20d7430d8ca70e0633120cac64b0006013c00380c11ada01e43b4915d020221b4884819505ce41c48758dc2832b000c027864b018201e43b490fb0ed60eec1d8806d05f601ac06f800700e235b40f781fb1a8611042dd851d032a03fc09b84a120e24a3c6ff44d18006013c0608dcf196e36cc717802709a10ede6b68685000631c4035806d009e001c0608c9b076e24a416e8c7b0006013c638806d00d632ac65b8c9f1916192488486d10202331443291ec9957000c02780c1004e01e43b48101000631c4036804f1ad244246a743b7800631c40368015002e03040388d6d03f2185431c869d19060a4c1db8abf16c602fc5c84c9b8cb6322c0138c9b1b6634f41b38e34993711549394c8b9926327c1b38cc8925331c46b686b100e207ec4944c7198e235b464d8027191612742498cc10d6232ba64dc00308aa013c0609272992f187421548478ca6211a638cceb18e235b2641c003000e31ee22a844920e237da63acdb31b7646b46d44c71893a124c71786b11c19316e0228c5a917322e463a475b8eb64672633c1d3011d316e31c82cd04bd302e84b8bb3824e000a583c0070076000a577c00308ef019423b4acb8e460d424fec0472235262e1dd83a903f207fc06a80d9008a0b4a4c2c12d0076024a4aed10b21f125661a18508928f16a41eb873c926b417c2034929826e03fa479cb7101d22c1a45cc4930ee11f4e3fc84028f171f1c3fe47718b22161c2bf858d19ce1244679475d8a7e063c69c43b79b6e32da185d2770fa60c2a0aec2e7233645ba002c00502b904c60de8519102103060018d55192e04240898cd300ca318a059c0390c561d7495240038182000c1d483bb01660edc01f82d10d621f540988d550762325c6b8877105f60a143dc878a8ee300fc6a582b91766334c08482e90ee11e2e6b48c971a9646ec6b845f18be2111c3c545f19bee11446f943b78006030435d8c9703fe07f41db8023000602cc06087d5026235541d483b111721ac435e88f3050209f420789290be20ae46c98d891b4a111c200897892531f5c49f48f3877607e41d882fb1766336c4798935017e257245cc1ff03fa0edc0118003016603043ea81311aaa0eec1d483b105a209f449488b90d620bec6ff8bb31a3924a635883bb07620bec7178bb3093a33aa45cc3bb07621ac417d8bb319b6111c4ac43b7800602cc0608d5507760ec411e86b105f62ecc66d896082630edc6aa83bb075204c411d82d1123617c4223892682630ea41dd80b3117200fc16881311aaa24a464b8d5d05722b2c5b14929807e352a45cc1ff03fa008c09889290f732b2c6ae478b888a38821dbcd6902631ee4060c003123a04c406086ad1c190306060891d0cba203405980c1047a0edc0988def0c3a32bc6aa827d1f06491485f88670be7111c3c541318166030411e83b71aaa325c098828504fa17cc6fb8d9308f600cc15c862b21f2110c3aed09d085517ce2268dfb1a1a3632099d21524ed04c64a3844d0182247435080b3047a0edc1328131092617ca098c1ff03fa030411e81310046355448e888d192e045c23d8133117104c66aa8947018202cc11e83b7123a223464b83bb075200fc168898521c2203c3ae92770261261601f85f116c5251e00180c1123a1ab4446849319d5250e2218bcc8be317c4655491d9ac212446b8490d82ae4de2416c15519f11f5e6be84011ab11f5631b804108691dc64fe808916b90ede0fe81ff0832010401140c1818205466b0849319a504c62498cd6818303041d483bb02620b446b080b31aaa000c0a884291c760edc3b8844d088637da3b8c11703f21dc43ea8089249235723eaca2f13a602fc5014779939a27dc05f89ec8ee307f40ff877100450ede0fe81ff0082008c1db877192820ae46a543b787520edc226844b264e364c71084fb09fa0ae47198d1106aa0cb449c442987760ec44a34151993e) (ReplayFast.packedGroup 6 0x386607f80e51e1d38561f3908a9c1b20042034e098dba142a702c5bd044137fe070818d043537ee3fb840290970f2c9a3884b113e0e6440084089bef1f1c9b64df3849a273c1a64def8316079a6f0c2a70d1937763d58a0e9baf0f9c2034cd387c2334a6e7c1970b7a087a6e5c3df049a273c1aa4dc782ea142a6e1c68f137226dc1838309004a30045ef869b0d3a34326ddcaa51b6f0ddc7cf4db384aa0a626d6c5a9270536a61838309175a30045ef824d1b4b0a8c82a4d9b87ce1022430c3b505b11b7e36f88609b270ddc2014d0d9a1a0eb463a4d8d817a0b126c4c5f90df536166b286c29b030f848254d6d87be09646b4c2a305a5359635386a90c2935661f890e89aab31c49874d4f806a4a1245cc4471171352e325884e9a8707e49ce4d3d87964e8269cc3d3274529de02a8a7695a3114c56840b5806202d269bc62b245934ce324924a9a5b09fc9264d2b88ae441a486c3d11219349e26393689a3b12949ca4d1987c24c2268ac3cf25c5344601392989a1b0f7c9834d0b88ce46da122c0350489340601891b099fb00e491241f7806e45a20fac05b22f104f60fa813c814307dc050475783ee1d5a150c237054132d61e98cb493770f5c4dd4cf38072494a675c0632541339e2d0933099c700dc8f54cdf83aa4d4266dc3d52691335e1f192b299a716bc96d4ccf80c24592666c3f5114133261ee821291e718e44794cc5809a486a660c28b254532f60269140996f0fd49c74cb58b4e4ea2659c5c30aba17a2657c5a7080e421c9d44caba186473c1684ca7a096085405190ac994705e410b4c9f87ae16a43cb9061040a4c048364c9b8b4205541eb820499270f1c18484029917168c9c149538b4e254a641c6ef0a1131ee1f1931e98eb31ac30a8731062e41ea638c0cf26ad31ae13686a9212524a633e892898b706342e94c0b8b6a16742e74bb3996a32cc2c94b71875e0e8c1694b0784424a9c0914aef87c2084a002c09d005e0012519c5bd031e087a509c53d0ac9283e234859f0ae9278e3779320939f0ed41d2824d05a527061ef92df069d26fe1ef8385049a4b7c98349bb8b52081a1b7c6f306dd2556036827892a702ec1034929819e0f8c1268385210a0a641da808301120d340b291169243093414c491d87360f9c201890b86b20bc2479c045059a098a45cc02d0c3a21fc324861d228600b44338865214643ec21685391a0d21d6015861f10fd21a602a91088faf428c85f91ca8f6f01a4142919e8ebb00e4315842c8be3019c09f81d3035910a68e1826882a301ac0d84025804a318c214815104eb01945d941519ada09d40a887d5076335742228d6482a310a458382750762000c3db815087630eec2c383b10b1a07ec03480670106020417c852916e247944348d2c885309d46b685870b1a1f5c00180c100ce14a4214875d1a5a372c2f8851914651d7613a87d7000603041d880690776019417c875d0852161c2c680670a5235b40fd85f110d227d404289e290d334ac1728cce8be31f542f8475d8b0e1634033852903f6283c4f78a1313ba02143ae89be88531f5c00185870b1a09d403385291ada1ab4214800300ca0ec403483bb05f2030466d8a0f0876284a3ebcb0722351ee631580390fad11de048809303c20a4213ac02518c609d423b8d610926302c669447780ca334c434827508ee0ec403483bb00ca0be4033804f160e07e40ff81fb10ea23cc3dc808301aa030243acd6d088e11346f78dad1a6e18dc44a91cf046a451c27e8caf0f76476c68547b991e6020c2c8d073141d09d658382751ada0eec1d887d50f6e1644001806900ca0be443a87b91aa921d60328cd28f7301a43dc8d4f246a0b940418a0e90d309d46b447d7a3d60cb491447b7825a446a3b8c0390c5643e2214cdd700ca21a213ac6711ada1ab435c86bb004a1dc4001842904ea446c01d8d26885310a4485842907760ec417d800303fa0ea40ff8d2719b600ec20987b7051a1f5c4a9895500451ede0fe81ff123e248401142759a4e000c1dd83b1024e0a1417f82748ee335b435686bb0d720094003877122361edc034806d11711ede3db847718d51ede1dd83b105f6349c0328cdb07520ec404184130e461f5c5b747719ada1ab41d886bb004a0eec0608c6300ca01a417c8aef19b644345078a110ee2128c70a477183f603fc24e87708b23041488d80c089a309fc62d4499802e444a24ac3b70382457c3da40259ada009424a86bb1239125601286ad1ad911be315846e876f18ac92141ef83de27040aa89ce83df056c0ab89ba804b009422a8d68804b00946b44195821a01e2012c1951ada0edc24a81ef004a00b401581f903fe036c16691cf1b1907be0fc81ff093207bc08280d483df07bc24c805700f21dac85f8d6d03f207fc06d82af059a210c3588f8283df04642688119015a428c2c881ef1ab916468e78d6c8933164424c46d18232367a2c8c0450086001c15780cd0b2242fc4218d4a8b23015c0fe81fb0ed6204c03c807b021a06cc32484410a22425c0d48ccd036a333a24cc045008e02b40fc80d9020a1264268c76b1a01126643a90a303df07bc02b864900f21da48ae90fb10da24a422044959ada07e40ff8057092a126403c876b22ba42fc43684d101b633f48a144d19ada0abc16688431b0912660fc81ff09a1125602b81f903fe)) (q (ReplayFast.packedGroup 6 0x4fae3d2879103914fa6148829900d242d29f3c29d27a54f9616287c30f9215cc9f1c7f5090d4f86183830517914a3e3fe8781251d48b60b8922ca7bf01ac0d353dd853a0b029edc55120c54f6683b8408a7af11e467953d587ea41929e9c3d519b645146c647538ea601ea8d8d1b11b594f4633e86ca92171e8c3d387750f9e242a9e7c3f506fd4e863cf93a0a79b0d6c3f653cb96ee0c145b553c98316073208dc0c90236008a9e2c4a727894f1e8438406a78b039409053c38d1e387291ac3ef24694ac695881d0a77b168c9de53bf8b460f249dec15504094eee0838e809c7738ec5c653b987be095c96f531f87be095c98f53b7801e00840c0441187ea1042101c0bb04054ece2c180c901554ec61eb8952a7474e8c3d24da99b524b6461d53af87ae41e29d6c6710e5944de26586f70dd244da9d5cf9d06be3eea9d4c5590a5941ee1eb907a9e0f063478353a38f22073a9d0c89f0e7d4e7606a82d0a73308b403590649f570f7c0bb80d1041d3e3e0479395007a083a177cf8f1e1e0bbc7d553958076023a9bcc067034d19ce3398614a6d300ec0485351a2ae019c0475349867a0f0299ec55904e54cc60a581e8a643019c0d6531f80760b42987c25913814c2600581aca60f0fd4206530180d22032971c299052201a413c51ff80d247fa950c54503a143d61c2826510f535b634e8d6c9b534a841518da9013e04145d6824d210a03441c2867d21e94a169309284a5bf0344168507d8a7241f296dc18b04614ace0c6836ca54b062c11652a1a54209346d483df013e04141c2867d10f60a64034809101a200f484283b5069938ce2d78e32a547169423e873c84e709cc138806f0a594a861e5809f154a0f9c71d8a7108061ff43c08b77172e01cc947c0e524e312ac0914da9813e49c49478aa5054604146d492a108022eb493083850cfa09348428e6d007643d2950c3cb0d1e2be439e889f2533200494bc3e7252b0ddc203528fa4e20c1c6005285812e39aa939c0e30b7e2c1a538c37714e149c66dd926b870a2eb2934c3b506a936ee04f8dbaa4c32a940398c44a4a70f2c39d524f875a4162926c559033e079a925c6ef02ea0d4a924c24d05a90956376825506a549160719088a33346644a952439116254a91ac88b1c6948b61298352a44b0ebc16c51eb8792254a04fc387013d02860238506813f028404f91eb244948a634b80bd09621084242522587ce2f7c5ad8e350f4620747108c4ca43719f436452158fee47f682e8e34a3d70fdc9c791eb188947b61f58e34a3d710ec62951e58f2e0c246e151db8cfa1b0a6e1c7f9081134361209112813f028404f82a307be34342008bad049a0b4c6558dc3188a31348ed8fb09a1b028415183df175a0934169868f0d361a7465580251f4226dc4dc8c45189a34348edc4210dde31428ead091137541ee83087970b5226ec39e89cf815a1a3c91c409f81420f7c04f81f902da26dc4dc89cf1b522eb434d869d049a31d41d6834c939f05b41e58d9b0ff241844e7409f81420f2c58085a9013e36a4347873d189a22743ce8952813f0b741f383cb013e10224dac59520e90c3639982a7078102861e5830d176e30046228bdf053a02846268cd30d2e02f46c684b118a21f2421087f5090902865ef89b501422c02186c30d18020c1c3a0914f049a41ec33e82990e5a076c7cf8fad06c23d6a186cc0107960c1c86687f920c2476c0b689ce854306748ea409f8b520f7c15787f9061a1e5c83089bb12a641b439e809f0c420a828edc3cb060e43343fc879723b6052c83c8b00a3b70c1c86687f920c20f2c4e7c9cf1759472e0328092939f0f7c12689cea11342243d3516183324c524e7c34d06a6273c36e868f0e7141ee33e824d10f64bbc13c487b8cfa093414847cd8aa6131c8a846958b521cf2150c681054221ec34c430d8ff21fdc0f88c9f061a1fb2327c3f10441123e830873c862707f418a907a862316a41eb91b104090bce07b916085e34d1c133d2b91c41046e14880690531028607283ed053a0c141ea81f10b5202e442d8dad0f2a1e6c3e687ed0f021f1c17882f306220c4c08d82c50582193c13386a3091e1a5401580a10bed470e07083f11c0946de07f8f0ea363424483651a1a6da1f1c3cd519f84ae447282cd065014641628cec16502ee008a8cdc5bf21cd441e3cd80bb220d46668438408a30b417c2045179a0be0882710c5a50d2e38828bbc3e907d62ca28b5d0cd0fee45a682e90e495430ed41d383bb21d12996550819714c945961da83a7069d458607a8022a2bf05840115081845a42040d6514183263d7289bc3170db51d6e3ad8ce2a23700a40e0887e929b252c4a6861495f316942d48af8a2270c54011510d88f23f5a885c305053a0f542d28697017a36343e487f51c39442644d9107904238723b2c7650ffd43ce17d90e105fd434682590d1042943ae0b68354a1d3423c8fe83c0976f0c1c1848bb6a1c301b440650d18086035a862c2152096010c894484b8612212a860c1151d99429e18b83c0a13b16944cf486190c20d52839c93521cd4166116906500d603f271fd05f080538ee1838b768dab1b5430a4e3780d209c271ac0e30b7e088219cc3390781220644086e49c6705ec10b4e2f860e4332715c0e5094e048a653c5af194d388605e8e1d894e4cf26c6c6971b19) (q (ReplayFast.packedGroup 6 0x27de4fb8b9113e9276e9a389daa9b7430c21890dd0c760d4aa6cd4b50865535e3188436a9ab2bb461780bb1459534e850873aa9a3282c50b83031459533e2ce85990b2e2bd2724ce491d02045c74654cd8a862e9aa5ac3e102ee011c10750c1a96a4302a65c3e11a1a0d441a7823b233953261e593c0a98f062c16454c59ce23f3c6cf8f82851f08ec14747678b721d9c10e54c3886a003430a5237862a48da301c5f90c0552ce1a194b2a9832dbc08681111ce1246e48f8303123534ae7d28fcd1f2a3f6478b8d2b1f7d457e021915e851f08f4147503ba076115474d54bf801a036aa5ec637086152ee01e915f012952e608681091c8d52de0cb82c8a6131e8410f4b6f9e1e4c247d142c98b720b2410f4339867e0ce24fbc4b5095e27da4eec9dd16dd52d6a5a8ed3022639c2a5ac1170232391a860cfa3218239aa508ca1106062812a50c4af21c52fae1828bea96c352845b054b3a1860d1428554a9a0ba439a889d08f22260f027ccc2e905ca3e62a52c82f0ba12dbe58a8b21060a27825b0cb6f29522d82800c2e905ca4002a50d4a529414f66035806503d12c0e1e593d924a527664ec8b05060e2c0a4eec9dd16220c1c4ed49dd86060c244ee54b18b720faca57c5d10f420882a56c02702261ec2a55c935044124de1f88936972312cc5c854a9860a27caa53c57902910e4e2dc83eb07255286a5089eea94b0c241838b5ca947150c51852038022480a9b9c69707aa4dcaa50c30313d9527e2d78cd685d70fc40f982eaa8071b9ca01549d996a421c930549b87d62d6aa2dc2d700924c3234ac3d70f2e41844dd8695015a516a175d05d0fca1fb410d82eb06d14aae1879470a297452c955820ea8e705bc10b4d2787de51ca3d7c5af1a4d1256016849482a301ec3d790f881f303e40a84b5781f24f7a532cb5714c94b7e5c08373171909561c28254849f093c96f549981a205ac10741079d9a39ac0838f0ea7df00249f7549783b208b2a4ac009000e03ea07cc019002603e236ad07f0daa164a18dc6d70635524e187836d87de0db2a48c2711c6e01bc0f1548f83e207cc55a548d87960dcc6738405a0ee1012979c6ef25e5522e0d0806503d5507e0c6941ea7eb07249fa821a994716bc1f180d119452c1e0708b06a2db17148b653eba7d6087aa17c30f285d52261e28332a90f0124168548586e62f82a41c8f3053152061e5873ca5c34b84a37547f8dee132c2934e879d0a1144743547d8dee1be499a547b93424da2a3cc2df06d151de2a886f0824b12c4092547582ae4dd2a39c7a50fd24acaa38c29d079a1dd28fcc3dd23f14ace1878375256551be1e8873ea8db17e431c93e88a4b1814292546b86ea0cca9cfc30f27c90dae18783e71bae4e7c1b55243a48638d2a0ac3731c7d41e6a0a9078a8d3094416a46738cf219caa33c38d28cb19f414b546382a605fc798542f879e50bca0854618036005407c545f8032004c07e545d815a0b42a2dc68f05a951661e7815326363452a2bc04302fd426e1e7941121364d72a2ad40d0ff11b6636c84cd0635514e3a09304a8a3133c36d544f8e0e513a16dc72d05b61cbaa27c7130db5513628385090dd610d2a25c73106320f02a24c01900160352a23c6e30b42055c98e544587e650b2a21c6a12861510636e873ea87f029c16b519987924662a1ed4112122339aa1dc379278e3452a1cc24f01160a62a1bd091276150d6a0b8e0ca86708ec11e8290a86311a4253849ea85f056ca02542d87b64482a15c3f528530f6c2095427856a1fb2a12c15b1d794dc61489371052d508e2d38e1ca3af018c8eb8ceaa8431d042f7541f87de1f9482e83690436099406f82f895072a0c3cc51d180864742a0bc3d7282d4dc601f9370a83b0b4c022941b8c660982a0cc6f30e59505e3cb906120f20cac836535d82b64d72870c65921c15056196906ca8271bac3975411879e168c0ad8204a81f1fe46eb540d87ae16a43cb90612819373e1f78dcea81b26ec82b873ca817195c37d521f809a487a98dc7990fba0cba1b6c1970b7a0db498d821ea8131f743d2540780ca03f2a02d09b0665500e3758614a74316a41eb93a11375500600d800d01a94ffe20e84190a094eee2918fa4a613043c7354f239dd64eec791526b93424c2406b42c5878e0b1288cc007030136de87691449b530bfc17d806d22312686008800701ad027e93589a11b5236dc4d0809ea7fb451401f834ca5e31bbc97853fba10e324a6dbcbdf154a30ec1848db694e329c45c649a193420f6488a409f813e30ea9fcc3e70805122620f848896af064c0c68b56a7ef4a9c10d53f58f221e929f9c23f047a0bea8a2c34d27da097a163d145058d4fc60329118a79709b417e52db84ee01bc17c528587de38d2853c731214d2ede021804506a509de17f827705f126866d492db279626845db838525094fbe00380fca50b041494253cb9342027c1c18b8ca5b70e044d04bb7a7960df45db528f81be4b6a930c3c7081136ee3d28a838f2207324d0ca831b761d049f8830527de30ec04f90cd188a4984947499f933e268401153db8dde16bc9ed5287a7da4a1c1a653f19b522f7a541cda91b761d1c5db8bed013e36dc54153ef8e8e36ea9f6c34d0c7a0d426ddcda901322edc6dd8c3aa7c3207441984830ade139a5dbcbb727c22fb29edc17b27b5) (ReplayFast.packedGroup 6 0x19406c80992306002404881b31daa3b3c2a6840106f62f1461192cb15c9157630c80d90f7e12842ae8acf80ca1924334886523060024567455d80ca03642ae8edf007e2b3e2b080908f7f01941048acf0f7e111c77147bf9976192c30c84470f7e3ad275bc2bb21f13ad60328ceb05ba03f4004809121ee0784762835d1dd932ee22384511ded08268618041086a10cc9078209012218ec2d5829103ba54842844acf888e114477c82091dfd126e24b84b701b23b34358849b19763adc0208435159e185c77386491d693ade2238ed0959f1864324844708a23b445678ee51d6b1efc8a34cbb888e114475b8eb9159f01042ad8432893712dc06c84a10936187c2ae864b00b619a475d8867057642fc567455d8c3e3b9c15d8649218e2b3a24dc55d1dce3aec770805b2186187477c405b80b6126a2aeceb30c320174765849b85ca10a224bc4b701b23b3435a86b10d6e48046e98eb51d92192406c84a10c3e19a4433886510d6428c85f90fb10822b3c15d8cbb1d76017422084970936157401c842d24be33ca2aec0690b8e157477c8eff008210cc04884d303661532567cbcd159e091c87c877108d2169c1e780352586120a75ac45100d2111c2ae8ef7008210d4907863b05021cba6e9c069007e09f4049455d8aba0104768455d80d202442ae84331da1082602080910aba10ca101c4b701b23b3475a84b701b21ad435884a10d42015c81e91630c9208240868ed904063b2a104c64900ae01c406c8a03145e274c4fa846907a60a4c8618dd30b4e120c77c88250f621e7c0148208840718646a5842910ca0c1487d82031105458e25b86b5208b036476b503d88aa3b5a778c63b20c53ad625b80d91d9a12dc35b86b10d6a036476b84550c9212843508ef1021a3ad476c86190cd2219487d8d0704060c241828eb305ee225c5f24eb59db2043422a86490d421864334886521f6341c1018eb504f6223475942038b762f3456784690b4e50c40f888290f2e20743c38203090612f48b14eb58576480475a4ef188aa367c4fa8a03145e3bc413d86971dc13bc622a80710532430c44b8a251de21ec40168efb08023bb2778cf0308023bc281bc747070247ca7fec3dd041d3fee32a865d052510a6325842885d70fac1e2830f08060bac3fb4f578916375a7aac15515064ef2758c3eb0b72437a757c0e3095a52c2754c7f90ffe1e5c830882f1d3306248364e898b860fd41164e7f831a439c1ba8dba9cbf00b4311842c82a30aec0a8450f80ce00f42874b7f8cfa1c1438595312a7a2dfc02580411cbe1bfc386804d06a6011c74c86bb05aa39fc7548eb11d5e3a2419482bb16bd3aa62298057208a40747aa8f010226353a74cce9908a6113c81e4e999d52112c74f4e5f9d323aa40e28e5e9d33071c0e08f549cff39fc2298ffc96ff1c2c382902f2a7a3a6401d86bb007e0b5437f870d007a0d4c385850b2a621c147fd953f16fe0c9c1948f5696ff2dfc5af82bb206d54fe80e844520293a6638587051d3140ce03692589d333a64754844920653a6622284531d3154f6385870523c23f7ca9dc4451f9540be8179033088640f2817c44b205d3fee7fd8ffcaa7324941b98922aa6f019404851ab804e46aaa9ac02b00f154ce02a80789107194c44155318e0a1c347dd552f888a407a817c445205d54b615d8246aa5714d460555298f3a1752a93c4451d0544660a5850aa08f16042f25037a06e411a41fc4dd107d410e0099118a06f410c26e9036aa4b3a8c75487351d49548e41585ccaa4316042f44ffb888a3fea8dfc5970b6a4dd48df85ccaa3f06341f782c8aa3b16b410b50638b56153c831486187be0934430551ba75e222c10f55199a2a222c519551789161592a8ac0e921714cde67386e3266d48b61e782048407169c101487b870a21ea568c02b15a138161f78e04a2c30e0c916441187ba10420b1c16322c12be62cd8af8996716ac659539b879e4e6aa28c31928a1512e1dd80250d1e0ea416b42b780c60ada902c06b2409499601c9264a0df19d483753a581164e928cec3e1233a34341aa53c787924f1a987c1fd289518be317930ea94325f4a50893eaa272e642a38a72aa23140c1a6550f87aa1ceaa86c3d3040d542e2578c26891f0f2c247524b870e492aa84c011000e036a4d3c53b0a82269a9e3d3c7040d2b560b08ad4aa0f16e42da8b58aa0b16e44f55503a1224d1aa80c3eb1465327e3cb89bb015a0f7c16b83b5193d416e64f89bb076a416a880c3eb2201193e070864ea9ff4ec456954fd8022001c06954dfa6121742a5cc5b90f2a1e5c82e8853044204442e84107820e52e472781131d65530653e854717a5528ea6f94a296df2dbca608e4f02323c52156c2ad0d1953ee1e590dea89f0c5ca2754f9a9f22e4c29a8b94a9f3150429d8ba2a9ef2e642a08ba6a9eb40c474a84471d4153ce1828bcaa9e30c1c1848bb8a9df309c2a08c34a9db05b40f654eb8032002c06b54e188fe3b4a8cfc23b29c144761ef82d3233e0b5a5dbcbb72239029e05383c09c670f8471954e980e6073a657c3d3195d528ea5189c4a9cf467482554e5815a538e1e48206a06311542249030a9c308fc1694c298b32165c61454df8a8e15044e454dd947612bc51a5237976e44a25c8c68f00492b562669236959b2b54566830715912b56184830515a9))))) (q (q (q (ReplayFast.packedGroup 6 0x37e42218e0e82bb094c01f8093012a0ef42c783ab077211ac36f815d0cfe10a490f415d8b1e0ef4129803f012611ac36f8019012a0eac1dc823b0cb646540f0815d26564a1c12d415d84a600fc04a858f077a024c23586df0cb607848ca8ebb020a1ccc39883ab077208ec05580ed0aba4d649fe93ed055e18540ae84431abd05767078dc91b5e2f1432a815d1c2d1b7e4c2812b015511ae129803f012a024c39983bd0b1e1cc41d58585076615f41dc858b0476008c09c846b0cfe2614095855d297605240ec93fd27da09dc16b861529221f5475a86df1c4637345d98df519d236c432a90010066027411a91d68dbf11146568ce51b563714684802f013a08d417291d68cff094c01f80950afa162c32d921f13c649b232dc65b088a110c705465b9be2112c6fa455d84a60ef41d5825b04c218e416b446ba2b646540a44429a2ce0d968ca81e106a10d2e33f8888868b014c0dd8ec684a7217c1298c6484df1244642865d0e66124c35582f718bd094e129834504fe35aa129c4550cda0d2c1a282530aba09bc6ab84550c92219487d8d070a2221b48ae805706ca009c9468c9886cb01ec03c81b3038206ec089928d1922432c64a434b868a094c026827b1b824a348388ca9295a379a129c45500ae0d1413d8429069637046ef8deb08d6094c12685f3005a21b48ae8079020a044c0868ca9225233821a5c42908aa19241b2802d11720d2c62c8ec50382196a1a5c61d005a11ac1a5887f117200b422a86490382315432dc5f310ce219485190fb0d06325c683859f097a13ac23485bb247911ae31e87310de2134c2f990990d050d962148e0306ca06cc0e381c1037637d46848d3509fe42f21b2c4291c061154324805708d60d94683446b9032205c3b9886d00f634444278029195a37f4684834b11e50d9628884291c060d1422a805708d634d427c8e07110e37d432d8cad0cda21b48ae807b005234241a583648cb711548f78d1089f31cc4271c65f0df511ae28c8ccf1bea1c0470344299abe0d1413d842908aa192402b802d11721a0c64b84d92352219443690fb22ba341c763807909f2356c1a2827b04fe355c0dd8113021a315c23485bb0b3e186c36e87f30fde1e1c3b0881b10a220a483e84870b9a50c437986cd0cfe1c9c3a78745013e1b8c4b644298c3611548d343459aa2217c632846b020221943dd90a31dce3b3c27190c308521cc41a2863d0de2134c32d86838c3a117c8bf465b9bea119c42644e3a1863b3c38d846b0202219477384298c9610a4333446b9dce11547738ecf08d6196c271884c8cb700b4646446b9dce196c67a84e308d635d2271c0551d9e3b9c32d8d5710da45748d5886521f645bc8a3886905ba339465680a309c60d9c69a806b1106460c288810522fa01e40148d0889c7380439987bf1c0d11ae773865b19ea219c85184290c9608d48bf86df1dce196c6ab8cf510da457401695330232219c8518055085245fc2718c97235621a416f916f0d2211ac9f1868299eb10a49454c8d8c3a1cc41a2863d0de2134c21690992515196e6ab80551dce192c767916f1dd2196c70b8119191a0d141a18e411a36186c0148cc38cd24694a994c8d80aa45bc8a38cf523de46ac03e8cc311e638e46a5886521f6220c0c98d4500d6015447980a31c7243246a5813f10da346c8ae802900f1196e773866d1dce3b3c02a91471dd2157432d886905ba47bc77683672356219487d88831a1614441c28ee71d9e0a2477b8ee1191a3b9424d4ef79a763b9464a4ee18512217c2c283b300d6465c8be8ee1020a41648604ee180f200a47708d0f1dcb23cc7724eed80aa46ac67b8e1f1996046403c807d005206cc690834311e63fac6a5886521f6220c28881931a9201ac8654ee980aa45bc774886d22ba46ac7768ecf077a0eac358928d05ae0e1465e4d0b9106144432591b51a16221c6a48d2119ee01ac8be4eed8c7e46046614ee98cda3b9e76782891ad53b9639086ca9dc7044c0ae4ee1804e00a46484edf804e045403c4ecf90be5192765c47f08553b1e22f926e9d8b18749484ec39c46115463c445b88b637d422b8e0a88c311446f1445b88b611846f84eb99ab634941ae8d50959f186c333485f90be3ae45674ec18df2149a75cceb9088e357a75dc44d088e37c275cc03f0c7e10d275ac44708a237d265dc4511acd2b3e1458d6a90bf32ec145885f020209f46da8dd121f6018c675888322de0b74567851122e638c265dc64910be355c65d8eb5159e43ec080916f0e623ae437d865b1ae53ae62888440959f0a1c5674eb584fa354265dc27d00c635425e2c0631b5d2b3e6ad835f1af5217e14588650cda35aa3dfc65b0d55157639987310476106431f8614884f188426e8479084d15363ea8e24893736c46e6914719d1125e6fc844918f910a630e861b1c05082632981f510be1dc2101c6b5040612dc8224203840612dc06c82091c8d0dee0318428841312dc06c8ecd0d6a1ac435b85c7092e126c03282090f7e15347818ee71df21874567837a8a9b03643df8065041218642a68ee91df6192403184290cd20b74433886501fa428c87d8009012215745678f008abb07dc8da8ec103a63b1a2a6c61901b21efc2e3855d1d960dee06c864b0cd2219443587eb10820dec87d864b00ca460c004809103b23b548da8ec286f7) (ReplayFast.packedGroup 6 0x35f42228d0b1fbd030e67484191abe3f2c6ae844b1a963efa019c9970c0e10646e8836100663ef47e0845508a239bc7df80c3085e1594429879720c24ebc83689470dba08cc0f081db1f623d7c1ae8f932602106401989971ba20d847e08451085e15944298797275e11547378fbf1f7a030c830894720da1b7411981e11f62076c7af835d1f260cac0a5827d1f421a541a982bd127508ce347802f029602b420c8017001e024404a812b1f423c4c15e805d013a202c1198759029e053446a8861119d08ce11a8233101110be06180330832265c6e883611f8211547378fbd002e003c451842f118204ac7d08f1300ba02743bd809511ce202c27f8f35005e21e227fc00f002e265c20c80331ba20d847e084551cde11447df842f11821dec04a8971018602b410093b709fe2532405c7bd0f6a451c93b88099f2609f47c0477b811a24ba217c0330832265c6e883611f8211447df84551cde080418e943d13521dec2178f348ef7008400781df02fd10be0a9855f11cd030e0198419132e37441b08fc108a23efc22a8e6f1f7a005c00789bb1da21e5c3cf812d10a6227c8c680910aca41b479a81e111820cac7d84033932e37441b08017089211142238fcf1fb239d46ec8fb7006602b409689bb231a1e5c3cf8f3b10a6227c2b2906d06562302019c997088e37441b08fcf088a3f642248e751bb23edc7f38021002e003c00e8ed7006637a4061918d21ee024479d8f65036604ec7008d11282e202c21740c3932e37441b084471dae3f9c7e78fa701860af46f240c3932e111c6e88361089239d47e7812b1e323e9c7f38ed71bd200cc2228021002e003c00e80c30ef620242178e0190a615944cf442fa0c234448368627085d37a623f8de58d7a3f826ecc017001e07840488095025a04ac14382811f4e3b5c78c8f871f2e0ae410443619bb2003c22484451bca3f7c73d8b7f0e463fd47dd8de922b60d847b54de9850a4eaa6f2cdd9088a1c7435f8fcc9bb310647e586bf1f7937464cb84191afa36f438e844308963efa6dec419088611347e04d7d8832110c7e5494d8c1a181c2ff8021002e003c308801d133e35f444e879d275e32d40a5894d07be093493490849afb183430385ff0c22251c9a3868f2492253268dcd1b275d2206a818cb48d9f35f49d844c58d9e13144404db5846e08e43ba4d6187b240da685cd0b1ac2358c6a58fd69afb02ec9664ce99afa33a420c85db0bc2357c6ae907e9afb10647de4d4b8bbe176483f4d3f87b2104a69ac5b70b9d2306460809f12e134c623d847919d9346e84889469a231e5c83093af09ca41b2188c6dd02960c42685c5e31afa178c2eb85dd1afe41fa67ac68f015a33b68ea894689bf137426f831099d310647e54ce1815a4e821a2c45f0c3a0d120a8c62502a1337635d82d49587055c0a98ac299a301a48c94ca980a632a2661d0fb23cd257602b802b12b932a601581bb00f53256147892499231394671832b101532361ee92d4990b170c2f44c739f4a39cc0868f16816711ec059483d8c4620f25e2cbc51fb211347e64c67972a317e28c85171ed113862708f3509ba3cfa270c4e109be3f1a62cc4931e3d315e3128eb698ab157c2854bc5889611447e74acb8b56179a4f1c0390859256632f872a91e746d4698488987ae422c4a3487f8dde0d4242fc4911c61213e2488dd8909b192c08c8cc286cf0d9c6bd4427884e428c433884e8eb7019c633452fa1de14ba332c61d19c61d6c85185f50cc920f60198eca905301a490c812b04ee38da3dfc5110be11d3e8a78b8e868b219c432886d214643ec8ae8649005a45fc1a28d07085612f42dd84690b3e20f2380c0570052070403d467f97261b8c5be42538016001c0d6415d82ba094c5cc465580924952284cd73093a3352214c429089e11246f8442998ee110c639415d88521954129921f24da0574284919118ca114c6b3465582ba157663284491abd14261d5857d0772162c3778acb0a1110a62148d6a88d711542238c72885305741b2c45518c90966226845518ed05761298259243e00fca0d815d00ce01a420a855d025a025c6af8447088a388c0f08364882b3aec214425982ba09648618ebb002e1ccc398823b085218cc1bfc6710c29096612983bd0756096404b812d06fe111c6af8cc50faa0b5a1bfc15d00ca01a4033825904a6025c09683bd002e1ccc39883ab0476105469f8cc10c660b5c30a87d50cae195469a844506fe1c8c69d44158e661cc411d84151b6a337431986150caa12746de44158e661cc411d841519da18cc30a865706ce33da20ac7330e6208ec6b586330c2a195424e8d7284b30574033806904b21144223841506e219fc1ae83ab077234ec2358d348cff0eac1dc8db11b5611ae0ef846a882b0eac1dc841503c2077c6ef846ba2ce0d4220ac57d0b163ad4230926d082a256212cc15d00ca019c03482591ad6195c32a838706ff0dfc6a2849d19a10dfe1bf8cdd06ba33821bfc37f1b4e0d846df437f893a0d746f443659a7e36d41ae8de484b30ecc1de815d00ca01a417c8081002e094c39987310476185431982591ba20dfc5b0415d807e094c1de83ab012a057420c85ff04be0984235898505ae0d9475a86bb1c4611146fc4365812a0eac1dc83650e2e35ac22384191abd11ae1d583b90cb63aec1b287170853)) (q (ReplayFast.packedGroup 6 0xfcc84942ef9f320bba8f3c7472431254606782d091c314cc2ed8950919f238487188cea3ab0e2499f51b3802e003c04844118e8e10427e9c5b513653c567e9849d1e2946a624b849109263c7284cc59b095a174283ec74723f13bd60ae8f83057637226cbc3bd2351240e2d689028abb10642ae8d9720fd3b5e4d48021001e15842ad81808c231c8c04c46078ab6061224bc60d0c0e18444dc8ed7092e1d2c8f744979dae18444dc85ad03f241f483f8ef521321d042f58497132d426630883b1876226e283ec6111372170484c8611137226a42ad85c30b823bd477e50398b4212f40ab9336892f18444dc8017001e106435a84b70122125a7bec55b1351240e4d4855511fa10ec4814f77a36641f277ec9a5136626bc476887f12313b5e30889b91dea26a420c855b276e269448489af132e3b5c476499d934a128c4cb498f933a10ec4c74ef58c2226e4685c561135125e61ee874125a925464c9854311b9239e3a38c8c918b0234a33466591ce25e2308c6111a1619943a091e68ccb342c8eb89a5094a342c4628efd12121ab43478741134a16643088021002e106477a80bf12a250ac48c85b907ae4bb447681a721ce06341f787a32a363ddc7be906102a6111c332873e9dfb1d0430685ff001e0f74854869f075e026406782d107120e041304ef59a161d04007801d12123bd406d942b123216e44dd92ed0f2a52a44764ef58c223b4a462cd0b134a1844007801d118a12cc81c86ad23ae3bf410080bb01aa3bd277ec3fb0e82008400b841912124a048fc92ed034e23b40c68f7723aa3df277ac61120721ab44d288c50966106477a8efd23ab111c4cb50399a16475c4d288c50966342c308800f0832007481c80d523a940e64d288c5096608041fd88c50e82008400b86cb23f24a04976867d11da069c4cb809700e606347314d0b8c22342c35990c9132d342e4d284a51fae18462db925513121844358859b24be40e4429885d20c2200468583e713120f2c39d84070dba0dc44e0824d126540e625085d092eb25d467389ae8c2349bc92f86b70bfe184420c89a512ea3b3c4cb86f1135e10843719038a51b214c826526fa4de23b492f84a10b360f2c8c9897506f2375c3fc87ff20c220bc9298ce70aca1b744d7853322c54a064c4890923f22462937d25f0d6e183430389890d564b541ee9192a4d338049cd525fa3ae495635b9218a47b171c25c52338e82475c90cc5ef126547be64686aa885f03cc21751e78d9619f449951d78e86262276bc1551dad47567de94e11fa146a60ae82d29d5b3ab481a4d978832365a24bc46b092d469e9c28cb4a34b0f4c15e8206a32700cc484517382ba0ef41d582d2a2cf422411051638b5e4ffa87cc3cb0ad143be2ce8f02a197540482f93c0a19336f420c8fbd088e3f3a85ec1551e593ac62ce83c91d6142e6a919410a13342644c04e238832388c7e54ee787c63b9a84cc43b12f13a4e22a8e92a1230f9c438508b88323ef42248e70a08b4ef40aa92b090af208442b503d90ba40de4008e40a063166c816502f815a3472816c74324a5402e26c87eea003122c2034fa7894a17426cbcd9718c5127e350849e9f2f21447c9d05d1b9d3e1e78090e490b7167442d4f8182ae39fa781c5cd10564e6a780c7a10b993bfe38686ca9df71294254898e9df352a43ca4ef7a1ca11a407484a521712c1e1f88b069ddb16bc2a885049dd3069c2964dc78dde157c6e34ee7819e4232772d4111dc34c4c2754ed788423cd2706d31d113e0e5c7064ed18dc63cfa767c55f13513b2e2108fbc89c3138479c4ddd87b20e04983487f8b7e07cc25e8ddd2a01103e20783ad10fd0df61be80989d8f16bc2864ec5889239d275bc38b03d91e0e1e8878319cd39061e592969c6f16dc25290e29c630fd49a74e2386c2111c7f34e07870a09341a94e01905615926f4c853103a4c8a6f2c74125d9376634b8d389ba3214c6aed06119cd344614582608b0f161c2f44d0b934a4d1c4a849a98bb6265a4d3c6f10e5d1dee2e085288bb71dec2ed874725da005c00785ef012925c61fa92808ef71dec4c448c1875e0b423bdc77b0e822304225897113520d844d349a9918211444b8877b08321afc7e04971888a23023bdc8c112e23444685877b1351352e7d884011f411dee2ed80172326003c91980931182106438c870d096e142c296877a9a2323042ed89a9051a342e222841908a23f024d4c9a911821064a9d4ce98b8626c62d685e8935323044d48419088a3ec24d4c401083211147d049719182111420c902f1182176c4d389a912e2003c00b85db1182106491991930e321c34296850b0bda1dea4d4c9a708320a344b8c9710802112c80549a788321144225902c92e31064225952e918324cc33e88c0929b0aec3b8492f87ee4e3a473c97d084225fa46ac5772095230620c8fbf088e3f62451c449201921e62299030901711142288e9690130f6c8f9477b934e26c429b89a88eb310ec61c45db8832176c2efc453088a39ba2edc4190bb33efc2248e7289ff16e41f794de885f0fdc832441b89223fba1d8c0c3132d08ce0fc88fc8187106406140338832265c01980c38186106c11983b10886342a20dc44708860d846b542338466030c20d841d085e13fc2ec85df0b2513fe2218361178910be20d841d0bb617842c942338186) (q (ReplayFast.packedGroup 6 0x220c027838d1b06233c93b8ca088af05741498c790a2e2e5203fcd5700b623b46bf815d0e12115c3358c691912187c32385910e2a1c848a18c8718f22194366851700fe1bd2335c4551afe1c24390815d1a9a35ec6b3861f110e45c4647459188a2240a22bc7090502334422b8591012e07846bd8d6719f6357c32391bc8b230a04034898508ae0ef41d9812b0b22443c08887211d69164635b82fe88af003c1408cd100d208f41de858f07660ee42c58041241e20a436f91fa884f51c43fc437b82ba187c30d8da084df4a2c33586471b7d016e6ab842704de0104838805a822324246b98d6b2376326202dc42704de0104088805b0502334404a81e10cd9016e33788ed084e242422b805b05ba2f4c15d8e2d1b72187c1bd405b91da109c1378909022219bc02084570f621644249805a8f63186422d8bcd1ade358c23e8c988b2333c415d8bd2822319bc476826f12120ef42c283b300d2019c032823105f22e640418cd500b604442c8405b9c1e36bc30f805a8cdf35fc4768721178919b62be858b0cdd18662c283b3024e23e2137c42708ae23b46bf815d0a5e18641378f831b2a31a42328b630d8a0a4c249890f19b109be0ae87b104b22d8c149866d10ce42fc421802b04de31da42fc649240d1ec67078e2d18fa046431286d1889e257230cc52f08ae1abc30c885f1c1d186612c8bd28a5f057429791cf0d5e18647c184911b39186615c8cb919621b4462e452f82ba14bc46e81190c3236646cf8e2c8c33003c46e811908b6011c0ae82bb1b2a119430c8d330c92015c3d8886510da1244014915d11c2124c67f807d19b2028c4878293124e330c8338d28921f1ccc32e82f785ee1aaa46ec15d18d20aec640452f9dea384a22dc15d08b623746cc445b85760ae465f445782ba0ef41d582d1239e365a213c8ed1ad6109c6bf815d0e66115c7c18df100721abc70b86451232116c34f86351c3614bc487491982ba3e0c6f88039055e210c85f88671d7646b2487c7211c15115e2138d7f1abe1abc6b98457121305746a644578c8a115c30e8733240e219c85f8771055e1a7c31a88d91ae9240e3908c7891f30244a4b912a884f23b46bf815d084e23e438a864091f337e422d800f1bf205746c78dfd057618946f883bd07560b4c3998731179a25045b1847d0d8a18547fd8cad222245646d5805b19c9116e390845a884f23b46bf815d11f2188c48486411206243c2138f831dea00e49da4427921e057422b88fd1b42109c3908d90921f05741de83ab05a6365470782bb08f2250a481c00f02ba0ef41d582d30e661cc432186151206365470782bb08f22512481c23d0c8e192c4818daf08f22632484c7151afd240e22b845b0e1e387a47ec62300720aec91148f99c2638b422b8715001e38b40ae87330e62190471e88f90c86192c30a823d1b7123e60ae8d99007214bc3908e2491db1c7c6bf48dd857a32721b3c3671a8a23746a0484f909e3722470c15d1b3a0aec71c48dd85ce0aec5ae48d98072428c85f89e30dc6092a467c12d26d12296084830a90c700f403381d3012120b6256904c903f0fac1e4859d040e1e5ca5c8dc28ccb0de4865460d898e153c28245ff801e0b5c16980a3215d176e1da83a706990c2e15c830a8ac7003c06590508abb3d7473681b51e65125e062817e8763002c8aa423397b6150c53e40219f8613947f4401786124982007c0171372479c8eb800f004224644cb85db0ab226cc29980171372158c1f5855f135e165ca5b402180423b3c0074033895a437a010c021002e26e48f391d7232500864d48533002e26e48f391d70b3634d44299061132e35f439087130e3a43244ba8017001e41d49ab8d190aee0eb483281290971007641a881e802f342c007d1e70066003c8eb89b8801f008400b800f003a15f42c280910aba265a00ec9a90042005c007801d046617742aa89970122263c251908a803b26a40108017003a175c2e180fb1e2908ce010907f03f246cc7be855d1dae264c119882d11b900ce1d88033092e14cc2ed88fd092e14cc2ff916311c2125a2ffc6dd092e14cc2ed88dd0ac6166c8169037113d158e8f38988892f479c4c488ed0b3610a681e8d34883b390425995168833166c87c436181e60fdc855434b878a0de4203426387ee4af2061c5c5085d00864cb80211372176c06185631df648cc2888497083222944d789a5084235f41b08fc51f7a1c1c3898fc10c9a1af47e48fc70c363f0c366834a818700844dc91e723ae265c6be89970bb61544061949f0b5e334c01089b91fa6106420e87130a1a052c13185db0a66479ca504263804226e44cb85db0a661c746de856510aa1e44390800f0bfe098c467842903a20de449d90e312d110a603882991265030e48480211372479c8eb80328043265c2ed855b00423b5c06185dd120610a44ce8f36885323b40aa89ae8187265c30685c30185008630685c303f6265c2ed855b0042003c2d6886320fe0ecc4508129024e10a2306c9970bb6156c2aa91e70042005c0d48e2311b226044bf890f031e183476b90bd11f118368f38e2311b2265c2ed85551302243c0c78021002e06a42ad860d0bfe1064988893f12fa199434f86971ef1388e4cb85db0aaa156c77e40c381861d0499c4d7d9afa388a214c41908513c568d484971e290bbe06f82ee9f33) (ReplayFast.packedGroup 6 0x46bf871302061ccc398836306ce0d9488882591aad105625e837f8b424cda1b2c1031afe0004383805d00b60eac389837b02ba0ee41a7866710ce428c1b2846b16fa35d46af86e30d06236463443659afe016c1d983ab02ba0ee40008713069e0ef41b2866b09fa012c21b85f921e50d96081836516f90d9e00783b306c60ee40008d7f0e2608f41de858b00d246548e682ff06ce471402081492316024a1b3c3ab0afa01a4000919500b619ac0ae83b9069e35fc08186630b1614341bf86bd06cd0dfe1d581030cc605741de82d30d8a261422d8bbf17762ef42108d5e84b3198c0ae83bd07561abc35b82d30c8209642978b6286c7003c6bf805b0206000413587310e6608f413686150e0e0a5402e83bd07660bfc1b1815d07720eac389834f009e003c08187310e6608f430a86630d8a18dc1b3c41518210d8e331815d05321c4c1bd83ab0afa04ac8c6866b20961af433386411ad2219c02090bf227a116c1238d4c852b48046bf86b71ac6124c66a40f9808210ca02ec6470c8a390a027c3671a990006007837f06c603e414a823d0206016c0ae87330e6200043248461092e13e432f8615108a185c33591430096219487d91b51a0e11046948c69009e01748dc813f03a6336417990b289f3162c2c284610a4e310a24bc29506fe00042c5815d0b0a118402d810306c603e433183ab0772125c3798527181e54443954497852a00040ae805b06c603e411e873307560ee46d1865f108a0d3c608446182ba144428b84f91b45000602d836301f205741d583b90002140c1a68c11001e016c14a80f90e621ccc11e8363000218ec30a85030b16161432f852706fe118428b8c4288c3152c6f64001801e040c02d829506c608f433187330e62000431b89590c29000602d81030c3e0a5407c866308c2379c71e864922860ca44338865217e43ec395824b0002110428884f888c305741dc83ab00b60d3c081861f052a0dfc1b180f908c219ac32491430096219c432886d217e43ec8ae8249236a356c007823d06522b446638d47190e01bc09f81d30046125c048446182ba0ee41d5805b069e03e4608437f86c603e4081805b02ba163c2c2857d0b1636446f1861f2286219c85f90f11a1e140c713837f24a2091c0188bb3239e11821b1c0f90206016c1b18df502ba364430f87311a6e450c18e837f10ce428c85f89e30ee2134c378863508c3389415d8dcc86c703e4081805b1afe24246af83630c92187c45c9143237a31bc43388651a0a190c87d88f286c70d8c23088b90c3e1cc46438d3722860c7443390a3217e278c679877109a61bc431a86971901118691583630c3e1cc43248d3722860c744338865214643ec4f191b509a6196c68f86fd0de218d4230465b9a4a190e09f81d3007a1f5a230cd171a06348432388fc81f3016c081829508c21b740ae861b08a236441bf86492422198c761815d1b22091c07c8dcc88c311842288e271d6a003c0ae8d910c3e08f439987310c76140c30a8d0f0c86484a14ac1030cb60a5422a845118f10a56081866300b6057432d82951731196e0818cbb0766016c1d5840d02ba040c3318291170a196c2878eb88cb70f2c02d815d075615f41dc834d20962df455f866b0b521b74929889f09bb200424cc3731bad0dfe6f183291c4d0d9e6ad83291ae9040e6b58d7f02061c743988d7f00b61264388815d0e660ef41d5857d0b1619bc1bf86310c5a1414169865b1b9a376c1b38c6d1b8a137422e8c0c8cb7162c2be850502ba19cc32d86df1b2236846c7845d0cfd196e2c5857d0a0a37ac32d867e8dbf1b7c15d8e251bfa38f422e83628dbf2d8c5af83291c061174713467382ba31bc63488dd0eda321a1bfc7310e6619bc24c815d077a0eac1d986b306fe4fcc35c874705a619cc48d8c948ce754e46e0437f801e1cc4399837e8cdf003c14786728cb7378c6ef845d18dd12660ae83ab07721262081cd6b00b635fc0ae83ab0772040c24cc711069d040e6bf805b1ad6040c38e91e3001e0eac398849902ba1ccc1de857d0d721afc33b867d0ce20b4c32d850f0c2a116c825801b297d040e6bf805b0e0a040a24cc71d093119b601e8067027e06b48a9818489330c74388866b007a15f42c587050932074c09f818523c6141224cc31d02050d9e0ae8dc11b0e0ca46ed4103801e16141d9822d075610340ae8733077a1cc435986b90d7e19dc33e867121e60b4c98086150932006c0818f0b109e0d9ca9c8da68cd705743358d8b1b420cac67f465b8cb62eea335d10506520cb4682445b82ba116c6c38ca5057e375230ccaf3182250f4620459180d20a148ca454d8cb20a14980454b82ba368c1938d20893734044038ede80b7016c4768d6a88af015c229854a80b719ac02d426f80aa54d203fc091007a085a02dcd5700fe35fc02d87150e420dec2c88eb5008219240ae858f0b0a15f42c584511b2236c4333886710ca42fc080927719d6126c5d982dd00ca186207cc15d1b220aec2a68eb480b7355c03f805b11da35fc324815d0b0a0ecc2c587150e121c841bd852704de219c43290bf020243ec22b8c891b7e368c714914719d649dc8da8cf705ba332c6a4812b20b203e222bc58b0b0a149c22b858b0b0a149c137886710ca42fc87d8101199e19b46d8849b1a7604ac0ec92048cdb057428b8651172a)))) (q (q (ReplayFast.packedGroup 6 0xf1c49c48ab92de23941f38915078a22a60c685bf1269229e11e800d002a08ec383c67d18f919be2a187068c9f166c58145df8ffe20bc41642bf9e8a3afc15f8f4689cb24c4270c38916c510e62dc864e820f03cc17c40fb847e09041ed919f17220f02069c021194a003400f80d301f616b440a9333030903ee01087490bde3294006801f02fe041c07d88ca820f180400685ab0ab64b442c084350a0d03ee00f800d02fe180430986f1125a248c5618ed081a719bc0108ca50c02003400a801f0c2622c41ee817f01f6156c378809111b610dc27280d300e622a2069c00d0036034c00f817f11a6229c46389af284a238a07dc01f194a003401088b107ba05fc33787490c1e180430980fb0b8625d496885e908721a7c08388d3118e238c0ad85de820f31b44b5890102a6177a07dc015194a00843a4866f001a006c45883dd01a602641c4808f09c222ac07d810689c300843a480990712007c652800d02fe180430985c125ae4b044ba8439125a248c4658ac309c122c601087490cde3294300800d002a007c30992d5012222c42ad85550de2061421b88db035a13945508e89213e23ac45548b18c02003400a801b01fa035c21a8ccd213e17644b288b5131a23ec488895707a20fc4921466f80423294300800d002a007c11d83db0cde16b4988904b030a156c048843523aa1764493466f80423294006801f02fe19bc45d48ab994a22c445388bd115522ee1ed800d047e08ec00d939c8cdf00843a48ca50c1e1824300800d002a184c2f792f9096e19bc04a855b11b624b449188cb02ae3172010cca50c1e1804006801f0c2608ec45d85ad0042230c378818520960f8c34f85df12e6266434b88cd02ae25224ccc8df02ae26624b9cf89065a3fa22efcf3d1e7e1b8c4d986971291008645d85df194a22c498893331272183c300800d003e184c378818512d6259c21b869f0d2e008479e48bb994a1804006801f0c2605fc46186f118ea25cc45d815702a6240245dcf3f0dc626b2454c8b1115222ec0a98ed09187177c99988c293231d1467445df8c02003465285df0ab610dc00f81850c261bc408280150122236c27288eb80e623aa272c23b1cde395c8a68e7709ca25aa46dc00d003e061430086130de2236c4b2899102ae3b422efc105001a0054048860f0c121804309866f0bb2249c11e823b0cfa0a4a2ecc5df0bb132b611683f701f9329e24e8f1298db31b42704c75994a31d44714ca5993a24c2650c373191d32761c68b62992b0dc45b14c8f8d2a503a644c28f1195321e5b18922917b22f445485a907de5462640d405275d245e1f5891698fb02441494c7b99ce41dc1a54c798b56156c2f24c77a0ba466a63ac8d3118e235c4d2c6e3134931b60aa815711e931a62de818f110d317662e8449089e3d3262ece590886396a5bec1f30b7e2df2607c07325412ece62f8fdd0a3e3d8a5bec46924b92d8e33e943296bf0f3ca1d4acf959e0dd41b988d6959f234c1bb89628303003400f824104760d3c1a686ef03012a86006801b01ad06fe0df8e7293c726e47c482b91f5126e615f82bd1efd0a3e006801501220a3a4d9c9670dc626624d7c8c7017223324d4c373292526961b9942e933b02f405d8ad2932f265c7318f6f03823cba4cbc9971cb606ec7a54997836e06d47464993894a27924c7c2ff27e60bca4c4c011000e03524c2ca83275d24d649a821e9303371c861924a92ff09f498049198022001c48c497d8b4e02ec9e34975a5a21bc24b4c5a10f0d15be241856f09d125761f48303293925661f58307230a193a450c3f7114125168b48794928738d42569244928312d42b2493f831e14f4164493b87ee03cc1144933827e412a494c69711d9246e1fb888e9233170c15080ef0455243e3d0882c921314f42e74497a0ca4e6424b49038b6a1c1a47cc53d181523ce990800b21ed23b61e59325081123861e480b923ca54323afc75f19cd23761c381e691b31a3c82a48cfa0ba174a447c5c31142003c116488787d6213e6dd821e908b16b496b482982aa3b82403d51521c9168e2d1815b1dc91f5e0518043001d1ec6832876d874608520cac6850d3d014602881948e2b3f5478f810f1cf11c1e2cb85ce800b4ebc00289ba8dfb1d1490d46f5a592156c44746df8b724c242e6467f825244a2339c0a508e5003e00790668cdf003ca61466b801e539a32dc00f29951916007919c8c2f003c6864615801e444a2a5c00f22bd14be00794028543003c150450d801e51f208dc00f02350bce00782f28a13003c87444f9801e2a8224bc00f194d11ae0078c7488c3003c494445b801e31ea216c00f26690dee0078d6486cf003c6c241a5801e06920b9c00f02e50d9600790ac8417003c1054363801e4caa1afc00f1aa90a56007906e84e3003c88b4259801e1852011c00f0045044622c93d6820704ac8e5405d8c8e2b3a02dc03f1a21013e21593670859000602d804f000235fc6a88d5b06be1c1c6bd404f8206198c02d815d00ba0a640278b9880bb013c12c81030cc601a4138805d052a0444896850884e301a402781030cc60a5408888cf1ae612446b141118222355a02ec069011a09c2027c15d00b600046bf8713009e040c1b18d7f02060004389837b0e0e1adc35e805d0cce219c85f815d1aae3534a968d6e86c711346b14259801e) (ReplayFast.packedGroup 6 0x1ac7b48cc3056e01ea437c61f10dd249e30f91f1124b040492391471e3d02ce32984931e3e02cc7f2861f1a6604cc43292471db502ce2498f1f00ca02cc76d803b248e049c3d692651f92473c9078feb051a189462b82bb1f7200d41238f410652247e2818ff0816702cc8f18fc8923b315c3568fea8413194c096812b1db63c7c15c803103ea08243dd8fc9217e478c4218fe48f7f124424e8fd502563c7a3dcc7bf1e821ee49158ff10e2e3f723dfc64310261efc441490b92160a341ab8fdd122714b4633490b9ed224161ae8fb8920346d47b4449b9e82190c43344958936125476d87d71e8123fe0e181bd1e821f5c7b448f58cee504a478c5a508d215d224fc0df093d23be3948b7f0e5d1db611582290aee1db2464c02d08ba468a463cb83158e2eb45d58a73116f249c9cd48b3829654a444e48afa0c2494a1b5c3c506d5216e256885a8ccb0f1433248ad87b238c23adc05523551ce62dc8d588bcb16ac2f2466b807a1d6a306c5ab0c1918ce1408cd0859f0ebc167405b8c66016a317c3ed1215046e068811a8c5b4e64840446b9ada11aa309c39112390dae1b9836a8c130f3c83c4587a40649aa284c3e10cd513e6316946c891f0f5c9ae43fd87aa36321a7c031253d0ce666994d8864f18b4317431f82ba0ce2177c38725e50b8e1f792b2859f0ef427c401787d6005a147c30512cd09069258cc51b8d03ee80085ce81a745a442840218e9647e200fc94f003e00841ed919f047e08ec16880d3019e03ea0c0c4b309fd03ee4b0823d07fa0fd4a3080fb0d5e0bbc4d640fb9f3a0b9479040d381a60f6c97e83810301034e11f823b07b60b44056919f0d1e33b447a83d111fe169439e889320ba4bf43a380d3118e50ac48288cb11dd00864a7823f047609048cf905507c6008411d919f07c623dc11f905512f616a406989830d2a214c07d40218042241c11d87388483007c4a7828f04820e8c1f2823f04760b44056868f059e0c7c4ad83cb0b4a1cf444f82e3123d0c7e18388b7115a0f2c2d2873d113e0b8e4008900859f08fc11d895119da241a120c68f047e08ec1208951120e33b405682d107be1ce401042418d1e09041fe83e305c50906120823f004a256c00082cf07820f8c47842e387d2241c1e481f10d1e08f411d89471112224c44e83710f3a161c9d78021063e0c9c3f682df05c63fe43578ff6859f22bc05d8cec851f1a3c4a7834f015a0b3c67688f712f6033c14743fd8d1e0094847823d1aa235fc17386af12ad0a3e006801511ae0a3c45942cf859e02b43478ced11ee25ec06785a507fa22ca1a7c68f129e08fc11d82d107c60f7c47b89630d2a16a44a38853113a1e7468a88d712f60d3c459932d130603ee4bb84af2099007e00f80fb130d0ff6884824104761cf439b83d10dba43ac4b1434f8b4a0f0c1f1873d286e23da07dc94f047a3e6407d848f22e50c2e2d4823f047626ec68a80ad2106258a147c925012208f411d82930d761ae44bb807309623a7a00fc94f047e08ec652899f06160dc41fe834f120e0f8c8cf82d10d1e02b400f889b10421a3c1b8828f115a24ac2d28e1c869f0c2c4cf800d047e08ec00d8201069e0f7c9ce434f86e20fec010837919110c2e1a78201133e003411f823b00360c2c1d1939c86170d3c100899f05ba08f411f82fb0476500416a86ad0d5e1ac47f38f8d1dba3f5c08b830a869f1824300823d047e184c120890703f20f8c8cf834f05f61424247c6af1afd0d3e48383e3233e1a3c1fb848f07960d3a247c8c9122639042d2848f0ff1267e11f823b12a2241c4cf83c9047622d434a87f9122e101a4cfc23b047e25441fd8acf06e20f7c0c04739879232821a7d3c10ff2268c83085a52901007e0068015003e090411d801b0e72520436e859b0b4a0d3c069899e92a30f8c4a849af870a034a4d6cf1d05ce3c324ccc8f712c6003400f946311ad26361f594151b9d26161b9830f291125d63cb8853105925ce2db90de82170f241f585b91d621024085917881f70fcc07d485b860a039442d496f879e254a0a3c4f3028d25ae35882fc92cf10e4070908892cb14d416440218042258a4afc153130924e63a18986924f1e5c42988f880430084483896f124e1d0c49c8966929314ec6054939879208ec4408c8f1271249e1b88c86804325241fd8927004122ee36e88ba92af08fc1208d711ae60f02496cd311f95161e1ef892c8aff15fc2c3494b86aa1c6c1a6494996c624c2496c24104760d3c188834c924f0e14498492387ce4fec6d648a987d60ddc45449158b3620b2488c37311f70f2c70a873a91d74eac7fa48e58d1e5202471c68f233d237e3a2872e91a3327445348b193c623ac76c48a7914e0e145b148a79162229a466c59b0bbd22c646684e5004225bc4728379129622c4455830f116a22f44af83e71bae354c21348cd9162166c47188fb119a237ca40889f10022344480cc95080d23461f583e911a2232246fc69711bd23ee11e823b06f219f4a19829307ce34f44a7868f0c0208f4006823b0d2e23ac0968127086a263436585470e4234aa475c9b91d920aec76648e3927219f4a19837107ce34f434b896691a322d446848db87ce31ea469c30f288d232e2dc90e691870c0c20148bd92960c0c4af45e58b82153c2f248bb8296418a45ac23d047e0fdc08348b1878a)) (q (ReplayFast.packedGroup 6 0x4d44fa4031805601d478f402ba46239e40148fc900da223492c8fad1fde3e2c23b8fd50d763fac22480570c9a253487e8440805300ac73c80311fca00a42a68f9a80533eb401480311fca00ac73c81750a1e3da40598f8b032b495c482417580623f940158e7902730a2c099402b805200c47f2802b1f16495c7dc8d79009604e47b48d2d1f3604fc8c88fdd038e08ec6bd81751e3e01ac3eb800f1db602a401388110a2206c4113850124d905d60158f8b00623f9401481391ed234b47cd91911fba114c92b8fb9038e3eb4423810d253a1ef209cc02900623f948c88fdd00563e2c92b8fb9038e01c40c581eb0a5a317c1ae8f9b04fe29ba015c02900623f948c88fdd08a6015c01581391ed206f403d876b0ed242fc87d91b50c9a3fbc48e8fac82730adc7cd802900623f948c88fdd21aa3ee409c891e82a3012c8f041398c5200ac5688329250504067b487d71e3d029e3eb8eda806300a42818ff10c36029c0188e7902023e2c0159251217e219c22a9142820300a428180a706e2198c93684fd0e5500c60808029009601a40188f8b0c7e49b413e826102ea0252018c1391fba029c01485031fe2186c0a880290a063fc41949251048e00c476d91cf051a3eb20a8d0bf10ce212209cd267005104067cd8029020213f49368133856e3e2a080c0a706e2198c01485030e55029e01485031fe2186c7dc81331f1608ec93680a709a613f4143827b1fba3eb473c8f9b08ce4a2c432886b10da0404420915d228e1d6c78f8edb0fae23fc62f854882673ee401482b71f36499c09982811cf200ac7d6813900523f740ca8f6900a606f494d81510491065609f8cdf03aa01bc0d685c521ba13dc2934139826604c414084551cf104ce15b8f9b026639e401485031fe2012c0ca813909fa4c9c7f5872104131cd47fa41398052012c7ee81391ed2337c93e806f0bf245f421b85c509ee3b020cac1b310e904e623381bd14d904ce014863302630adc7cd40a78c7e1952014c0291f5901f607e8225014d00a601490c31f1500a603e8f1f00523f947a08035026204e47f586370266219c85f927710863b6c15780470cfe065420d8fd4826739e40998fe4827339e47f2803518ae42fc433813388aa217a098cfe5026642fc4338130826749dc42192091db501f68618f8b1e8200d403e8feb18ae42fc43380291fca04c630f86490ccd01f68618f8b01663e6c0148fe51e8200d403e82e91fde197416e8637086a001c85a407d914a3b6c324861f239e3fac9088c56805300a478f807d00ea3f5203ec02918b101d635a804d893a3fba014cf41009a01ac032806d1ed239e47cd8029026208247ee404d9e8201f47c592591f3604cc0318fdd24da13ec7f88fad009a0a2c1448e791f7200a4195835724c63b6c08980750ede1fac38e927f1fe9013603e8f8b009a04cc7ee8fad24b23e6c031922f055e04e47f7841b1faa498c0818edb1dc639e209ccfad009a1acc8ec87231fea02547dc80991cf20d5c2008a6a82673eb403e8f8b048a39e46bc92591f363d040e1802900aa14cc6bb8d7b026220442298f690a221454289807b0ed2040463f8fef0266015403d8769020233ac16e9197044e089435682df046a013406f84a1091a097414481ed035a481409c81370ea602b486d87570c5a16543f8425d820233ac16e922f28360f7c12e918320b250fa12ec3df026e03ac1658614848b14cc026828b012a016c8e5926d070e1efc7f786b30dde1ca203ecf41056e3e6c7d6807d1faa498c76d825d1fba091473c82850082040a122c2b9006a044c0e180571a9e01d47f8876b217e091438c8fb884bb0ae401a87b71cf2044c02b922105063ee41ab825c80fb0adc7cd8fad0c6201f47ee87b71cf2046491082831f720d5c15d84fb08610aee7a08e791fe2015c6a7407d9e820adc7cd807d1f5a0aec73c8285241d0aee29980710232118c0e189f5138a0a0c0f6407d85763f747d6807d1cf20a1423bc88d083501f608284a1006a01c423181c3026e01f48e7876b1fd642fc62b42bb820a12847d687b71cf204dc8e78feb0c4a0aec36841f583ea3ee21abc1c703823f748c88f40856f02cc7d6428d85763faa137c6b11fa9092676d91cf1fd508261ae87231f7107d63918fdc82671ad47ea40b3826602cc0fa8e790056113c22484531faa3f247ee926323223b6c7a081130e4639e47dc81c10d6a38447f741f5816604cc329806304923f2401c8443088a3f547ee820906ae3ee40fa87bb217e4944134c7171fe107d613481f506ba0b7478f8f6900ca470487b4249a3c604ca059c13300c609bc73c80b31faa0a347e487d524c63fac76d8249056e1eb2146c13304de39e40598fd50412242c3dc8fb9051a076404b426f84de11dc7ea426f805604cc24881191fde09bc3b590bf123911de015813308ee1eb4434cc57109b1aec7f5447780c60ade080916f0d6a3fba099c0631fca187c23b81331cf200ac426834f056e3f52099cfe508ee194c0598fd5026621a223bcfe50ca6090c1328455089a111c2288e791faa3f247ee820910d2010423b927700ca1eb478f810103e921a67f2824304ca3b6c15b8455088e114473c8fc91fba082401d84771312268493c85af07c613f482542b79db6187c32980631aee249c73c802b10de040442388691e3e0b7409480a301fa) (q (ReplayFast.packedGroup 6 0x7e00680228037083c10883a30aee08b200ac4b702690036498801b003e0034270823f047625442e3806111a2261a006c931047a003400a823b193a1c1a00fc01f1262006c270806b012a260c036806100fa22fa036c23f0476254445a806c812b026c498406b9262006c04d806a80f71aec169406b89c2260c64e83e700c208fc11d88a707c60b4c035868f11d901b645e8982803f24c400d8b63071a13844d78061070a0dc44c38917114e22ac69e83e311c5006e272890700da006c4988095079208ec00f84090ff21a54468401f803e0abc468406d9262026c030401b994a235c498809b11ee08fc11d801b055e0c2c3cf889f00c2007c4a388d91331006e3078601001a006c49e80db00da1a7c03d8ed8813726bc5b1409587ce13944c3407d8612007a03dc69712f501e61e2898c80ef02fc8d08cb480eb40d4756903f08be3a7a036c93d11ee02fc4bd406b8b364272030c939136d01562dc895880a7166c9758ce680a30c3c3ba404f8b361d0c476404d84a235a201cc6c90d0a1b2a01bc74525ad00b614b803f052100a609d80590e99003e0078fe500523f24223802c80632354116402d806e00a47e480311cf200b40078fe51aee015c32488b90be63f74433886510da428c87d915d0d06325c68380790b3e11a42dd84bd0fde1c8438d881b1fea3fc439a8e1d02263eb201bc0311cf2003c7f280291f9235dc7dc88b9068a17ca018c03700623e6c0348039232a3d047d6800f1fca00a47e485f310ce428c6718ff10e361c4c7dc92931fe900e67d6800f1fca19240188f9b00523f2413e82811f163ee401c85f3242e126a01cc27d1f163da4030800f1fca19240148fc911fa00e430e8d770be6219c43290a3217e43ec679875d24ee1dc42208469097a3b6c15785bb22b231640274037801e3f9432480311f3600a47e48fdd006e09f41408f8b1f7248ac2f98f4110ce219432190fb120100de7ee800f1fca19240148fc91226143c8de8f40806300c47f5800f1fca00a47e4861d1f5a21647f7826f001e3f9432580291f921874699886518c2249476d403180523f240078fe50c9618743348867214620f476d8865124a3eb2015c1db11e5003e0158f9b026601347ee8723001e39e40268fdd24823da40288f41027600a47e4803700623ee40db8c9104d101460078e79009a3f749208f69005606547cd404d80563e6c0078e790ca6016c18e803100523f2402680671ed246d44098789231e06547a0404d801e39e402d8cc1007e00c402680291f92024c04a835f25fa371c1c38fad1f722afc5c28b930802137a018c031009b003c73c802b02723e6a018c00f1cf201447c5803f00523f242218fd50d6a040c026400f801e3ee40148fc900563e6c01880531e82070c02a88c9021d014e0078fb900563e6c92b8132806307d4007c02b1f3601540148fc9005a35dc0288f8b0062003c3dd87bd2146457440b8a7700f63f740d981c103763d047b4813f21763fc444186270b7610ac8bf84690b3e13647bb4031805211247e4400f80563e6c02a80291f9200b40078805101e43ec3b9807b00f206cc0dd810500d63da444185112409003e0288f8b00563e6c02a80291f9200b46bc8d7b06ba33ac7b482dd001e20643b98a77006201ec03c8fdd1e8206cc0828049027e42ec7f8862722fe134c0c2833d0692014c035cf1f021a3eb2029c06b00fa2d5a007c02b1f360d64675835d00a23e2c441800f1fd61ab47f78c7f1f59003e2dd805500523f2401682351aee188c72f842b097a167c234800f0fe61dac3b08a770a41003e23485bb1ed208ec0148fc91aee12f4211859f0fe61d8429081f71e82014c02487510136039c0078f1e80a7130409e8a0e80a304c4015c0291f9200ac1428e790892014c7a080291f9200ac13f8f8b0c560a1473c802d05063ee47d6823d00ae0d3c76d80510ed642fc62b806d1fd601d47ea405180523f24016805119520402036c0291f9200ac13f8f8b1f5a0a1473c802d10d1014e0148fc900560a1473c82831f7209fc7c583b70f6a4574018c4490e0100ae01892311cf200a47e4802b1e8200dc7d690e11e3e014c40787730eed014e029884d246239e40158f4100523f2431192891fba1c5c7f8844919c5014e9188e7900523f240158f411faa116403680531f7211bc7c590331faa48c40368e79005205d47e4406d9faa39e408c8fac80a748c473c90d51ed2014c0148fc908b200c40158f41006e01dc3b590a319c6043a018d2311cf200ac7a081c1036a3ee486a8f688057196401593011cf100ae0158fd500523f24038802d08b200c47b48053014e3e2c92b925924f63ee40368ff103761c5431380770ed6428c215847908f63fac2688eda814f00c47b4802b1faa029c0598fb8814f00a47e4845919521dac85180291f9204447f580758d5a106a018c06f24b23e2c86a8fb900523f240158fd508b208f402b849500623c7a026c04d1e3d00ae0158fdd0e2e3fc435d8feb0e3a0822015c2271cf200a47e4802b08921aec7f5823d18be43540378fb924b201d40e38f8b1e3e02d40534227805616447ee850f18bd043e38c8ff0816700a47e48459007243547b4871f0e463fd438c8fdd0b923fc40de883e80633f5408780df00523f2422c8071016500ae0148fc9246239e401580311faa1c540bac4590167) (ReplayFast.packedGroup 6 0x52c240844503a11c0601086ad14821acc5ac91fd0fee3902368c0e30da11b5662180e30b7e1b46253826e8d670fac5ac46ad8d06008452082e303f6170c1fb81a50d5a1d046258aff0b4a47ac05d84a70f361e643c088210f223874347812508022eac33e86c30d4e039c6218c1f00e6054c08e928f039104960928c428d5b07ec1fb81a50e8a2bfc1f385a905462d7c3568c15173a0f7c6b680e7214e19f434d80a68d5b0ddc4be41a58b5a0692342c07324e11a0e17180210d0629046258bff22162f72341c6831482312c8f580bb0f361e045ff830727891a0e52083cb0d0a1a0c3568bf5169e0c1c35946ad8d0a0f2c5ff8a41060e1a0c35686b3a33641743fb8d928d5b0c1c5a4837700e6100c3b28e2a8d0b312c5208bff15fe0c1c2e187450b5a0f8c34292c920961dfc6218c4f02961e441bb8c0e8d0b414c05693c48d070fac1f48b2680432a8c0108c3918960b8c57f868514824ec405d87950d06417494293b10f3620843568e2116351ab66b08b3327621e6c41080bb0e9616a41ed880905460dc4187945904864f0c1694685989629049d880bb0f2a41743418b5917fe0fbc6ff46838e96170c1fa88ad28524b2406c81831d7a054c0aa8c1a8cff1684371946e8cf30c1414e83fc82fb0f7c6e5824d02fa448a092c073024919a61f7818d0cc70554a8d4517a09e26ea010c2e31482008461c851701fe2d6407181ab0cab06347824653a54e0472328c0ad047d193693c90dd1121008617180211871190e2d48d1485c7314c55182e30e86190c520431387d22ffa171c2e3187104e615183e307ee07ec6b690a7277202cc17f898f01ee03d4189857d0271192e1838bfe8c9319f486746458bbe38ba321d03d12290b8e1718c528c7f5034429891485c72a8c31f82e320fa29042568aff1ac2307c2cd85b71e06151c621463f85c618fc1fa942d175518fe3a391f914822ffc57f885b17b918ce3a38d3e89c7138c9b842e385c6314a317d215069518b61bb90728c5716e4313d4a910a1187e81e85d085c7187c2cd82e30c1e2904311ceaf16b1187e1718c38822f1d0c4668e2e8217038418391b680ab0f2c02a4109903e042c0848117296118761848bea8c1f1d0c61c42e398a62d6452082e31546239c30786158e8e4c12307c5b917ba2bfc77c8dac8bd7503442942e396b2166c52082e30bd62a0448784388bd70b8c2cd8a41095a038c0c6876685c72a8c5ff8a410872183c3a0859b1756417442887a50fd216e41c4867d189612cc2e685330bd61cb460f86f305c5183e5518bff148210e40d586151482183c07080ff1e0d185607081f307122f741ea8305053a06343178f6c8c1f0c145b446018d2e4d1c95c8d1c8bff4b8c39545f38f461e943ba87e928f117ae33e828d0e59172634b8076881f0e0420745919a4e439a2b3c5ad047506b61268694828b05140d6454d8b3615320d6c06f0359158e05982fe8a9b4d1c8508fa68a9732d44158fa68a930c0c8b5452f8b521e5444991a5128d14862cc8fa68a2f1d2c64645158f2a214444989bb25461742289c24d2681143e3a3942a8a1b1be437b80228a130f240cb85bd12690b761f482dc8a070f8c06782168a0305e426f800d059508c62e2809b046113ee42b883889e3084c1d1938e89db1d0c1e5859b1c1a40c2274c63b0861058e109936f074a0e8c06580c502c513960b68ad526ae04f40d0808103c9126e24d939102d6057c22d44e18952174226fc5c5098e16bc0fc822b20ca1ec404d83b3235d13461f192fe8937067c9c7939100360eb41d180ef2096529c09e4497a07a173a24ac747215112460cf855902da2372202d34706061012246c4cd034605948ef4479905e245223bc4a70905058e0b1845b021e08a2237c45b0ed911ae273910319b5118e25285cc88b703bc075801e88b347f4428444187ee0404114442d861201e2215c74123f1106e2cd87430b9d01f603e918882eb0f741fa817484771d1411d401d8906007427443b78b5a4d8a1bfd0610f2e4ebc45d906c86f7156c56543678002164a1b2c4350c190d8e86e92792a390d661b891d2834b0f8c82980c9209603440d243578e8a0c9a1a2c3c906f244fc68a433d8b5a0f8c829800d20950c9e2e185ad0bd50c2e40e848085e7496c24142e98b5a179a16ec30723310b2e2e29302857713b42b384f0856f094433c8298854342848184295905625ba146c24d25c50a2e89b86ef016a26fa144c54319ce0dfc44e856b105e19ba137c46904421e8c3d3881d0f02120c224811c84d304f48fa80aa84c3057c09e406380c6111432891750eb9097630d911a84b319d41269055064e270415386e9004501563a180548497326c2a18e0084930c1c86f42458092506a11fc3e3042908f618793448477158464242359ee6145c7b84227844e08d4525815b152d08d60a9815715e1089e56e8a8902aa3032104d0c7049507de0939394801b00343eb41f5801a24620d2c00d12350656006888e82eb003424b4173801a17fa09ec00d0ac504e60068508826700343224131801a1b5208dc00d0a950446006852e821f0034150410d801a1432081c00d0235040600682f281cf003423540b5801a10b2059c00d06f5029e0068366813700340d24095801a05ca03ec00d06c901b6006836280d7003422d4061801a0a52011c00d04b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1562cd805502122d4c16e8b2a80ab2b6402a8ab691ab309c5498c0915da151c93448d38796101a468ca9d151a25bc52848cd8f4641743fb8714919330bc9d88aec917f30d4604943d15d9205e1b8838d102e102a45ecb55166e187453348bb8a82151c54f48b983063ce47e688b5896a089a455c8ab088e3b12455cfc108aa39ba453cc4915fa30d416e8bfc914b3f6422a8e7283df07bc4ea89c902a6287a1aecfff06ba4092446c3e3003e1164446488f87c61164138888d82d6085a441c37313e121d6074839290df0f8c825486d8b7252ba435c68910cb02a42394859849a4152144c37301f501260248865145a28ec51a8a23079612bc1448ca3107a272c2a383791eae1592144ca23147e0a242a088592a0a014a434c45905ad219602493db145a28ec51f8a350a8212bc2b2885d10021eb472089ca90bf28dc2a08a2e90b3028c4fd448b9c82122c7d3484d894a271a424c3e303f20f0418682a30d55211e4f5951f1395210e2db80fa907b20f43d748418af248ea41fc4a5296120f698c87cc8513272c51f8a2302ae272c51f82891445207e35586c2903315441654817860e2de2409c0e517dd20460ae9348901f4dfc2238e928fe70ddc1b98a8c8faf151c2a18c408c3b055c14445df8af602aa127c2a3049d141600c84cd256d093e1f1824e89f703240cd430187060934042830084930f141244499878a12620cdc1a103351166064861c8093012422c84290b722a4c61784b309db166431385d088b3012421487ad07c6084c02485b9181230a46178c3509661efa214c59b1d5d10762dc84590ba105ce02680b2809310740b9804907c6299c5a984b30b3210a45aa84c70b5e334c2a8823f20962cdc056814b06f213b436e8505083e13ec41644298a8640f42b2441d82e62d0c024c7f30a0201242148fab183a30645468543083910a60d183e70b36177c1e584290a862ff43eb8c48900b0ddc07d45df950a16dc256830729f5012628083e30bbe068c068820f009222122efc59b07ce20142ef834a900b2a1454f830729191fce28085c7152630d461784b30eee302419c8c2709723b2a3f8c09121ee019411547eb875e4e6413841a38b8a0fdc832822d034604023ebc307096625ca0b9c3e304261eb40b9859b16862d543de8b368f7f37442e8464f8dc62d320b9c7ad07c6084c9c7868501460f940b98b830b36193c5ba87bd86e61b8c47d464f860e193c3ddc6e3174d066e0cd801e8f73066c0af81e68f5b3eac3d647b784e20f023dac5b7094a014a3d6c16d15aa4d5c064801f03421e862ac88dc8f131b8c0a5830f06e64c72280c3e30b5e154411f850120951dfe06480ab0af608fa3bbc37511a51dbe3a18a2c8ed7067c9d44173971e028e2ac87692722067c2e2838d249a522c0af801f014608fc2bc852881fb067c2ac838d03d6022c9c8948b03ce4e3c1d783a301fa00640518173210a04348b681868ea70f3c92146d58026001c0c246cf8a86313a359c3091285194692c82fc8c47052c4c244858b32150421085cd10ae121230ec0d1003d180e02b875289bb16742cc8af6862721741e284dc80430c4c0108a410c46194497d861d0d6615843a2867d071a138c869872f0e5a1bb405386030df51ace5b483091715138e33e838d21a61cbc271872c8c3b187436a46518c46008497d86510c4600845208c390d9e1acc3b58aff0d660f2c5ac924318951dae36785610e8a16b4858806b20a617a42f6876b015a16cc250877316162e543b78b9c8ee709ac04294668d9f15843a285c30d0a0fdc11d8cb3114217b4116859501ea12840878771158a2e8c5ca86cf17391dc633e838d28711dbe071826e8d9f11a421086ce8e3f1a3c4e046238e3e188a38ac3cb282e4f02325c81d1c41188e6298a410e2a192c2cd87430c451c563258a41186e2cfc2cd860f0eb51ab605a86c28c970c4c52086ad0c961c543b7830917b91dbe61b8bc715d2183c9c447158e2a314c3078aff0eda0f2c48a885310ba20041f38407282e307a3b6c3df0c7d1c5661b8ae90b36183c41688530f2e4ec461546d5976a0c1c5e346ad862629043568309186e183c1788c2a8d5b00843288bdd0d0b0fdc15183e30ed200c42208101021e4ecc83240318332057c018465186262904325c64b1871145e1e7820686271c5401092fb00421c541898c390ac229043568741189616943288aff017647ac3ca905d0a2e1acc34245178b860fdc83285ed01be128428b46518ac233a43598b590daa02b405e905317b90c4e38a8021062629043a285610bda12845ff870118950c4e61c871500422bfc2b385ad062629045ff8c4b16b2169488586d50ca22f723b5c5a10b4a311a3b3c42109051c56629871514820f9c3b3476987c652623b3c743079623342044411871610423b0c3dd0ec11d961ed8761871644523aec59b0eb720b43abc7a125091d462cd85d121424d1a3a6c79720b51c7e97e80208e2b0084383d2fd18711c0605d80e50a2d1a0e06f88a08043008455141258176145a010c683004229045ee830918962f7405e8e21104a1e1409246ad8e8a3eba342ce3516b11a0e341802114820b8c35686b30e02312c5ac85a50d0a2bfc05d86d48d0b2d6462586b314820f8c0718469094e38d43d187a70f4a20743c087910daa310c05680730d0a4234a8e84010d1e) (ReplayFast.packedGroup 6 0xfc475465b849a2484475829100d2196c064881e91d700f42ed931e91c743944f5474da6161d323dbc31b0f6d198637c866091bb430c65582d2910b31ac151827b04d622146b48459261e02d246cc5b725e923261f786de917f1a3c4c546f1953a547c5a9452d898e1844296809081570a940554611808200f4283452d80ce4c0a128c2510525135626a8a84809300640e293050092071400c8611009215642a881c5003202641c485c70972025c36594bd13ee203c5cc44cba14a2e0c5639269299a4292024c019038a012404c407b81c60394595404980320e2c1c48381038a0f6c2e380970a5a19dc338870d0996104c02480ff075e506c03d8b6e89970f6c0fd85c507ea132c293452d87160e2404b8381117e1bc426384b90df23b0429685c516ae2dba45fc4b9102522d6a0e82d68c7b1cb431e872e8db306ec72b41c58e8e00620d7c1af1cae39b40e28e728b1b163436c485f8f4641743cb906110a23a6240fc24d22ca421213cc2790a5920664c4936890271b2401c86aa89ab1594428905d1196135459247ad8b723c0421c477fa1a6269a31ec63d0a1918e616b863905a11b662c586d907811db600f845901551946152877e89ab2c7c30e8a568997132c36c830d004501268ab852c803301243b7801881470e343a740638b3a150485c40498ca2028c024876d0515012632880a3185e018c9c0859909664f6c26a804880c7028c3288c0900c622d43b6d2351685164623485991072415c24040638ca2028c61783d10eda328c41e85af09a60f8c3288a93042a412c056814b16864e0402487a30f4a0c3c1f785911cfe06341ba87db103a1fa41b4832f00c620e23b6c651270201242cc84b309ab417442894ef0b9905f684a946e81471db4051859b0ca230bc25994d515da0a2c2db846903e21e543cd87970fde208442988391c3a173434784d5186a1bbc0be8b8e8edb028c00c86511812166c61784b3116a535457683d10b6e11a43cd87990f2e1e7c0f8857510421f7442988391c3a173439a84d5186a0aec54986c7833e206215dc30f02a651aa051c6510032028c89b93db02721eb42cd84ad0e82171c61a8c2f1526204c2db85430b9a214441394310d4212e402a40a38a02194460486c70146166c2568c2f0b6e30d43718a9302ae150c2e6885310660aec2108c268d8f19445c746b98d3a17ec2fc804d103d19463a1801886bb151c36f42a18f224f22146c4c70aa247da145caed29aa26ea139c0b301f901269428b4280330064516801900920d72125c0e910d9089e61a8aed19362a4a0d1c541144905a607180e5164103f615183df24720b4c88e86c31312194200cc01901fa089c89b8d6d016648f402ac6c90d8e19c405a401980aa0124139805503465414113859b00320e1c0b4810d0d721cac36e9031113a20bca6e85d082d3089c1c380fd1ada44dc05982a30092166c1ef923910b20b4c88e898905fa203492c86f90d8a1cac25086dd0542174200cc1a301fa089c15180550092006408686b90496433c37784c707be32aca59850b23ee0b440b488411312069a00ccd6d226e02cc15183df24722164169911d1312095c17e80d5101a006437c8ee88347012411380fd054601541ef85c507ee068c8328257263e447416886bd0d72011c45594c5094a28ba07ec0fd00920154139c5510ab2092e4e589d7147e537412540fd8516015411380fd1fbe0e1c2e3898129b6217c7e58273021a3fb425c910c84e70e1c396867d04e623aa07ec22705160e1c02a80fd0e0a0a3207ec227051601542e384b9009227ec1c38ad507be093433e80fd0ee24bbc891872b01fe09c400f868f178a461c36e80ab19c2274a145c055044e22fc37c828b0ed922fe02a82270eda27ec324c3850c911db602a85c7294612e4a6e8fcc85170a2c4fd428d851a27ea31fcfd91a6e3efa0d6c68f07be37ca02ac76d044e01240d6805507be18fc2cd8981105a21744008eaf1c82291202ac1ad009201520d6c76d0aa2089c1ef80490b8a06b415183f70346419488e8cab244d06b61f3859b117e0f2425685b7105a437c42983070f2e47ac0d6476d91b223243b6822691b323242ce882d10a61e5c8f5885d10020f2411383e708120c1c0d648d58dba26fa0d6c1ad16e522fe2cd88be91930124a678eaf156e089c89b8049299e20b4429906111920a8c1fb8d6d01660bfc472911c9193533c45fc82d10ba20047178ad8917703a4a58455387de21b2214c59d062620b2113c0490b8e089c2cd8429144a28644e884a90b6e1744429879728224e6c51489c30aa61e5ca088a29245a052c83083cf0c121cec36e850b0972430c7c14429844e537421448b98ff21262214c2271446166c21448a78a16205e86182d4885316dc165c3130ba1089e024822705960d7648a88530f2e2322165c429156e2454429879723d62d4a113c4ad044e1544165804911aa089c2a8835d0597067c165435d898e15442e285270b8e12e47eb870906b9089e256822685bb49b416a42278b8e12e402488bf0092089c2ac82dd0e420d763f98fb2844f01241139391125e012430c819f114e15042b28f7b10ba200440b852d12aa0d72113c18311723cdc45d822691af067c2e285288de318142fc86f90de21c9245acc2f181225bc57642dd83063f5c45a8f428213214c42e88010e29)) (q (ReplayFast.packedGroup 6 0xc8e1ea8697196a02fc3ca879b27421fb43e3832289030064265874109022294533942b23f226b653e8dd914a12296240801909961d044d692d907da26bc1ea8971053a37644524971a3f2244e2f78b0e914b2adc5798ae3095e151c48989710bde2bf49ac8551114926be58e83f523f253045e98d3f15a612bc5e185b721dd26b61f692d91345269e64d93af25e22d524d1c74128560f6c59b89a3134e2ada4d1c3d1061e0dd40f8939b28b21e543cd879904861fb441087dd05360aec1688735205d120600c84cb0e8208640f983f11346120453e89ad25b22a324d6c30f28e21e8c4ad448180324b641ed8a8d061e0f4424049a7a1520ebc4c5448187e216e40f9821912b611a425287a320ba20743ba88510536173454c844509024b9c41c49a387e216e40f989a321ce06343d1835d25b24aac60849a387e2269c96c89a2934f06341ae8bd293470fc44d383af131606341ae89a315e5262e2f7898a934f0f6c8549121158e268e2dc90e70f461e5c1f8818d06ba4e6c608499f894a548a4ccc4a521dd263e2dc8ef6931b150c7c0435d895e0d724c5c3dd019e2544a2d8ffc931312cc42648a58a8e3f34173812b0d6a2292265c01909961d1c4c3c5ef1741132e25284ca829b16640a6417587ba0fd42e293d502ea4fbc8948ddd045a44d41074983a68e282a4bdd347163915962db84d590561482265c0190996166494685650e8e418426a9347123250ac2f78b5c9233295c2a38b2289ab1d1c48c91f909a924664bd83f5285634fc2f78919157525ee3cb8aa914ae32d44bd8b11117b0f641c0874c8acb16642dc85d110a241748738a8489ab3f7c2a892d909a9132e00c84cb0e8e17bca8944cb8032159496c8747099647e47ef85511179132e3a385ef1fbe02642a884ca92ef25dc533456581a6159248cc56510a61e5c65a891924d22eba173cfa51f2a0b9c7ed497b955249a458f4977956e49a459b49739532108454f4967a1ca2ada4b1cb1d196a2ada4b0c99d13ae02fc505495b950a439453349578b6e148246cd51f1655071603d81c48edb09c43b6450987de142212cc38504b1204625288d885770f3c15d4349869220424aac5ad2675253e1ef932e920714d4481494d8a7240e24a1c049004107de03281f685d70dcc175493587d624d2336c1d30cd924f61eb8ea8927314f48df4103859a040a498c3f7131d1bd62d586f4925716742e6492787d20fac5954425878e03ea00cc425003212a461f471f870a093438f49258b3623f248fc4ad29b924762ce83c901f511c61bb847091ab12942548c229177054ca8d4425894a0066212874317de10943a180188c3f16dc2e6401980322a4c9c08b430b3612347c342ed86d20bb43ba44ed996a2f2a212c019084a13b42cd8a85165616e430f44ed884a00649c08be714fe13b459044258b36109446a88ba920b09f416a4425884a16646174425920a00649c080d30ba1108e21284230bed241600c8b429177006454988bb0b322a7245dc8bb14cd235681e904c809f0fa402748d3854a0a9c2394571955a3454596424b87e2092a245cbf910962ee20a6c751268e1a5c2b692b480fb2f2c5768881185d006603e874300fa05345fc8a9d0b6e0064245859b0ba1122e42e880112022f6200cc5b707d200642cd85d110a62174400834b1742306404d824d0d2a2bea0a6c07d029a15c4245832b11a5122e1f4848b1209234e2ef8a74809f0c0c34b804e8ae301f40a6801907ce122e04d85990b6e3e9c3f9885d1002234a0a6c14d09162b642cc85b71f4e214c3cb8cb51771122e1958570829b0534542832b8b3216dc245414d86560fa42cc85b708d23e9c428885310ba4184400834b029a2b1c571948124a6131634788d4829b0d2c83087970b3214440f885d5277e0534a4092530fde1a4c262486187be1d32195c3e90b3216dc7d38a5110a621741e5879720c220042ea94e32902494c203814b015a1a3c36e832b14e62184546491b86e21d32482c5990b6e3e9c42e88011202282c183890492030fa4480491994ea32d45234901860649822b8ca7d12ba2942238c3c91bad01f661784710b6e01f42b8876f17de205e8858bca8ae324043a88a0080fb11c440b859b1526026c6048bef17960a741f6830f06ea15c461a855100fa12347e6457187a2150c0ab86e30ae111c640b8a930032033ca4f8bef0136166c60485c5186a150c2384817902e30bc5768dd91795205e5498c2f091a24642a88aed0b6e166c2e68853103a1e5c7818c090dde26ec9d780ad0296142c20f93230d1e205a48cc59b0b6e17344298797044d137e0aa8c0480fb171426384df1a8603bc094807c880b0f2c202491780da421226fc5af0b8a137c06587b0891b151c613447188e230d42d791890f6205e40b3845a88e30f44187837507da1b8c0ab891306660a6c14e87dd179622641f192e50e7d026e2e2848d08e2032c062845b013608aa489c6e306ea0c3c0ab857088e31714246890f08de026c22d84708eef30d43bb8c08921f0f840bb820e92172ec405e8be6920f53cc5f74905a09229f22efc5b70ea111c683283af0bbe1ec2156c471055924065f788ff97964d7c61748fd879603ea45fc025117e512a0e2ca1701d227aa024c019038a01242f789fa91ef272c2a38a3491e7214c3a6d0610e99238e4718a1691d7) (q (ReplayFast.packedGroup 6 0x527c3bb8461171d087600c874723f206ac7b581930e8e47e42cc852f0e8e47e42a391e882eb006410e82ed15da006430a817485db0e5c9c982ed09022f1c313c4d51969120647c88530f2e12521cbc3f30e8e0e5c079893b0bde4b541d392da872f1204a838d610b32255c429862713150c8e85380b2843b0064191821d15da1d1ca15817595fe14f40ba421d8b32087457f432380320e5c2cc832311f2214c3cb8d150c5a12546048695049a2e3a316c747115a50ac4db43239872143c19145df8d9e14ba1cbc599072e23e429e885311b21e5c830807d1a2a25ec5a188bd166d0e5ea83839716b115c631385ce8a5f547c5ac4397a1ce417428a432391022f7210ecad9156e01f61f8893e803301f400c8a9c829b1fdc2979260803300643a1814c803305341f3807d029a0ddc00c83cb080e1ffc41789151475006600c807d029a030c1e5821d16a616e4316421d87d62d4a0a6c14d00fa30ba0a6c07d029a08742548a94829b05344738018829b087400c814d003201f457d859b1ac2306468a879520ba232c5a9421d80fa2a7410e874100320fcc03e90a91ac230642e38afb06462d4c061804901b228ec5ec80b906ea2e841c484b91ddd0c8e9cd83970f29087600c83f30e8e42a400c807d153a166c6b0821d0186012451d8afb27122f6210ecb5315f630642dc9385273501f600c821d00fa05362e2842f123d01f603e814d091a05342b8807d043a1d048fc80491359053603e814d0ae21dbc0248951064616642db85cd08e7151c195c743184d0c8e3258852829b15c410e807d003205343a0804923f225846b08dd915c611a49b986dd0dc62b1c57e867d07121544397414d843a01f43a0801923f215c4024859914162b4c4b094ff1ac21e6c3cc8bc310421f7470e8735057501f603e85711312177c2b8804914fa01f619584a50ae2087403e907d029a41f40248bca829b28b405e814c80fb15c4024859900fa0c8c9469061268d0c8e00c821d0ae2358402482190b320c8c5058975136d05e6435817908e515c610e85c5085e0062276c377195d132e94c885c85db166427682ec872b16dc155c3130a41087610e8a67055608741ca848d8e862a4a1cac0190e820fcc8548a5128a629f405f8cb50f36208453e86971a390aae10e82ab072a012454989cb109629f21cac2ab043a006454984a50b7216642e8875110a6217453e906110025204a64868f06e23b9c5288715193e2a32155c21d00320fcc3a390a90b722944440880914f9087610e848d0c5608742468741122508761558571099612344c980bd0092270c10e83eb0d65087605e84b30b7216641ca80e30efa1e8c429821d023a06f42e649c38b3226cc9c1879b104238824d9c74315d9264e02489518e862f2a2c8c6a9279515c62468741003232343a083f31a7e16e404c8389158e22ec5c144cb8556247c2cc818d07de23dc36f448d855616642658571091a41322b8c4cb0556012442984d9a0c225ea246c4b313250aae24682aa872f4174465439588d216e40f99061103a16645e5869719b61e1c99186dd0976107c26c8eed18690aae155895685f70a8c4a842aba07a0aac1cb89b285570e5c265857100324e0442990610b324d1c58a83e3019e4234347873d21fe0e541e88b2d27b62cf42528853103a21442cc8469201616420bcc2ab05f5059e0bc8167138303b4078801e937310849914963a68e2f2a2b8c571091b0e5c246862b8e862d0a246c7430b7218ac2cc84a5091a17322b8c5710996255c429879712c515c600c83970b32132c4ab8853207a15c24d9d3810a4115c63cb8aad20f615c24d7c3cb0c5913b63cb8aed1a2a50341ef8c08892b13b4576439780320fcc24a83969347129436f498d8b7226324c5c7971a2a32d4589451587ae166428a480987b650344c54397803226bc2cc8397156e06341f7835d15e50e5e4d983971bb22c721cbcd6113662cdc9cd87990fba1e6c41087470b320f6c151880913460dc41cb82bb28b211a425287350486517424349b79a2a32d45e149b38b7235842cc8627094a17342a3818d07de546c0a98c10917706341f788ba935f00644d784cb156d26be440848109962c724c5c8530a41132e2dc86270a4112061ed940d05db214c4ab428f8a82014a119c54715e505d671b8ad2803305d45fc817509962a142cc874100320a3c56c91f921522cac1f28232851f0a3c6ec8bb8851f16643a0942b16560fbc119c18d06ba2fca0bac59b0902012400c8233153a247c1478b5305da05d457d42ed890208cc51d804910b62f62147ca3b00922f6418282190b720a3c3d68b07015a071c0388ba101fe0e2479142338032120411982ed0646442c024801913ae05d44f5432380922c7456983f507ba44845b642ed8032132c24082330e820bb442d829d03e227ac1fa83ed064634fc51142ed8902012448f820112c226ec3cb88530b6e53044954233890201241198a7d0e72272a119c4810092247c2dc898b135e0fc4873818d0f461e9c3d286df0ec61fa42a182ed27b628fc39c823285db06341f885b903e601244d98a0b01c20bb24d9c3f103e61ce49558a2285db282c5e183d106ea0c3c1769430935f2b4c39c89d6931708044b089451375120624084cb0032261e3a08986914b42a41d792d91315103e9cd8c9b275e3064624814b081d) (ReplayFast.packedGroup 6 0x2222090c24d210a207c18885da80ef2a9403b8a9d02422a4a185c3a705524342090ca7d0616048418489ca82430c2c4e580bd094e388440d882520ba1e148f681210d06299a185ca9d14fa1a5c25b87450bda156c54c897309463ef4a5e8fd080ef01dc54e8a8514fa442c4e54077953a2a945428a7d061612dc3a2832715261a5c03b8a50861729f434b85a525f2256c2ad8a9912e611a43d184a30615109e04d852e872f16941cb417587d20dcc187842702e90b6693682d8887b0a8c13582f5261e01b2215d4f510f2202a207ca49151e056c54343d9a0463bcc23d902882770f440284005827600121cbc30307d224a21c8c45920a5085e1ba82171a290df62db841a86bb166ca4041a9a9d626840d4435186a22b7c0ab8af486a3054c0aa8c12865b10f421f85f680fb166c01a807d0e86261c617407d806a00641968035185e01f43a391f9003200d4625853d0de101f62cd807d0e8601f401a8019065b0f2c1a88c4a80fb166c1ae807d006a0cb4617874111590cb6196803515f614f41be8c1886bb01f401a835d1bba30ba1aec32d0722214c3cb803515f6345460c43318552007a03ec03516a60cc403e87410032541c01a8c2f07b2439c3d18797081e2bea198c03516a60cb401a8afb031e14f42318c1880fb0cb401a859b07222bec42987971a2a30645a9807d185e35845fc432d803200d462542e386f20f142014227a0be05d61e383e9118500d60ba87430069085e0a98a828413064c0104035844e00d410481750032183c21d8c26841310ac0ba4035842e089c01a801902ea125c3074035a5b200640ba82e32a0e06ac29e83dd0e82166485485ef01320f948a583710662063c1ae8f63109e3d6438787230e3600d40078f651ece191c30d832d04110cc63a0897085c71d042f78baa844f085c0ba8019044e0cc49c982e2866305d43a080190bde2eac2da853d158e16644cf862c844f085c11342e38b322544576860f196a14f44cf42278032089c2408b1d1bb22ada113cbdd1bb22bfa10bc2e302ea00642e383972726183c1138217181214bc3a7867d070a21ec490806911d6024210bc3e30a7a0abc2cc83d10a421dbc25985cd10a621543ed881d10661e442b88c350b5e064c1ba830f29d207340a58217015a347441c873519fa0cc22b8c6e328e914861f180cf293e083c61a814b0dc6542c49c4227803205d417183970c1e4e4c576852118121664113853d094a2bb42e385cd10a61e5c9d7814b1c0e1d3a113caed0a7a1b743778c35044e12f4414452f87c6033c29745218a7a26621cbc74128550df60c9846285c700640ba87410b8e0df41718397092f1204315439782ea1d0400c88a52a0e247c29e85990b9a214482e90e708762d2a171cc39114a0b8a1bed50706fa0e5a231c37512bd0df629e859906fa125c231862a892f14f46b08481156e266459b44818a7a1664231c18f094a23221bec53d0b320df43158bef031e0fc44d1437d8a7a166423183db10a2214c82e879721ce2adc1be863307020eb44d343978b322d641f7818d06ba310a1c8c5b512110d462da853d0901092e252824a84f709ec98640d38b72034c29041ad81d224da0bac175035a00641c841ad86a205d42cc8019035a125c5208bdd06ee0f1c1cb83e7080e1fdc3ff905d105e316c5ac842f0b661482276c53d01f50a861e383c5178506b62cc84ed07ce0a8401085b503590a8615084978b6a14f424b452f9f56335c10782ed8aee059422d82ec8543033c71983e3189e177c1bb85431f56083c720814b02ca1fec150846e89db0f9c1bb859909da16d429e88fc89db290460f949f11b6313a265cb1d12022caa212c5b70a990e5e0278bfe86a305d400c8351072304142598021207a284a1a8c1750b3200641a8839115fe2b4c2da853d06ee0f9c212439187920e4426588f887230f9c2768bdc86a316641a883970b6a14f42e7885110ba41743f288012a020e4429789d7156e2b6415183f701e60ddc1f3819305f2375c132934c8a5f0f24240c3e710090e462da853d0b9e21443f283e909020e441e48ac706ee064c87a83688903173c42e880107d24a521cbc59906a22bfc1bb83c91bae1fe4830859911f61cf436e868f137e2eaa1a8c37706a216d429e83e70b9e2174400834b01f60f24571435187ce0d421becab71a2a2cda1a8cc1f16be2bfa0e5c3b5074e0d420d6c53d079620120bac599003205d41be80210a7a4e4c51684b30b9a21543c8885320c21e5c14590e317960e5c0c98b8f070a19f4490865b00e21b740e58737029606b21cbd3930a7a12cc2cc85cd10aa1e44604819306ea53a4613437d82ea00641cb80210a7a16d42b884b306fa0f7429783f522421202297c01900420df42b884b30b3214f42da85cd10a6418429e85992a3e25ea240d0e316d90df600c83970b3200843a3907d035614bc6b0837d090114be3a3853d0a5e50b41c483e5127e2cdc0c983751ee915c62cc8019072e008429e907d108d14bea8f8b0e89032de403e8b0e872f0e5c06c89610e8e3b721cbc3db0032171c1cb83f50c66448446343978902250c29e85b509664b641cb89768903166400c8a4113ae23e442987971a2a288c29e8ddd108d0e5e2cc853d0ae10bb611585f1025d087607992db127505d60ba8599003208749c98c390a7a173c429906112c6)))) (q (q (ReplayFast.packedGroup 6 0x2a1408b851509da2c84554891907ce0ddc2db891c89db13b428ac5b90a2a0fac4d745158b36547c2a38be489db2c842768e41164e1ffc41793db0b6e19bc592439790564e32093ca7f006a2f9a08bc127022e37745f14117824e045c5f7402d852e00b487b42ef8c7e3e12145d3ef2a6d049e08b812718120a2c1c48b828517049c08b91311811049e08b851505164f3c1cb939305de07c42ce8c39024e1d044c08c2f186a129423484bd0a6a172c4b48852824f0e5c61c82ef0b3a07c49c98127186a12f429a8c2f094a11a44b491c885df036c576428b9bba045c28a874d0f0a01241ef89430f961d041778c350a6a28b42ce82010c3e214c3cb828a8f970f7c51683870b3a23cc41647858e9a28b442d8bca8e9b37743a68aed070e1e1c3b78c2f221625423a6caed070e1e1c47f8a2c8bb301f45494515822e01f46ee8a92870744844fd43178a7a096629a8a9e849b14f408dc53b1531045e3a1824d0236045c12c83170b6e2b8c60c8c1f062212945e190e30a76304218bc49b15c50c462688cd70ed2057c2bd838284b3045c08d824d0b3a07c42db82591832307c5c18469011a4d0428a843f183a157c86185d91821096608b811b033e4e44077855904f223145c1425789523042126c11b00fa2a3208dc11b022e093412b80db15b21d0c4c0838717fe2fe45fe88812a562ee4430885284af01f4542424d872e0062093c48b07be0bba090c3c706064f7208dc743062e045c09380db0236144c563411b82360f7c1c3874d10a609340908957174109361c380ad049a33b4299868f181609645d5411b87be046c9c780cd04ae2302126c0c7019a043c0f381eb010218b2093c317022e049c03e842714a1049e18b83e9022e080403e8a73070a093433e8311024224841d791650bb6033409382290dde43b2322c4cd08b50c5e3a1831689170e1c6e3924b0abe41ac0468cc4872f15641cb4317822e0c5c24580dba0ea4d5c06580c501b5122e18b83cb0b36122c2db8ad317b207c44ab84690a2a214c3f7879720c2175481884db13022f6a245c59b12021ffc417848b12ae2bea245c9010ffe20bc3fc879706060fa44ae8b030b6e06244c08c48872f046c0b8811b033e021c0f2431780fa29f403e83971539045e08b864517c61d0c18b83870f0e250c1ef838715b21d34429894917e50c5e3a1848b142d045e08b8943062e288c18383e910e212d460843178f0a191408b83870f0e0f7c4a183fb0ede275c18b8a3f11e6240a18bd24b049a27ea177c3870abe1bbc17787290e5e0c5ca054785822e1e144a1478782da4d5c6c080d1019215dc087822b280e078a3c2c3e9060e12b44384117822e1d0c1fd94d107d2166c1e585b729ba437a0bdc6ef02f6381a30fc4ad0c3d13b62da83e707961d0c2cd837709d919163228a850e86166c72087ff105e20b450b464580fa1d0c2cd864513950c862a3894085c307cc0c685f304360b94170934a858f16a41e680bf058e4d1c449889d0fda1e7419043458b520d123bec3f125d11dde7368fb71f62117c93a47678b5205344449427278d0b1e34b80bf058e4d1a39bd4410e491c56005800703611c0679c8f2d037a395a378ce9d08a240ea367c00702fd0b66a5e82d88d73234c2c946b3903a10f208dd39115aa116a06dc10f0af215dc116822b075a03bc22d811b0291028686e8fbe812b542406d8095014103b6076939685630f343ed82b10ee91a0e1818b768cc30c3c5c0465b8a723d52244c7f50911192e234843e88df1f143e94227844e439210ec2a304390e0e067845b08de06743b6430187060c02108c16b04210c061808161129d191e0b081e284b30e1c0468258843b24ec1fb80f30332067410e806d0c65096612c892086030a8c1804633811a04ba316c16102e2007a311c18b2661127e24f82f886030c0448b423986e6308211bc23704721fb22fbc74b1089177e25e8b7c8b4716b401b452f88d2169434b8309017a388492e8825073e1f2c1fe45278d2e4d1c6fb889a887f16ec9b5443d8b3e11a4251876684df19c405a88b480ef2a9403b874b0bde29ca03bcaa500ee10fc5498a9d087a09ba241c67d23b602d4136866084df272c2d28469094e09bc53381a507ee294405d91eb0f361e643cb88210fba1fe470e848314e6107c34787450546476c63588590d4e2a344b984990ab6044439a86230a1509be4e584a708d20f2c2d281f307d616fc07191ed24861e8c528878707c612ec54c826f087602b4010908d0b821554290c10d0a4d10f621e8a72892f5154a64443da58e299c9888a510e8a12dc240867d0dfa00e435480b3087a2a343f9830f21362a7c2ad81110bca1c9455186f306d910f615183df210a10f443d4311862233d442c443f887e2a72240c6770d3a1b2a21fc43f152511ee37185a2887f2a9403b843f14e62a144e583070902125c23d84a10e02294223dc5a50e8a4f4437e868f08f6294488388d0892f170c33e87450b5a0f8c35c823f259246044b98fa0890338644e5443f954a01dc21f8a7288c71eac478443f896e1bf43a29311087e11ec5288a8d0fe6299c18785c321364b2454f443f896e1bf421f847b150a1fcc231447b8cfa0e1443d91ff1241118e1f583cb03e608643a28a8d061e426c54f85e512b62a8c0cb85f300f110fe9888a5086234924090868f06e2) (ReplayFast.packedGroup 6 0x1e7c3fc889f24c208a4203425f9ac230d212ec0e7070e0f4c2dc81f30a661504405893d04be098c1f5814d0ba64984203825d0c460234a7b42639ac2309a12fc5b9127a202c6b080e7070e0f4c0f98a2507d605342e99261080e062c12e88b303cd09761e98229928e077e15993cc83b716e43ab85ce82e31d740b841cb9d5e2bb20d8c30907ce49820b8c1b102e201149c48ab30a822aba0d8c045100a05c60228171154e3584556830907ce10620b8c1710b6e4e2a0b8c04516390586256841c8237065c49a40f78dba534a03ac715228a0eb418a8715036245149ec806f0fa1011607381fb07ee011449d819d01ea0e1c245807501ee07b431682a906924d0207bc0e712760e1c07a829701e618cc08281b303ae49e412a867d04c61ddc08d8e7b1e863f9c12e8ff280eb039c02280f5070e24ec0ce819907ee03cc03a81ed02e209da03ac0e7008a03d41c3893b07ee03cc0eb92db074e01d207ac93b033a066407983f7010e023413b4075a5b60ed4097404587ee0c74073807526ae05b483a857720ca44a48ac8045296a0e1c91b81ed0e261c5c7e58f8d1a6e3f9a03ac3f701ce0e1c03a80f502c2079c0cc80f70116043c08082a904aa0be42b1827d0dd20d4a07bc0e700ea058407a83f7271e00841c382410b36097c07b8fdf0a6a1a6a0b0c16102e2076a07bc31d01ce0fdc9c78021048203d403a86dd0dda1c4490580f7039605840edc1d30881072e18e80e707ee4e3c010838700ea03d412086dd0e221bb490580f70dd202cc0f385db033224c207bc04105de14ec36c40f580ea039c1fb85b70a66077c0ed859b045208b42e780f501ee160426e808b0cea110203ac0e707ee0e1c0fd871f00ea07b40f58171021e0aa41a4933e80eb1c7c073838700ea45840e581d70c8e3fcc7dd8e7b1e8619f412e8fe68c8f075c12a811a8397191c220411ba2c20e1c1fb819903ae04040e5873920c901d6073811b070e16dc03a471f81ce0fdc1c385b70b361c7c0f681eb02c205c40ce810104ed1c7e29984dd0b9d1b6629a86d880eb1bbc36e859b0b8e14cc38987170b9e12e4a6d885300ea1c7a39cc5630b02513a12fc353007e097c917824b0e551c7e830906d20622b9226ec8530f2e27ec26e8b6c8d3727e434d882c8db328c457891b1179d1a6e429879713f613745b346758c2e052224ac495185d13769c68ac682374d54073c4dd00fa039c08d80191545039e03e859b0032039ca8385cf14ce3e5c55145d98e8630d22b4cab713d64e0c58e454987ce210a0c4c18915350e5e1cb892a81cf039c26ec31d00b2358426cc07d09190c8e2ce85991499039e18e805901ce0c8c2db84c500fa132e2528a9c898b01f426542e78e123bfa073c31d00b20fdc0fd84c505ce0a8c42c869b01cd0b9e00c80210b6a01f417384cb94fa01f43a88a9c852f09b433a8296898b01f453942638dda1ba416780b304c5118e38b8352866306dc36c432387ee07ec1518d6d07be0c8c1b04277866209da1dac3b5250d0b9e256884c811f01a404741898312293a12cc4630ef9092e2fe8d8880b34b642ec8743006a060403e85d9049609642da805919a60f7c1e58dcf032e29443d1891b126901660c0803500fa1764125825919a6166c4748a7d00b2294212cc2591011092e03e81170bb200d42da81810496298437782e70a762972173c3cb0b360fa420d856910a60c0c8308a5314aa1c7ca40424b8796166c1f485b5120614d4429856920c20c0ca40925314a6131452a4189910229ea069c5511e2d00d696c8034809f19f439740358302045c0c4802101a60b9c01a85990e86092a01ac035009e2c6c2898b0a806b00d453142e7822e06040c480d300422d3c4cd82e70366132c26e8af700b22f5c2898b9c80b31d0c1e485b907d224040a687f9127a41743cb80590ba5132e1738c7117ae1d0c2a440d3967e30ac30780d2890b00846389357178e02b434b848518490b9e03e8a9a8313060408b82e70e860b9c0c485990fa60064265804909af144c58744cb8032135c4c087f50995135e276804913ba433426c87f885cf062400c85592702207c31581f30e7213b44c08aed186a20e4289933d131e11a487286a10f461e5c4b482e709ae4eba39cc0490ede1ce44a8481f8312034c5a14189985e1d0c6178b53003220fc4c088290312144c5cd8afb0b72207a41fc5b907962564024883e905316e400c84ed10520f2c4ac883f942245aa41cd0e511161252414cc7112851f2e48e83710f95207e872880b87ae217a0c4c59b079616e4872916b0f464174181879720c22144569818917b520262cd8874900b2c642a08b168feb2d543fb905d0b6e24f44b347f39bde174a3e9c0e9107d06260c4873a8c47224c44e905d0f3a087c31193ae8f0b068431644198b6e10620c0cbe3024f049c97e818089cb150425a85cc8303049c28a84e50f0a06042898b788303166c4a18197142e06045fc47cb87be23cc20d44e5824e1e14272924b0abe371c66286490cde1f2a272c785024e2fbc3e984e517fa2ffc31fc3eb0b3618fa272c55909ca2ee456c888117f11f4e3c287cb97de166c7578a168f0b045c595474d8c9219be462808d23724e9a31fc535296d1216257848489db156427240598442001602c80050409049e5f192d9024e13b228ac74317dd049e3a1812689db)) (q (ReplayFast.packedGroup 6 0x247c0028a23178614bc60c4127829a082c0a68127027a126c0b8816125fa2f1a0b8c14d024e126c383814d0a6a38dc97e8c2e829b049c0a68bdb027a045c5fe8373080a31220a6c127093605345ee813d02c3045c29a87b517b10536093813d022e05840a68597027a0f9c08b83c509362fd423484a5061e0dcc37187830d2e4dcc15c817c82c304f408b814d027a045c2db853500a61ed42548bf0827b10bc49d80f30aee160c0ce8199027a09a4108801e80670c1c019412782e20584093938917b5049e0b08127147d05c657e8161824e05840ed800502e21e5c4298903287a302465b8c1e83b70584093800502e21e5c3fc8499036300145119389178505c6a088a2319162f0a0b0c1b102e2045c2cb81270b6e2bb465b81610ebd06c60b881b1022e0f141fd8597024e16dc4eb8acd006506c61f48ad8835b2b8c24c8aec82e3165c49785b7024e05842e7885320c200146738ae2824f049c0b881ad25fa045c61a81f117fa05d45ed41ad824e2bf20b8c127000a03d407985b715fa167460e8135025e128405685d11056145a093c171024e50f408b4127a5fa06b457f8aed271e0f949c880ef033e05c408b85970ab209e446281db1592049c0d841db82e2045c2cb8ad9060606c63718b02835b05c408b81a39ba2240a0b8c59701ea03cc2db8171035a076c0d18135282212849c241ad82e224bc2db80f301ea06c411481ad04821354a084241800a189c5e04229989606b62cb890310a61e5ca72812e82e300140b881ad15c505c649785b701e603d40028ae302e22ba41558af6843f0a741f682c684174bf461a41a3996e0fd40fd8005022e30545e080f5085e24ec0798585033a0664097820b034638da0edc1db02b605620edc5350b6e045c07a80f3026a12840028bc321c630620d8c005185e2f2c9658c08835b16dc1fa81fb01ea10bc49d80f30b0a06740cc8135025e12841058053034714cc75b41718b6e533c29a8135025e128405685cb10a6207457d843d15e5058629a802082b314d420a414d86065232093c3031571048620f91f680eb0b3c346404580fa299a00bc6b310a500162cd8045024201d4002831d01ce005c01a8117024e0564299814d0a6a05c20acc5b502c2173a022c31d002e045c002812100ea039c01a85b5024e05640b085cf120614ec0b8924b1c66090c0568045167105c629d8b4682c3217440089011685056618e8017022e001401a81590a762d2a0acc5b50b9e214c3cb856880eb001418e8017022e2c72002c0e7000a26d40b08121063a039c0028017006a144409380750a7605c49ab80ad02b2149c61f4171a49638cc12180ad008a309a0b0c005063a039c00b803500ea14ec29a8aef179d00162cd8004829b1d341204005863a005c0938035029a048407381b31302058429a81a315fa0f2c0d18901210e00120b0c3f1296d053618e8017006a16d409380e702422f2c1e58959029a157c120864902c214ec3378a0282c30c7400b80350b6a14442e7821f045105361f8851104b9048697e80e680eb0c7400b81ad024d0116480878b024100162cd83eb0b720534467905d03e6088411b8004802f039c4c0804501ce05c41f0816d002e0e1c2cd816109da2c74a8381b10b9e14cca7681e7011a01d20d8c85320c24d1c5a94161808a005c0b081db0362166c41689ea8363214c42e9061100206c44ed89e483b7011400b8b1c82c3011400b80e701034bf45a1401781ce05c40b683e1002e4d549ab9075018a032c2ca838709da05641f58161011a020430b93fc82c307b40f18533298d05662dc81a301ce30ac2428c30802f05c407389b502c2005c01081db02b1058607392fd02c1076e1f58dcf032e417416487f70a6a06c451f41a387de065c4b28c34802f005c0ac85b91476247c3a8401782e205640d180e702da005c3fb905d0ba6062c3d041a381ce05c497e89b502c3076c0d183ef02c1068e0d18a2882c3039c0b889b502c1076e07392fd03b628b20acc59b04fa008412f83eb296e3abc0ac425d832e0974164425f81ce4bf42cd825e84fb2db40b8859b226e039c2ac816d25fa097c1f585b90cfa0954059827d01be52c411084a10f461b1483088e484fb039c0b8816d04aa0e1c2cd83e10b22098c16781e90ac6062c1d685d31a321e8c36e88ae84c709542c882cf0166158c17e83ad12fe0d3212fc75b140109765ed853517b9087e1f580e7070e16e4428885320ba1e5c10f91d30ba908a62dc85cf10a23e4c57f4171808a05c458e817115a605c45ed831d01ce06cc2cd8171045200a42a08bd28453039c9aa8bca83bf19ec6d94159940e1504501402987d60f5c2dc81f30b9e0e4c16488530f2e41846da8205040e001439d873d02b2027431084db005225a4439846d08d21a620b8c04503be2adc0b8859b04520df41e9885310ba1e5c83088012a1a1cf415e8d9a8453039c9aa81df008a2d0a0efc1710b36039c0f985b90b9e2144429905d20c208a41ea873d26aa077c576422982e2166c0739355070e0f4c2dc85cf10a61e5c830873d234a4524a8682b510a241740f983ef1b9e0b243f68c3906b6156480341df87d6452449281df0ba505c60b8804516aa15045a5417182e22bf40b8854115e505c60b885b903e6166c12e825f07d6053482e85d3044205341e9831d01ce06cc4d580050f2e) (q (ReplayFast.packedGroup 6 0x2ce41598b3d051e0b2400e89cf16590ace04a8087043a049c59d82290b3a2604596895710a61e5c8308695245a41b4861814b0dba3152093c127010d09061f382ca824f08a404a821d0b6e167412085d110a60acca0683df024e2cda159c22904bf1e5c2ea814b20c202542af869520da430c70440ef87d20b2a043c087012a0c7412f84d6810f0b3c5a180ef010e0b642ac82ee81df000404a8229040203bc16c411187da2fba077c55911ae4e3c9c885c50d8e0acc2bc8589099a0e8c1d780ef022201b4a4342d98eb2309a167c22905b216dc1678b3685b30f9c114809504be0b2c2db82290b3a0b642e842ef91ae19149c842d98952255c61f42cf8b3a090449382cb0ba10906252824085970f3c429943510b90ace0cf81e484bb2cdc12e85b5006909765a18b37124e1f2a114c09505960d7c0678cd7026e04bc2ca84a101be154c04a82cb06be033c09b84a1216231c41888229168e09745974229859e025416590b118e20c441598b2d04522cf2167c095059642c4067835f026e04bc06f84a119ae1654638831129622d2c59b85b7051e2d52165c095158e02343b8838d056e19f421a88ab15e500762578541082e108400e885327c2136c17942c9895e105c2108de8845316dc11442c798e21e1a160c59709c90af693c82d8847b168411e42b98b7e201a15ad4f1120d0ace3a388a4855716842b8421187d60842154c07d06450a863a1835c852f06045f0427d855e025202cc31d00b100d618e803480fb06cc03e427987da17ca013c0270c0509de1f1888484d307f4282425f843a045a0c3c4b3270a4ec207dcd39147502862599384812b4bf404a8bcb084a30bc04ac269072a09a407d83cb0b32156404a83eb0b72097c0c38005052a2eec0508bbe84d303ec002825f177a02542dc8187052a2f3413c8bd481f7097c04a80fb04d216642dc827717a212bc165427784be025407d8269079616e408d4269800a2f045dd859907d614eca5b40fb800a0f2c04a85b904be2ef408d8bd6812b097c04a8b1c8143150421080a101f5097e212825e803b166425784210a8209a442985cb0ada15ac00e4269903a20cc2b7425f84ee061c14a8277000a02540c3825f04d231242dc8c3f04f3339c2a08279113909a60028c1884bf166c598827d13ca097c1348479113909f613e829582de1ebc8c48047107909f6598859b169a2c242ac838d011a1e240f64279905e106a13bc277012a541c13c854d189509e613c8095030e0f9c0b79507000a157c13e93470d2e224c69e905d06e21fca07dc2c901f6062c906427d878e046c60c4279830e025413c4277812a541c00282770b3609f42a68c150f7a311a13ec54d0c7e312213bc095000a09dc13e8957169d09f64818b5484f305bc8c480ad0c022d4a13bc85320c209a69a390310c9e2cc212fc7cd0dba244212ec5970b6e1efa114c4a9051d087e61a943d181108461f88bee84170604a088be883b714ec71b41b18966082a0c3c187092a15946174187830e076c108821f036204244ab41b18b3a16e40d88bcc843f16742dc854b043e30fa108c005178616742dc80050a9630620edc211030f02540c381db163a16dc11484a911022d12114c5d10452214a120c4a9168908a63cb8cb516a5087e2ce85b9036105c62cd817084232bcc2cd85b9000a2b8c18984e083b702540028aab0b6e2abc254859b059506c608484e0830f16742cc8ab082e30fc407484a910d9046e1b9811a829b41743fb8498828743940c04127a87a2d52088c18703fa050a04ac095029a0084093891f09e204442db821115a5044604a814d0042049c2788171271204420d6c1b115c505c60a68095024e282c52084f113ae247c2db81da82c3157c0b785af22a2141c3759180829b049c0a68cc90b6a0254002859b02c22f0c0d682cb179505860a6812702c202549b78213015a0f0c66485b5000a166c48f8171043e0c242e890df10a621741cc87c520c22004160840b0652543a10fc2f1185d05c61788c1882c30534093936f015a02545058a3b1306226c34b882102e105360a68161095a02542528a04835b282c2598bd8829b06b40a685b5012a08462ce800514162f645e1820b852a17420edd3870b3a469c51d414da5fa05320d6d2fd0359058697e816081ef166c2da853b11de03dc2e5416182c212b40a6c1610b6a4e1c0a68aec835b00142da859b0ba2217440081ac82c34bf404a800513ae288c07ac0f5129228d209ec9611475044656982f115f503d642e8801093228b2076c58120c9025609386c701da025408b816315fe07c45ee8c4b043e2ffa079c46926e503b604a811701da049c0b180f325fa07c45e58c2f043e2fba079d2fd15d903b62da812702c6025408b8373061e0f9c1e5859b01da07c424c8767278e22243ff8bd908fa5292076cad315f6101456c4095824e0fdc217893b01e604f407a85810aee06740cc855f026a04bc04a800901da09dc35486a70d6e1ad41c681110e5d05361849090824f049c0a68a3f17b60bc4624414d824e05340b08cb7125e30bc5168bcb26be2fba0b0c12702c200820b8cd1d1475058629a85b5123e014c0028bc31c6e30620a6c127000a0a840a68021271e24bc1f2811702c253c42048d5d0ff105861fd8160829b049c0a64161942e5344a46414d897a14d42da891f00a6) (ReplayFast.packedGroup 6 0x18c114825f030200d410587ac85671504195427d8596082e196820a84bf0cb4084876e84b307cc12c416186f220043f1934305c503b61c682130abe05bc9b783a303da45640768086802f005c16041118b32347442b861e81f716d4551406381f605842ec8063091a150c2cb81090ede187c42a8791091a055c084876f06560dd4607406381f605842ec81110656018c19585410b2e04243b7861f10a6207412f862b0d0a2544914834c84bf04243b7832b0a82165c3ab861e80c704243b784b5136616dc03141618e8217bc0b0420581c6194c9424161822203ec3a092fd02c20f748fc91f3040a0dc4539859b095a16dc3eb8ba702ae17345cc88550f22303a102c109062e0ca44c689ea82c34bf407d8ac70b6e042415987d713ee43ba07dc10901f616bc12f876f02c2123419580730a8e081401084c70aa209f42e2852d1ce509f6246832b0a8e04243b780730c56038c7398f170c2254da102c25f0409058612f80fb0b5e044416c83e305e603240b0827d09921dcc44642d981f6044418e81090e820c4c01087af0f9a32f431d86e701660b6433e838d05321f548ed43138abe0c743a0851109c60b6613e825f822225e407dc74301f6097c4d9859b02121dbc1ac894284bf514c08840fb821203ec3b789b30b3625449c6879710a6097c24684730c3d097e07d810904be00844d9876f12a24e343ca905d0d8e4a14315425f81f626cc084876f12a24e343cb88530b360c4a07dc10904be008400c8109004232dc2cd80fb13ae2adc2dc83ef15a62bec57982a5817a1b4207dc109004232dc07d82d9163a0a945ec42d9a71a1e543cd905d104238849428b5281f728ec505869701f5097e97e825f05b210ec57942d98b3a0c541a482d91531097e08489d704be272a10bce21187d044619684d90e860d6c19681090222250c2da82170b3630bc25990b10bb21b8c29a84bd0b9a214c41984e708420caa1adc32d021204444a182171366166c1accc2f12de1e5c429831386260caa088c32d02221452164c3730591044619689510e860a7410b8305079a0cb42cd8c2f096602f434b8111273d0d363a18c2e865b5084196434990560c4a196c07d0e824bb45394323a5c64fa439687270c0a17e4a3b43158b3a4e0c9cd8a7c862714ec30f40fb941603ec4eb421782121dbc18a83f5042e0f741c14217862a0cb418b831302121dbc1fa89d70b36097c01085c5254a085a18ac31520ba2144196831706260c8c2db859b0b990c4e2a38312865b04246f2876e8653042451f432389520c4a18bc10913950c5608488e28627042451a403183f60f8c9cc876900621eda179c5af28e50b6625682d885df039459242d98a7a16d487742a587de1d4a06ac2d305aa1904152804701a90b3e1e7831d0486487c88c828e85970fbc0cb859b0dbd0b261e293f88567294454c82c9153d042608482b325fa0062084c2b325fa042403e8aa2859312a403142b38212183c00c81090c1e156413e93410cfa023419582a9a18610aa147d31b245909f62e3874e84bf167429e818884af103c0ed84de84531d0c604421d8a6a0562105c53b0655081621d832a83b7054c0ab8ae680f3373c0cb81f3078a01e41b9830f04f106260c9821682b312f423d4143930a50246e741278dc648fa084c07d021212348998a7282131d0c97e832b0a221d62077c4210dc611aa04ec469087e206c4dc408782c24dba029c53b151100a6014807d0e8e429404c4029803a01f4549801d00fa00a42dc80191546039c54683c5023500a600e8045003a16dc0148087098900a62878029003a01f452f80e714b20e5452d40298052014c217857719ae0422029c01d00fa2a7400e807d00322a8c02984a50b6a007426240538052527c0294029805201f400e8a66805f0b2c4ab4029803a01f4014802f01ce2a32017c02f003a006403e81890b6a132c262402f803a0d8435083d1055201f452884cb003201f42db85d110a2214c54e8aa311d2209c3cb90611022081c102873d20da0274017814f0d221a4c370832c8053007403e8029003a01f40778957153903be5428a9301de2942029c01d00fa0064551801d00fa00a4093801d00fa2a7400e807d0b6e050c25280528287007418b405380a6438c53c4127803a01f4268814b02b22a7a084c01d00fa2a7400e807d003229f455181db1531021e03e801d099500a602c811714b1007697e8109012a021c014801d0b7208a42ce88d50ba2214ca0683df043d0426014801d0b7208a42ce88d50ba22144429905d0f2e021c872820a810f00742dc82290b3a00a446a85d110a641843cb80950abe0f5c836873d275e26ec36e868f029602b44534029810e049c00e8095045200a4250821d0212144c6b68143226e02cc02a88610f46174c0c593a9021a1c14362414387d616e4a7c87ca821308a4014820109521862014c2290b7216742e8885d100244041b888530f2e17540a5885120ba174c0c5827d0366079c29983eb0b3a0b2c0144087803a021c11485b90b3a1744428905d0212050a093c01d024e08a44c0825f06e6095a12fc3c92782097c3fc421d87d608a41e485b90b3a0dc4a55937b278d049e2af85b9045216742e8885110a6217482e87971002174c2ea83592201021e25484a5187d007604a8087043a049c59d84a508d216dc114859d03e2))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec18e80510036052c4c287d90fc21fbc4118d2f00a714642754051a1621164106806503c5012600283e3047e412c056814b130a1f7c3f087811046047c22b84ea806b0014183802fa91a314200ec0050032104461d4019803a00d42b0874512aa03fc2c080870c9a00bc5aa8b4b00f600645a9402f92aa1604043802e808b0a742d28697017a4f4c33c87c30dba1f242b9848918a900d60028b5b003b00d40228005180201e400e40458e8a25542c08086806b007401a80450ac2042c07f8bfd17e601ec0244045800a007401a804517f612f42de81f323da1eac5078bf6808b00740858035805200be2b08a3f01fe071451d864d003228d2014c0051485007600e92fb003a1d142b089550bda03fc2c085b3010e193401a8045005230d425086e3005e2ec45f3890b01e500a632680350b5a0f8c825814b005101165068a25144e28a429b842101d23c9a01ac0ff13c22ce459d8b3d02d20062014c0ff03e601140b4802917d22f9401a8be6805330d40148c23009314dc78b4029897a07cc01487a3238501165128a27145200d629b84690b4a00ce25e8126805f205c617401da5fa00145a0801d145500a62d086e3106641844b484ef08ea19fa00ec00517da0fc407081f307a200745e4829d00a21e8c702401d800a00740028bed097a30b42de8110803b42c46194019884214dc7934017874608b2002c033003200a40178017000a0a8c073801d07ee07ec1ef90a71ada02cc17f911d0b361a3c01a85b5123e174442990610542006407380350b6a005c019802f003a166c9aa8aed145a061c61740298052166c00b8019000a039c017801d006a16d41ef940d10a6247c2e840298b3600640738017003a00bc9aa803313ae072c55b401980c600a400c8033002e06b2014c04900b200644a18045014200a40294059805e005c04a8765009301142ce80170032288c604882d10a61e5c8f58c18808b00cc00c8ae28053250c29e80a08033018c0148019002e0114024824d12864e24a604049803200a447b4045806608cc5284029805200d42da8017012a00cc017804500921d9404040498b3a00d42da8017095a09042e84045806a00a400b8095005e1d9400b80f48053006401a853b00662bca00cc0170052011407b805900fa0284024801880fb03dc019807d14a1016602280f700b203ec00cc019004103ee00b88b718160904549405980660f445288aed06f2166c02c40f781ee167400b80351816214c3cb922d20c2505c304906d0dba0c942af8fb51f0a0e3416740f7806a16d400b8095006600bc2cd85cf10ba200424c876515d90286017801701f6250a024c0170b6a22dc4e5938b14f9011607b804501ee005c01a80fd0092087a022c0450b6e028207ec0f7005e005c04a803501f70f6c2f58c0a81ef00cc00b8afd0c3a068c01a8a508143250c01a8033002e16742e788530f2e4e6c916941103de4e2c53c4059802e1522024c3c50066533c00b85b507ce0a22022c017116e087454f403380fa011402c8a6701ee011454e8599002e00cc082804901f612cc2e8885d1002039c24c8a8c808b01640178017012a1a145a98059006a16d40178017012a1a1415180330b3212cc2e8885310ba4184400804516860a8434780a1166e216458740a1802e126202cc16d0065011600b8765012900ce00b8029139600bc00b8095006a1a144f5859b032e247c27f402f80fa00bc0198a85006b005c04a801d128500ce017803325fa2a12019c033002e0114014802f022e2fbc56c8429142d00ce017803301fa2a12019c02f008a045c00b81a317f900be03e8045022e0f442cd8059002e00a402480a1004216d401a80810066011408b8059002e00a402480210b6a028401a808107d228ec01789d6806b01143a380348103005c0148081145902860508017005201245288a9d139603ec0d840a18b3a166457d4081802e00a457694d5185e1674050851680b3011404080fd0b36045c00b802900922a744e580fb0966016407bd07d152502062cd8045022e005c0148049004216d40d18a9f189228fc2598059082230d202cc01707d20922019c5b707d2005c019404580c6011409c8b2a808b04e4022808100b22adc00b89eb14ce2cdc9cd879710a60c845a54081802e02544a18045027227ac55b83d701022d542af817116860e2c3a380f7169505c6493830710e212d45a54081802e02544a18139120614d40d1885304ba2cdc1c58860808b04e402281710272005c04a894301022d546648b53168612cc493830710e1020600b8095128605c409c890310ba2004717808082e304e44f540fd802e03f207bc4b501ed04e609c8a1702db005c3ae41398b7204e421c905d10a2005c84c4139802e05c451a4111832e0962084c2ef13cd03f685880948093005c00c80490129018e00b8028806b005ca158094802f0cb41a680630452042401a862b022e0fdc0fd876f0e82005c1ef8943054635b409c820b214e26cc05980bb022203f200bc32d0b6e018c114810901ce26042ec876f069a254405e8017065504463478110806b00d4256825e806b0cb4031822901ce26042ec82b3065a018c11485c7006a042412f80e704fa00841f7834d128625442ac91370b320e1c2dc83970b9a1b7c4d9885103160f840b6905d03d2088406f82630e9d00d6196834d0b32) (ReplayFast.packedGroup 6 0x33bc15f424987160ea488a424186ea0c3c37192e0847f18c431b86ca8473042c4a293ae811f0a0404742338a323f62114c14b0139088e2de818f0cc500160028660844300143414077800a01da10fc00514c9087600292de84270014a4d420d800a523a105c005290908160028a7083d3001471d41e3800a2ca20ebc005147107560028c3283a7001462841cb800a314a0d8c005156906b60028b408347001454841a1800a30b20cec005182d06660028a8a832f00146034187800a2a920c0c005141105c60028bc882df00145d4416d800a2e020b4c00516ed050e0028b6a827300145864127800a2baa08fc0051601046e0028ae0822f00145d24115800a2e7a088c00515ad042e0028bec81fb001462640fb800a300207bc385124103d634e946881e716b483a805281df1cc4399802281db0f2489f93be817b03b455c80bd158103b605c80bb16c903a61d1921c81cf00145808c21134a314204ec5ad1b01025604a8005265a313204ac0050b4a4cb404e80e725be027c5808c5318a20c3c0f8809481cf001404693410cfa49b44558c44814300145a8409d800a4cb45d680050abe0274622409f800a308204ec08d268219f4154409588d210fc3ec848e810b00145218053803200842ac8053000a021402c801900422f246038c2d012a0a5461940958d2e099c33f401b803200849c8801b271d021600c80210ab2014c02c8019004202149c783a327221564862857911ad021602c8005293601f401a8c930fee020682e805a80fb001411c405b800a016a035ce81200a0454775405ba50a2d6a02cd2fd005d00ce22c82d0805f0064010855900a60064010802f0d0a0a8c3b483e3042615640198029021a423416980ad019249b402c84b905cd016600280190042066c3dc81eb003e12e46e98071010a472c02d8b0d172e34ac22582048067006401083e30ab200cc02c815f03aa210410a806b08b101663b483e32096083c27d884080670064010802f0ed20a8c1f182130ab201f4064823f041e21040e98029211a18e486086bd0d761dfa017c00507c6084c019856700b20e340148e3b008a1d3c0174059803200840408033021a4e3c1d7939128be0f8c2ac948b10d100be0028c01005e3082019c0190042156401980538b820eda019c019004202041fc810d0df21da41f1855901fe19440cd80590e121c3404a803300a6412c2bb8528812b0f8c0fc801306360c3435584b90d81016600280190042066c3dc81eb003e021496f80291c760162040c01900421dac07f801900421da4328807d83364ea202cc063000a016203cc005188901ae0d093a880c700145c64059a2ee2d6c8f6905d079637ea019c3e303f205ac0af80330b1e1eda029c3e30af21334447858c806705ac0af876c805b37840114019800a00649b2809f000a00649b28a4280330064016935b005a158401985ad00c601ac11d874512aa17b42c085b30942021c02c8b3707d630645e180bd00a5016650e89ff13be286c02c8a1e80d700b40198019034a414c85880ad0e8a25542d983e71446014c59b4063806610ec6014053983a306460885a10da100ce016801926b600b42b085ad04761d144aa85ed0b0216cc25080870c9a00cc029806300d601e403e8b5480f312f429b80790a6e3efc210842d17b101ae62084bd00d5018e51a8a3f097a14dc5058063147501f61f58c4118922f6c2d282a480f32c740318b5280d72f4c2978c3e80a700cc016874512aa16042b085ed010e12842d6823b00a5018e2d080ee80b31a5c2d281f30139014e6178a2d17962d0c61a86970b4a02f42ef4033805a1d144aa8581010e16cc2d6823b00320f8c035904b0ee6052c0198b0f0f76050a019cc2f1686309c61a85a508d207cc29b8032805b001461080190ec200b2028c005175900d60028bde805b00141e88045006a00a4016805107ce2d6c5ef830f061231342d28697017a388423484a727ca206c1cf843f0e9e03b46284051800a10b45ef402d800a00d43a0804500321a141f38b5b0472065c187836d1b9e1bcc3d2874f0fd20e3433e83690e5a09940168f5c806b011400c8029000a00d4626800505e22f7a024c00516b500d6002868516b60f442de811a804f0e340274019804e4d9400c8be325fa009c2d693650032302411d802700324d94511810b166d009e0028019004e0a5c50a8031800a027a013d2fd004e00d41c39357058e41d42bb8029008a00c436e924f1a3101160028c3a806b001400c8c20804f001400c81b3004e027c00c81b3004e00144f481970b7a0f8451c8213147a12f412c4027800a28844b68b35180e0fb40cb81f30b7a038418382230f4e41743d487ab0f021f3c3fb861307960e8414f8c1711e24f1421d8e2b0986009a00ed1dd045a006e1d190c4803300642b3800518020074014801b006a0c1c1f4800507a231346288bdf061e05bc0224035803a00a400d86e300630c1c0028c4d27ce2f7a00dc005003a00a41838019063a07e40d983e321621da401a8741189a314407285a5094e1b8c02485770af615f400d819d033209c43b68459044a083c1e081d503ae1b4c0188728809312f41f1904b0092052c4c287d90fc21f9441180531005006e00280192162007462886e3189a11a42d2831d047215e42bb857b0afa08aca2f801b071a2eb200dc22b097a)) (q (ReplayFast.packedGroup 6 0x1e7c0c885a900f203c42e081f3096e31e462085bf08d24df4478417b82f603c20c8c07901e206442d18af2832301e40788b4b07ee4e3c54c818f258e28d41bb8dad0f2e1fe43cd87c706120abc176839907fa30fa0c7c18f169601e407885c1039a1d045e98555187e064407191ed0b7e1e9c3b194310d4251fc2418b98839b01e40c78b4b032204141fd81cd15e603cc1388a98839b063c5a582f10323063c51a8bd31696064403c931115e603c40e6861918220dfc45c41cd80f24c4457983df092e0ddc54c83011731064603c80f10b821d042aa84b728fe01520c7c079258e28d40c78bd307ee03c49c78a9903222bcc61f91eb0f2e1fe4238419195e60fdc03c92c70e8203c49c78a990b5230fc8f580bb0f361e6441087dd1c3a1a3c39a8191057630420c8cd6d226e09ca0c7c079034a2f4a0bdc5a300f105861c78e6c824316842d28c3c81e3048457980f102c2334c608416180f2048457980f10ab605844c88b4a82c308ec54c8161184e0de411d8a991886540482e87f707d601e40908af301e2156c97c8a35187e05ec176416184762a64621818f043206ac1ba8f5d07122e62078c12115e608ec54c8c4300f2310429c85a10446309c1e582291822055c4a686e3055624341bc80f10e8220c441b883b16960c9c41087930fc6058425b81cd03a20cdca448c3f146a0644312834f073a0a2423a843e8453310c11d8a9902422bcc6208223184e0f841e585a10a7201e42d6819306ee08a45a592a9209602b40a581cd0f1e1e4440e88330ff64dd46eb87350e820c9c25b8c3f1c3a28d2114c377032601e42de8229110d088e621823b15320484579853900f216b483e88151696052c2de8e7f25ba3042090c12102ab309c5cc92bf00f104862d483d704762a646218155146a088c0908c1102a60de4321879b0f3220843ee8835055630fc10b80bb0512508c39a8cfd066d04861eb81211882064c1bb865a824316a40f880790b56156c2dd8c3f276202ec23487950f361fbc41084bb02420a22111ca350b522a641508c1107ce23845e984710ff221841c28b9882ab0f5c11d8a9918860bac5e9815504462d2ca8090cb0cca1e8c1b888611821088e03c85c3096e1d14240837b1fae30fc218892c82ab310c11d8a990b5207c403c8741096e088c5a585c318f2055461f8c41275e192c3ca42eb80f20bbc3a084b704462d2c9638bf30b9230fa111c5a900f20fac2de818f04465464a8d8c411822052c2d5855b05d6320a177c881187d08ee62182ef05e6309c03c83cb265a08ec00c8a350b5630fc5798c4112a607c425e879f0b7623c2179c2ef184e310c03c932d003228d45798b4b05e30f241f59243187d0bbe97d807882ab170c25b8745064e0dec579815518810bb66498bd282f70fac0f983fb262200bc01080770b7a28cc3d58377173221fc4788c410a3605eca498c1085d715e482340b9933a2bd405c8bd485cf06d403b40c18aba0cc406042dd8b0617a2162c06306f205b214ac29505860fac31742c38062027a14dc30701f50a568a7867d23da038c3a085bf020a1e9c3b184b901fa510c364427d9e12124c7b7402fa6224d94017426f886a3bc4219420f88d21f0466d41718cfa09ba051c0290062047c0c392fd008a01f4491803502e203ec05180290e820fdc018804501ce1d3c2af867d004e31ac86986eb016a029a0b8c029008a0c1c16487f90f2e0a52099c3cf1901041e16c8427026601dc0838377008904ce1e583d502e1041e07e82d90136072c1f08045020e083c48782ed0429041e21380350d2e02b406280cb04fa1f9c3e2906105860b149b68cdb04860a6c07d86dd02660fdc49d806f020d09f6056807703260f9c21380350d2e11bc162936d05360e6c07d836907ee09f216cc0310051046e16c81970792046a16cc3c5079e049a169c0ff1e22078e07180e503c503a607482f880ab12040598054859f0fbc0f987ed0536507a165c15301723cc48e88ecc851311a423b427580620a220d7c1af00ed099e133844f04e90b1e0c184f5258906be0c181ae827b0064248802080870abc021813c84af0b1c1b241db84ae076c56d42c78c1a012c83142c1817e281a15fc5ad067a4342159d1c70bd10aa633e8096854b19c433b80ee85430f9c0ff4297852e0c1c0cb429f860a050a14ec0bb03410a5608f91eb01f90a260cb8127287a075213ec265020d09d613a844d1d4109d6225826684e30f2c45442678de2114c81d42638746489212ec25d089a203a130d26d06aa18dc8bd425f832606345a741c386ee2e1a0dcc1c71ec506d638081b9036a070c7b141b99ce606e4730425d901e110c2278e9684b7116c8ee425987761ae2126c4c7099a06120c0c2e103010926377906283ff16a45af41fd83fa549c74241fd88a6228a0face8708a6115480b416b83ea170c2d6826102d6116c3d841d7a97a0b72078c53901e106060c682ea81e30de40ab8c688183157473081c11e59010e4b080b915f5000e012800300860304a2580f10e96075c34b818081e30ea496a40438086000c28e81fd03f207fc00f944529f9000e12481fd03f6000a021c24903fa07ec1268003938203c413a8003008601dc9ef8cf918c606d4691424d87520fcc20688bf004a1a3c12481fd03f20e0484b800729fa096c0bf80c1139a27b44de89f102a6) (q (ReplayFast.packedGroup 6 0x208407880fc80bb01141848034801f02c40cf811100ee01cc736805d0616003a02ec0d5016201dc0398111170e01741e58ac105424112007c0b1033e003c03b80731ce1017602e8ba681ab02c41c78051033e003c5b7807700d616b403990c11ce202749bb830b001a097c730406ba23e1c84193405d8162041402e820d05b20e3a02ec19f016201dc039811102c2156c0cf800f16de02c403b807302220414377805d00d63a3c5db830527b6008202ec6ef063a156c2d584d3001e0414a59805d26ee008202ec00f016201dc039819f060a3a6c185826700b9003e1028745033e02c41068205001e156c1c780d50dde01dc0828021060a01cc0f481932a4a41c41298e6481ab156ca5986ef0b56041412484c727b60a3412b815106824abc06a82710e8a1b0c4ce820280bb3a9473e8629048e1ecc85f887d10ce1b942fa86cd0cce3a9c3868ea0801f02c4106838f040a01dc0398111033e08cc5d38b8f06121d1473d83ff208a003c5d080f3297a10c43769524801f0c74391870f0e3617740078e771cea186c02e8867217e091c734833f21860d0c105904b158108ce058807705422e9a106c111016201dc039819f1cd9081608284b883873ecc1768e6c822302c40f3811106e2067c10681c30dde07a4861835302a2237a0f4c07700e604143068021060a39ca0e1c20d016201dc03981c303d2079c1b8819f29b60812106c0b100ee070c03981e903ce04441b8819f0ab6536c5c4820b824a39ba102cb8901e70a8407941e9816229cc2008111033e01cc3a28e7a83cf0acc0d8c37705660dd45bd419f820a02c404b411181c20812079c1251d2903a64b582a301d102c6070811101e6067c0588ac707ce2e841e49243161d02c655e8b05170e0f5c058416982d23c9c1738f2a82d30b8c1778f28829b0b8c7374127824e0bc41748f26824f498c17882f31e55044697d80e082170a7c0b440e1a5fa01f603e81e9071a041416c807d052e05340cf833703d204440a58053024e0c3c08581ad01c20fc4106811b03ce062c10d82790f461e94a0b87750fd219f43a082df06de1cb20a6c19f00fa07a4183810505b2082c1c682d2822301f40f4810505b20a5c0298337033e0534183811104160c3c2d48133051e1b74121867d071a17fa0a6c10505b2014c0d68239024d01f60228105029a00840cf82d900a60cdc0d8807d023e142402441b18e8201248a7809f0cfa0e34a0c89a8829b0cdc022830906aa05343a0914f006a009c33e838d0dd61b9c11980a6829b041416c8053033e0b0c1ac814d03610d660cf82c3009223349424355820a0b641a7c05301cd0d3614c926d03210d261798f18866f04142ac8330833f0cdc2b0810506620cdc0cf87450649044e73981131da90cde97e8337060e011219bc33701f50cf61f3811f01fa01f44be40dd87ee067c06e8559274a235c2668100866f0414497833183020082196c07304e6048a11ac2350a32147c81541bd9cda3ed40de8f5c803316b400c92f7004106ce0d9809700e6391a119c10d275a02d205fc0bf0d2e121a0f0c5e90d6e179a0eec05103b207840ee92f904650ca61948fd905c63f02119c745064a00845d987030e1a1bd411980f906510cae020826e86530bbc1738fbe864b4bdc190c5790ef50c6e02084330b56513216ec57b05b90c5e80782e3202d0c56177900c846708cc7b241b1a3da06c202bc45d00ad0c4e22f8056861712c402b43058a7e015a180c53700ad0bce22a805685e3114c02b42ef88a2015a176c44f00ad0bae226805685d3112402b42e7888e015a171c44500ad0b862218056857f119c02b42bb88ca015a147c3cf051d010e4b0804284b30ef412c42b987d6546a0efc2a30615076e0ed840e83af0e140ef413d81b604f20b5d27903ad057e0af816a810b0fec04240f3820a03ca029c10500a505f6318889482f30fb4170413187a205f2054c0a902f103be0778130856729a453541fd80261b3a0fac05703fa435c0fa419986ee0662157c4a300ad08861108142855749b40bd42a18a8a015a144c5c1056501ce039805684e712ac02b420f897a083a08cc3e305ad01ae03581191c91010e0218bd884e32d94133c309170d007e0448083003d07960f282e684bb162426680ab003d08ee31b889483b706cc0ed41198232044c777419986e60662114c1830291088e1338056842f08fc21b41cd8d6a0646455805681874b1c061818f8396060621d805682f7097402b41558856015a092c42100ad048618783eb06f20f140c0405780ae0552078c0bb284503b6a24945681630fbc92140799e1e0afc7ad405781da05ec03c83fb01e22fcc51a855507d20c1c3a28c3f0b4a0484250910b01ca11a45e9812515e60f8c0178ce9153203fc5a581f323da16fc15c905d0f5615d458391670d4a1a8c3fb8057015a02c41718c111c6630fc4ca807918820d8c26084bf08463c92090c07901e2155489c40ed80f203b407885c1096e0dea076c12102f601e40788bf3188217042aa83e9096e4cb41748a9915e60ddc0764121831e05ec03c8745265a03c45f98a990b8215542f2830307960ba46208bd31732048457993bf27a219f43cf868f021a227c39b418f896e01e20bdc18f02f62bcc61f8cb50f3620840c88217146906460c7817b15e632d43cd882111021d0434b80bf2742) (ReplayFast.packedGroup 6 0x1dc276809e80db12dc04180fb018601242df81f3003e00d407e869708d21694036881b20ba1fbc8cd84bb010e01da04ac0fd08d2016496781d2810712dc00f8083096e007c01a809f0606354c0ba408399a60ce402c803506063e8203fc4b72266014203cc469017d01b62d785a5094211a49918487083e02b48c4821502ce0e8c1d382ff0d620a7a035c5bf031a4e8c873401f896e007c028406387de084c0d6401f80f21adc2f780790d6a1ac400f808d2682231428990c30cba05542ac8063025e0bdc04a82a70231018e28980cf0129007e03c86b50d6e1ac400f865d00c601ac0c8816b21860b548c085fb0c76092c3558725018609ac02684fd035601b41d2931480d701e435a86b1003e018c03580790d6a03dc03b86b1096e0b545b880ad0252033c06680c7023e046c1188af9040e1e5463b804880c704b4482401f80f21ac48b986b50d6e12dc43d807f013604ac0968083011203a412e944b01ea0b5421a8525050e018c153868905ae02ac1d283e3065215442d88523003d018e2868062813701e435a82932186073203fc4b7031d01e633e8079025a03d40448435025601fc1738ca71f8901fe7f1849d1e3101e633e80f7096e01fc03c87410d861a3c04d809f07a20c3c04e949f03a502762d086e30cfe04c444c82430fba4d04199815700ed026e04d867d0321026e25b811f0cfa01e43a080f702d6430c9a0807715f2026c2998551013e06240e5409b8d8641c403b92ad239e05ac005812f036a094c9ef85c5098e148203cc67d01ee44cc25b84a1013601dc03c8155083e430c149809d023e046c57c80c50d1e0292062c2d516e204a48c090ab0bf242d40fe806f0369029639e8d1b1136054c4109323033902760b580cf194603d421a4079896e44cc03f867d008a01e439083e70d860f2c347840711121fe408f90610e7a165466b407980fe19f403c82df05d20b9c748409b8cfa4d041c690c302aa157c1a6407f8cfa0dc40c88079856e430c8c08cdd053101ae861819080c70a4431e94770e4d01660e9812501f900be9b28058803b047c1a282c280374da403f401785b2027c00b801b008a074c1e885a1134a1b8c08f8911002a1d0433e807702ae090434784b90d95006e16c80170052014c08f802f013e00740ea830f2136087400d80dd004100be16c809f05b200a4029811b023e00740ea82752822056c371830f0e821e6484d87dd06e2087419a867d0036090c1918020803b0b641a7802880370c040ac401785b2005c0738044802f01140148053009200a414a8076802b41f400a801d005e170c2d6801b02be224482580cb018a043c00b401d802a41f409e8101003a018c014401d802a41f4080802902c6036c24d8d5302da045408b814302de16ec2cf86e3041d005600a80eb05b208f40318106802b03ac04e816502ee0054075809d02ca0f84954807720fa0aec035801d08b2032404d91dd01be02947cf8e6b037601e2052c00f014a3d740c982ae8137069483e800d00de026c00780a51e223e4417289ee814b0ddc4f9409b857639ac0398194803b01ac15d80eb013a05dc1f092a90b5a01dc83e81f902c2007406b85871f3e355c73580a5038e4eea035c0eb00d60aec1f092a9013600742d18586813702741a1833b068e05dc0b28cd307c2170c3f5905504c21aec0c840158136116c12d9321002903ae03b80eb032e01cc08282bb20fa003c7354197a0fa03ac007819700ed03ae03b80eb0361065e1628196836341f41c781b11f3d0656159802882c32d8489488a081d727ec07580cf00c60584171822e82c303ac067816100e2032c03180c5032a0b8c8ee41958b5a412c0ca82250029018e061806282c303ac03b8309019e030c0b080638442018a0b0d07d0b5a07dc0b0430980ee41f401482bb02c306c40b040eb81d627ec18480eb057601dc83e800f00e639aa184d07d01d600a400784b904e63e8a075c07720fa030c075823d058a018c110819681d7170c2d692a911221ec41d180eb032a00f499441f783ee04b411791dd0cda412a171c12906ad00762d685c300390b7e74582f320410b4e74082f320110aee15d80670cd64e5444842bb8b864774116806507463e3a083d07d020d018e83e8062827b08f409e8058847b41f4a4f84d10622052c03b8427058a05b408b874f04790ace98889fa855f168c520429f8d6a3f0c1738fe0852f4054171901c851f40441719018851b406c1719012829b0bc40a640579f6a39b402b8fb084f7400c171900684f31d042f0836684e30bb47374267824a0abc7de425f8cfa083212bcf371e760aec72b42498e46118a123c15520e2091c17782f31d45091e75582f1208108e61778e7284673f2c1708fd6845349e407c8136841b083417582e11f81073e1828073039d068e81382e7203d02fe2d38cb5257602fa0ccc19901e2068a0a0c60b02820c32106cfbd05ce3f3a001c3f305460f6c8938f991b52000ca4a908d05a20c7c13d401fa10a08a400f420b9d0a0ba4806420585e20b8c7414203862e0b9c18a41a1894e06820f4c4a701f9067e899809681db3cdc0768ed2832f0e3c7cf417387de06349fb4111879600d407e809f1c420de4412880127f104060188052805b02d401640f385460fdc0808c6b261e1ab405a817281e306641ba819681ab047c16186430f36)))) (q (q (ReplayFast.packedGroup 6 0x3992024c005262200bc30a838f006600e4024404f849a14aa024c3e30546237433e81548067001401c8615262200bc1f185ad0066178c10a904b01a2156c89a818500920e3c387871b0e4609441499451059a029a024c0050aaa008403b914128ca079a019c0050546011401a855b262200bc36a803907c605ec38587170cfa05c41229451006500d61f1803480730014988802f012e00141278039262200bc1f185ad0122412c0028013049e4c440178606807300140d2931107c616b410a93f105fa01240278d69050e00e2027c00512d61abc2f64039800a01241f185ad042a0344988802f00720244032867d0b2200f2024c005262200bc04b403d800a1d1416d4039800a00e4988802f0b82011401e824d0a51011600283e3262d00e60029311005e0f8c0d285ad12664de201ac0050ab60af2018c079012900a63a28004803b053473982e91f7d0056102820a800b014401883fb000a00a400e8014806344cc022401d803e023433e8031268100560028029003e005402c874127a2014200ac059002a007408f80050052007c02984010092013c0c385bf031a0ae43d186691176052c3cb81d3013e26ec37780ad026e01c403585330a160014014801f002e41c200ec68f000a00a400f83cb00a6007400a805500b21d042008049009e00d40c381f30b7e06343d187ab00a219f401c80fd0d3e23c411f86350976016c04f825503ae052c03893ea80b70014014830f013a0ac40e9814b1d8d0156347807700aa001400a8029009203ec090805108c2027a02ac077000a00a4067801f0796014c17d8243009e1e8c3ed906100b61d04200805501fa017404f830f0cfe0cbc0e9814b0b5e140a02ec015009244dc71981cb10fe074a02dc3cb26a6005445480a080a701140298377030d016600a804507960124454818680a70f2c00e8e3f009f0054024919b030d00c6111855f0555007600a8062802f010402c4015802a001401480510cfa007c10684350112016200ac0050052014433e801f018617e42fd801509f244ba00ac0510bf20014014867d003e030c00a872110250056002802900a217ec2fc867d003e030c1948637225d001600a80050a1e00c400b80e10586013c0024017802a014c97e801c800b005497e80530272005c03b82c3023e005400286430f2a41741ed874708260f9471a400580a6005c08f803100ee0b0c1e78015003a042c1f986430f2a0dd409c8005059d014e8998014803b005c03b80310586047c08282cb0285005e00a907d002e078c08280ff25fa44cc03b801d00da2dbc9a88654803b0054899907d0271005e4738015808a005c01883e7001e08741e584030fee417400a821900b500561618017001e0f9c08280530092005400e80a280a7005c0188049002a0cf200bc04500a61d0402e811f07ce005c03b81ff0585005e029874100ba047c02283e70b5223840f88031023619f4082801700fa157c1c68409233223b458187f70ff2188436e87e5046e1e5c39589bb0de602dc057809f0f2e4ebc0f8814f02760dac401868100be1a6443b875480bb01140188105010a01dc14a8049058604140228031010a013a029c05300ba00c402782c280bb041402982d900ee005c078805d0aa2008410f81cf01021e3202ec10500a601dc33e84b900ba4f44045821f035607a47b0408b8d1e041400b810d01aa1c9465183e3224a0ca202ec053020a0b6402e807680a719f408280170abe0e3401388f50dba1bbc029811f0236026c34785a90e7e22743ce93af029607b404584350651026e08284b927a1013e027811f002a19f483e8199020a005c03b80a50fee12e405580bb07ce0d2c02e87410536328c1f1805501e61b241fb809b0546181439882f91092008413b8145032609f205dc04f023e41f402240aba0fa041425c82c903423e8a052c30f009e047c83e8077104e1f9402280a501f60c1c07282c90ffa1e0419640a5a0fa01141f3819900ee04141fb809b004216ec0c9836904ca07a407e846900ba0a8c24f909280bb0174022409b80ee41f40228105002e140402ec05d0221013e03b82c302a6190c187837502661e643c8809b009e00d44918044809f1b7403b82c306ea054c3a3807303a214cc0278050813701dc16186430f321e441ba8153040207ec08284b9014a0fd43a383db0bde120404b807304e6026c72d81c903a200840c18141031614cc286916c814b041425c80770586190c3cb87f9061e0dd40a981330402035439a827309320a74076409b80e60c140e840959cc206fc0de407980e206f40dd81b8809f0e240274059808e04da021c5570649000e04180e300f201dc04180730942000c0b9811c8007016404a801f015a000c0214059812a01e403b808300e612841f7818d04361e8c3d387970f02048c08e92d901362b6402c8ae2813702ec3218c1880b30f4402c409580da01e403b808300e61d2c1ee92d3112e104c0a5837107ca038c0c693f4810f0c141508a410b824b044d889d48107007c89989fa80070f6c036874b0432007c8f9908d0d62000a03fc01f008501e697d806d803e12e202cc30f06ea05e200fc4b700b2007c250811f006a01e407e405980fe016425b804480b3020c25b801f094200d407e80fb0b4a1a5c061804903e601b402c81d3012a4c8c0e5881b1042417444d919b0cfe) (ReplayFast.packedGroup 6 0x1d4016803f16c20d4c027827a804700a402c80230e1a0232011c05900ae029c97e86b50d7619dc338867d001e0164018804f226e008c15681eb0f0a07b2027c88313e5012633e815521860a62007c00f0052016402f80690092009c33e84e902a90126058800f00b200a402f806903e9003e024802900b200c40ec8863009e44c4050808d00aa003c10186bb0dfe0a3414b8735051d015633e8328809300a40024043817a1de201cc00d009d005e021800d801a1c8c02480c3001a1c84391803500aa005c17680d0802f00e400b807680ab08ec36540178186003439087230d96030c006872301ae00d499380c300aa005c1048f608093030c106400d8186003402480b5010202fc032803900ee1c740248d4b06ee408a040c0bf018600e403b8377010102fe06180492262015401a80bf1856099c61840bf8072064c03b406581860124106400d80aa0034030c01f066100ee00f82a8801b00e4024800d0076097c04b403b801a01542f8800d007201dc0249131006a0184064871d248200ec124806300ca076c1a883d91a9602061708fb280cb3d2c1708f4880c300340328fa3009244c401c8035041a3cdc38e9241007608cc124806300c101960068049226200e401a820d019a1c74920803b04660924031840103b60b8479a403b807619f48ad400d807201dc02480bf026e04d400680cb018d018620081da8093015401c803524ce0124030807701f20302030c3b108650126067805d003e015401c80350092038ca6b40498072033c00f805d01c2499c01a927900c652f4936913100aa037c03080490012001c1298cac8093033c0248055006a10dc834824b0e4d0186832806500c202041d6826304a636dc5b081e705a5038602087f081bf00d49368298819f00e402a80cf00a2037c07080e384a608ac11683f727dd038601a843281bf00d41144047808e012c03140cf806a49b48988039019e05f48c882490cfa079c0e140cf81be00e407080410096033c03b40e1805200d410b40df80aa00e41d8803529ae035a06ec9f90dc627c206dc0ab1ce9023e2998033009e02540478003060a0a8408480b70041033e06782ed132d033e12b80cf132e06dc1758e66818f031c73840d780aa083401a803904a610ca06ac05303f246244378593008e4362068c2eb1ce9033e74682eb1d21032606481a2819b007c7d182e11f41032e170827081930b841759020818f3cdc0e08fb2818b011402e8593014a051c2fe84308187007c05fc055066102ce0599070814b014c02e84f3014902ee1738f18816f017c02984c7014b02942c9804d00330eac00c40b59ec20b847af40b380121a1a057c3b103c902ae17982388127017c029852c80eb008c0598074802300240088092814f0164021c029009d00160218004810f021c00240a584f20012051c1e1000902861958004813f0c84002409d8636001204dc5f70009025616e8004811f15fc002408d85120012045c26f000902261638004810b19340024037806e0012040c8a1000901f6674800480f33a24002406f999a0012036d2a9000901ae960800480d34b240024065a3ba0012031c89100090186117800480bf1704002405d8bae001202dc54f000901662ab800480ab155400240538b560012028c5c30009013e2f68004809b17a400240498bc60012022c5dd000900f62d680048073158400240358ab60012019c749000900c697c8004805f00142c2857d003217a42c783bf0b1609e200cc019005e00cc01880050ac2156c0c182a5096e03e40f78d1305ce3422018c005006600bc00c85610ab6060c0ae83bd020a01dc40c82d119f600c41a84033800a00cc2b0807700e63192019c005005e00642b0855b030612dc0f78cfa8063267464c402f800a00640ae83b9129612dc00285610ab6410c8c682a524ce064200cc005077a15f410a904b00324d94669816524f20a9425b8031005e51ec0c84031800a4d9404b8d5f18ca0c4c6b5402f870a040c42c4019800a156c002857d042a49e41d9904b0bc6007c00c86d5231a104c0c887330772162c391806103ce00f2009c0050b5a0f8c8258005262200e40178615071e0014988802f007218540f38005262200e41f1802f00623e3c01982a3002600d44068659032100f663782e91bbd004e00281a500264c440178031227600e40108033216e08d2018c005262200bc03b8005262200bc02286d50c2a00e4019838f00d201bc2ad8030802700141f185ad209600140199311005e004c003806f0daa09342a7877a802700141c880390066004c266813f101a00142e0865f0a6100e61f18039007a00143a2867d021a1bdc02680a6807b001401c803304d6093c988802f07c606942d6803d209600142e090b3009d00f60028555007300148298005006600e40d29311005e06ac03b826b049e0f8c1518459009200f4018828311ba055201ec26d011e0a1401e404984d60a8c02884cf063201248c6814880a309b405a8d6904fe013400280b3014e178c3624049899e0c6436d930f0e260bd48ed867d0e36520a01cc00504da09ac1279311005e0f8c15185ad03f21bec12587450cfa182c39886d707820bd48ed86fd0d1e024412385d7042a19cc0774033800a168c00281a5262200bc0d58021009200cc01c807700a20014988802f041201da028c079060a)) (q (ReplayFast.packedGroup 5 0x1e40fd80c5016621ac361400781b201440fd8077009a02542bc80530112002400380b90542044c7424009813a0ca2003ce4d05de392a000c00d0002003c00e400380be003433b867128fe01d2000c00103f2003c0018005003e011c0428339086a004c2fd8007001213dc005805f016e004486c806c80230eac1d1801f007a077c0fc80a30b26219417f400b801e000400f800500ee001c02391e100350026023808b00c606a40f24007810a007c00c805d24ce13cc06a4001801e00043479071297a009400480070d0e0292000c01f000a430c007800300ee004400b800b086610d402980350bf6006c02f808b00d61d04000826902fe369406c8043116206cc4f6401b80420c140558fd88017003c00680078096001c0058005034e079200bc0050d7e435c0a891e1006a01ac05740118cfa003c00680ab1fb20bc473a400f800a007c006806100220244033800e80230014006806122ae003e04f80368007001400f80ff002200f4001800f002e00c44ee89d907c6009c00d8007005219f401187d511ba10d4361868b0bf21aaa013c01f001e000c01889d9002e001403b802700e603fc006867d1ca60bbc72a4031802e001403b802700e6004400f80ff001a026c8998021012e00c2007c027003e03fc0028077001e00ec047800d2266025c639403b801e001403b802700e6007c07f819f1ca1003e0018b43002e009c002807700e6128409187810ffa001403b83cb001d000e0028077004e01cc2508003042200ec15a9272807700441f1802700f6000c108800500ee01cc2508e350f4e1e0408e80ad00d9009e00f89eb003e001403b80830076009c5058a1706ee089a01dc01f1459009e00b801107c607cc00f8a3b007a03fc47187ab0b7e23c425d8181148227ec02f825911ba008e006867d02d1005e00f81c48023007c0e28011002e007c07f800500ee008c5208305001a3c5a011c0231c9e0d2417880d321ad008e07c805b0125004601180ad002e001400f8011012e010421a80f500fd008e00b801f01fe008c0028077003e009c759927913fa46042fd8673014a02dc0938a4100630c147294027800a007c40c8eb28047007c07f800500ee01cc75988191c9d005e00b801f01fe00147598f1310320ba47274017803e03fc011801f01fe004400b80bb1e25008e00f8a3b1e2611fc05d86bb1e35005e002803a8023001403b8073003e03fc727400f87ce364a002c00500c2005a002c05f005201a4007802900b200c400284e9004e27ea002c00500b20ca2002c0a7001e00a402c803100be19f433886770d761ad497e802303ba004404a8005011a51fc0cd88630dfe) (q (ReplayFast.packedGroup 3 0x260068001005201f2001c003001a0004028802900d2002407c83288013003400180da800f0eac0174003801a000402880070d7e013404a805321ae018404686570d76007c35a800100a219dc33e8003000a025ca3f8015005a2d82003c001003e001c0068a3b07ea00cc20983ab1a7e143c06c805103f6001403b804d012a014c04481ef033e397472282a10582021a003c00107ea00cc20983a7003e01bc03c8099000a001c35a90d526c20a2c9f791e1001a0072003c00107ea00cc20983ab1a7e007c287806f00f202640fd8005000e01140048191012e0a2c140802b0152148a004c00107ea00cc20983ab00de) (ReplayFast.packedGroup 2 0x5200e4006801f00060004002807700e601c4003804913f5001e039838513f500060008051000e00240028077000601cc03881fb003e00a40348095011206bc0f7800f00161c642748f5106263d3a007c07305420afc4fc867d1e75002e7a980dd0cfa0bcc7a840038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34608 : (runProg 6 (evenMask 217) (s34608,get4 s34608 0) p34608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h35 h39 h62 h63 h80 h88 h91 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s34608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7614,(R u1 Z3 1)⟩,⟨Z671,Z4802,Z671,Z671⟩,⟨Z1624,(R (R Z5580 u63 63) u127 127),Z1624,Z1624⟩,⟨(R u113 Z2510 113),Z6556,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z172,Z3842,Z172,Z172⟩,⟨Z1023,Z4973,Z1023,Z1023⟩,⟨Z1945,Z6012,Z1945,Z1945⟩,⟨(R u49 Z2688 49),(R Z6818 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4162,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1199 u88 88),(R (R Z5186 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2180,Z6182,Z2180,Z2180⟩,⟨(R u124 Z3081 124),Z7021,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z507,Z4532,Z507,Z507⟩,⟨(R u124 Z1452 124),(R Z5347 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R (R Z7401 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7691,(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4833,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1723,(R (R Z5646 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6630,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z218,Z3881,Z218,Z218⟩,⟨Z1065,Z5042,Z1065,Z1065⟩,⟨Z2030,Z6052,Z2030,Z2030⟩,⟨Z2787,Z6863,Z2787,Z2787⟩⟩,⟨⟨(R Z377 u16 16),(R Z4260 u20 20),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1315,Z5224,Z1315,Z1315⟩,⟨Z2212,Z6228,Z2212,Z2212⟩,⟨(R u124 Z3097 124),(R (R Z7081 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z547,(R Z4604 u102 102),Z547,Z547⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6392,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3460,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,Z7818,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4893 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u35 (R Z1789 u33 33) 35),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨Z2574,Z6692,Z2574,Z2574⟩⟩,⟨⟨Z268,Z4032,Z268,Z268⟩,⟨Z1116,(R (R Z5079 u20 20) u102 102),Z1116,Z1116⟩,⟨(R u45 Z2090 45),Z6086,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2887 120),Z6916,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4330 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,Z5263,Z1345,Z1345⟩,⟨Z2253,Z6276,Z2253,Z2253⟩,⟨Z3264,(R (R Z7200 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z579,Z4738,Z579,Z579⟩,⟨(R u93 Z1499 93),Z5437,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R Z6452 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3525,(R (R Z7447 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3767,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z933,Z4930,Z933,Z933⟩,⟨Z1835,Z5962,Z1835,Z1835⟩,⟨(R Z2626 u99 99),(R (R Z6764 u16 16) u80 80),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z308,(R Z4088 u102 102),Z308,Z308⟩,⟨Z1151,Z5122,Z1151,Z1151⟩,⟨Z2152,Z6128,Z2152,Z2152⟩,⟨(R u62 Z2953 62),Z6954,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z488,(R (R Z4418 u63 63) u127 127),Z488,Z488⟩,⟨(R u27 Z1370 27),(R Z5316 u20 20),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u124 Z2287 124),(R (R Z6318 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3333,(R (R Z7299 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z611,Z4773,Z611,Z611⟩,⟨(R u93 Z1532 93),Z5516,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z6502,Z2475,Z2475⟩,⟨Z3569,(R (R Z7474 u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7637 u88 88),(R u65 Z20 65)⟩,⟨Z696,Z4808,Z696,Z696⟩,⟨(R Z1630 u16 16),(R (R Z5607 u63 63) u127 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2514 113),Z6602,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z179,Z3852,Z179,Z179⟩,⟨Z1030,(R Z4981 u100 100),Z1030,Z1030⟩,⟨Z1949,Z6024,Z1949,Z1949⟩,⟨(R u113 Z2719 113),(R Z6828 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,(R (R Z4188 u63 63) u127 127),Z356,Z356⟩,⟨Z1215,(R (R Z5199 u20 20) u102 102),Z1215,Z1215⟩,⟨Z2185,Z6196,Z2185,Z2185⟩,⟨(R u124 Z3085 124),Z7057,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z511,(R (R Z4552 u63 63) u127 127),Z511,Z511⟩,⟨(R u124 Z1457 124),(R Z5366 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,(R (R Z7406 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,Z7711,(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z4852,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1734 u33 33),(R Z5718 u102 102),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2531 49),Z6648,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3978,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z5059,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2035 39),Z6060,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2820 120),Z6868,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z383,(R (R Z4276 u20 20) u100 100),Z383,Z383⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨(R Z2237 u99 99),Z6240,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u124 Z3101 124),Z7131,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z560,Z4656,Z560,Z560⟩,⟨(R u93 Z1487 93),(R Z5403 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6410,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3465,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z906 u20 20),Z4910,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u35 Z1822 35),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6720,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z281,Z4054,Z281,Z281⟩,⟨Z1121,Z5088,Z1121,Z1121⟩,⟨(R u109 Z2116 109),Z6094,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6932 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z455,Z4342,Z455,Z455⟩,⟨Z1350,(R Z5271 u100 100),Z1350,Z1350⟩,⟨(R Z2266 u60 60),Z6288,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3309 124),Z7238,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4744,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2452,(R Z6464 u88 88),Z2452,Z2452⟩,⟨Z3533,(R (R Z7451 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z959 u20 20),(R Z4939 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5976,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6779 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4117 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1158,Z5142,Z1158,Z1158⟩,⟨Z2158,Z6144,Z2158,Z2158⟩,⟨(R u124 Z2976 124),Z6970,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z495,(R Z4436 u102 102),Z495,Z495⟩,⟨(R u27 Z1381 27),(R Z5321 u20 20),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2299 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R (R Z7305 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z615,Z4779,Z615,Z615⟩,⟨(R u29 Z1555 29),Z5535,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),Z6520,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3575,(R (R Z7480 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7647 u88 88),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),(R Z4817 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z5616 u63 63) u100 100) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z6610,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3868,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1037 u88 88),Z5007,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 (R u35 Z1983 35) 39),Z6036,(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,⟨(R u62 Z2742 62),Z6833,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z363,(R Z4214 u100 100),Z363,Z363⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5208,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R u124 Z3089 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z521,(R Z4562 u100 100),Z521,Z521⟩,⟨(R u29 Z1469 29),(R (R (R Z5373 u20 20) u100 100) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6376,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3434,(R (R Z7412 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z7748,(R u1 Z41 1)⟩,⟨Z776,(R Z4861 u100 100),Z776,Z776⟩,⟨(R (R Z1759 u100 100) u102 102),Z5732,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2551 113),Z6660,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z251,Z3998,Z251,Z251⟩,⟨Z1096,(R Z5064 u102 102),Z1096,Z1096⟩,⟨Z2043,Z6072,Z2043,Z2043⟩,⟨(R u120 Z2869 120),Z6882,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4310 u20 20) u63 63) u127 127),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1329,(R Z5238 u102 102),Z1329,Z1329⟩,⟨(R Z2241 u99 99),Z6252,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z564 u91 91),Z4676,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1491 93),Z5420,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6424,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3491,(R (R Z7434 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z922,(R (R Z4920 u63 63) u127 127),Z922,Z922⟩,⟨(R u35 Z1826 35),(R (R Z5846 u63 63) u127 127),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z6736 u88 88),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z290,Z4066,Z290,Z290⟩,⟨(R Z1142 u88 88),(R Z5093 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2133,Z6108,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z466,(R (R Z4368 u63 63) u127 127),Z466,Z466⟩,⟨Z1356,(R Z5280 u102 102),Z1356,Z1356⟩,⟨(R u124 Z2271 124),(R (R Z6300 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3319,Z7272,Z3319,Z3319⟩⟩,⟨⟨(R Z591 u16 16),Z4757,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5467 u100 100),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2459 u16 16),(R Z6472 u88 88),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3545,(R (R Z7463 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z141,Z141⟩,⟨(R Z983 u91 91),(R Z4947 u20 20),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u109 Z1917 109),Z5990,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z332,Z4134,Z332,Z332⟩,⟨Z1169,(R Z5150 u100 100),Z1169,Z1169⟩,⟨Z2162,Z6152,Z2162,Z2162⟩,⟨(R Z2997 u126 126),Z6987,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z499,Z4452,Z499,Z499⟩,⟨Z1413,(R (R Z5330 u20 20) u100 100),Z1413,Z1413⟩,⟨(R u45 Z2308 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3357,Z7346,Z3357,Z3357⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4786 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5542 u100 100) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6540,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3594,(R (R Z7486 u16 16) u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7668 u88 88),(R u65 Z28 65)⟩,⟨Z724,Z4827,Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6618,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3876,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1041 u88 88),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u39 (R u35 Z1994 35) 39),(R (R Z6044 u16 16) u80 80),(R u39 (R u35 Z1994 35) 39),(R u39 (R u35 Z1994 35) 39)⟩,⟨(R Z2757 u56 56),Z6847,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z372,(R (R Z4252 u63 63) u127 127),Z372,Z372⟩,⟨(R u93 Z1299 93),Z5215,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u35 Z2198 35),Z6218,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u124 Z3093 124),(R (R Z7076 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z539,(R Z4594 u102 102),Z539,Z539⟩,⟨(R u29 Z1474 29),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6384,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3454,(R (R Z7419 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7767,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4871 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1763 u102 102),(R (R Z5742 u63 63) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2555 113),Z6676,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,(R Z4016 u102 102),Z261,Z261⟩,⟨Z1107,(R Z5073 u20 20),Z1107,Z1107⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6080,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u120 Z2877 120),Z6894,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z406,Z4318,Z406,Z406⟩,⟨Z1335,(R Z5258 u100 100),Z1335,Z1335⟩,⟨Z2246,Z6266,Z2246,Z2246⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7195 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z569,(R (R Z4708 u63 63) u127 127),Z569,Z569⟩,⟨(R u93 Z1495 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z6432,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,(R (R Z7442 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,Z4924,Z927,Z927⟩,⟨Z1831,Z5942,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6754,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4080,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1146,(R (R Z5114 u63 63) u127 127),Z1146,Z1146⟩,⟨Z2144,Z6116,Z2144,Z2144⟩,⟨(R u113 Z2939 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z477,(R Z4384 u100 100),Z477,Z477⟩,⟨(R u27 Z1362 27),(R (R Z5302 u63 63) u127 127),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u124 Z2278 124),(R (R Z6306 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3325,(R (R Z7293 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z4768 u20 20),Z599,Z599⟩,⟨(R u93 Z1527 93),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R Z6480 u88 88),Z2467,Z2467⟩,⟨Z3563,(R (R Z7468 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3816,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z988 u91 91),Z4959,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1936,Z6004,Z1936,Z1936⟩,⟨(R u120 Z2667 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z347,Z4148,Z347,Z347⟩,⟨(R Z1195 u88 88),(R Z5160 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2175,(R (R Z6174 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u124 Z3033 124),Z6996,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z503,(R Z4516 u100 100),Z503,Z503⟩,⟨Z1425,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,Z7357,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4792 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5558 u63 63) u102 102) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,Z7500,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z7633 u88 88),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),(R Z4803 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5598 u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),Z6560,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z173,Z3847,Z173,Z173⟩,⟨Z1024,Z4974,Z1024,Z1024⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨(R Z2705 u61 61),(R Z6819 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z352 u103 103),Z4168,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1203,(R Z5194 u20 20),Z1203,Z1203⟩,⟨Z2182,(R Z6188 u88 88),Z2182,Z2182⟩,⟨(R u124 Z3082 124),Z7030,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z508,Z4534,Z508,Z508⟩,⟨Z1453,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1453,Z1453⟩,⟨(R u109 Z2319 109),Z6352,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3397,(R (R Z7403 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7696,(R u65 Z34 65)⟩,⟨Z750,(R (R Z4837 u63 63) u127 127),Z750,Z750⟩,⟨Z1729,(R (R Z5708 u100 100) u102 102),Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6632,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3954,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R (R Z5046 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2031 39),(R Z6054 u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2803 39),Z6864,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4262 u20 20),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1316,(R Z5225 u100 100),Z1316,Z1316⟩,⟨Z2219,(R (R Z6234 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3098 124),(R Z7107 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z551,(R (R (R Z4618 u63 63) u102 102) u127 127),Z551,Z551⟩,⟨(R u93 Z1484 93),(R Z5397 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6396,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7826,(R u65 Z66 65)⟩,⟨Z883,(R (R Z4897 u63 63) u127 127),Z883,Z883⟩,⟨(R u35 Z1819 35),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2575,Z6696,Z2575,Z2575⟩⟩,⟨⟨Z270,(R (R Z4046 u63 63) u127 127),Z270,Z270⟩,⟨Z1118,(R Z5081 u20 20),Z1118,Z1118⟩,⟨(R u45 Z2096 45),Z6088,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6917 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4332 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R (R Z5267 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2255,Z6278,Z2255,Z2255⟩,⟨(R u62 Z3280 62),(R (R Z7201 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z580,Z4740,Z580,Z580⟩,⟨Z1500,(R (R Z5442 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R Z6454 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,(R (R Z7448 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3773,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z934,Z4931,Z934,Z934⟩,⟨Z1836,(R (R Z5970 u16 16) u80 80),Z1836,Z1836⟩,⟨Z2628,Z6771,Z2628,Z2628⟩⟩,⟨⟨(R u39 Z309 39),Z4094,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1152,(R (R Z5126 u63 63) u127 127),Z1152,Z1152⟩,⟨Z2153,Z6130,Z2153,Z2153⟩,⟨(R u62 Z2965 62),Z6961,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z489,Z4426,Z489,Z489⟩,⟨(R u27 Z1374 27),(R (R Z5317 u20 20) u100 100),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2290 u100 100),(R (R Z6320 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3335,(R (R Z7300 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z612 u80 80),(R Z4774 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2478,Z6508,Z2478,Z2478⟩,⟨Z3570,(R (R Z7475 u16 16) u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7644 u88 88),(R u65 Z21 65)⟩,⟨Z714,(R (R Z4812 u63 63) u127 127),Z714,Z714⟩,⟨(R Z1631 u16 16),(R (R Z5608 u100 100) u102 102),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2515 113),Z6604,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,Z3854,Z181,Z181⟩,⟨Z1031,Z4986,Z1031,Z1031⟩,⟨Z1950,Z6030,Z1950,Z1950⟩,⟨(R u113 Z2720 113),Z6829,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,Z4194,Z357,Z357⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5202 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2186,Z6202,Z2186,Z2186⟩,⟨(R u124 Z3086 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z512,(R (R Z4553 u100 100) u102 102),Z512,Z512⟩,⟨(R u124 Z1458 124),(R Z5367 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2323 109),Z6360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R (R Z7409 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z7716,(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z4854,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1735 u33 33),(R Z5719 u102 102),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3982,Z244,Z244⟩,⟨(R u93 Z1083 93),Z5060,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2037 39),Z6062,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6869,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z386,(R (R Z4278 u20 20) u102 102),Z386,Z386⟩,⟨Z1323,(R (R Z5234 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2238,Z6242,Z2238,Z2238⟩,⟨(R u124 Z3102 124),Z7152,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4669 u63 63) u127 127),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1488 93),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6412,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3467,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z907 u20 20),(R Z4911 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u35 Z1823 35),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u49 Z2579 49),Z6724,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z284,(R Z4058 u20 20),Z284,Z284⟩,⟨Z1127,Z5089,Z1127,Z1127⟩,⟨(R u109 Z2121 109),Z6096,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z6933 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨Z1353,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1353,Z1353⟩,⟨(R Z2267 u60 60),(R (R Z6294 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u120 Z3310 120),Z7240,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4750 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5463 u63 63) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2456,(R Z6466 u88 88),Z2456,Z2456⟩,⟨Z3534,(R (R Z7452 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3797,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z968,(R Z4941 u20 20),Z968,Z968⟩,⟨(R u45 Z1879 45),(R Z5982 u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z328,(R (R Z4118 u63 63) u127 127),Z328,Z328⟩,⟨Z1160,Z5143,Z1160,Z1160⟩,⟨Z2159,Z6146,Z2159,Z2159⟩,⟨(R u124 Z2986 124),(R Z6971 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z496,Z4442,Z496,Z496⟩,⟨(R u27 Z1382 27),(R Z5322 u20 20),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2302 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R Z7306 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4783 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1556 29),Z5536,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),Z6524,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3585,(R (R Z7481 u16 16) u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7649 u88 88),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4820,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5618 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6612,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3873,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1038 u88 88),(R (R Z5011 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u39 (R u35 Z1984 35) 39),Z6038,(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,⟨(R u62 Z2751 62),Z6840,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z365,(R Z4218 u102 102),Z365,Z365⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5209,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u35 Z2191 35),Z6212,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R u124 Z3090 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4564 u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u29 Z1470 29),(R (R Z5375 u20 20) u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z6378,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3439,(R (R Z7413 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7753,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4862 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5733,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2552 113),Z6662,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z4006,Z255,Z255⟩,⟨Z1099,Z5066,Z1099,Z1099⟩,⟨Z2045,Z6074,Z2045,Z2045⟩,⟨(R u120 Z2871 120),(R (R Z6886 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4312 u20 20) u63 63) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1330,Z5241,Z1330,Z1330⟩,⟨Z2242,Z6254,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z565,(R (R Z4692 u63 63) u127 127),Z565,Z565⟩,⟨(R u93 Z1492 93),(R Z5422 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6426,Z2382,Z2382⟩,⟨Z3493,(R (R Z7436 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z923,(R Z4921 u20 20),Z923,Z923⟩,⟨(R u35 Z1827 35),(R (R Z5856 u63 63) u127 127),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6741,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z294,Z4070,Z294,Z294⟩,⟨(R Z1143 u88 88),(R (R Z5101 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,(R (R Z6110 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z471,Z4378,Z471,Z471⟩,⟨Z1357,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1357,Z1357⟩,⟨Z2272,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2272,Z2272⟩,⟨Z3320,Z7275,Z3320,Z3320⟩⟩,⟨⟨Z593,(R Z4758 u100 100),Z593,Z593⟩,⟨(R u29 Z1508 29),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2460 u16 16),(R Z6474 u88 88),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3546,(R (R Z7464 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z159,Z3810,Z159,Z159⟩,⟨(R Z984 u91 91),(R (R (R Z4951 u20 20) u63 63) u127 127),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5992,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 Z2661 120),(R (R Z6786 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z334,Z4136,Z334,Z334⟩,⟨Z1172,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1172,Z1172⟩,⟨Z2164,Z6154,Z2164,Z2164⟩,⟨Z2999,Z6991,Z2999,Z2999⟩⟩,⟨⟨Z500,(R (R Z4466 u63 63) u127 127),Z500,Z500⟩,⟨(R u27 Z1414 27),(R (R Z5331 u20 20) u102 102),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2310 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3359,Z7351,Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4788 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z6542,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3595,(R (R Z7487 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,(R Z7670 u88 88),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),(R Z4828 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5632,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6620,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1042,(R Z5023 u102 102),Z1042,Z1042⟩,⟨(R u39 (R u35 Z1995 35) 39),Z6046,(R u39 (R u35 Z1995 35) 39),(R u39 (R u35 Z1995 35) 39)⟩,⟨(R u120 Z2764 120),Z6856,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4254 u20 20),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1304 u91 91),Z5216,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u35 Z2203 35),Z6220,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u124 Z3094 124),(R (R Z7077 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z542,(R Z4597 u102 102),Z542,Z542⟩,⟨(R u29 Z1477 29),(R (R Z5383 u20 20) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6386,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3455,(R (R Z7421 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,Z7797,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4875 u63 63) u102 102) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 (R u35 Z1770 35) 39),(R (R Z5746 u63 63) u127 127),(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,⟨(R u113 Z2556 113),Z6678,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,Z4022,Z262,Z262⟩,⟨Z1108,(R Z5074 u20 20),Z1108,Z1108⟩,⟨Z2083,Z6081,Z2083,Z2083⟩,⟨(R u120 Z2878 120),Z6896,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4320,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,(R Z5259 u102 102),Z1336,Z1336⟩,⟨Z2247,Z6268,Z2247,Z2247⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7196 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z573,Z4733,Z573,Z573⟩,⟨(R u93 Z1496 93),(R Z5433 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6434,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3500,(R (R Z7443 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z930,Z4926,Z930,Z930⟩,⟨Z1832,Z5954,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6756,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4082 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1147 u88 88),Z5116,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2146,Z6118,Z2146,Z2146⟩,⟨Z2942,(R (R Z6944 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z478,(R Z4386 u102 102),Z478,Z478⟩,⟨(R u27 Z1363 27),(R (R Z5306 u63 63) u127 127),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u124 Z2280 124),(R (R Z6308 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3326,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z600,Z4769,Z600,Z600⟩,⟨(R u93 Z1528 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,(R Z6484 u88 88),Z2469,Z2469⟩,⟨Z3564,(R (R Z7470 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3817,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1017,Z4960,Z1017,Z1017⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R u124 Z2669 124),(R (R Z6792 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4150 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1196 u88 88),(R (R (R Z5164 u63 63) u102 102) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2176,(R (R Z6176 u16 16) u80 80),Z2176,Z2176⟩,⟨(R (R Z3051 u91 91) u127 127),Z7000,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z504,(R Z4518 u102 102),Z504,Z504⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5341 u20 20),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z7370,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4798 u20 20) u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z5567,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6550,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,Z7530,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3632,(R Z7635 u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z694 u16 16),(R Z4804 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1628,Z5601,Z1628,Z1628⟩,⟨(R u113 Z2512 113),Z6562,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z175,Z3848,Z175,Z175⟩,⟨Z1025,(R (R Z4978 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1947,Z6016,Z1947,Z1947⟩,⟨(R u113 Z2708 113),(R Z6822 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z4170,Z353,Z353⟩,⟨Z1204,(R Z5197 u20 20),Z1204,Z1204⟩,⟨Z2183,Z6192,Z2183,Z2183⟩,⟨(R u124 Z3083 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z509,Z4536,Z509,Z509⟩,⟨(R u124 Z1454 124),(R (R Z5363 u20 20) u100 100),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2320 109),(R Z6354 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,(R (R Z7404 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3679,Z7705,Z35⟩,⟨Z767,(R Z4849 u100 100),Z767,Z767⟩,⟨Z1730,(R Z5711 u100 100),Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z6636,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3970 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),(R (R Z5050 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2032 39),(R Z6056 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2806 39),Z6866,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4270 u20 20),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1317,Z5228,Z1317,Z1317⟩,⟨Z2222,(R (R Z6236 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u124 Z3099 124),(R Z7108 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z556,(R (R (R Z4620 u63 63) u102 102) u127 127),Z556,Z556⟩,⟨(R u93 Z1485 93),(R Z5398 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6398,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3463,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z7831,(R u65 Z67 65)⟩,⟨(R Z904 u20 20),Z4904,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u35 Z1820 35),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u49 Z2576 49),Z6714,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z275,(R (R Z4048 u63 63) u127 127),Z275,Z275⟩,⟨Z1119,(R Z5082 u20 20),Z1119,Z1119⟩,⟨(R Z2107 u33 33),Z6090,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6922,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4334 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,(R (R Z5268 u100 100) u102 102),Z1348,Z1348⟩,⟨Z2257,Z6280,Z2257,Z2257⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7203 u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z581,(R Z4741 u100 100),Z581,Z581⟩,⟨(R u29 Z1501 29),(R Z5454 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R Z6456 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3528,(R (R Z7449 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,Z4932,Z936,Z936⟩,⟨Z1837,(R (R Z5972 u16 16) u80 80),Z1837,Z1837⟩,⟨(R (R Z2649 u56 56) u60 60),Z6772,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z310 39),Z4102,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1154,(R Z5138 u100 100),Z1154,Z1154⟩,⟨Z2156,Z6132,Z2156,Z2156⟩,⟨(R Z2970 u60 60),Z6964,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z491,(R Z4430 u100 100),Z491,Z491⟩,⟨(R u27 Z1377 27),(R (R Z5318 u20 20) u102 102),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2297 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R (R Z7301 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z613 u80 80),(R Z4775 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1553,(R Z5532 u100 100),Z1553,Z1553⟩,⟨Z2482,Z6512,Z2482,Z2482⟩,⟨Z3572,(R (R Z7477 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7645 u88 88),(R u65 Z22 65)⟩,⟨Z715,Z4815,Z715,Z715⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5610 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6606,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,⟨Z1035,(R (R Z4990 u63 63) u127 127),Z1035,Z1035⟩,⟨(R u39 (R u35 Z1978 35) 39),Z6032,(R u39 (R u35 Z1978 35) 39),(R u39 (R u35 Z1978 35) 39)⟩,⟨Z2731,Z6831,Z2731,Z2731⟩⟩,⟨⟨Z359,Z4196,Z359,Z359⟩,⟨Z1254,(R Z5203 u20 20),Z1254,Z1254⟩,⟨Z2187,Z6206,Z2187,Z2187⟩,⟨(R u124 Z3087 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4554 u100 100) u102 102),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u124 Z1459 124),(R Z5368 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3432,(R (R Z7410 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,Z7742,(R u1 Z39 1)⟩,⟨(R Z773 u80 80),(R (R Z4858 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1736 u33 33),(R Z5720 u102 102),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2549 113),Z6656,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,(R Z3986 u20 20),Z247,Z247⟩,⟨(R u93 Z1088 93),Z5062,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z2039 39),Z6064,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2867 120),Z6873,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z392,(R Z4286 u20 20),Z392,Z392⟩,⟨Z1327,Z5236,Z1327,Z1327⟩,⟨(R Z2239 u99 99),(R Z6246 u88 88),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u124 Z3103 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4670 u63 63) u127 127),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1489 93),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6418,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,(R Z4912 u102 102),Z920,Z920⟩,⟨(R u35 Z1824 35),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6725,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z285,Z4062,Z285,Z285⟩,⟨Z1140,Z5091,Z1140,Z1140⟩,⟨(R u109 Z2122 109),Z6102,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z460,Z4352,Z460,Z460⟩,⟨Z1354,(R Z5278 u102 102),Z1354,Z1354⟩,⟨(R Z2268 u60 60),(R (R Z6296 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3317,Z7249,Z3317,Z3317⟩⟩,⟨⟨(R Z588 u16 16),(R Z4752 u20 20),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5464 u100 100) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2457 u16 16),(R Z6468 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3536,(R (R Z7461 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,(R (R Z4942 u20 20) u100 100),Z969,Z969⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5984 u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6782 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z329,(R (R Z4120 u63 63) u127 127),Z329,Z329⟩,⟨Z1161,(R (R Z5147 u63 63) u127 127),Z1161,Z1161⟩,⟨Z2160,Z6148,Z2160,Z2160⟩,⟨(R u124 Z2987 124),Z6982,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z497,Z4449,Z497,Z497⟩,⟨(R u27 Z1383 27),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2303 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,(R Z7332 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z617 u80 80),(R Z4784 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5537,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R Z2486 u80 80),Z6528,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3589,(R (R Z7482 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7651 u88 88),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4821,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5619 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6614,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3874,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1039,(R (R Z5012 u100 100) u102 102),Z1039,Z1039⟩,⟨(R u39 (R u35 Z1989 35) 39),Z6040,(R u39 (R u35 Z1989 35) 39),(R u39 (R u35 Z1989 35) 39)⟩,⟨(R u62 Z2752 62),Z6841,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z366,Z4234,Z366,Z366⟩,⟨(R u93 Z1286 93),Z5211,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u35 Z2194 35),Z6214,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R u124 Z3091 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u27 Z528 27),(R (R (R Z4585 u63 63) u100 100) u127 127),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u29 Z1471 29),(R (R Z5376 u20 20) u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z6380,Z2329,Z2329⟩,⟨Z3451,(R (R Z7416 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7758,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5737 u63 63) u127 127),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2553 113),Z6666,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,(R Z4010 u100 100),Z256,Z256⟩,⟨Z1105,Z5068,Z1105,Z1105⟩,⟨Z2048,Z6076,Z2048,Z2048⟩,⟨(R u120 Z2872 120),Z6887,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4314,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1332,Z5242,Z1332,Z1332⟩,⟨Z2243,Z6256,Z2243,Z2243⟩,⟨(R u62 Z3169 62),(R (R Z7192 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z567,(R (R Z4705 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1493 93),Z5425,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6428,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R (R Z7437 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z924,Z4922,Z924,Z924⟩,⟨(R u35 Z1828 35),Z5886,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2602 113),Z6742,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4072,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1144 u88 88),Z5104,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2138,(R (R Z6112 u16 16) u80 80),Z2138,Z2138⟩,⟨(R u113 Z2933 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z472,Z4380,Z472,Z472⟩,⟨Z1358,(R (R Z5297 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u124 Z2274 124),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3321,Z7277,Z3321,Z3321⟩⟩,⟨⟨Z594,Z4761,Z594,Z594⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5474 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2461 u16 16),(R Z6476 u88 88),(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3547,(R (R Z7466 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3811,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z985,Z4952,Z985,Z985⟩,⟨Z1930,Z5998,Z1930,Z1930⟩,⟨(R u124 Z2663 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z340,Z4138,Z340,Z340⟩,⟨Z1192,(R Z5158 u102 102),Z1192,Z1192⟩,⟨Z2166,Z6156,Z2166,Z2166⟩,⟨(R (R Z3020 u60 60) u63 63),Z6993,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z501,(R (R Z4468 u63 63) u127 127),Z501,Z501⟩,⟨(R u27 Z1416 27),(R Z5333 u20 20),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6340 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3361,Z7352,Z3361,Z3361⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4789 u20 20) u100 100),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1582 93),(R Z5553 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z6544,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3613,(R (R Z7488 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R Z7672 u88 88),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R Z4829 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5637 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6622,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5028 u63 63) u102 102) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 (R u35 Z1996 35) 39),Z6048,(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,⟨(R u120 Z2773 120),Z6857,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4256 u20 20),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,(R (R Z5221 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u35 Z2204 35),Z6222,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u124 Z3095 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z543,(R Z4600 u102 102),Z543,Z543⟩,⟨(R u29 Z1478 29),(R (R Z5384 u20 20) u102 102),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2333 45),Z6388,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3456,(R (R Z7422 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,Z7802,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4884,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 (R u35 Z1782 35) 39),(R (R Z5754 u100 100) u102 102),(R u39 (R u35 Z1782 35) 39),(R u39 (R u35 Z1782 35) 39)⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,Z4026,Z263,Z263⟩,⟨Z1111,(R Z5077 u20 20),Z1111,Z1111⟩,⟨(R u45 Z2084 45),Z6082,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2880 120),(R (R Z6902 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z429,Z4326,Z429,Z429⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨Z2249,Z6270,Z2249,Z2249⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7197 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z574,(R Z4735 u20 20),Z574,Z574⟩,⟨(R u93 Z1497 93),(R Z5434 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3505,(R (R Z7445 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3764,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z931,(R Z4927 u100 100),Z931,Z931⟩,⟨Z1833,Z5956,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6757,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4084 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1148,(R Z5117 u100 100),Z1148,Z1148⟩,⟨Z2150,Z6120,Z2150,Z2150⟩,⟨Z2946,(R (R Z6945 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z483,(R Z4388 u102 102),Z483,Z483⟩,⟨(R u27 Z1368 27),(R Z5313 u20 20),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2281,(R (R Z6310 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3328,(R (R Z7296 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z605,Z4770,Z605,Z605⟩,⟨(R u93 Z1529 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2472,Z6494,Z2472,Z2472⟩,⟨Z3566,(R (R Z7472 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3823,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1018,(R (R Z4965 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1940,Z6008,Z1940,Z1940⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6799,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4152 u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1197 u88 88),(R (R Z5177 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2177,Z6178,Z2177,Z2177⟩,⟨(R u124 Z3079 124),Z7010,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z505,(R Z4520 u102 102),Z505,Z505⟩,⟨Z1450,(R (R Z5342 u20 20) u100 100),Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3393,Z7371,Z3393,Z3393⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4799,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1617,(R (R Z5571 u63 63) u127 127),Z1617,Z1617⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3617,Z7551,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7636 u88 88),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z4806,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1629 u16 16),Z5603,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3850,Z178,Z178⟩,⟨Z1029,Z4980,Z1029,Z1029⟩,⟨Z1948,Z6020,Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R Z6823 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,(R (R Z4186 u63 63) u127 127),Z354,Z354⟩,⟨Z1209,(R (R Z5198 u20 20) u100 100),Z1209,Z1209⟩,⟨Z2184,Z6194,Z2184,Z2184⟩,⟨(R u124 Z3084 124),(R Z7056 u88 88),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z510,(R (R Z4550 u63 63) u127 127),Z510,Z510⟩,⟨(R u124 Z1455 124),(R (R Z5364 u20 20) u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2321 109),(R Z6356 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3410,(R (R Z7405 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,Z7706,(R u1 Z36 1)⟩,⟨Z768,(R Z4850 u102 102),Z768,Z768⟩,⟨(R Z1733 u33 33),(R (R (R Z5716 u63 63) u100 100) u127 127),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2530 49),Z6644,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3974,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z5058,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2034 39),Z6058,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2817 120),Z6867,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z380,(R (R Z4274 u20 20) u100 100),Z380,Z380⟩,⟨Z1321,Z5229,Z1321,Z1321⟩,⟨(R Z2236 u99 99),Z6238,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u124 Z3100 124),Z7130,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4652,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1486 93),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6408,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3464,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z7847,(R u65 Z68 65)⟩,⟨(R Z905 u20 20),Z4907,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u35 Z1821 35),(R Z5796 u102 102),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u49 Z2577 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,Z4050,Z276,Z276⟩,⟨Z1120,(R (R (R Z5087 u20 20) u63 63) u127 127),Z1120,Z1120⟩,⟨(R u109 Z2110 109),Z6092,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6931,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4336 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R Z5270 u100 100),Z1349,Z1349⟩,⟨Z2260,Z6284,Z2260,Z2260⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7233 u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z585,(R Z4742 u102 102),Z585,Z585⟩,⟨(R u29 Z1502 29),Z5458,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z6462 u88 88),Z2435,Z2435⟩,⟨Z3531,(R (R Z7450 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z953 27),(R (R Z4936 u63 63) u127 127),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1838,Z5974,Z1838,Z1838⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6773,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z316 39),Z4104,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1155,Z5141,Z1155,Z1155⟩,⟨Z2157,Z6138,Z2157,Z2157⟩,⟨(R u124 Z2975 124),Z6966,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z492,(R Z4434 u102 102),Z492,Z492⟩,⟨(R u27 Z1380 27),(R Z5320 u20 20),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u45 Z2298 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R (R Z7304 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z614 u80 80),Z4777,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 (R u27 Z1554 27) 29),(R Z5533 u102 102),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R Z2483 u80 80),Z6516,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3574,(R (R Z7478 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7646 u88 88),(R u65 Z23 65)⟩,⟨(R Z718 u80 80),(R Z4816 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5611 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),Z6608,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z188,Z3866,Z188,Z188⟩,⟨(R Z1036 u88 88),Z5005,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1980 39),Z6034,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2734,Z6832,Z2734,Z2734⟩⟩,⟨⟨Z360,Z4212,Z360,Z360⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R (R Z5207 u20 20) u63 63) u127 127),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2188,Z6208,Z2188,Z2188⟩,⟨(R u124 Z3088 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z519,(R (R Z4556 u100 100) u102 102),Z519,Z519⟩,⟨(R Z1460 u91 91),(R (R (R Z5372 u20 20) u63 63) u127 127),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2325 109),Z6364,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3433,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,Z7747,(R u1 Z40 1)⟩,⟨(R Z774 u80 80),(R (R Z4859 u100 100) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1737 u33 33),(R (R (R Z5724 u63 63) u102 102) u127 127),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2550 113),Z6658,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z3994,Z249,Z249⟩,⟨Z1095,(R Z5063 u100 100),Z1095,Z1095⟩,⟨Z2041,Z6070,Z2041,Z2041⟩,⟨(R u120 Z2868 120),Z6877,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4296 u20 20),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1328,(R Z5237 u100 100),Z1328,Z1328⟩,⟨(R Z2240 u99 99),Z6249,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u124 Z3104 124),Z7180,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4672 u63 63) u127 127),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1490 93),Z5418,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z6420,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3489,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z921,Z4915,Z921,Z921⟩,⟨(R u35 Z1825 35),(R (R Z5842 u63 63) u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 Z2588 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z287,Z4064,Z287,Z287⟩,⟨Z1141,(R Z5092 u100 100),Z1141,Z1141⟩,⟨(R u109 Z2128 109),Z6106,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2901 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z465,(R (R Z4366 u63 63) u127 127),Z465,Z465⟩,⟨Z1355,(R Z5279 u102 102),Z1355,Z1355⟩,⟨Z2269,(R (R Z6298 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3318,Z7250,Z3318,Z3318⟩⟩,⟨⟨(R Z590 u16 16),Z4755,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5466 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2458 u16 16),(R Z6470 u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3540,(R (R Z7462 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,(R Z4946 u20 20),Z972,Z972⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5988,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6783 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z331,Z4122,Z331,Z331⟩,⟨Z1167,(R (R Z5148 u100 100) u102 102),Z1167,Z1167⟩,⟨Z2161,Z6150,Z2161,Z2161⟩,⟨(R u124 Z2988 124),Z6984,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z498,Z4450,Z498,Z498⟩,⟨(R u27 Z1386 27),(R Z5329 u20 20),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2306 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3355,Z7345,Z3355,Z3355⟩⟩,⟨⟨Z618,(R Z4785 u20 20),Z618,Z618⟩,⟨(R u29 (R u27 Z1565 27) 29),(R (R Z5541 u63 63) u127 127),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R Z2487 u80 80),Z6538,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3591,(R (R Z7484 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7667 u88 88),(R u65 Z27 65)⟩,⟨Z722,(R (R Z4825 u63 63) u127 127),Z722,Z722⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5620 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z6616,Z2522,Z2522⟩⟩,⟨⟨(R Z192 u100 100),Z3875,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1040 u88 88),(R Z5014 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u39 (R u35 Z1990 35) 39),(R (R Z6042 u16 16) u80 80),(R u39 (R u35 Z1990 35) 39),(R u39 (R u35 Z1990 35) 39)⟩,⟨(R u62 Z2754 62),Z6842,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z369,(R (R Z4250 u63 63) u127 127),Z369,Z369⟩,⟨(R u93 Z1287 93),(R Z5212 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u35 Z2197 35),Z6216,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u124 Z3092 124),(R (R Z7075 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1473 29),(R (R Z5377 u20 20) u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6382,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3452,(R (R Z7417 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z7762,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4869 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1762 u100 100),Z5738,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2554 113),Z6674,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z258,(R Z4014 u102 102),Z258,Z258⟩,⟨Z1106,(R (R Z5072 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u120 Z2076 120),Z6078,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2874 120),Z6891,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4316,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1333,(R (R Z5246 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2244,Z6262,Z2244,Z2244⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z7194 u16 16) u80 80),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z568,(R (R Z4706 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 Z1494 93),Z5426,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6430,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3496,(R (R Z7438 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3761,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z926,Z4923,Z926,Z926⟩,⟨Z1830,(R (R Z5894 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4078,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1145 u88 88),Z5110,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2140,Z6114,Z2140,Z2140⟩,⟨(R u113 Z2934 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,(R Z4382 u100 100),Z475,Z475⟩,⟨Z1359,Z5298,Z1359,Z1359⟩,⟨Z2275,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2275,Z2275⟩,⟨Z3323,Z7291,Z3323,Z3323⟩⟩,⟨⟨Z595,(R (R Z4767 u63 63) u127 127),Z595,Z595⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5475 u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2466,(R Z6478 u88 88),Z2466,Z2466⟩,⟨Z3550,(R (R Z7467 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3813,Z163,Z163⟩,⟨(R Z986 u91 91),(R Z4957 u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1931,Z6000,Z1931,Z1931⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6790 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z343,Z4146,Z343,Z343⟩,⟨Z1193,(R Z5159 u102 102),Z1193,Z1193⟩,⟨Z2171,Z6164,Z2171,Z2171⟩,⟨(R u124 Z3028 124),Z6994,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z502,(R Z4514 u100 100),Z502,Z502⟩,⟨(R u27 Z1419 27),(R Z5335 u20 20),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2313 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3366,Z7354,Z3366,Z3366⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4790 u20 20) u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1593 93),(R Z5554 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6546,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3614,Z7497,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3674,Z7689,(R u65 Z31 65)⟩,⟨(R Z747 u16 16),Z4831,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,(R (R Z5642 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6624,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1056 29),(R (R Z5041 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z2001 39),Z6050,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6862,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z376,(R Z4258 u20 20),Z376,Z376⟩,⟨Z1310,Z5222,Z1310,Z1310⟩,⟨(R u35 Z2209 35),Z6224,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u124 Z3096 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z545,(R Z4602 u102 102),Z545,Z545⟩,⟨(R u29 Z1480 29),(R (R Z5385 u20 20) u102 102),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2334 45),Z6390,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,Z7807,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4888 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 (R u35 Z1783 35) 39),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R u39 (R u35 Z1783 35) 39),(R u39 (R u35 Z1783 35) 39)⟩,⟨(R u113 Z2558 113),Z6690,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z4030,Z267,Z267⟩,⟨Z1114,(R (R Z5078 u20 20) u100 100),Z1114,Z1114⟩,⟨(R u45 Z2089 45),Z6084,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2883 120),(R Z6905 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,Z5262,Z1344,Z1344⟩,⟨Z2251,Z6272,Z2251,Z2251⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7199 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z575,Z4737,Z575,Z575⟩,⟨(R u93 Z1498 93),Z5436,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6444,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3506,(R (R Z7446 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z932,(R Z4928 u102 102),Z932,Z932⟩,⟨Z1834,Z5960,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6763,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,(R Z4086 u102 102),Z300,Z300⟩,⟨Z1149,(R Z5118 u102 102),Z1149,Z1149⟩,⟨Z2151,(R Z6122 u88 88),Z2151,Z2151⟩,⟨(R u62 Z2952 62),Z6946,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z486,Z4402,Z486,Z486⟩,⟨(R u27 Z1369 27),(R Z5314 u20 20),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u124 Z2284 124),(R (R Z6312 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3331,(R (R Z7297 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z606,Z4771,Z606,Z606⟩,⟨(R u93 Z1531 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,Z6496,Z2473,Z2473⟩,⟨Z3568,(R (R Z7473 u16 16) u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3830,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1019,Z4968,Z1019,Z1019⟩,⟨Z1943,Z6010,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6805,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4154 u102 102),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1198 u88 88),(R (R Z5182 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,Z6180,Z2178,Z2178⟩,⟨(R u124 Z3080 124),Z7017,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z506,Z4528,Z506,Z506⟩,⟨Z1451,(R Z5345 u20 20),Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3394,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4800,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1621,(R (R Z5576 u63 63) u127 127),Z1621,Z1621⟩,⟨(R u113 Z2509 113),Z6554,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,Z7605,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34608 ok34608)
