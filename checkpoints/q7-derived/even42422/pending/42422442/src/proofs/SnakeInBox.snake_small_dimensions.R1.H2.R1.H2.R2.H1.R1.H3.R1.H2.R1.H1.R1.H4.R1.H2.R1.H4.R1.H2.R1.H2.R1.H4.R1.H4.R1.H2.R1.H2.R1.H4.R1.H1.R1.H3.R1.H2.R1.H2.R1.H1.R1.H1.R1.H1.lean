import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s40279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 140747555258390) (lf 57349)) (node (lf 2751782921) (lf 98967321215016) (lf 2751782921) (lf 2751782921)) (node (lf 141300197744825) (lf 7527082325669036064814) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577798375) (lf 101165472284728) (lf 16577798375) (lf 16577798375))) (node (node (lf 109960357789828) (lf 3457393) (lf 1153055656032239652) (lf 109960357789828)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 9371909865326282195008) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 130856380489838) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626131) (lf 878296495806578716) (lf 127550328799302) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 900805695703154716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 85221547048972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523800663) (lf 972885280778911752) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014031999119) (lf 1144021519816441908) (lf 105014031999119) (lf 105014031999119)) (node (lf 499763) (lf 9371729708147047514152) (lf 499763) (lf 499763)) (node (lf 193520556802128) (lf 882790749182656534) (lf 193520556802128) (lf 193520556802128)) (node (lf 1157564758318907584) (lf 1153011674090078222) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1335443) (lf 3162439) (lf 972868789983297572) (lf 1335443)) (node (lf 92919941079177) (lf 112161729380396) (lf 92919941079177) (lf 92919941079177)) (node (lf 55531042086981) (lf 1080959575597416494) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 138001863278660) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887652997285959254020) (lf 3359103) (lf 1153049059096592422) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 131955757547606) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040681615) (lf 698134917183275016) (lf 16040681615) (lf 16040681615)) (node (lf 1974385) (lf 1099008061853302892) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488019) (lf 900827138461597726) (lf 135254426697808) (lf 100615985488019)) (node (lf 101717107957927) (lf 774706002963824670) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 698140415144149006) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 9076861008551869251592) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 1144024267454660680) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 9371846801737359360040) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 1130494776941264932) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 972859992816402452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 972885282657959972) (lf 11074084997)) (node (lf 3154485291) (lf 11677958190) (lf 3154485291) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 7379562420672666271798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943819) (lf 16844980294) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 13087637548) (lf 1098979471933440056) (lf 1171471)) (node (lf 1466419) (lf 711654511353249820) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756680) (lf 137997836664840) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507124990184) (lf 9002677715489687502856) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3825377289) (lf 1080971124227833896) (lf 1153051262549065832) (lf 3825377289)) (node (lf 9076626847213796245654) (lf 8264961087021922041886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 1130537656418992142) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 8560027917512914272268) (lf 1024123) (lf 1024123))) (node (node (lf 125906229502117) (lf 139651063988348) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107741) (lf 783720901484331052) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 1071946881670430756) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 1098959680724140052) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 1062939679261327396) (lf 4764852231)) (node (lf 130303739125925) (lf 117659958689846) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 8855401025763917086774) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 16846094416) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675923) (lf 15033720928) (lf 118760409710660) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 7084333436405832597532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 140754333794312) (lf 1761367) (lf 1761367)) (node (lf 68727329415253) (lf 1153011673687425032) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537312397) (lf 1080971124496269356) (lf 10537312397) (lf 10537312397)) (node (lf 4362543157) (lf 1080950779504394270) (lf 4362543157) (lf 4362543157)) (node (lf 6376054815) (lf 138003206012948) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544365527102) (lf 1153051256375050252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005338443943) (lf 92369580261406) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228243487) (lf 864785692092792876) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 138003206160422) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 8560027923010472411158) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1108004265656238102) (lf 1106053)) (node (lf 57727112241161) (lf 112161460944936) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559293) (lf 7896026214343152943150) (lf 17248559293) (lf 17248559293)) (node (lf 16577781927) (lf 1130531062167699512) (lf 16577781927) (lf 16577781927))) (node (node (lf 109962438189188) (lf 3375481) (lf 9076626837863919976486) (lf 109962438189188)) (node (lf 61026049810447) (lf 13690896460) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 918844283468480584) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 17181925592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 98966516703378) (lf 107212853379100) (lf 129756868476998) (lf 98966516703378)) (node (lf 9002857885867424645268) (lf 8855355975473992138780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15034163414) (lf 1044920335097200652) (lf 15034163414) (lf 15034163414)) (node (lf 69826975260759) (lf 118756383178760) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15101075615) (lf 107214598537270) (lf 15101075615) (lf 15101075615)) (node (lf 417835) (lf 810740297540993064) (lf 417835) (lf 417835)) (node (lf 141302345474265) (lf 138003206029334) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195139) (lf 1153029266276384782) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3293511) (lf 1153012775078117412) (lf 872488965)) (node (lf 128104447402121) (lf 131952938975276) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 7084369478396991160372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 1130531062973005892) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093899) (lf 3506559) (lf 882806687403638840) (lf 112710479093899)) (node (lf 7583686701) (lf 15033401440) (lf 7583686701) (lf 7583686701)) (node (lf 15973564558) (lf 1130484879457419272) (lf 15973564558) (lf 15973564558)) (node (lf 62129856913489) (lf 140754334613612) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532423) (lf 107212987924510) (lf 140753326932048) (lf 118208171532423)) (node (lf 101717107859607) (lf 7379481342685233922078) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 828747553117241358) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 1153056753664835592) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29140078370853) (lf 112163273277516) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056347) (lf 9371864816135868874792) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 1130511269615927332) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 738671708118220820) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 9076680879959936892964) (lf 13221601413)) (node (lf 15772000427) (lf 109963242962996) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 9371810780636921724982) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930667) (lf 138004279394374) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1215988393071165446) (lf 12215148598) (lf 1071975470918910008) (lf 1215988393071165446)) (node (lf 12148170899) (lf 7527028272577902870556) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 138003205914632) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 675614715594063880) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 878297596391964716) (lf 9076870070726705397868) (lf 237595)) (node (lf 35737953558581) (lf 7527136360068471586846) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 738675560972320788) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 972878683977482252) (lf 2056435) (lf 2056435))) (node (node (lf 8412490009117514285188) (lf 95667980976156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 1130538757407031332) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 9003056024455457079316) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 140748494864420) (lf 9597689991)) (node (lf 130303739076749) (lf 139650191573046) (lf 130303739076749) (lf 130303739076749)) (node (lf 127556839309448) (lf 9371846814931498893376) (lf 127556839309448) (lf 127556839309448)) (node (lf 130307497500845) (lf 138004547862608) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 16107462768) (lf 1044942872669454404) (lf 14161191059)) (node (lf 101716973740181) (lf 810733703155580956) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248573974) (lf 1130484879725854732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329169461) (lf 972868788104249352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572181645) (lf 810743601377476654) (lf 121506572181645) (lf 121506572181645)) (node (lf 532537) (lf 1080950780309930014) (lf 532537) (lf 532537)) (node (lf 17114603743) (lf 1130533258775068692) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106334) (lf 6789077437138304417806) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875364007) (lf 100066161770526) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 8855337969871575646252) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 1130533259983028262) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 9076545764274534137878) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1153051257046138902) (lf 1597573)) (node (lf 31338833158153) (lf 131952670539816) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 7584161893) (lf 1130534360702631992) (lf 7584161893) (lf 7584161893))) (node (node (lf 11476770955) (lf 3187075) (lf 1044926379994955814) (lf 11476770955)) (node (lf 131403384971407) (lf 13691224140) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 963882476215369804) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735727) (lf 1130534363923857512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 1144021518205829148) (lf 1108015258624950342) (lf 1237015)) (node (lf 65424767508519) (lf 1144000075715477532) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 1071941932861472780) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 1044909887320621064) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 123158188507292) (lf 107215269625920) (lf 123158188507292) (lf 123158188507292)) (node (lf 1548459) (lf 7896026211044618059816) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 1071941933532561430) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326211) (lf 140747018469390) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 972878685588095012) (lf 1409392645)) (node (lf 128105521160329) (lf 100067235512366) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907571875973) (lf 8855337974269622157364) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080992019110232232) (lf 1130534361507938372) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112711552835717) (lf 10469531676) (lf 9002893914660080746552) (lf 112711552835717)) (node (lf 4362444841) (lf 17046683772) (lf 4362444841) (lf 4362444841)) (node (lf 53331750395977) (lf 1130493675550572552) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194665) (lf 140754334629998) (lf 7584194665) (lf 7584194665))) (node (node (lf 963857191810515078) (lf 783718705078321192) (lf 140753059381352) (lf 963857191810515078)) (node (lf 135801968418983) (lf 9371729702649489375262) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 85221681184782) (lf 1728667) (lf 1728667)) (node (lf 7986913337) (lf 9076473701182937939980) (lf 7986913337) (lf 7986913337))) (node (node (lf 88255274414891845003001860) (lf 13087244372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575917) (lf 963862687556223016) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 137999715794980) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 828743700665794580) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 1044925280483328036) (lf 7231862348606289805445)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 900819989354315830) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930637) (lf 138004682096710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480971) (lf 13423370312) (lf 9003056044246666379320) (lf 10671480971)) (node (lf 16308920467) (lf 6715389547731715719196) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771729391762) (lf 1130533257969762312) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 1153003977105915912) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 900814494413422636) (lf 1153056760375722092) (lf 1269907)) (node (lf 35737953558569) (lf 9371810767442782191646) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 828747553519894548) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675216444) (lf 118756651614220) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 30239724216359) (lf 109961632350236) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 810742499248603180) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 1130504672680280102) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 1153051256911921172) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 1098997067341004836) (lf 11208351879)) (node (lf 1062944631225090188) (lf 117660629778496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 918839885421969472) (lf 7181279307) (lf 7181279307)) (node (lf 1080994218401956012) (lf 135250333057104) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 1015875) (lf 1062968272469459012) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 819740902410338332) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 747682759690207244) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706416615604) (lf 7231952413996934955016) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551960965571011592206) (lf 918841538044854318) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719529) (lf 6641602578033813061672) (lf 106115288719529) (lf 106115288719529)) (node (lf 2089183) (lf 1130538756333289492) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 7231862345302922264590) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322021408760414342) (lf 10603888670) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 7896125292435443646508) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 1130537658029604902) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 828744800177422358) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 6789149506826970382372) (lf 1597575)) (node (lf 7046897705) (lf 98967589650476) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 9371810776238875213870) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 140754334187576) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 1098969576328790054) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 16107044948) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062962225558880396) (lf 9371909871923351961676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 1130538761970434152) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838725143) (lf 878297595452440606) (lf 127557845188688) (lf 5838725143)) (node (lf 93694038668630720082395158) (lf 9371702681051725103134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608356753915930) (lf 1107970729880502284) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805995245751) (lf 1062968268442927112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 109964249694280) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 900812290088566824) (lf 1564843) (lf 1564843)) (node (lf 876647) (lf 1130538756467507222) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 1153055654555844622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 9076626836764408348708) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 11677630510) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1026930679425286276) (lf 918833288352202804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133265261412394) (lf 1130538759554515012) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918828891447050372) (lf 13087522846) (lf 140749836959800) (lf 918828891447050372)) (node (lf 11216124835161132335144) (lf 7084261378811794538524) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12396716473473078755400) (lf 1130504670667014152) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 140754334695542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551422750854) (lf 900827139132686376) (lf 140753327816812) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 9371756724247253647390) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1130531059349127182) (lf 1810525) (lf 1810525)) (node (lf 206716105818168) (lf 7231862344203410636812) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 125905692598437) (lf 123158389555296) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074909) (lf 6715398563727063498796) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 1044925281758674980) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 9002893894868871446548) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 1107975676206039076) (lf 2617319431)) (node (lf 7315234853) (lf 105565330604086) (lf 7315234853) (lf 7315234853)) (node (lf 57729259970569) (lf 9371864823832450269238) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 138005219033158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 688195) (lf 1153051259327840312) (lf 11745222791)) (node (lf 64325255864357) (lf 7895981168451274506268) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 1130537656016338952) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9224480056519836713138) (lf 738665111048454152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164980977407000588) (lf 94568939421740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3825655849) (lf 7896125284738862252062) (lf 3825655849) (lf 3825655849)) (node (lf 6510338135) (lf 85222083837972) (lf 6510338135) (lf 6510338135)) (node (lf 69826975227967) (lf 1062968268711362572) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 88859811120682653817520134) (lf 123155772080156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523358271) (lf 819749695819005996) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 137999849930790) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 6789140491931134230550) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152082650513412) (lf 3244399) (lf 9076843009546522525732) (lf 9740205152082650513412)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 105561438453824) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574767) (lf 127557845606504) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3557007381) (lf 734173611149213724) (lf 9076861041537218084932) (lf 3557007381)) (node (lf 134702591025301) (lf 7896071240443822080028) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917878962176150) (lf 882790748511567884) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523800691) (lf 9002839845076273135624) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546511) (lf 1144021519413788718) (lf 10671546511) (lf 10671546511)) (node (lf 101717040857256) (lf 774711500521963560) (lf 101717040857256) (lf 101717040857256)) (node (lf 1585320401457348688) (lf 747682760361295894) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303419248833) (lf 8560027918612425900046) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 31338833174565) (lf 10604216350) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325151) (lf 1144008871808499756) (lf 17114325151) (lf 17114325151)) (node (lf 7986798663) (lf 882806692436803640) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 1153022669743390742) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 118757322784790) (lf 90117)) (node (lf 7046766631) (lf 100066832859176) (lf 7046766631) (lf 7046766631)) (node (lf 17248559295) (lf 7084369475098456277038) (lf 17248559295) (lf 17248559295)) (node (lf 15638257831) (lf 138001057972280) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812293645844612) (lf 3211639) (lf 972878685722312742) (lf 900812293645844612)) (node (lf 4228243471) (lf 131954818023496) (lf 4228243471) (lf 4228243471)) (node (lf 59928551710789) (lf 1080969472007602240) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584177088541540398) (lf 138004682965102) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 99516339626117) (lf 878297595318222876) (lf 129749620490310) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 9371846795140289593372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 137998105182220) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800631) (lf 8560172030501967134728) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140077751713934) (lf 900827140072210486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499739) (lf 7084360464600666636328) (lf 499739) (lf 499739)) (node (lf 141302345490649) (lf 1130511268676403222) (lf 141302345490649) (lf 141302345490649)) (node (lf 141303352131776) (lf 1153012773601722382) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1597587) (lf 3211591) (lf 8560036937906308562980) (lf 1597587)) (node (lf 128104447402149) (lf 11543412780) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412128261) (lf 95665833803822) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789388457) (lf 118760410406980) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797112474035109892) (lf 3383707) (lf 9076861025044543668262) (lf 9887797112474035109892)) (node (lf 1071961176664227982) (lf 14362312790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845455) (lf 1130480481410842632) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946281) (lf 1130537662727225452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532435) (lf 918823944785068062) (lf 17181638736) (lf 118208171532435)) (node (lf 135802102669491) (lf 774706005648179230) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 1153051256106614792) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1400995) (lf 1144024269602144328) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 918826688598081576) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 828752501791981604) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 8559964871516177481748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 8560172045895129923620) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 139649654702126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821732469624815622) (lf 7527136373262611120182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 14496784454) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 11678277678) (lf 140749837041720) (lf 25840603750411)) (node (lf 3691421747) (lf 9371657643955939688476) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 85221278613512) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140753663541484) (lf 1153002877594271752) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 153935386165268) (lf 107213659013160) (lf 1153052362060709992) (lf 153935386165268)) (node (lf 9076653869361651826838) (lf 8855256897381701435422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 1130538755930636302) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 1153011673955860492) (lf 1040507) (lf 1040507))) (node (node (lf 125905692565637) (lf 86871887822876) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559221) (lf 9371729710346070769708) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 1130534359360454692) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 140747421122580) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 1071946878650286116) (lf 2617434119)) (node (lf 130303739125901) (lf 123157516910646) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 9371909859828724056118) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823949) (lf 127553751547984) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422724115) (lf 15033172035) (lf 1044942872669372484) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 7527055294175667142684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65427317907527) (lf 698136016963354636) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389566549) (lf 6789149491433807593480) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832345237) (lf 94568939749420) (lf 14832345237) (lf 14832345237)) (node (lf 3825639465) (lf 86869740781598) (lf 3825639465) (lf 3825639465)) (node (lf 8523603999) (lf 1044920335634071572) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 5534689832924518449166) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100616656707719) (lf 94568603549726) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341871) (lf 864785694777147436) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 1044926383417786406) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 9076536757075279380502) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 140751985098774) (lf 1138821)) (node (lf 3825541157) (lf 11274977320) (lf 3825541157) (lf 3825541157)) (node (lf 17248559289) (lf 8855256906177794457646) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365787996326) (lf 1062950677531951160) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1006739467) (lf 3424633) (lf 1153022670817132582) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 117661435084876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162573) (lf 109959484964936) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 1062977065811017832) (lf 16175194343) (lf 16175194343))) (node (node (lf 98966046916740) (lf 1080971123422527516) (lf 17181638726) (lf 98966046916740)) (node (lf 1499191) (lf 918820094212669468) (lf 1499191) (lf 1499191)) (node (lf 14564376776) (lf 1130531059214909452) (lf 14564376776) (lf 14564376776)) (node (lf 69826975260727) (lf 1044909887320539144) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15101075613) (lf 1144021519950659638) (lf 15101075613) (lf 15101075613)) (node (lf 94905178124558540946620442) (lf 810740300225347624) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305049) (lf 1044920335768289302) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 1098956382189174798) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 7231952429390097743908) (lf 1409359877)) (node (lf 101716168319113) (lf 11543740460) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115943859833552900) (lf 7379517383576880857140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992019110461608) (lf 1062957274601717828) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112711552835723) (lf 3539327) (lf 972885284000137272) (lf 112711552835723)) (node (lf 4362461225) (lf 139653010145376) (lf 4362461225) (lf 4362461225)) (node (lf 130856783528078) (lf 698140414741495816) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584211049) (lf 1130537662861443182) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782210711) (lf 1144021518340046878) (lf 140753461166160) (lf 118209782210711)) (node (lf 135802102669479) (lf 7527055295275178770462) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 1130504671069667342) (lf 1826971) (lf 1826971)) (node (lf 1144050110474928310) (lf 6051171644292049518604) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88253503491431971867082756) (lf 1144026466477916236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224227824150015983770) (lf 1080956277062533160) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 90170355925028) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 8560027921910960783380) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 1153029267752779812) (lf 11074183301)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 7527172402059630149686) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722712141) (lf 129752774836294) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1215997189164187654) (lf 12886237248) (lf 1098997068683182136) (lf 1215997189164187654)) (node (lf 16308936883) (lf 7895963154052764991516) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1044920334828765192) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 675614716265152520) (lf 7986913395) (lf 7986913395))) (node (node (lf 253979) (lf 810742501865848876) (lf 1153052362329145452) (lf 253979)) (node (lf 31339772813353) (lf 864777995511398430) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241755165) (lf 1130493676355878932) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 8707691942095406694412) (lf 2056427) (lf 2056427))) (node (node (lf 8412526037914533249156) (lf 98966515908636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058205) (lf 810742496564248620) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 140748495478820) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 1153049057888632852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 1044953871812460580) (lf 10134560903)) (node (lf 130304812884109) (lf 109964048269376) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874296242312) (lf 918839882737614912) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080994218402152652) (lf 138004682096720) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013723795) (lf 16107724912) (lf 1062957271447371844) (lf 12013723795)) (node (lf 134702591025331) (lf 7379517370382741323804) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 698140415009931276) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443654372) (lf 8560036922513145774088) (lf 16443654372) (lf 16443654372))) (node (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 466985) (lf 9372026940224896368670) (lf 466985) (lf 466985)) (node (lf 1827031) (lf 1071941933398343700) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106302) (lf 1153003977508569102) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6715398561535624495238) (lf 105563719991326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575583) (lf 900814491796176940) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 1071947981182058534) (lf 7449944167) (lf 7449944167)) (node (lf 3211569) (lf 1153012774138593302) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1153052356557783062) (lf 1138823)) (node (lf 57728185999397) (lf 11275305000) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 7527136368864564609070) (lf 614467) (lf 614467)) (node (lf 7584161865) (lf 1130537659237564472) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624254603) (lf 3219847) (lf 140748629000230) (lf 13624254603)) (node (lf 105015105872015) (lf 139651667968076) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 112158508220492) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 1099005862830047336) (lf 16175194287) (lf 16175194287))) (node (node (lf 2080563219) (lf 756694358199435294) (lf 140753326932038) (lf 2080563219)) (node (lf 65424767508503) (lf 1144000075715805212) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 1130534357749841932) (lf 761939) (lf 761939)) (node (lf 113039213249465437307715638) (lf 1062924286098538504) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 15033958558) (lf 1144021520621748288) (lf 15033958558) (lf 15033958558)) (node (lf 1548443) (lf 819747499480105000) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 1130534358420930582) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 140751985033230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 828755251310133384) (lf 105564793733166) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026932878649893058) (lf 900818889842688052) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1080992018976014504) (lf 1098986071620747332) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112711552966797) (lf 13087506460) (lf 1153029269094957112) (lf 112711552966797)) (node (lf 7583670313) (lf 6198817663272125448220) (lf 7583670313) (lf 7583670313)) (node (lf 62127843418185) (lf 747682759421771784) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194641) (lf 1130538762775740532) (lf 7584194641) (lf 7584194641))) (node (node (lf 963870386419851410) (lf 819747502097350696) (lf 1071986468182671468) (lf 963870386419851410)) (node (lf 135801968418967) (lf 7379508364282998194206) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 137998239318030) (lf 2056395) (lf 2056395)) (node (lf 7986815033) (lf 1153003977374351372) (lf 7986815033) (lf 7986815033))) (node (node (lf 88255274414894044026257412) (lf 139651063988308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 9371909852132142661672) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 138003206144036) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 972878684514353172) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1062939679261245476) (lf 1105927)) (node (lf 3020251173) (lf 131953475846196) (lf 3020251173) (lf 3020251173)) (node (lf 57729259986953) (lf 9371846809433940754486) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 134150821412934) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 13691543628) (lf 1153049060304551992) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 7379472334386467536924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 1071941932593037320) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 6125057697579801018376) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269899) (lf 900814488306475052) (lf 1153056760912593012) (lf 1269899)) (node (lf 4362543159) (lf 900806792530427934) (lf 4362543159) (lf 4362543159)) (node (lf 14832738461) (lf 1130504671472320532) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050138345532) (lf 140746884169740) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88858040197222780681601030) (lf 112160655638556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 9371756731943835041836) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 882796796832153638) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 1153055654958497812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 1108004266595762212) (lf 11208417415)) (node (lf 1062952877763674252) (lf 123158187999296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12175328511995280900106) (lf 9371864829330008408128) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1067481769849749676) (lf 138005219033168) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 1597564) (lf 1098997069488488516) (lf 1220629)) (node (lf 103916265447573) (lf 9371765730346996776988) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 1130494775330652172) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416615604) (lf 828737103596027912) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551960982613777399830) (lf 1080971124630487086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288703145) (lf 7084324435803647606824) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826975) (lf 140747891441684) (lf 1826975) (lf 1826975)) (node (lf 141304358904033) (lf 738668408912248846) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8486322024707295297670) (lf 117658348077086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 8855355984270085161004) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 1107976778201088038) (lf 7986864231) (lf 7986864231)) (node (lf 3326259) (lf 972878684648570902) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 7231871364596804927524) (lf 1204363)) (node (lf 7046766601) (lf 100067101294636) (lf 7046766601) (lf 7046766601)) (node (lf 1728707) (lf 8855337970971087274030) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 107762541969476) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3441021) (lf 140748629082150) (lf 1155085)) (node (lf 855780147877691534) (lf 1015892) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464460) (lf 1080976069077368908) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 140754334580840) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838921751) (lf 878300893987373086) (lf 129756868477008) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 1130538755796418572) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 1098997065461956616) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 352291) (lf 963880277192015907) (lf 352291) (lf 352291)) (node (lf 1564827) (lf 7896107275837910876200) (lf 1564827) (lf 1564827)) (node (lf 843843) (lf 140747891458070) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 7231799298206673846292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 1153022670682914852) (lf 4630814725)) (node (lf 1044936279962468488) (lf 117659421818926) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1026932878448541828) (lf 98964368687156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960235) (lf 140750642962500) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707914) (lf 11275624488) (lf 118759604486200) (lf 918828892453707914)) (node (lf 1369155862459154472) (lf 7379409283991684235292) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1513262256791060552) (lf 882790748243132424) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 141303419363565) (lf 972854494452875272) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675913) (lf 918826688060915747) (lf 140753864687732) (lf 1543675913)) (node (lf 7010591510958326464662) (lf 7084369466302363254814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1062934733740933134) (lf 6510321749) (lf 6510321749)) (node (lf 1693418338862825528) (lf 738667309400621068) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 99517145063557) (lf 131952335093872) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 1130531060825522212) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 1153029266679037972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 140748494782500) (lf 4764803079)) (node (lf 7315234829) (lf 109963377180726) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874249) (lf 100063880314934) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016382146554406048989228) (lf 17181139014) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 1597524) (lf 9003083065844430651448) (lf 11745353871)) (node (lf 64325255864341) (lf 774704906136551452) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 1107970729612066824) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 972867688592605192) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 963877534184423468) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 466999) (lf 8855355976573503766558) (lf 466999) (lf 466999)) (node (lf 8523620447) (lf 137998641971220) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 1108004264985149452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120685952352403462) (lf 131951865233436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 819749698503360556) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 91269867634726) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 738672806958759958) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261111943) (lf 3285391) (lf 1153049058962374692) (lf 110512261111943)) (node (lf 3154468903) (lf 112163608428616) (lf 3154468903) (lf 3154468903)) (node (lf 1925323) (lf 1144019866924777536) (lf 1925323) (lf 1925323)) (node (lf 69826438324271) (lf 138004280311912) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5704491029) (lf 878288799225069596) (lf 1153051260133146692) (lf 5704491029)) (node (lf 103915996881045) (lf 8855301932278463594524) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 1130511268005314572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896983) (lf 1153022668803866632) (lf 7986896983) (lf 7986896983))) (node (node (lf 12819095703) (lf 864790095440904244) (lf 12819095703) (lf 12819095703)) (node (lf 105565532897448) (lf 774711503206318120) (lf 105565532897448) (lf 105565532897448)) (node (lf 193520556818524) (lf 1130494776001740822) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304291786976) (lf 8781388847497343172622) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 22542605918217) (lf 139648580960286) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 8855401020266358947884) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1130511270958104632) (lf 7986798631) (lf 7986798631)) (node (lf 3408183) (lf 9076680872263355498518) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286727) (lf 3440955) (lf 1107967979624726550) (lf 286727)) (node (lf 31338833174537) (lf 105564391079976) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953559225) (lf 7527091332868290822190) (lf 12953559225) (lf 12953559225)) (node (lf 16577847527) (lf 138003206307896) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812293645844612) (lf 3252619) (lf 8560118003799113007142) (lf 900812293645844612)) (node (lf 7449468943) (lf 13422788680) (lf 7449468943) (lf 7449468943)) (node (lf 42336231399437) (lf 1144019866925105216) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 138005085618292) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 810733704834072708) (lf 900805692213190684) (lf 17180524614) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 918820091528314908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 118757658820620) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986798647) (lf 1153029265873731592) (lf 7986798647) (lf 7986798647))) (node (node (lf 12953313437) (lf 963877534855512118) (lf 12953313437) (lf 12953313437)) (node (lf 1007677) (lf 7379508369780556333096) (lf 1007677) (lf 1007677)) (node (lf 15101321433) (lf 85222218055702) (lf 15101321433) (lf 15101321433)) (node (lf 3162371) (lf 972878684111699982) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 9002758795676143108132) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 117659287601196) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926090784102505085681668) (lf 1144009971320127534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474212521) (lf 138003206406212) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 1153055656166457382) (lf 9887797121270128132100)) (node (lf 3154485289) (lf 139652339056726) (lf 3154485289) (lf 3154485289)) (node (lf 15973728458) (lf 698136016694919176) (lf 15973728458) (lf 15973728458)) (node (lf 62129856946257) (lf 1108015261108060268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145171) (lf 918841536971112478) (lf 140753058463824) (lf 118209782145171)) (node (lf 105015777091751) (lf 9371720695450234617886) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 747682759824424974) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 1153052355618258952) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1466531) (lf 112155823800355) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 8855355982071061905448) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 1130504672546062372) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 1153003977911222292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 8781532974780047196196) (lf 10000375941)) (node (lf 11745468587) (lf 100067638165556) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 864791189650931766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023324234301610) (lf 16846094406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603750407) (lf 13087653934) (lf 1044953873154637880) (lf 25840603750407)) (node (lf 92487031301390908245950482) (lf 6346436651858344083484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 137997836746760) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 6124994647185017716744) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 153935386165256) (lf 1144006675268616232) (lf 1153055660595642472) (lf 153935386165256)) (node (lf 9076653868811560468630) (lf 819742001921966110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 140754333843470) (lf 8389369941) (lf 8389369941)) (node (lf 1007723) (lf 7231952416195958210572) (lf 1007723) (lf 1007723))) (node (node (lf 6641602578041397330052) (lf 92369446043676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 1130537657895387172) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 1098997066267262996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 1098968476817162276) (lf 4764917767)) (node (lf 103915460010125) (lf 131953610063926) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557845983428) (lf 9371954895824997842998) (lf 127557845983428) (lf 127557845983428)) (node (lf 132507057823917) (lf 138004279394384) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 15033983072) (lf 140750642266180) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 9371729701549977747484) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1130481581190922252) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566517) (lf 747672309632122888) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861581) (lf 1144008874291871788) (lf 12684861581) (lf 12684861581)) (node (lf 466997) (lf 1144001175227105310) (lf 466997) (lf 466997)) (node (lf 15101321431) (lf 1130531059751780372) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953199) (lf 6051198666989325418510) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005875314855) (lf 95668115193886) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341855) (lf 7527172396562072010796) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 1130531060959739942) (lf 15369543845) (lf 15369543845)) (node (lf 3309867) (lf 1153011674626949142) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1153049058022850582) (lf 1204357)) (node (lf 2751766537) (lf 117659019165736) (lf 2751766537) (lf 2751766537)) (node (lf 1153027620231151800) (lf 819750798014988334) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 1130533261190987832) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3449251) (lf 882796791798988838) (lf 2885787659)) (node (lf 96218744414351) (lf 123158993305676) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 1144024264971288648) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 1130533264412213352) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810733704834072708) (lf 107212853706780) (lf 140753058463814) (lf 810733704834072708)) (node (lf 31339772796951) (lf 9371864809538799108124) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159866687688) (lf 1062934733606715404) (lf 123159866687688) (lf 123159866687688)) (node (lf 65428660084791) (lf 140746615734280) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12886196380) (lf 105564055699520) (lf 12886196380) (lf 12886196380)) (node (lf 1564861) (lf 7379517376979811090472) (lf 1564861) (lf 1564861)) (node (lf 17248821469) (lf 1130531059885998102) (lf 17248821469) (lf 17248821469)) (node (lf 3227907) (lf 140747018387470) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 828752496087728164) (lf 2483101701)) (node (lf 128105521160357) (lf 139649520484396) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 7527136372163099492404) (lf 125907840344261) (lf 125907840344261)) (node (lf 8855486620552901755048) (lf 1130533261996294212) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95118293049477) (lf 107213658325027) (lf 8560172056890246201400) (lf 95118293049477)) (node (lf 7583686697) (lf 16107143280) (lf 7583686697) (lf 7583686697)) (node (lf 15973728398) (lf 1130485978969063432) (lf 15973728398) (lf 15973728398)) (node (lf 7584211025) (lf 1108016360619688046) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782145159) (lf 774711505823563816) (lf 140753863868496) (lf 118209782145159)) (node (lf 135802102669463) (lf 783713202218582046) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 882790748645785614) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 5534689831825006821388) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044227608610) (lf 1144026468625399884) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548349) (lf 92367298920488) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 137999715713060) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 9002749779680795328532) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 90165322760228) (lf 13221666949)) (node (lf 15772016811) (lf 12080283700) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 900819986669961270) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478797) (lf 138004547862598) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1215997190170861574) (lf 12885450816) (lf 1108004267937939512) (lf 1215997190170861574)) (node (lf 12282388627) (lf 9371702679952213475356) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1130531058946473992) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 972859992011096072) (lf 7986896979) (lf 7986896979))) (node (node (lf 1286299) (lf 819749701120606252) (lf 9076897092324469669996) (lf 1286299)) (node (lf 3825655861) (lf 8855301933377975222302) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 747682760227078164) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 1153022669072302092) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113556504708) (lf 100066027552796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 8264952087519248678956) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 140754334023716) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 9003074038853966594068) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 1062968270321975332) (lf 11208302727)) (node (lf 846771849111306380) (lf 112163071557696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127557845983368) (lf 7896125303430559924288) (lf 127557845983368) (lf 127557845983368)) (node (lf 1080994218402152620) (lf 134150821412944) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161207443) (lf 1015843) (lf 140750642348100) (lf 14161207443)) (node (lf 99517816152213) (lf 7527091322972686172188) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 738675560435449868) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 9002758780282980319240) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1302559) (lf 878307492130979886) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 1144001175227432990) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587351) (lf 1130534358286712852) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 6125057700878335901710) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322024707362447522) (lf 109961766567966) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114341567) (lf 9371846803936382615596) (lf 17114341567) (lf 17114341567)) (node (lf 7986815079) (lf 1130534359494672422) (lf 7986815079) (lf 7986815079)) (node (lf 3244337) (lf 7231952421693516349462) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1153055655092715542) (lf 1204359)) (node (lf 57727112224777) (lf 139649252048936) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 8855301942174068244526) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 1107986673805738040) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476787339) (lf 3375485) (lf 118758396526630) (lf 11476787339)) (node (lf 131404458746023) (lf 14362001492) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464516) (lf 1144026463994544204) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718443) (lf 1130537662458789992) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563207) (lf 774708756708950046) (lf 140753863868486) (lf 2080563207)) (node (lf 65424633258007) (lf 6715371534432717832222) (lf 65424633258007) (lf 65424633258007)) (node (lf 1007709) (lf 1098963530625744908) (lf 1007709) (lf 1007709)) (node (lf 140204310421719) (lf 140746615816200) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15033958556) (lf 918844280247222307) (lf 15033958556) (lf 15033958556)) (node (lf 2056381) (lf 9371765736944066543656) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 1130537656955863062) (lf 876645) (lf 876645)) (node (lf 3416479) (lf 9076861011850404134926) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 8707691955289546227748) (lf 4630618117)) (node (lf 1044936279962468516) (lf 109962840309806) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 918844288368394372) (lf 7896125296833490157620) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925227) (lf 1130537660042870852) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 10940039198) (lf 118759604404280) (lf 774704907278172292)) (node (lf 7583834157) (lf 6346391615862070296604) (lf 7583834157) (lf 7583834157)) (node (lf 62128917192781) (lf 1130494775062216712) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161873) (lf 140753864188020) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870385950048390) (lf 900812289282998307) (lf 1099008065946943596) (lf 963870385950048390)) (node (lf 105015642742935) (lf 7527082316872943042590) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 85221681266702) (lf 1663131) (lf 1663131)) (node (lf 7852597305) (lf 6125057699778824273932) (lf 7852597305) (lf 7852597305))) (node (node (lf 99517413531813) (lf 117660831416406) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389140541) (lf 9372026945722454507560) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 1044925280483049499) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 9002839851673342902292) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1071946878650204196) (lf 1006706695)) (node (lf 7315234859) (lf 12080611380) (lf 7315234859) (lf 7315234859)) (node (lf 57729796874309) (lf 8855355989767643299894) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722466349) (lf 138005084799046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 13691805772) (lf 9003074058645175894072) (lf 96217938911367)) (node (lf 1482805) (lf 7527046286976412385308) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1130534357481406472) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 6789140484234552836104) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 918828892922937388) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 900806795214782494) (lf 4362543159) (lf 4362543159)) (node (lf 123160135041180) (lf 882790749048438804) (lf 123160135041180) (lf 123160135041180)) (node (lf 114852565098911132447113276) (lf 118756651696140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952419553314) (lf 10469670940) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 7379517379178834346028) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 1130511269750145062) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 1153056754470141972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3309933) (lf 140751985213476) (lf 1122313)) (node (lf 8707709974640019669132) (lf 131954281152576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 963875879145603136) (lf 1679563) (lf 1679563)) (node (lf 1080994217999302828) (lf 17181139024) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1946329107) (lf 17046986878) (lf 140751985475652) (lf 1946329107)) (node (lf 101716973625493) (lf 7527136358968959959068) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 828747552983023628) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443539636) (lf 972878683709046792) (lf 16443539636) (lf 16443539636))) (node (node (lf 10551960982613777399822) (lf 107214061666350) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864792845495992488) (lf 7379472340983537303592) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17114587295) (lf 140754333892628) (lf 17114587295) (lf 17114587295)) (node (lf 141304358904001) (lf 738668409583337486) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 918828890305691692) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1130538757541249062) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 9002839852772854530070) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 747687702794911780) (lf 1335435)) (node (lf 57728185999369) (lf 105564659515436) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 8855355985369596788782) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 138001863196740) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 24740957888523) (lf 3506557) (lf 1044953871946678310) (lf 24740957888523)) (node (lf 1071961176664260774) (lf 17046683732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 1144026463994871884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 1071986464089030764) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 819744752982736926) (lf 130856380121168) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 6715389548831227346974) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 140747891376140) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 140751984984072) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 417827) (lf 963880284506996808) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 8855337967672552390696) (lf 2056383) (lf 2056383)) (node (lf 843811) (lf 140754333909014) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 675621312663830548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 882795691616272420) (lf 9463472261)) (node (lf 1044936279962452104) (lf 123156980039726) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736550504451858498) (lf 1080962874937835572) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726091) (lf 140754334285892) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 13087604776) (lf 1044936275599687736) (lf 7527046286980775231620)) (node (lf 1369155863667130408) (lf 711654508668895260) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1513271052884082760) (lf 1130511267736879112) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419363561) (lf 666607517010395144) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825393685) (lf 918841537642201128) (lf 140753998905462) (lf 3825393685)) (node (lf 9076653869361651925158) (lf 7527091324072197799966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 1071941932995690510) (lf 6510321741) (lf 6510321741)) (node (lf 206716105719864) (lf 738667310071709708) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 125906229469349) (lf 131954482577520) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094009373) (lf 783720898799976492) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 1098959680724058132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 118758262308900) (lf 1543626759)) (node (lf 59926403915789) (lf 112162400469046) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 1144014369366638646) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873101) (lf 17181925446) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206178758790) (lf 14362001443) (lf 1153055657374416952) (lf 783713206178758790)) (node (lf 64324987297813) (lf 9371720694350722990108) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308434414017740820) (lf 1130538755527983112) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566579) (lf 8560027915313891016712) (lf 8389566579) (lf 8389566579))) (node (node (lf 10478164998020038606860) (lf 1008900885470511148) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953542185) (lf 918821193724297246) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 85222083919892) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529086) (lf 140751985016844) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100617059377319) (lf 10469998620) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 9371765739143089799212) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 137999850012710) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 738672807629848598) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111941) (lf 3309935) (lf 9076861023945032040484) (lf 110512261111941)) (node (lf 3154468879) (lf 13422461000) (lf 3154468879) (lf 3154468879)) (node (lf 1663115) (lf 8855401031261475225664) (lf 1663115) (lf 1663115)) (node (lf 13503584177088541573222) (lf 129756868862060) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5704687637) (lf 878294296783290396) (lf 1153055658179723332) (lf 5704687637)) (node (lf 134702322458773) (lf 864776898684125212) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 85221546967052) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986896951) (lf 882780298453483528) (lf 7986896951) (lf 7986896951))) (node (node (lf 14966579351) (lf 107214463991860) (lf 14966579351) (lf 14966579351)) (node (lf 105565532881064) (lf 7379481348182792060968) (lf 105565532881064) (lf 105565532881064)) (node (lf 1585320401457348688) (lf 828747553654112278) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304291786944) (lf 9002749776382260445198) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 57727112241189) (lf 94569274638376) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 963864886579478572) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 101165472202808) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 1153029266813255702) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 140747555340310) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 109962437656616) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197728441) (lf 819750795330633774) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 1044936279022436408) (lf 16040911015) (lf 16040911015))) (node (node (lf 109962438189190) (lf 3309943) (lf 9002839861568947552294) (lf 109962438189190)) (node (lf 25841409253391) (lf 139651399532616) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 8855355999663247949896) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194347) (lf 138005219836022) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771907383428) (lf 918841536836894748) (lf 127557845188678) (lf 85771907383428)) (node (lf 9002857884217955877012) (lf 7896125283639350624284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 138003205947404) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986667575) (lf 74772159971336) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100797085) (lf 100066497888310) (lf 15100797085) (lf 15100797085)) (node (lf 516147) (lf 7527082322370501181480) (lf 516147) (lf 516147)) (node (lf 17248821471) (lf 137998776188950) (lf 17248821471) (lf 17248821471)) (node (lf 3187075) (lf 9002839848374808018958) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3260743) (lf 9076545771971115532324) (lf 1089541)) (node (lf 128105521160359) (lf 123156845821996) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 1144009971320455214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 1044942876092203076) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95118293049483) (lf 3441023) (lf 1153056755678101542) (lf 95118293049483)) (node (lf 4362461229) (lf 131956428636256) (lf 4362461229) (lf 4362461229)) (node (lf 14899822734) (lf 698139315229851656) (lf 14899822734) (lf 14899822734)) (node (lf 7584211053) (lf 1130538762238869612) (lf 7584211053) (lf 7584211053))) (node (node (lf 100615985488007) (lf 89620801880094) (lf 1108015258624950352) (lf 100615985488007)) (node (lf 105015777091735) (lf 6715398556030482104350) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 1153055654153191432) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351717) (lf 1080976073842098252) (lf 1351717) (lf 1351717)) (node (lf 2056363) (lf 918826691282436136) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 882795697320525860) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 738671707447132180) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 9002893903664964468772) (lf 11074117765)) (node (lf 11611234443) (lf 105565196386356) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 7896071254737473241142) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 127553751547974) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 12080930868) (lf 1062968271664152632) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 6715371533333206204444) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 118757658787848) (lf 5839167571) (lf 5839167571)) (node (lf 140753663525096) (lf 6789077433839769534472) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 153935386148872) (lf 783720904101576748) (lf 1153056760107286632) (lf 153935386148872)) (node (lf 1515577) (lf 9371765731446508404766) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 1130485979774369812) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 828739302619283468) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113757855906) (lf 94568469331996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559197) (lf 7379508371979579588652) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 1107975678689460260) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 140751985082388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 1107975676206120996) (lf 4765048839)) (node (lf 130304812884133) (lf 12214829110) (lf 130304812884133) (lf 130304812884133)) (node (lf 118760746287240) (lf 1144014369366966326) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507057627309) (lf 129752774836304) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 16107044899) (lf 118760409792580) (lf 12013707411)) (node (lf 101716973740197) (lf 7527082315773431414812) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672278) (lf 698139315498287116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 747672310303211528) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832345229) (lf 1144021519279570988) (lf 14832345229) (lf 14832345229)) (node (lf 4362543145) (lf 8265105202209998159902) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 1062934734143586324) (lf 1843423) (lf 1843423)) (node (lf 141304358887615) (lf 6051207674188580175886) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 100617059360903) (lf 98966650126366) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 900814489111822380) (lf 12953575607) (lf 12953575607)) (node (lf 9003074085041038983332) (lf 1062940781927301158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359023) (lf 747680006213517334) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 9076861016248450646038) (lf 1335429)) (node (lf 7046766629) (lf 123156577386536) (lf 7046766629) (lf 7046766629)) (node (lf 565315) (lf 9371765740242601426990) (lf 565315) (lf 565315)) (node (lf 7584161895) (lf 1071957876786708536) (lf 7584161895) (lf 7584161895))) (node (node (lf 9597722763) (lf 3506553) (lf 1153029267886997542) (lf 9597722763)) (node (lf 131403384971431) (lf 131955086458956) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 1144024264971616328) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114734831) (lf 1071984265065775208) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966516703364) (lf 1144003926019784732) (lf 1099008059235991622) (lf 98966516703364)) (node (lf 31339772698647) (lf 85770229153820) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034163400) (lf 1130533258238197772) (lf 15034163400) (lf 15034163400)) (node (lf 69826975162455) (lf 118756383260680) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15033680028) (lf 105564056027200) (lf 15033680028) (lf 15033680028)) (node (lf 1548467) (lf 7527091329569755938856) (lf 1548467) (lf 1548467)) (node (lf 17248821465) (lf 1130533258909286422) (lf 17248821465) (lf 17248821465)) (node (lf 3293443) (lf 1098956382189256718) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 828752496758816804) (lf 4630585349)) (node (lf 128104447385737) (lf 98967723868206) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713432342661) (lf 7527172400960118521908) (lf 112713432342661) (lf 112713432342661)) (node (lf 1049465172316979368) (lf 1071964473856475204) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112710479093893) (lf 10940022812) (lf 8707746009480191049784) (lf 112710479093893)) (node (lf 7583834159) (lf 139654083887216) (lf 7583834159) (lf 7583834159)) (node (lf 130856783528078) (lf 738675560167014408) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722695761) (lf 1130538762373087342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 819742003734659206) (lf 878296496611885096) (lf 140753998102608) (lf 819742003734659206)) (node (lf 100617327796375) (lf 783713204902936606) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 1130511268139532302) (lf 2056403) (lf 2056403)) (node (lf 7986913385) (lf 6789077436038792790028) (lf 7986913385) (lf 7986913385))) (node (node (lf 88255274378863047984037892) (lf 117660831105108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575925) (lf 8855401018067335692328) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 90170356006948) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 9002758786880050085908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 118758262226980) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 117659824472116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478765) (lf 130852286480454) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911371) (lf 13087801408) (lf 140751985377336) (lf 96217938911371)) (node (lf 16308953267) (lf 6641602571436743295004) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 1062934733338279944) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 9076473698983914684424) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 878307491996762156) (lf 1153055660864077932) (lf 1302683)) (node (lf 3825655861) (lf 864777998195752990) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 972885281047347212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 864795044384964764) (lf 8855247897879028072492) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852564517) (lf 828753601303609382) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 9076861015148939018260) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3391851) (lf 1071975469576732708) (lf 10134610055)) (node (lf 1062952877763674276) (lf 12885590080) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296242312) (lf 8855355995265201438784) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855504637150434525356) (lf 138005084799056) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161436819) (lf 1335420) (lf 1044953873959944260) (lf 14161436819)) (node (lf 134702322573477) (lf 819740899725983772) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653084887) (lf 1130493675819008012) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443654324) (lf 1153012773199069192) (lf 16443654324) (lf 16443654324))) (node (node (lf 10551816850382935736334) (lf 900827139535339566) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101717107974313) (lf 6420241649148895789096) (lf 101717107974313) (lf 101717107974313)) (node (lf 14967038111) (lf 1130537656821645332) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 6789140487533087719438) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486285992611741450374) (lf 112160789856286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 918828887621337132) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 1098969578946330662) (lf 7047274567) (lf 7047274567)) (node (lf 3309873) (lf 828744799506333718) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1153056754604359702) (lf 1335431)) (node (lf 3825541129) (lf 95669054717996) (lf 3825541129) (lf 3825541129)) (node (lf 1614019) (lf 864786794288775214) (lf 1614019) (lf 1614019)) (node (lf 7047028777) (lf 1130538758749208632) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 3391869) (lf 1044926379995037734) (lf 13624270987)) (node (lf 131403384938639) (lf 15033172052) (lf 131403384938639) (lf 131403384938639)) (node (lf 990904631520952460) (lf 963882478765523020) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 1108013062084804712) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691241495) (lf 783715955963707422) (lf 140753998102598) (lf 3691241495)) (node (lf 65424633159703) (lf 756691604454309918) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 1130537656284774412) (lf 778323) (lf 778323)) (node (lf 140204310421687) (lf 1044953869933412360) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 7527172394363048755240) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 1107970730551590934) (lf 827427) (lf 827427)) (node (lf 3449251) (lf 9076897040647423164430) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 9002839860469435924516) (lf 2483200005)) (node (lf 1044928033423917192) (lf 112161863598126) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412634141899923931268) (lf 8855355988668131672116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 1107993270875504708) (lf 7449976939) (lf 7449976939))) (node (node (lf 918820095354028164) (lf 10603749406) (lf 1098979471933358136) (lf 918820095354028164)) (node (lf 7583834153) (lf 6715326497336932417564) (lf 7583834153) (lf 7583834153)) (node (lf 62128917192777) (lf 828747552714588168) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 140754334679156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870386419851398) (lf 900812295390167080) (lf 1108015265201700972) (lf 963870386419851398)) (node (lf 135802505322663) (lf 810734802667208734) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 1044920335231418382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 206716105818216) (lf 6789140486433576091660) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 95119098552453) (lf 1144031966183538774) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074925) (lf 1144006672785571880) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 1044925283906158628) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 1153022669609173012) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1098968476817080356) (lf 1543577607)) (node (lf 3020201997) (lf 139650057355316) (lf 3020201997) (lf 3020201997)) (node (lf 44535120437257) (lf 918834387863830582) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792429613) (lf 135250333057094) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671480967) (lf 1335380) (lf 9076861034940148318264) (lf 10671480967)) (node (lf 31339638464533) (lf 774704903452196892) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 1098963530357309448) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16309182643) (lf 738665110377365512) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537050976269) (lf 918841537910636588) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825655849) (lf 918821191039942686) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 1130511268542185492) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 140746884251660) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 117658213859356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 7527091331768779194412) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 91269867552806) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 6125057705276382412822) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899020807) (lf 3162479) (lf 8707908128071660404772) (lf 4899020807)) (node (lf 1062952877763625100) (lf 12885917760) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 1080969471202066496) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 17181925456) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 17047249022) (lf 1153049061109858372) (lf 46731190509587)) (node (lf 134702591025317) (lf 864776895999770652) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101266) (lf 1130504670935449612) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023543) (lf 8560117987306438590472) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 1144009973803499566) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105565532897460) (lf 7527046293573482151976) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843297) (lf 738675561106538518) (lf 1843297) (lf 1843297)) (node (lf 141304358772929) (lf 972867688995258382) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 2751782949) (lf 131951999451166) (lf 2751782949) (lf 2751782949)) (node (lf 17114325167) (lf 9371864818334892130348) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 140754334040102) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 9076626829067826954262) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 747687703466000420) (lf 1597579)) (node (lf 101716168335525) (lf 109962706092076) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 918829989817319470) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608430249) (lf 107762542051396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217805837) (lf 3539325) (lf 140751985229862) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 123159664394326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097415308) (lf 139646433460308) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762366017710) (lf 1130534364192292972) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517546408279781031942) (lf 878301993499017246) (lf 134154915053648) (lf 84023517546408279781031942)) (node (lf 93696104730989123407757334) (lf 7527046288075924013086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 140754333827084) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 1153049057083326472) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 109964250021960) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 900812292772921384) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 747687708499165220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 675621313334919188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 882795692287361060) (lf 10000343173)) (node (lf 1400875) (lf 131953073193006) (lf 1400875) (lf 1400875)) (node (lf 12027664485213765386246) (lf 1144013269855338548) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726059) (lf 10402529350) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707908) (lf 11544059948) (lf 1062950674377605176) (lf 918828892453707908)) (node (lf 1369155863667114024) (lf 8855148809891132719132) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1513271053890756684) (lf 85221278531592) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 141303419347177) (lf 972858892499451912) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825393673) (lf 107213658685480) (lf 9076861061328427384936) (lf 3825393673)) (node (lf 9076653869361651925142) (lf 819741999237611550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 1130534357884059662) (lf 8389402717) (lf 8389402717)) (node (lf 206715971502136) (lf 972867688861040652) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 99517413499013) (lf 139648916504700) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 8855220876281263800364) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 1130533259848810532) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 140747421040660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3260771) (lf 1044925280483409956) (lf 2617368583)) (node (lf 95119232770189) (lf 12214501430) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 8265105215404137693238) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 14496784464) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 14362894422) (lf 107757508804676) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 6715398554930970476572) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509764628) (lf 140747891343368) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852679253) (lf 9002749773083725561864) (lf 7852679253) (lf 7852679253))) (node (node (lf 85837127663780156267462668) (lf 1080958479508570156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543157) (lf 9371864810638310735902) (lf 4362543157) (lf 4362543157)) (node (lf 8523604055) (lf 137998642053140) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 9076861010750892507148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 96218610196615) (lf 139648446742556) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523341879) (lf 7527136367765052981292) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 118758397141030) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 972867689532129302) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92368171745412) (lf 3342703) (lf 1153051257985663012) (lf 92368171745412)) (node (lf 3154436111) (lf 117661166649416) (lf 3154436111) (lf 3154436111)) (node (lf 15772246155) (lf 963875881695756352) (lf 15772246155) (lf 15772246155)) (node (lf 110621361578709332567834670) (lf 138004548747372) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46732801187861) (lf 774708756574732316) (lf 14496170054) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 7527172387765978988572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568621101206) (lf 137998105100300) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8523800679) (lf 882780299124572168) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819095695) (lf 1080962877555081268) (lf 12819095695) (lf 12819095695)) (node (lf 516157) (lf 783718702461075496) (lf 516157) (lf 516157)) (node (lf 193520556818512) (lf 1130504671606538262) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304291655872) (lf 9076536752677232869390) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 3825541159) (lf 95668786282536) (lf 3825541159) (lf 3825541159)) (node (lf 12953575609) (lf 1144008871808827436) (lf 12953575609) (lf 12953575609)) (node (lf 16040927463) (lf 138001057890360) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 1107967979624644630) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p40279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205a977c58f20d14bb60cc81d9259a075c185906704f24bae302876525024ba62d9869e89e313c42768536a5cf1104972d22310c94b8e0b08106a5c30a040eb52df8cda4b762d986eaa5b71ea496cc8091056110296bc76520d113fe208843e89fb13f429284fea5ab1b3c2f085bca5a7178491952d1882e4592967c04502c249da966c31725694b2e01680291e794b262fc84e508854b1e0be929ea58b212c3d3434380d602121a0c341072e0d0a961c03d25154b062ea862e806f065c01b52bf8dd60b2c33a52b583324ad295ec7df257722143db52b9801a002409752b7801204c295ac5f100c60762959c2310613118c043430586120e3c18252b18ad613da957c5710d1e1da28d9c3f7236504de1da83af07622f42099c137002a04ca956c19f008e071237ac475094d1bbe07281048ceb1bd42d286ee8ce319d42d18670a55712b4252809701b94aa619c832d04694a9e04780b4a54b048407592a3860e0dda950c3ef06754a5694a9118a53f0394098529d8b424a6e2d1869e90db202443652998bba466294bc891104211020d7c197006609740d75295a23e1cd485d52938d9e4a02948c0e502154a3e31d8672a51b023c06e528b811e02e2395c7470efd1c9e39385ad0e554a260d092878c1207ca942c3e923714a0e20b854f0875201e1c58815100d1ff644687fca50318143b28724a4ff105c2d2843aa4fb105c2f2843aa4f709bc13b8247016d49e63928723067213e293bc08f016d49d60a9814d016d49ce0d18247004949c63b2869ea4df016c924526d86220762935c0170b7949a62fe844188221102933c41100ce110a932c2c70755498e0268106a4c3068430385bca4bf204c3d0524788a2491a92ec567094d496e112860700da07ba92cc069242d495e92b8a550dc6293292bc6e50dce2a6a3eac0790faa495644987a2a4a721a43f6c8850fd9494630c81d7249f204c432524d91221fa2923d231248e01e2925d223105d4926208844100f22084923c8910f4149163978e72a487116c2278cc0a483091414d523f9c260b5c6b7523d8dc635ba91dc6e3171148e626b9237913620ee446883aa46b1a7406e84a6a467105c22f8043087148c620881990fb620840ec8707088548be22e8628988317fc315489786b60da462041b3832e46940d94795912e1e54916c84f0af5222e44d87390f2f1e5c445522b8a7e1d32914c40f084d489e208843ca44b1f4c911c891104148862918535092d2e361888b8ca43f065c0d7521d80d602023a6c7410e991d3e3a083bb0e9d48663a49218a437103c2e28455084d48663688536806f0b5c2e380370361485e122809501b948560728106817f15d41fc876e817702ec00580bea4271d1c2b6871f0ed948460a583dd022e05ca907c7430e021d6a906c3bf0cb21d4a905c85510ae2042904c5690e8e1ddc903c3ed0edd210e27388430f9d0426084800d021d02260cf80410bc60bdc11581ca810f02240048086a40b01ac043478b809a10d23c4c0070f161e22901c4f50a6d48062be876123ff228442651fd90a21efe44687bea3f70fdc3b851f98bae10ca316c5d9044618b28fbc1a10652089c0f851f58b8e06ba8f9c33923ad47c604a828d01b947be0c98551031947b616783aaa3d70b1c19e51e582f2479406e51e9809a042a8f3d0bb22321ccc89051e5803604c28e9c14d23a5478e07281348ee31d1c3b851e1882e067c027802489231774248843aa3bf0914136487790ca224443b4d3d9a7e34f429b51dd8bca013c21b481d909620728edc179025e006c06e51d991261f528ebc6cf0e51475607383aa8fb3039402582fd02151e4e3c987d88133054c04c51d38a6e0e540b551d18a9e46da8dfc1b700491f2e8df87caa39f19dc150479f8f961e7c426857ca39b1d1c0f986070c121dc28e5c60903e147260d081f2a38f03ac09751c581ca04ba8e1c69d2383036c15051bf914621328dec5b30dd946ee06d91b9848a0a828dbc475092d46d68d3857ca3671d1c2b8869d0edd46c62a78496a35f206c3d7c8850f5d21ce4428872a35b1b3c37551ab91262062420c8a3108146a63e1884ea34f457c427484590ae2112421c79710851ffe42288570ffd469640e884b0fad468e1e29186a3431fdc44687c48ed71d1c3b5519f9032224c433519d855e28d28cdc6e507761d428ccc63b0cd9465e3fb888d11354656122829ca32718043145191848a19a40dc826e8c67168439246318c621684319518f8b0222728c6c09b0c8e461a440c6050e491e663cc8880a2e70ef48b9518b914222528c1c3b9230546260d181a50755461e1228272a2cf1d048b351858f3e1fe418d51838e8215343728750a30345a41fe517f901a1f0e44c87c2a2fb06d48bdc3c904d91fd644c87f4a2f3106420d8536a2ef131c26d5175898e139a8b9c54d0ca61d4a8b8c2c722dd2c061da83b3160145be12283c9075545b60a4854d02b545ae15a8a1ea2d3457c40651678a9a1d428b2c5e10871216e3e9881391221f6a3cec79d10251e1e3c3885b0b3d458e1fb83e90ef91f9e45187e6a2c303940124239837608e28afc899112d4576405915b91461f2a8acc8a90fa3215c3e848a1914622828abc3c904dd1f1e2cf88651122216a3cdc8a11146202a2c0c79b0f8d15fe0a485410766056a288c5810a2215fa8aac47b0949) (ReplayFast.packedGroup 6 0x3b6402d82e908a617bc208821b02ca13842218821112204fc0a087a11fba3ea498792cb00f1059682682e91db2114c063821b0c1a0594234813f1fba01cc0a08fa9009a485494f81870a11059617487350e66419483390690d9e1824391876520c61aac5ce87730a09031e174860d047a4e047ee823700e6068476c821b1b6236bc82684110bde114c02d930508d2105c06384e10886208444887a1270a3ea4072804d242a009403c92cb02d2024c27840c780b60ba4229832900e606846d88daf026a04cc00d800d01ca03ac0b68fa9270a1ea43d0817b02f220244488f7510561ecc99090630c0e07cc13c828f018e0eac04584051e7a0ddc0b2916f01694e1602d82e908a6086c9c1c02b00f14c069809066a7033b6409d8fa900ae0ba4306823d209a10442f78453260a11a497784e10a06110c41088910f420134174821b00f24b2c0b0810f06e606529bfc5db267b18ec335486d8f5221b430c532b90da1ea28fdc69d23f54c663588618a403156c900487187f60632293c89310e112b623a8536895312a429384aca62b22443d94879910a21e297dc25b0b9212349a647db8fb60aea174c2e920b949360cc924ca3ef00fc042505f82f204c2400c04301010ba61748447260910fe451880107150ba621f905f209a4bec174905d00da407c0348f7504fe014c2fe81990462118c8fb81db25f30c2c1bd840b20d11e9e919903e85d3417c21f904d05d2407c2fe8ed90f4e01bc7ba805304024cac443c19904024c523d3ced91fba417498c82e9209a407c029820100f217f420887a90f4e2024425882b0fc2110c08d931a8f6f159c2c842f38d9e1c8a174ced920ba01c47ba80731fba4bec1138603209a014c00b8009002a04ec7d492f905d24194185832b20ce1b2c443875702160db4834858f0efd0ba66d88daf06f20dec0f682e905e60fa413c83ab051e418c9908825110a1edc06581070116058479e52fba67a4bea9bec1f5010d4cf682e846300da407c817806b1fba0c3c0348f7514b609fc1b28a3514920b1c95052fba09a3b6482e902f00a6002497d8073203e05047d485fd040a066498c8079267a1e9c833884b09e61f8498d92150a120c2c0c38132a6f7174c31d86b90cdd4de62c98440a6ef13545c45375861e4c6a9b7c03f01014d9695e80caa623019c988926c887f10fc76c905f26ca4dbc9b9c231010d10e620b8438a6e300fc03f5365a6ca4dbe231905ca6cb40bc040835b06d20d9401f936514b547de2fe8067082247dc3f1536d88824dae06592bb10494da6300862aa6cf14b429384f6a6cb292453582c707860bfa9b1d2a107de0e7c14d53618c5616f4126868905414cc640c889300ce4cc29afc03d00fd49360eb82bd0fb749343ed535d8bfa019c96c535b807a02029acc6030452118499b5335882e012499a535786e606329aac4f3065a04ca9a9c32d06f54d46979926ca69f11d4255526d833249b29a6c6370cb54d2e0b080b6a6931b54392534789c21c9a9a2c16103194d0e2d785b100494d06208831725924c6c979d2f310514cfe2fc8440a66b124c21b5311a6221f8a97dd2fb205d4c862fa84408cff058402280b6887f417c21f867f26424cd296cd2d90fc54c8633f81f50b7e180c315862f267e40fc2e4932120c14cfe22e905ca67b0164188932b03b10cde02d844086630cc419b83aaa647164c937467fa09a41742c9867ea3ef2024415844309c2142a21fd05f087e47dc991860326694cee449885d0b3d221e2fc84112592139441487131096221a991c5d303ea4c8a99cc1a103e14cde2eb862ea3ef413483081f5042e40bc8fb93358402407a999c2f90de14cc64119268a3ef016c20881a10c0647dc0f881ef1fba0cac19290672592208c449881920ba104498c813b1f524cc481f93178bae4c5a998cdb11b5e109c240848d1e7a01140b0810f020e45c400d80bca65f066402c926d8bf649b2994c32b03e14c4e207802f085110fe82f9313087d4c9e128866ea62f105c98b5313a09a4c4c8179327203e4ca4996c5fd24dd4cae3ed88910f4201e4994d31920b94c9e2e98603044e4c8e990862aa627016c82e931900f21ea4404882b2626016c82e931900f21e8c44988190c064c6420885d3264248bc81f842709024c8c833873120ca4c9696e866aa6474c8c09f81411fba3ea48f1c4f323c54c8e19c92faa6431afc834531f8f861f3292ad25510314c760cc85fb062e076221fd061209a417421f905ea62f013498b531b833217f40ec5313a4d2407a96bc60323ed21fe96b9062887f4c6421f90670bf249ba21fd313203e016c98c80790f52202443f882b26363f7421f832b027e40ba33fd31924dd10fe30181a1082207cc13c90690cfe17d483187650e4e138421f467f8822110c27087270eae1d9483186370d4e19fa98dc60303420ce427981f30e4e09e43ab90690eca418c31b86a70bea19fa989c05b26324c4c03c5319804e00bc81f84170bae4c5e22e8438a62b09fc0eb53138f524c46404882b24d14c3e0b0804524294a8e1f892a2a2cb002400c9164a61b163c284530b80124c2600a8106a5df4bbc2845307a0ba4c1683493038b1e143a980c4f325de14328ebd1d720c94bfe8d58822a5fb11a428752fb827e3f7297cc009002a4bde17c810aa5eb002400a92e2a5e7212c3f052f1a52e)) (q (ReplayFast.packedGroup 6 0x6c20aec14902b9057e0a4815e82b305240ac4425881e1092215c40f085505de0a5817682e7052c0b94171829605c20edc19903b5074e0cc81d28887104422141d78332075a0eac19903a91d763a1875c8ec71d0c3b1475f8e861d7a3adc7430eb520ce3a09172902b1d048cd47518e821d42222c41108891d4e3a087528ec31d0c3b047c9902a1f22416c85710a9202642b883c858b2024162479190121e423d4c8090f511e3e425878e9053212c41447b190961ec23fbc88d0fed18e644c86388fe322643f847e591321f9228cc8a30a311fe645187f88f1b21ec3c64805910a20ca3d6c8930f591e1644887848c7321bc31c459f90c6167a401c8610b3d1fce42f859e8a33211c28c47f190921462264c835099111ce4168472871720141c547e590060e2a162c7f305891e363f882c484871f9412140078f1a001a3c2c785000d1e3e3c780068f231e440034db18bb64b7a6d7c061264121fe033931a90bb068492d41af8b9606ba413c747255d20660339268806f084c01b478b882e1e2a3f1c747240d124620b84908f73105c8fc462d8c0618b23d3c07123e103c60a880f08db31d2436c424f8346093a3b4c7470ed11db63a3876c8edf1d1c3b741ef834207ba0f6c1a103d905ae0a6816a839b067c0e641cb833e072a0e3c19f038d07260cf81c883d706840f54435882e10d221dc417087519163a5864485a7069416944d1883613420e2c19f0389060e0a781828c970f048b34437882e10da219c417086510f603991ca884f15c48fd440180e64b5a17cc3f3242502fe3a380be85d3105c8ee427780c2019c7b6411f873e0e6419e4005a09a047c033901f080200140fa82e9043241a4817832927150016063840100d60be403f82e9260e111c82684110bde09dc270843d1052212c435811f00ce407c063840100d60be48e590670e5e41944118893103221740008005008600f481f8f3d0b8a109c246864a85f3413408f8067203e1004063822505f240ba13bd04d023e01847ba80c7080201ac3d3817904ee01fa3d3d04d023e019c80f80611eea031c200806b02f247940ee813284ef0034098427184e20e4413b44ef8a3e12aa203c6930d81100608f8fdd00ca4132135c26b07550bae0b08105003602d2146c203249d07c61128086823f031c174904d023e07c4223844b20ba40fc96990650e5e4c020f8d05d023e4b9481791e31f521e9c174904d0bde104406384ef20ce1cbc83292d3207e00e40f8901f0406493c91890631122205c432842725ee186424090610d424dfa0f8c11f25ca40bc06382e90e5e4194834806b1b6236bc0d0822506520dec1bc81eb03e2100420382eb0c0e0a32277c7a725ca40bc08f82e9209a17bc063938d09e60cb480f87270406493c43f42f985d2475c82e411f85d241340638daf1fba0be47d4813d205e417408f8447089640fc02192d320ca1cbc83390690b1e102c28684ef0102064c0348183072e0e34951411f9fba0be47d4905d0f4e04f481780e1209a031c3f1901f27124e34112882720ce21ec27287b920d2163c205837b0616047c76cc16d03250be617c8447260d0be67ee82f9203e1f8c3d3905c8fc7413417482030bde104476c88090fc64c6c08d84431052212c43592ed20d10be697282f9205d4b96174904d0bde417497792e527490be60638225271a0be483353a58f4e0ba439a87332736419483392cb20c14bbe977904ca747010c23253a183ea01fa99ac5dd266945c61f79170a73f010c03f5389818e4e34833822500da0ba482685ef0822110c96484e11fba0ca49c4538d80da08940bd52ed85d217bc101924f0c32418c350938d25d94e7640487e2a6331d9439352f784064c628f1c0c7007e0ba403580e525ee41943979067065a478a9cdc21926314bbe17485ef0822110c27092eea3af1ccc833860909e60ce48eb53998b1e1b1a9cbc03f24394e5619083aa8f4f031c17485bf0b8a1e9a9c9c47509354e462b586f4a5c301a404052518c0a4b82927c19905021aac92846c9a49e1862325d0610c96176c36486ea8687010c22f8342a71f18ec8aa538d85d24b662f792d8a717102c1bd428d87560a342545389818e04d4006807ea397068419c91caa70f4b9c30c5385a5ca18629c0c52d0a014d460d0832b0c1207b2999c573265311d4252417b834205ea982c84f1073226441c464b85d2103c2e284270b3e186424086350d42192c83085db0cd510a6207842883b306640ec52f98bde4b6a970c7650e454a1e03981a106724a1a8ebc2e90e6a475a965c5db23593b6641582e9104317bc22047ef81a600923d9c19925c10be6174872f20ca41a417c840b06f905960498536821f17142f586ab0c31031e82e8ed9209a016c17484530bde1044063821b021e407c0b2902f25de1384221882910961f8497c931a8a0b17bc97341f38d9e17849994165821e407c76c904d00b60ba422985ef0822086c09f8fdd25de13cc270906726a2110a087d04d1db2016c17484530bde1044063821b0342059481792ef09c2110c414884b0fde043c7ee8073065207c41bd81eb0c0e0fec13c90630d560af2087c2e9209a17bc2088ed908a6016c97784e10886208444887a102ca40bc0d080c70436183409d8fa9260a11a4026807925964bd40b0810f05f24194397906702f718249944165a09a) (q (ReplayFast.packedGroup 6 0x3cf43db42838bba10ea13bc0a3088e07d413b846320423ddc02f9069209d09de05181f5088e09dc7bc902304fa414213bc0a303ea111c002827705063db403185f10d6a3dcc42b8f7f1eee117c7b885c5239a0a344328f7b1026406c95a4283800a028c13b81f5088e017493c901d0d6a0a0a93cc0a303ea111c00285f123ae1ad43f088131052219440c91cd2397413c22f903ca0370c2c98c8f8084ef028c0fa8447000a406c7b68f730be21ad413b8f7708be3dc497391cca037001405181f5088e49e48e5901d0d6a0184141c5ef0882488c43291cd2036117c14151cb800a017c2f881f524fa0c2c8e5527d8be2111c0ec8db910263f74907d04f10ca117c8e6903ca39704cc0b68faaa097171435a861910ca204c8eb501f82c204227efc4410d524e127b3d04b1ecb1b3c9284a7f90ca266e91188188a0f1b4c26844bf8a9e1252051c005014612fc4cd806d14fe3d9c7b980650a0e02140138043007a00fc7b88f2b1eca12247ef8f790c0604f49608f6f1efa4e342e684d51efe10ac97f88549fbf0194907450780da3dcc0fa82291ef217bc35a8fdf10ce21a48d588051eee4d6c79587911ee2010c28384350aee12042614fdf8c3247342e18f711efa4b4c7bb4a7f933647e453f47b58f6a032a7edd24b097929fe00280a3097e29fc7ed4791806a1e427edcfe11fb617bc0308441104a20147ef86b5203e13024cdc99b23963dcc7b680a31ece12fc04381f5046249f24cdd1cb097e028c4cd8086a4ff1734214499b83ea49fc13e8283133640a293fc23124fd472e8e580a3097e4a9296ac1d925e6110a964c11b08854a9653f8f66a4fb49a47b751cb897e028c53f9278a07f12f430c848124f929fe53f811b0232296c4f68f398ae60fc40c144e384fe075a25fc087014612fc7b38005207e472c79c93171eca08c409e8f6e897f12fc27191f98452021a271d03f000a138c0218507259210d225fc4bf010d40be2fe827f205d001e00380caa2cf010c833c5d7086d410e34984a8897f40fc4cd9029097e08c481f899b207607d481f899b01463f9402e92a520b512fe043800525aa028c8b381f500ba09fc96b81d70fbe20143f684e3008602040099067011647e4821924d05760fec12880b909023eac0b681930aee12fa833d06725af17c42fe9050a5ab40742279022a593161437a52bd858e0c028fccf41089e3cea833c27f20cd419611a8086a07f001481f91f91eed40fe81f804300da02141149064a3f300148fc937320c94abe300862ea3f3028c8fc8fdf00ba40c48279021254b17f44258fab0fc220a4951c119088949fe8168fdb203a0c3c13f8a5b26c628d2831c0611fb2418c7eb527d8b7e10da93ccfd700be3f6c7f0820320d149a61878db88127024c05b525b859203c2927c6bd0c51491e114923180da020a179c60105e548be16680f0a0bb417481982032031484e2c99228800f4aec003520f806a1e442f792f0a41b201440d52079fba12f28fdc5dd272547e681881ff204147d62ba8182a3e311e404c51e59b5636b429b51679fc2113c7ed4fa7873e0d12051c0a3010d3cd624492288f6b1ed495d91ab104a074e9bc92288147028c114921d03ea01ac0068135061604c47d3803f007a010c00281d31b723cd453d85730de93e9e90e8043000a40fc4cd800520b611248254f399ee611247b840a38146021a06fd1672059032682882032039028e90e803d0086009c00281f509c6028c7bc8f731e563dc42f787912356219c7d340a3800a01ac90e8043007a0034098816d026a138c01f80a30ae63cf437a81f500d60c2c2718db900c229ec79a833901be17bc220882524464aec43280c901163ce47d3c6b523993cd679a84892035028e01390511e7640f47d3808b09121e4440d87af014603ec53e51e3a33e47328eed02b09123cda271c4e320a2115481e51dba39a171401c8867235610a28ebc05f04fe17c40eb51cd8b8a18628e5cf79089e3dca821cfdd0d6a41dc2249335208541862f786b50882492c2604fab80be09fc0eb92bd019936e640c8db5a5e621fa4cdc58f0a19241613f808b0bfa419a3c8c4892435138e227844920850a0e13b8f7720d2408213ec06120d1055e830881881bf10440888f791b6a36e483c8f411f5601842fc808b00621104412882b2576032c064827d050605b409880df0f2206744cd84e302e61f343f283ad02ae05ac482519b8bba10da83bc6b50d6641da2cdc5250a5a129a0e9cf73203a3e9c79d819904fe017c018808b01961ed495d87df03a6075c185859b026a037c3c451738bae10e28b3c21920a141a640c85fd04fe4182833c0cb257a075a832d04f089e41aa831c8190bfa09fc0ff906190564e740eb505d843207fc811504d8c0e07ba81fd04f0892410279ec51b1e7940be9b281daa03f15dc2864fdd8d6a41427d4c5670de93dd618581329e7b147c25348a381ca4a922fdc5fb248d22662a0857a9127182493c42eb808a0baa146c5f1051922462e0939a911b003493f4887809e49f2442c06f23b521ee03791e490df06848e648638d4e4bea430c059110d217e20b92d490af019c9a0485588224b22425c06726e921260cb91f4908f1d04906483d8abe483a41ac5d7245d056e0a4815a82df052c0b74175829605d23aac7410ea906b60cb81ac8357065c0d541b1832e) (ReplayFast.packedGroup 6 0x86c89f85d90802072c80782f505d704ec7e7426585e209920edd137205e076c17581f508c644fc10190a300da4d7a817d37d05d744440ed803d226e0bac86b902f0bde17f489f90a308c608c4918502fa26e0bac86b902f256644fa817d2ed23e601b403490a31f2a475c4098865205d47ce0ed803d01024bb489b844708be449c87c890525be4c1c43241db83b607d417590d7044a428c118913f0be208ac83e8f5f0066095c42491d910ce4bb48f9502fa24e241635a844f0c31076e8938f5f226e076c482902f010a111c22f8463222243e489f86b50bde1652817c1db1ebe010c02090f920fa09c412b9246920b014c03680692222428c4828f9483b73d7c89b82eb21ae076c021845f010a014c03680692222428c7ca81f70406022c83e913f205e1764318830b0c5e0dec2ff840b0d85076e7af81db201e43e401a848923ee021a3d5c7850f5602928fbd137088e118c888913f00ca1ad431a41db9ebe44dc8fb834321f24c342238463224e076c89f530d9ebe47dc0435247891212645bb51f785d6435c0fa822b0462089483e913f2146171c2f892fb23b2219c8f9d1270d6a1864227911085d744dc9868463224e0bac7af9321045e47cc83e8271201e095c90e8a1f2222010c22490f8a3e704441758f5f261a0d1c117822920fa09c4851834104ae0c3c50d42eba26e4c34231803d243a403c17590f9262e4c6a175d30d007a4c84117907d0076174489b8463248e428c8f991f725de1f748ec921f25ee06c41288fcf05aa0baa8f9d30d1d4e3a9410581ff20fa47cc8515321a26e0c24986531b827a3f3a986d13f261a449a98cd229233e1862986d1370e6a453496990f9043247dc35a8455239a219488892df260f266c85152df88aa1ad42ca8f5f007a4734432922300da4b7c22051f7a3ee44fc980c5ef222147de2f4913708c647dc0fa820b0c5e176483e51f7a3ee4c0485151f7a26e118c2f483471d4e3a940369359045247cc87c91f7258241f47e78305229a0b5c9bb53018bfa444297dc03304ae487a97bc03905ae06c2978c4e108894bbe031830f03b14bb689b85c50b8643e4969914ca5bf01847ca8f7700fe088483e52bb80da4dba927c2c707de0cfa903c3c9230d47ce117804100da411a8f1c5d9039147768ec88670c31472e03385fd0f6541e64cd87d2a0e71ad4838ca7f0c3141be020901a84cb09940e250538bfe493a825c0410101412635a9126a08f180c2ec933903de072c8b881c8a08b17940e55041854e28ea81fc5e5039140f699884289efb010403f4f7980d24e7a7bbc03b0b8e186443391ab23b248a490f848104a24b0a7b8c5f12095127e2f8820903ad126624c851f093d3dbe2fe80670502055a7a0c6670d813cee2f7844f08822094911880510ca40fa795c29710bb181c8e447b5852e41322cad1e30f21037e26786d501e1032630491f28147037c06480a3000a1ed47bb844708c6117c7bc85951ee11ed606f80c9045208947bc8f6f1efa12a231fc37f05151656036935f1e56076e24487911036201435a84bc81bf032406f822900da4d7c30181ef04f2028c2308463088e00140ed806120823cfc0458489006a1ed20edc0c901be028c230903d045201b49af8f3b000a122422384a9209e3e0482940df819201b4051844701be01842ca8225271a4d7c0ed90791e8217e40458441104a4aec065827910ba12a20edc00501be018405184470bde110441288050b2a032431f86b503b518fe03084470bde110441292bb00da08949af8f3f0116415c065906f04f22172131c2630c7e0242815c4810cd53d9e1f3840c90f300d424486348d0315ec3f8884e8c6b12f4418882f2356488c0e945958c6a00140518447019201b406f845f0b2a4c3483d459580c217bc22088252446201443c88650d6a165481584bc8b2b473430c8f67208a1654340502b83ea08649af91dc9ecf473430c902b0b861ccc8238f672091418e2ee9059892610ea82bc0611b5e0a149b5463581be028c31a80c8a0ab0b1c17f4f6d8c1207ba06fc0c900da028c223800523963db406f822526be3cec3c8848910362014903502d82c20c1206fc0a31eda472c2e280c9088e037c0024fdd849a16f27edcfdb088118d603080050342111c232903120d61ccc39a85ef0d6a41cc83890750882182442f8f65104a18d483788790d013dd62958535094d1a0614286809ee716ac33546838ae6060a06fc6b50c1a037c81687330e6a416482b905b0c121b3c7b287230d06415243bc6430123024412746838eae17ac142868310ee1862377c3c707861bba7b6cfdd20a109de3c8848925bd03260518447000a03247b68f730bfa3ddc231845f1ef23dc410180cd8d6a29fc8e640c98146111c00280c900c203348108463204617bc35a8441104a20140edc4c10aee1422066c0c900c2028c223881910564e742fe827f03b60c2c41292bb1eea033413b811720c60dec2058fe4a5af102c907c57703253dd67ba80cc8193032480e51af897a48343c8504f8b92022c01a825b014a46bc91440c9800a028c0648fdd88c6413a064c44720a203247ee92d723ae204c9074f7582da3dd40ed4f818bfe174c35c862a9eff174c3154f7d8e661cd47bf8f7d1eca3e02972c48724354b7e90684bca54b11d424a527d87e60eaa93cc577031d406e035807e9ef7)))) (q (q (ReplayFast.packedGroup 6 0x44fc2ec8f951f9e00ac93f829905d6403c32182e705ee0bc48a6903d039204e482f90f9082e49cc1d58181064e04ba09cc1db1e4217f402c902f04ca205c409922310fe110c18584e1264204e281ec1db1e4200ac027903d21f1190e7ed913f0bb2072c02780471ebe43e48179377224d0bae0ed8f211f2a0baa14cd27f03b63c847ca8fcf1fb644fc2ec8daf0bfe0994430819f1d4e3a9400681cb05ce0bdc17892ed0046006c07686d90b7a190c1d582990302037293fc1db1e423e549e08fcea48f05e409c505f89aa49fa7cacfdb227e36bc43082650f6a428c025939f1f2a03942fe81db1e420164817826502f2417c8e2915189c20c2c96a4fdb83b63c847ed90d702823f3c980873522993f6e6d782650f6a428c2fe81db1e4201648178fdb248e403c8a8887f03ae0c2c13c8884a2a336bc13287b526ba428a430c1db1e4209940379111201e218489f84531f2a491c7edc37d081645427cacdaf04ca1ed4851900f205e49a486b486184ca01bc80780090bb2491c0e547b580e21ed2132c1db1e42099485188611f2a07ec9d2804b20f93e569d381db1e423e5402a92df21f200bc03c87a1244609947ed90a2a74f4b7c87c81db274e3c8296fc86104ca428c0ed8f211f2a015402693a5226e4c5c89f93a920fa00b496f53a984ca428c430804d274a3e542f284392222111c13e53a590c2099485181db1e4207ec102820920fa435c9cf913ea713453417e9341839a10ec059810890c3076c7908fcf27823f3c430913f04ca428c0ed8f21041200ac7ca805525bf475c3f092c5276a01e2430c1db1e4200ac13290a31f2a0154430907d03f644442fe84e30fc24b148f980789fb720648884861845a17646d785ff03b63c84015826521463e5402a8201222217f4430862f0fc2111c9dd426583b63c847ed913f25be435c200900f05d63f6c89f92df21ae076c790901f20fa0834132501f80964e7a132cfdb227e4b7c86b8227274a09940ed8f211f2a015480f87d7258a01e42238630a03f36bc1328fdb227e4b7c86b93a9229a173c9d292fb03623d7c16a901ea5bf076c79093c503b63c8410b92df20fa00b47ed913f1f2a01549c487a323b2050489b8fcf262e43e498785d125f63d7a96fc1db1e423f6c89f8ea71d4a088c9e892df00964d029e8c1db278a3c829d4c5d5044e31029b9c07306524ce2980c04b0bc60bf40e54fdb9fb64442824c04908693f6e0ed8f2104363e5498090f920923f6a980c5ef03b63c84229821b275109960ed8f211f2a0154350826503ea4dcc98091111fb7076c7908055279a41f42f78453110e12047ed9126a79f178421d53cb8b8e4bea980c1f50d42076c79090f908b200bc03c92c510d64c048e65373a6e636ba132cf951b5e09949b9d13f0d7a4542132cdaf0c0e09949b9869303dd4dce0ed8f2100e64f12132c1db1e42086c3508daf0c0e01547538ea521ae4dcc0f69339052a0a3c888801500124f3483e826507560b9c16985a503954dce86b81db1e42086c3508daf0d264f2a132c1db1e4201549e6907d04ca4dcc7af53cd8bde114c9e653cb86420c946d7860703b63c8402a81ef0026002488884530bde4f2c83e93cd805a171c43653cb9d4e3a949e593731ebe09949d553738bde076c790845326e54f2e0e281c905e2168c9e4c24f07554f1e321824ea78b04fc80753c38b8e17ac35591dd25f54f060a090d6a76f039417a810aa697016c8885149a05e01e26d7c1db1e424edc9a58f5f229236bc89f85eb205e4dcc88853bf8bca013c21c53bd90d64eee962807890db21b403c53b980f21e8c8ec92faa76f36bc89f81db276a3c829a5cdaf227e076c790934b276b116c89353b3890248a29d8d02f03b601e4790532183b63c8409d9320a6974d2c88853ab84be0eaa9c3c2f502094d2e0ed8f2100b645246d7913f0bd640bc9a5804921f217149c38daf227e1aac8a4534b8952023c0ed8f2100b645246d7913f0bd64eac0158fcf2696120489386a91fb54eae0ed8f21229236bc89f85eb208f40bc9374fdf8bd63f7a6d7c1db1e4244448f99149222240bc6d78f6f214536be9d590f9229244442fa81db1e4236bc8178ea71d4a01c4823907d275f00b49375047809e411a9d6c04d25a14eae8a491110bea076c790902f275300bc93750478446411a3d9c5f70f654e2e0b092a69b5f45247ca8daf2716435c9d281db1e42015481787a123ee01e29d3c457224d47de8fb9110a74b076c7908027005a00ac83e8fcf273f08b42ec939b85ea072a9c5c1db1e424e2c017802b21f23f3c98b9136a717076c790914900aa40bc9c487a11b5f488c88891f71b5d4df616c937ca713076c7908079028244dc7e793172222113487c53858ba248a29bec5cf03614de622684409e6b174479a53778912126450453758bea4dce014926ea6d70f9c0c6536588ee19129b1c2c7067d40f62e684d520794d664cd87a0a68305047e7532182f2403a98dc27901b94c360249172a46301e492f81d6a05f40bc918913f03b63c841008217041a428c86b907d0802012c175900ea60f20a422052ed8276403a96fc073208d491e0ed8f21027e04ec86b82f51f9d48c60ed821b1e4140be0ed8f21205e083483e51f783b63c848f9c451224d40be0ed8f2123e6435c8178201214547ce0ed82171e4140be0fa81db1e42) (q (ReplayFast.packedGroup 6 0x478c684529782a2054c12d895528b2122c8f08ddb03ee00120d7c15102a6518412d895528b2122c20b91e11bb638fc01280050bfa019c2d481af086e1f4c2239296a8c305440a9814f1a021acca318ced04b22554a2c8417004a51844af546382a2054c0a7819f23c20094a2c89a728c31a4c06e545fa4be01e2a2ec1c9033e169c012545b87ae0ff24aac15102a625544ab8024a8b35164245848719f15166680848d1c3d515ea2b81f7041a32caa2bcd9f040232baa2ad455041e080c6cf54559b6e07dc6f1530787260e94139815102a64c1c0128d0d033e36f4a28c257117d4c1e1c983a504e6513468685350a46105c24e8e2b260e36f412b89570912399a983cde71c9617f420b8e2b006a169c0e481f5260e3a2c1178ccf26371134937530783ea379c72580670bfa105c715844b260e019c2fe8153029e1f848eb81d7263634eaa26c15102a6068401284170b4e51346868e2b1c9600d4a288dbd039207d41108223199e3a2c22c94538bde49baa28c25711815136a26944aa89f083c8ee8848a89b148c29a8417093a09644ab944d19f2121c680544d882e12342458e1ea897169ca25825b1181512e0a8814d19da072410f822119ea32840a0810719cd51266888d0d0b820e4c1d2827302a20e6c0a98cf1053a0a044a4825919da478467c8cfd00ce112c146494982a2054c4a489470049511e12c8ceca88b04640b841c785ee071aa21c09f02b9510632e86630b7950fe06d90428c831d2c3208536a87b150496d543b824604a401254398a1e13f2a0cc2fd283150de12582a0a86b105c20c8494a867156c87c9431a3fe15ea640c5590ab63202a17c1dd254208ec1cf86bd053943e61ef90f8a85b11d424a942b8bc24eb421c9429815e05aaa13c175284b1f2c2bd54239142456c1f293ff02ea19dc06084aea20315ac9c084ae96a3156c2ae8b50a1d343a4788844d2201508622b84551e3d507e8768f0508b643daa0ec1dd053d1d562a286e90eaa48dc8bb53fd86d64ff2a0dd2bf05fd50662f181cc854715ac257429f85460e6414f48478a7a46d4423541783ba0d02a0ac773281b1a44a06541383ba504608f829ca7131d7c45383612711503e3809174a81b0fdc3b74c8b8dca1b9c645540b8c1207b2a04c53f1029501e26680f0a80b01c40f55403a7d2226aa00c67927ff0f942b18760a7fb185439f53fb88fa02629bbc5df0391435e079937687130ef486b86e90f92227c1c452e98b5a4ba29fcc5490ea54fde0ef81e706f1039e36a80e6a7eb03f47e953f39116192a0bbc76322b205da8e7c0c1239d4fc61c4918f02bd1d7633c875ca7df181434f53ed8a7615e287cc55b21f10e2632c85490ea90b862a4884684a70e2412982e0a7d71b8c39c53e99076136a9f3c6650cbe16f29d4c55f27514f961ec875ea7c7227c8a653e187761ba43a853dfa07a139a9eec82d111d428e2b083e50e02428c8a653db836a0bfa9ecc6790ec14f5e1638302a7ab177421c53d383c60cea9e8c563222141f62a2873920fa1d428cbc3bb232e1d429e2c7fd0f9d4f060f6869909514eee30381eca76b22843b053b18f9220fa9d4c7010ebd4e9e13693a58bbe072a9cfc1b506014e263738738a6ef1b6c181535d80e200929a5c6510e994d064168578a643444437188a522be48aa8a4c70322221b8c8a44b2987c60f9459452fb87ca1d7c97bd15902e94bb63028722a5bf026c3238272a5b703e40ad5197a32e0b8a96ac8a524ff457c40a5249860e47de1cf826ea3e70e6413751618a8a1b8c3a8514d8dc6192a8a4c739114f1e5c45351378e221d7a893c11b063544461ef90f98e061d7a86bc3b70a86027c07f815ea147462c3af507d8f2e226a81ec845115140be44d87970e7d403e3e187bc9fcf09b47e7c2490cd53d7e02581c49e43044437b833e9d93077414d4ec58bb2071a753cea71d92019c0328ec49d933a9c77280631d913a9e02b805900b63f9a752c5d125f536be2ec80410391218610592fa84cb17540c04169808a04340a681690a6d076e0379160827340f443081db1e4204e4013802d005e41f487c85d9087104e609c911103b63c848938451201e452209ccdaf04ca40f488881db1e42449c22884a10946403c4308139205e3a9c75287a30f4246ac8ec9223103211048518593034201c4111822720fa435c97d802d26fa487c0d88f5f229a094416b808f1f9e011496890f92452120405e816922f214dc0748024a07b218481e845d226d44fe03780e523c1411e2fe81d6a07b076c79090f9005e218409c8625088e403c81782651b5e3a9425184a1224e444403c926f0f46164c2fe91ab23b248a485184810912088c1138f5f20fa435c047921f03624df497b825105aa45347e786f1008a48640b480bca01f076c9a58f2090c3076c790934b10c24442073c0e705a521860ed8f21201e009c01790f900563f3c0148f5f10c241f42f2903d05ea4d0281ec86120fa179489f90d70e6a4e22807c1db1e4244fc22985ef25b64ec27edd3c707553e560388f2a90c3076c790913f2222114c2f7802d208d190e01687d527950bae2f885c705331ad430c4139a22204e483e8daf04ca1ed485185fd23ee076c790802d00b240bc92441818bfe1af4315413983b63c8409c91f3222104e688888611b5e09943da90a303b63c847538ea51fb6) (ReplayFast.packedGroup 6 0x16cc339546f82a2054c67e946f0bde016c8f08cf9005e51c69de91cc8b9f00a42e7546f99da33f49e6c05b279909dea388cd30d5651bc65d8ca104ee330a146c0670519415e0459056a8e3060466f86bb28de32ec65085350a46330c24b86b509122a3a9b6c06126d94f2e10793caa8df32840c083a502a20e4c0a991e104da32bc12b820f2786334c31d946f0d76337aa37c5dd082e05440a9866f19861ad45f4895f28db10bc012546b80b6110aa33c151029a012c08353618c7649829a1ce572596394a94bc151029a041a92ac58f08160642834c15102a64d0a750c5ab0ce5071e3c9859e835f1f844148444835711743174181835e0e4c1d282730a6a148c0c08d0d0356127471581c7199e01048348e6709122882705c0c11ee9173e10d9452838f06041c983a504e606bc0d58e2b0022003c0138d0d0b9e36f402581c71d16116410d8e0b24de392a705c5ef1c95071e71585cf1b7a382c0e3844d1c95382e2ec8535074a0e6c0fa8201042e379c705860303de51b42de86450f6a4d820e3ce2b0b9e36f42ec8d6724aa1e8c3d091ab2446417c7508e4b1032379c11181c70282382a2e7c20d1d4a1f5c9628e4b00b6113403c41ab804e013c02190691b7a333c10681ab004e392c02d807908a2399a0d5c20d0f46476490f81ab0b9e0b5433a8ea0a4ab01e402d8e4a9d3b022c052418187260e9413981af2892060492a825b0a6a148c94b849b1d3a330aa26c6bd19bd4a5e92a85350a46010c24e804304b65164510497184b625c25f7c14d15aa03ec5f75255804e14d41c98523074232840218041007e127467c906919da495468485ff252e51646828463258208c467a82ff06ca2f2294bcce719da33e41c983a128d549562e486b1041e21248ec886719fa112c2f786188303060467e8181289206bc01392971b9634242ff944d24aa11446805255804e016c03c87a323564764a338ced0b964952a33c02702a2054c8f09466a89b34240d7800f00220e4c1d28273073607d4100820d042e33c4676946f03de1764a3a5297804e372c6848d0108a24a5c0fa82010f6a33c294bc05b00f249bc3d185930bfa476467887b504464956834921f19d9372e02d86b10b82086c22985ef10d906060c092551b95352607d8d58830314d4291849b0302096c0d78393074a09cc510805b09165164731804f0d62086c9e68004830306bc6a48180a4ab122c71f4d499a92372e12d8393074a09cc29a8523093628826a4c20d0b96009c24594591a92111c9dc805b1c7d352624087b88303512412d81af07260e94139853502a2148c0a981811a92478402581bb045a12746e5848d1bf205046aa4dcb9792372c1b28d509b97053407c8ad49a93096c1c983a504e6352429a8523093600143598bf30d7a372a6f7d25500f1352624580048303352412d807507260e94139818128ae27f20c0c25b289206bc1c983a504e614d40a8852302a6478402585d9093a060494b81c7289a08046e98d4d1bde123426a8beea89b51645bb529784b6373c6fc8201252d060612d82170301352612d9449035e0e4c1d282730a6a0544291815328e2085ca268d4923c2176424e818196ee06042468e3a9a931ed46a4544da8e206bc1118217289a1e9440280051b561acc245845109793526691808b042e096c013944d0f461eb4052848d1a9151c6a388223044e368aa38d4490bfe096c0d7800f00220e4c1d2827307361ed40f794730bb251c4a3ac5b326c1413e246904ea8e70e4c1d282730a6a148c24d8e9d000951c63da85ff002205440a991e10bb24984a368d291bf2123482784470c5d51b61d0853102f651b2a37c3a10a6233b46848cf50bb2180c0bd946e90eb21d440e9228a8df16f4a36c1c70db151ae68a830709aa0b745e5487d905221f2a34c3292571519e67c85c928b248a2a32cd59028237f26a4cda7009a3524a31c151029e050409d8da31aee0ca409754618aba509aa26c0270a6a14ac2918531289a01e402d91e4a89b05046a4804d1b4e11346d5544b809a3522a24c5350a561292a23cce7027633aa983c28505754a5e2468b769d3b122c51049738c0607ba4b8c48d144106be1c983a504e605441cd8153035e4a5c0cf81a723c25174012930712e2096ca258d1119f233f46789449053a1a9c1408d0912e608bc3138ca1089a25ba4b8c5230a6a12741d2814d0736343474e8e2b1c96511c14e8de7050225c404f8902a88f17d401a81f50442088c6678e8b089a016c03c86ab26564732983c393074a09cc94b815302a2067c4608024a52f06bc1c983a504e605441cd8153252e0a740d0802520d2230294bc9490a6a14ac2575069a0d2511c686506984ae096c6de4ce399c60a1413f8dea99c714d429585230a6234941408d3c9293054c0a780dc835f0e4c1d282730a6a05441cd852302a6513498381af05364a5ca3091e128ba12744a48cf119c633e467e805f20d2112c2268d09045e32824a4c25b28ca2522a30c39b07260e94139944d035e0a6c983853502a2148c0a9946304b651844a48025082e1274a32c955091a374c13f8d2ca8c733c46718ced04fe09644a4546187260e94139930704b622fa94bd44d0a6a148ca30849b252d51760a8815328b951860fa9460835f4c1c1c983a504e6513429a8523093606bc0fa929728c333c40fb820319da))) (q (ReplayFast.packedGroup 6 0x3de0c08277132e174c29a81510a46054c07b8951195e478424b944915a718ec4adc6b90cd5255611187b492a303dc29a852b094a0e4c1d281a704da060413b89970ba61ae42ff937b244218a422e8cc683a7174c4a840f7830209dc4cb85d301ee111c22881d31c9e254635c932683a714d42958677094903de0c08277132e174c0a8815301ee33f402d81d303ea08041068cf119da4784617949119f21a8431a41d380b605440a981d319da4784a488cf90f0b01e43d191ab264648a20e9c05b0302174c1d28393034e00b413680790f461e843d291ab244620149c28cf91b46344435c937b1ca6206467840f784ee265c0c08535074a0e4c291802903a6069c1068f3504da03dc24b8e1b26f64dd471740f781ee074c1068393074a069c136878512a225540268bef12b635624a8c41707260e940d3826d030209dc4cb85d302a2054c56980250b6e2544313866c95a70e4c1d281a704da0534026842f15a62f9c6a4895b841a00a402d947e8f0b05440a9892d16ee24bc5ba946d2441074e07b8277132e060429a83a502a20e4c29585230a62054c0e9826d23ca1e140fa9457290e0684200817b1aee14046e384e512b62fc4a318025289648823c2c05b0052174c9ba80791b821e8435c937b244651920e9c0f70052060413b89970a6a0544291815323c2125c0e98e1b0f0a07d4111822d1bae37f402c8aff80f21e8c3d091ab102648a493685cd26851e160a98151033e05343c28b77159224f4012804b037e356407c8b868f0b080410b8aff1bad074e0148277132e060402d81d310561ea403c842583ea14d42958f810949074e02d85350a46054c0a891e1092e03dc0148277132e06040e9821700f21e8c8d5842504463542212c5350a46125c50441d380b6054c0a891e100521e140e984251a52354640c84412426374a694d01f00b6054c0a891e10ba6100461786a110f251d46aa4425a03e1e1402d815302a2478440f87a900f20804694840102f610946c088551c6d34a60a8814f1a9a04ec6bc8ddf26aa04c46f984e10bf251aa212c05b0f0a174c3018424985f180c31544258c6a1a8431541d380b6054c0a891e1005237e421282011b9e074c4188c2f10361ebc74e8d290f6a368c7074c2f82a605448f08df9029e48a42c9946b28ce13846a88131027635f20e9d1ab03a510960a9815123c237e40cf814d00f22ddc564893d0f4600948d5804b037e10946a880ff170d1e16111822d1032373a07bc18104ee265c12b87850f42488c07b8d6b185d368e35684bc985f14d429585230a6247946d1805b28ba089c200817b1aee21546e340f78f0a1e8491188130f46095c1288029030209dc4cb85d3042e30bc07b93751ad6370435c937b28cb4884729945d9032367a729c4170bfe05440a981a1004a10bc3144d6b84a214d40a8852b0a46054c8f084970b2f4dec25240f7a356095c128853502a2053429181531b56478424b8e1b26f6103c9148e4f0b2e17343d98e531bae51c41118d591592027407b4c2f84ee265c02d80591bae36ac111945d009630ba3c2c25704a209dc4cb878500b6016402b8dd71b563614111945d0802012ca324c2f828235623c2c257005209dc4cb80790402085c3c28dd71b562bfe6fe8401203e361409d8d588f0b0acc15882a5042e080412b8277132e06040a88153082212f44179223088217d43c291e11b3e3704a4d8da28f0b095c1288277132e060429a8523092e4dec7178785134b3704707901f1ad51e1601483a5072605341cd813b0f0a2b8c57a8b090d7e1ae4206829d080236423c2c09d01f603d42128817134a1e124cbc53502a205342918153029e34246658e631c8e00a4228841100b6527c61782571b6e067c8f0849708d2389c57f8995132e0274012804b1ac603dc3d180790402085c09d8de320ae381a07bd1ab0f1203dc2124c2f9a12332c7318e47293e114429a8151029a148c0a9949d1b6e067c8f0849708d22bfc5f28997004a012c0df8d6301f230baa4ec05b08a200a4a4e549f80b61144014815102a6122471391e11b6e5276106947fa6464ee279ac4571e6a51faa4dc2271f0152661368670a5f7158c97d54978d7e337a92fc07924be1eca79ad1a51e69525612b8a16a92705440a6804b270d51a610b8e06a0af51a46c54d2599e237ac6eb90571a495246014802f19f1522ea45948d291f28741548a74a91b0a9c1578a28a917285ca458a3ea37b46f4336548b856a28caa44c5f524dd521e10682171b455216113862aa90723140125481805a00a4676547f841a3a92a3ec44d1c8d51c60259418a8df111ca37844d264e391aa37c4471c4e4c9e2ff862884ef09dc9938cc3089e32fa993c27708b6114c71f4f2b9976112c65f4e75813e285a2e7c45908a6386a286c481264d09de13b821b0a1a340435a946e8a1b09dc10d860d02a2054c01485cf23c251c423486b51cbe38fc73a85ef00b6163c03c87a1244651ac270850c8b9f09dc2e7821b0c1a14d429585230a62479432193c300b2015402b8e4f1bae34c46c287b51e560ca411e547b9c364f346d354718052086c306853502a2148c0a991e1092e11a4a389479a8a6386aa38c02928f238fc2f7805b28e151e60cf8151029a054c2448595132e2e5c57f85ef004a06ec0258c2f01f23562a3bc09d0f0951d609d8d80a8e7) (q (ReplayFast.packedGroup 6 0x7ec6554d238a6a148c04d849b088e1ee2655cced199e01640148cab00f133e66768ccf00523cd2676ce0b1a76026c034818099571e8491188191c9532962288e4a9943158c0ba4c31a41a48a25f9c5c1041218625bbc54d07821d4a5b7c11d0e22365a53fd15d07f9265e227906092a30534497c14f031923f6100821b1bc5217e2b193d122b24842337c45126e9165e01b80091c163294038885f07260e942cb827300a6333c650825b0cde51346508ccf04b614d42918cc309361acc2458bf28cdf32cc1d2839b19a60a7414086a7125e07d43ed45978cde165c66986ad1985165e42f859703ea3e022cbc63b10be19bc35085d3006e382c65283a50726165c7c0822d04da19b22cbc06f195601c46598cbf196e0c3c2cb8db88cdf217c01b8e0b194a01c4659806f19563284004839b074210944a882570cde32bc1168cb706760c3c47e8cb3074a0e6c669829d0502525c6054951806e382c65280711966014c3ed8cd311fb331c42f81d3088e23f23edc2810fb61eca47eccc310be00dc7058ca500de32ac0388cb3197e328402988571ede336c66986010d7220d443c8cba90bf00dc7058ca5197e01c465985fd00de32ac65080171996080c47e828119a6330c35a844f10ae165466d8cbb0c0a254431d885f19ae170c8394951806e382c6528cbf1996330c22786b500e232cc1018ca10a6a0e941c9814d0a46053c1398ccf0936096c2458b7717ca2fcc11d846d24aa1b1a47ecca500e2332c4cb823b194a265c0388cb30406014c65f85fd03ae1f7c3f688fd199e1f748ec93cb195e177c004814d029e254412893570399254665280711966080c0298cbf0bfa075c3ef87ed12a1265e0388cb30406014c65f85fd03ae1f7c3f688fd199e0024337895185761ad4661492fa3c6515c5b748fd84b61ac415d4485890a1462337c2510cdd1d560a6814f031d19be12b9377195d10de0a8814d005652049c38ce6821b17f422240f7807617444cb8ea4819b388c73c844b1c8500de07b8181019a512401b810d1cc608a47c0410d81ee03340d0803702a2054c08684370082009433782191c0205ec0448e710e5e39b2337c14d11fa24fc07d94671ab910de01b8d01019a043407b81a1086e387c29a8523092e0e941c9814d04da1d54002820f125e2ddc6948b75083e2de2086c0f7019a068421b80371c3e17146808181289218ec29a8523092e0e940a8839302a607d411282211c0209b43aa800510c24764433810d004a169c71f866f089617bc35091cc821b00147008393074200fc6ae82ff05ae286201bc0f7019a068421b8037021a07d4114822112a2389c6db8e47091200d412b85d1243e11244cbd1a52451254629a852b0a4614c435a8951132e1e442ca881f0bde1e4c9e591e4932f386c6d385ef2796171c8ee4951889e115470d410d819a0434a244037819a512401b810d8f6a3dd201bc0f7019a068421b8cf9289206041c9814d07360e840a781f5045208941108d0919ea33b435a8455006e00fc03e8ce705fe0b5c618818d0d76103201bc03b0b8a05440a68cfd0bde241443391d9036200dc16a810d19cd1d56680825700090bae07e8754819b0e941cd8153029e3dd4066829d01b903367ba80cd07260e944cb826d12a2054c0a780dd14fe1a4c51482eb0d6a391a53fc5350a56148c2988cfd04ae47924a4cd9f04fe348a21bc15102a6105c0218024819b14d429584a712920e4c1d2899704da254407b81810a6a148c066944905d629fc24b8437089e11247134437a8aa053421b8d2914f6274404f8a1e9a5301f468ec9c51412027c4fe443782a2054c21b4a7f82a2054c0218437804a51440a9814f1b6e1ad406e869311d10bae0c08393074a265c13680f726f64884021846127a9033629a852b19e233b40fb80cd24420bac684846103a61292175c1f7089e29fc17540cd82a2054c0668cf90bba010c21b8025088e16dc7b7866f1a221aec68e40cd8bfa11247b78d1126f6033468449499eea16d41c983a5132e09b40c085a70a6a148c20b84970cde0e6c4a48be78d260a724cbc5350a56129c4a8815302a2478429a8523092e067c07b8041004a2f9c0c0899719f233c422485fd00ce054c020814f01ba09e4220882b273a4e840eb499782a605440cf8041004a478429a852b029e265c06e84a50d2623ac35a8e27045e3e025f3ccfd1c36265e24488d492a3254471f495580864f52497c15102a624b4497802492a3376c07b815102a6053c4a880dd04f225540cf91e10082387c01293a10bfa019c0eb88bd0fc208bc4148e63089620624aac5fd00ce340407b83a502a20e4c0a9826d000a095c0fb88bf1182075c01287dd008647647528e1e92a3376c68080f7074a05441c9839b02a60a6c69a827f118a230c012804104da5254002427785b22dc207bc0f7198638fc02d8be71a0209dc4cb85350a561294253895117de376c3da895503ea51fc002495184ee265c0c08597888e074a07bc18104ee265c2e98535074a05441c9852b02a603dc240859717ce129425386b926f609b48f0946f12aa25442448e1b17e3374c5f7c2012659254667e8cf10bfa25425f3c15102a652048f0949092a349bc100820d042e33c46768cf5203e1004a23459781ee120413b8997030214d41d28151072614ac0a98ca1091232ec8f0826d0b2d) (ReplayFast.packedGroup 6 0x14c2ce80c7084a060467e802900f21e843d28813100a338c2ff8f7500e201bc6eb8d851cb633d498e8e5699c7368c727459d818e1674014802b19c6524467393171a09338e0c085cf0b3a00b40178ce319da369a671c1810b9e2fc60a68153134b09a405a459d8b3a51223c2c2230f5916762ce8181018e174c212852b0c761ae4335866d0902124c12882690f0a1bd43c4805b194a2fc23c4c153029e0a5c03880dc8f0b016c3c28da68de30064935459d806e06040638d190b3a3dd403885d30c761ae43358bef244211746ef459d80b6109403c87a110261e8c01b8411018e14d429585230a621bc4671807324de164c2ce85f51a2234f46c893b901161e24070813f134934660638d158302074e0e9944899c7349467190468de300dc0388bef0de1342691491a5243d33d629a852b1aee03642534ced892649d2473c48111cd33ae13c81568b9f51240c085cf018d1bc6a448dea82af17f40ab45cf8d72174c31d8009006e19ac058866c857b1afc6d841f381fa03ec4e540c7830207cc0638447266a173c06381f30302111c99a947d1c4d031e21280c70de2378c7238ceb0bfa0af2675c0c70de2378c02c81f319d6389c0178075084a060467680791b6e1e8c2ef87ad04d207348d5823b05ea0bdc6b1905f1d2533c60cf804700491bc606381f319d6389c0178425030205340a98e4700b61bc46db8269008e02f424087848de3016c6758e2719da01146b185d100b600bc2128181029e01e40a087a30f42381c8d591d92446417c0d88e9305aa176c37886cf1d2e215482b4ced99d6389c2e8802f084a05340a98079194a1e8c12891ab276602f2675c1810c8717740249058818f07cc21281812892031c013802f005a00ac32186b519d6124ca3d8d550bbe09a40e6941905ea38cc39a8df899d705340a98cea8c8706040a681530c8633ae05e82690506369a063c075084a06040a6815319e233ac05b80b519ea0944134881f19da031a67ac4811afa190a675ccf1084a33ac3d1807900ab014c02a4ceb884a060429a814d0a56148c2988153235647646848cf52436120405e825104d233aa684d063030133d6212947899e3060421280090092011c6848cf1090233d48d58d7d1c36190c6d386b5279934260238009084a14d429585230a62094467a91d919d7212467591e499eb01543d1807880ab054c0a7805b00b201546eb8d31052e0372678c14d017533b63c9884899d71094a2948e784a202f2321c4931c3d10de29a814d0a56148c298815323ca386c249826901790af6013926e83e7109401b8f7500e20af46b381f319e2375c9ba8dea83e7109401b8f7500e20af46b3843700de190ca488029005633f46758d191a22339c146813f0b8633d40f98d148c8700dc029842500f21e84409849f050200dc02984250be201e43d0881303b20c2c911839b00de14ac7278d911d02215c221813f1d5a1384707872719da1dba21bc03700a634246f18e8f0052497a15ec0371eea01c46b382bd1c8e34246f1802917dd0af66b3803700a6002421282bd0fc24b1403c802900564a5c67342bd884a10dc6b381810c7600dc02982bd0bde49bc2209491005220942ee8d01100a1ad481584bc857b10947ba84371ace0af40c0803700de01c46eb8d85259a395c3028d771cb50af601b806f00e2014c13c86431c8e375c71f82bd093d190e01b80530822190c6848de3005217f49184643806e014c03a814d1ad60af424f8cf11af2190c35a80291b3e284447389db00f208ec3d087a529261fb46a682bb01c251da15ec14d029e1f7c3f6818d0d6a0fec15e4d6b9a02376c014945f093d34666848ceb19e234642298856886f00dc7ba806f001235ac0148ceb027e10dc67a4d6b806e3dd403881810d76396c6c08d6b17de378a6c0c5ef08a610949374d7d8b8a48a26bbc63b0eca1aec34f4d679ace114c6b5c4511cc5359e723845b1c7d35268da875291fb469c3a94425830207d42128d491ad61eb401b88fd00e2359a6b5c21b041a36da6b3cd490a6a14ac6b384ae9a9310946a481f50b2e332c3d6820f195d359e21281f511fa181c6ae9373043608346c58db70bbe1eb401b800903960bd409d8d629abb086ca344d5988161df23d6c0471ab102863d680a09ab3177c13481c89a9335246a8c03d001200da6a4d3a10a6a14ac69a4d3b8a6a14ac01b8d3580d2129a694c03f020d06060c08e669a47216c90f4d0d874a0e4c0a68153016e02ec023826e99db05340a79254994b174401d87d58faa487a0c0cca5030234341d28393199f09bc655c535029a148c0a980bb016a012424a4ca58302343429a81510a46054c0238cab0a6a14ac2538069199e33b46f38e4b194a0604686820126b2014c03c802b25ea359a67cc0c1094d329667c8ca5199d33e667c84470302343402383930742392c22784491d1638ac73e822f0bb24c5c8b281cb25660c0a67cc15102a6478471584491c9533b629a852b19da01c42534ced830234340a980470a4614d40a88caba3c2125493a41818136382c69d81811956348a0c0c18119da333c29a85230136126c223845705d238aa655cced199e0804655418199da333c6de8cf91d16116c10a81811bce016432141819c1634ec04d8071030133e67058d3b013633e4691cde700e200da67ccdbd19f238ac6918ced199e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3c150447788ee11e412745238a4614d4655849a9d9346247ee83aa9d5b011c8f14e93808e4a9a747c07126713a2e0da82369d03485c946917c9cfb0b2408092cb060d39e61fb91b89ce30b2c1d54e6d8b4a16843944df39be60c1a733c3ab231209242de4e638832129271bc3c91c6d394e039886e9c9f07041384e4ba2f249ca723c6d30b79390e2b887689c7f02541274e3784de38ce17383aa9c5f15d41fc87709c571c5c2de4e279822064a711c24926c9387e3ce83fc9c370f3405982729c1f0fc41d54e0b836a2bfc17f4e07823a15840b94e018ca24fe26fec1bd047937e61258c1a9be70e7c13a4deb8d0e1a2c2de4de787920704346c24504dd1a26344868d0b79378e10693b890f3112443c4ddf8e86480265fc567197d0af622782bc97e717c45f94ddb8a76136a129c3b704a5375e2ad93209ba7113c7ef49058bde24122cac4550b29373e22a8f709a1317846844dc787c64f62678c47519e137062ac91749b7b016c9bc42eb87760baa6dbc561288906ae2eb81aa9b630ee496d4daf87924e7a6d5c20f27851d1610a93cc89c7017c27144c9882a132231cc7450c710b160ce82c48f1b06743c642438336090a239c41308e535361de8d4c9a4b158c6924d1187be34426d3c567269d367e2b38cc292930f044a44d918a9e4e4a6c2c03b270935de3028d769b03019c8234d798a8a4f826b5c03920bd032627980c89acf080c8eb485580ca215267ec57319f9165e2ef85968a1b17842864d63809e40fa6aac22f1b5d354623091669a9b152ca214d3b8a8234de1dc857b235250f2698c2e9266a09b2696c28527fd34961f2875e9a430f042a687c322be056c86b864a9a33151407d83c102b534560ee92a09a23157c89b4d098866154ca154d058ac6456c450817306261d7a67ec3f501b6060a67ac55b0af533c68fd849699db01a414f4ce799ce16f43a482cb22dd33ae1648ad299cf0784346919499c71e0c8d94cd78f0602fa669c5591131331e0958f389987153c2c84843908605ca65fc4ab0a3e164265dc561023205ca659c55d0e8615f4900884d0cee456c94280c102e932be2bd8ca7a3fe1d7a60dc3ef1d9130462ba83f90ed92fc634780be95ff0e7c1c781b504dd2b4e14e82a1011e4d724d2c3c923ee0c024b7c3b522c125262a6815c91cf05743e4889f0ea51e9603892888f3f01349ea47898f3e05d23c2c3f70d221daa364c1b50479173e2e78a6b055e2a0a2e7cc1b233a30422cec3f923e9165e023826903990c7e2ed9360863b0c7c1c3831c893f016424f450d809a10ea1d4c15102a633c21cdc5db26490af60338fde82d346ac6be40cd8d92075a063c96f0d3a268a02ac05502d2331c6a88425030205440a983a9006e49d424980cd034200940638229117903366a88153029a0ea401b80b504a2060493a849309022fc415e8447084a053c066928d04f214340e9859c819b0ea401b8d5103022fc40a983a502a20e6c14d80cd1292230ca4140cd857a111c0c08d51075200dc93a849301990ea615e8169084a14ac298806d00f601a403584f907360e9414d814f13fe278450681191af209fc69040cd82a6053405a825124ea120421281d30f09031e93a818102a6053405a825109022fc40638169084a03342e78db71c4e074e2e883a882d31e9402a81d302d206042cb93351e5632ec2e28cbf0bde109429a852b198624144329223094a129c40c8789196505a60b4805519961e960e982bd8a6a14ac69a935b006d074e0b484250a6a14ac22382bd03a6117c6a887a51c8e239c6f184a70a6a14ac3c484a491cf239c0a9814f00ce09f469b8ceb01b9239e03680691bc609f469b47a58f4a06040a68153134a34ea3d2cd3b088e109429a852b1a6a173a3c2ce1b1ba609f469645cf829a054c05b8481016a09440a885cf004a1e942e283a90f0a00123d2ce1f0f0b1ad447545cf829e06847ba928d04f214342e383a90b3b386c0ab8dd28a1b14d429585230a6247946cf815780ce055a1d4c03b1a110af602a82bd02d2165c0c084690092031a15ecd3b030200f406341d382d201542cb81810c8611a20b4c1810a6a14ac0b486b9094905a602a8d1508c6117465d8cbf088e06042e9842502d232cc0e9863b0bfe0af4315822d195e00ec4cd87d3102e10dc2869384857b17fc0c0863b00aa118c2cb85d30c5608cc134866c82d3015468a846308ba32ec2cb84470302174c21287850b3a0af49658cb7195e00ec1d4853502a20e4c29583a10a620c0466b937d0fae207482f8169194d0af60c085d3057a16763019484857b118c02a845d197606042cb8785195e111c2e984250b3a337c2e7881f0f2610dc12882bc8b9f00ec9c284812649167665b8cdb0e62335a21bc03b0ba2487a0e9ccbf1986334c65d8cb308923dba063c14d02a602d433380b680ab06040638055088e074a02ac5350a5612942ce8181018e1e9421b87851b56173c2e984250c761ae402a8e1b092619aa02ac05511cd10de2ce87a50b9e06040638425029a054c6eb805915a6069c3d68269086e08b405e802f1bfa120457f4ad38b3a375c02c87a50b9e06042128dab11ce33b470d48e7805a01e43d191ab029a054c65288e727091e96212859d006e38fc3d280530302031c2e98cfd005201e43d088131eea01c46eb87b315a6393a3d2c481006e) (q (ReplayFast.packedGroup 6 0x4feaaaac1dd0469554e0d181a1053950de3f79436aaa315b43b853c5a78a0c6297bd3ff07ca158c97b554f85fe54a40e4554d87960534738829d03c216f2a7ed4fd0ec1552e147833caa931a5c34d85bc8243049c0908024aa8f036c67e954300e60a6aa1bc29f286e079c012431587be158c692831502e539c63a48e70aa8b01140238304aa870a8414d860726714f1e04a93c6aa831b743c3525f8aa60f2c92f553f8aea4ca2a9ec6270d8954ee07894b0aa734dc49af816aaa6f1b3c31986eaa5430fe409592a0a24f1c1c8935535899a14da9c3c3cb02064e1aa5ad4b50f9d54ce37b8736aa630c0ca9492190dd554be3ba8192aa5b1b6c0799176aa57157c3888d11098e046c9ef4f218ac60f948ad88a11e4154a617f85e30605549e37b8500aa4b15cc25484a502fe4f22a91c47d095d548623d8672a7a70fc49e9551f858e383aa8ed15b1b6d546e18085df208d54661df9160aa2f08d411e806d239111de23b83aaaa2b03a408355138036041aa88d3a911521f4465d550f80de04baa86c06900fd542e02492a6aa13063c1f5840ca8af0b1ca2b5507890e3612a82c0fb2925540e2b9934eaa0315bc0958182a9ff182439254fd8b0222a2a7dc3ed0eea1032a7ac3ed29e94f26299809708f64f22a7ccee31da6084c77554f78bc21252a7ac775265953ce0888142a9e315d48bc54a58bfe52928bfd17f07f953be38394ed898e210e2b08842a01f403c0a354e58a8e5392a75d28d001249daa37d35f007a51baa74c4cd0a01539e2a383b329cb03ec0ad54e380d201b414d42ef873e0bbc13754e18e061ce2a6fc3c905fa5376134816aa3e747cc20654db8c0a14023aec3db0eb952ce1e482e72965536607d9176a9af044467e54d5879206fca2e54d3879206fca3d54d18022008c0835309a6e200fc98454cf8c0e1a7aa66c5710ede1db434a871ca997004c0f554c98ac60f94163833d29724de637b811126f1531e2a2874ca98b029c04c54c3842e086c1009084a98319dc9ff4e2b9c561f3a9bbc3c122d935769f3902b0b79332e1f2856326ee4ffa65bcd5d1996086465b54bf8d3a109c3048478a97b112c783515987ca4562a4fc069293d52ee77782031e3d52e6163833a9e570f0479548e78782153447354b78f8a52d63df8142a96709841d554b1a2ca1a0aa57c37f22c152b665c8219199913be28d84eea9571af4254549d87925272a54c06b025d529e30e85bca94b18043b854a3a42e4a3413954a18ad61292a4fc3c926e24d7c03f81bf05fe0e7c136542ba8563bba9d0c56b274152760e085d5060152162a68d1901f65212a4dc60900e207baa4bc069292201faa4ac6010e49524e1e0916d27c71f249f1549180160372a43c56107ca344408e9376a90b4ec48bb548387c64ea2176c2ed075552068b282c9075551fe1e481bf02060bfaa3ed0cf201604fc78e547b807a09b23b1c6f70ec551e63d383aaa8ef01bc90b5159848a0a6c8ca80c10cee456465049a5838226923b5d3bb28161daaa3ac06b00d2060aa38c06d267151be00980b6a8db01b4944485d80da2172a34c03f060945668ac93fea7a7049c9e95467a572406aa32c2452381518e1fa916e9bcf19946f351c187ea4702a2ec0ad04d9515e095833ea8ab045c18d54538ad60fcc38f93caa8874eeca2154518ac64842a26c54909161d4aa25c0732201512600481eaa88f02cc2a99392a88b166c27c5443a80a12a2a15cee103fa3c7aa14c3ef048a0f240da836f03ba09bc8ca86b9046950661e9835307f93cae8b6864b01e63caa9fcc11b0e220c729f0c57507f2435a9ecc39f060d4f461da8750a79b1c7c3b853cb8d1e1dc28e0c69323811d76381875ca7871bdc33b8762a78306d413853b98cce09c29d9c24d20554e8665584f8a73f109c23c860905394e1e0dd82fea26f1bdc21350d7a26e435c717532d8d1e4cb29c2c5710d1e12929bdce1f115533ae1cb839f19d54de66929377a2b205ca790cd251e4205ca9bac5730d26036c9a75365834a3f7a3c2c24507ee1a443c284790c124652682c3d91a09473e9ff91cf19414d7624690a8a07f1a7481f5359872e0bfa96fc39f25bd4d5e3a5824907554d5633b80c1268715ac9a74d05912a227c6828e1e9e6b02cc79a532d8ae21dba993c6db1b5d459606b9164a64b06d432386db13494c8e0da8234a64315343a9531d858210fa96dd15f0ea51fbe06c87eea59b0544164916ea44315341e0922102b5033e06a80cea5431c7c19f507d8dc641f2935c3cb0592040418180df0dd5497e0819428a4ab50149e05221a31e192a90dd28d00124a2a909d15509520344127520d8dd60c02900c3c90cca070413a51ff80e607ba8fdc6eb060547d60808103004947762a29176a3af0e7c14e4a7f87ae0da453f8cbaa36b13548ed51a58c7609ba8cec3c9073e0bb4136516789a214da8b2c0d1004944de943886f00e2167286bcf9510de01cc0c1507386060c04a3383aaa0c7046c0a1506187e6417e2b8876c9d930e7c1c883a51d9141661cf83910601033e067802498bf10642574b4198be04645a0505785961b62823c3010606012c0e4503f87ee46ea815c47b0c893f7e16480249fbb0f248b79189059616f2676c06d19d93dc68ad81749e6b154c0b54f2b8db60c1a715c7bf02891c7638e8e2a995714b42524479853a) (ReplayFast.packedGroup 6 0x1c5c1d5834b01b633f41258c5f065a4fcc090434b829a0f2c3a383f90f7a0b1c1d5868f1c5e1c5c8c487750ae2233c1a5834727e6548ca2ad4550b39548e0bc8e3f22ca168c93555018d1e54faa2ad52302414fce1e5810323f754a48fd434b8d1e38bc37b834aa78b0d6c52c532181b64a6e34784a88f7b1a3c71786f70eea29641ad834b8eea0d2a3a7c2a7055627f21c5c5b90b5e1ca21b1c2a514390d2e53b8a6f143a0efc83e428787c2052c14342df8e9e0b7c8d987bc86330f8465d42df94a22aac1b1874f07160b7c5078a6306960b0c94d83e9030a0c644fa81cf22b14a6e53182c3141e0d2c51e81d106330f7c0c2831913e90b7e3a78a0f144e06a41db8363030a27d41c58a6305861d3c507834b28a21f343fa82df01fa2a5a1c5c38b07ce0d8c1e3814d0e9e061420689f50f7a09148ac951106560ca41908a9f075615ac297850087172a9c3a7838a86c70d8c0c74319822e0c621c5ca0f0566289a1b1c74f141e29441b183eb13b21d3c5078aa714a22aacb1a87bd01b633f494d8a632a8e0f7c161823f048a0e2c0d48a26a5370faca808329153e0a7c30a855f0e0219dcb0c875a8f7b2a9c51e82ad141d1eee62085ff25350c6e0a187bb0f7a1fe43e1831b0702539228ac3c10f86457c4a49321013614523fdd4550586580c3fd516d823252d465d474fa2da15c43f186990d2a46cc51e93f313ea052c9e28a6307b6294416183ed0eda1bdc3a3818f029a0f1c554874107761b94a2a87fb22be580c3f2874f144e08fc32395d8a7e715c49e28a6314a20d340c28a5113b215c49e28a6305862a5c171c6e705c54f1652883ed0eda1bdc1b28b6713b22aa437293f2a2db58cc1b8916ca307371c8c58e00a2db2aac5288a6307be58144fa818513b203e455483b9230645b218cd3c528a10a1e8ad87f9087e05bc1438318ac6758cc5558a51154e298c1ef96352c0a27d2b1bcd79152d58d61f58185081a27641d683c501f22aa4513916d231e20cab19d5b5078e0f145288aa715522764513854d2b0a20caad9c3ab06420a6a5b3c3c72b652d065b38b40a333174c8cc56318f4e0cc2b10d5ef2c4216f2a48c06929220202b17c5e30de558b62ef81ccac57588ca874fdb80360b347ed56298ba608d2a2ec1b728b9589e2298db8ac3b0cccb0e5625807a49dab11c01b002a0372723d1791c8e14dab10c6f1003e0372b0fc2d307555876075961b8daa0b4ab0cc8a70e793cd61e68f34ac2f01cc8e34f1183fa3c42ad0c3ef2b4157feaff9370ac2b33c43365613a6e200fcaff5611809609b2b07c12b19f958361da8752ac1701249455609899614dab03c0fd22ed5816a2887cf0ffa1c0ca2a560384820edc3f256018cce386aa2ac2c3069a5152affc015021557f62d085df2a2d54461f29510abf702b40b5537987de07741f285631a2a4de419e55f9a33218ecae255e7836e579aafbc1b90469529e31194a6abeb01c494655f384da18ecaf8c5df0cd50b8e1dc82e32b2d57be00e801701b957b61f985712bd21a543b855eb8e0e1ce2ac5c69d2bbd14563238270871703e41dc81492b160b7c28a838aab170ee407c958b1b6157668c483ab04de576436a81b90b7957a62b885bd0e3a1a643b855e7816209b2af2c6d7099a0b4aacfc3e9078a567aab7c3e52add578e167833cabc307741f79158abbf07741f79194aab30f64aac55dd899e1b62aedc74905a20eaaaecc5b900460b4aaebc01b001a02daaead15b1142473a8cbc6e90a8a03f48cb55d3875e5702ae8c7c32b2d573e1dd8e00ab9b565c8c78d7891570f0445288ab278e387aae5c19f034208d2171c0ff05c557260db80b104e1571e01e80b6ab8b168434f55c3859a0cfaae0c3d92b7f0d841fe55bd901656ee45093a898cb0f4c1ec8c64ab7304640a155b78c4e1b1a9e6c3f3279956d61f395b386e210321c5c7f70715562634e829caa97077460d829f282f0e7caa5541187de07741b894170fa222a469293ff0dee19dca08541786e20f942b18ca102e6030408895891835475e0b88111282e34543b291d6ab130e7c68a53c787825622148c291278d46f62ed91bcab63079c14d55af865e0a6aad6c245230e56ae13795a9808e569e2ec81caab4b1a7473c55a38eea46caad0d15b11423c841cf91ceab3f09148c688a50f9a473aacec5d904e1460e3e4889f2305566e2a695852305090e3d88242ab33180c74755978772151c07f815aa31b0f042a687c322be4632ac9c3e92b25473e1f291ceab270914ac94e0787ba381aacac8951029564ea5f869d232946364a4918d0ea55646122958f87ea551aac6c21521a541160279044ab171f143fb82deab131f0c8af916d05b6192aac3c5d50dd946861f4840c85c746841715585913a16046d85583801a005403f5581841e083477b557f808e011417f51c387ea470aabec63d095d55ee0098009017155e600f8011016955de2b183e502e532861f28ca0aaeb186c2345573a5720202ab4c6152ad24582ab8d2b9243955be1fe915d28a155b62b59178aad71a4c9a755698dc640baab3c57501b61a749a740a9849602a48f855658bb2175418254458ad65112aafc0db2abd558e080940696cf046c08b8b66aac319dc060829eaabf1a4c14f45ab8b6616ac394555d8bb619b2aadc6090e5155669bd8760aa971d94aa555578496))) (q (ReplayFast.packedGroup 6 0x52e4078927b05fa415c37b8adf195f599c4ef4adf8ab632bc2bd83e307be213c6068d2115bd3f76310861b0d7e59a494b941b0aee511c21d84670a12528429685330ad6455473186bf288e392c0a680c10696102c2018185205657647ee962b0a021bdcb368a43242627ea5c0cb8124262c62b36c55b195e4bec1f183df164d59a61a5966885df0f24177566b923e50cc4955297a83615dcb35966d08d2592c94b566da83659ac2bb8621252f06541e1840b257e4a5c0c7810701b60b24a92566ba83615dcb35846908da1b0428485dd294211d421d566b8c42186c35f83cb2836147c1a585772cd2102c20192bf241a04040b093930876119c284856b1cc645543f7926b0b7959a62bb877ea8370d2ca0d83c9037e59ac2348049009a09b41cf82ff0aee59a2b35d41b037e0f242bb834b0d7e09c41378045073e0bfcb34c40b0efd599e5589665aa0a2a72b31c9df28662732a0dc5770696598cb3284690862013402781950786506ab32c5770696186c31096652cc6036c0c75665801e0044b26814f0ae612948aa85bd05961dfc1e183eb2791598e28f83cb020605ac3bf840b2a7d147e28d851eacc32854a198a02acbf156c657565d975250cc5c752bf83924afaa61d4c32cb6080c10c8ee2acb7530c77581ff1ded595e1649656a8e71694a395659938a284ca828a0aacaf0e8c1659166acab0f2c9b283030602067c8fa56538326036c1b14ee9aca63ba40fb8edaaca708341009020a903154c24a502b8d7e0f2c0a681850816100c906902b242e5202815c3cb241a478c95f810123ea1fbc04a926b20554afeaa792bf0609506e205941b0609375e4f189f113d227ec4f789f90cb2375aa8ec55d28c215ec1f283dd109a5474631564387c258eab01c19f2c8540ae8159602a84b230c15388be817b55fc05e4ea18b423a820b8c55d284a05c2b28ca311c0e28eab27c53f0a8214f4585525580e24952b26c00b00120372b25c5dd0d81399e1e48e66ac9314fc2a0853b161d4d769ae90bea193431477a908304124322b23c37b060959160da8672ac870684119564187c2304aa2cd0ff2232114c78752558ae249547b683f30ee10606a2c81808a1b1434180524987924922b1fc5dd086558f61e4941a90fb0e5c1c683068e2f0fcc38b95e28cfb21f433e47cb8f9605cab1dc55d284a05ca719c71d0ee10bc61788e32a4fb1d1c163927ca9f315642bd502382f203c2103d023040e58ec0fe821529f1081e811821d040e53e2b1dced504124062811d0232c7607e410894f8ac7742140fd8ef6a04740cc81182051db958e62588a08ac6b17843755321a64227aab19c39f07220c1ab01c5bd2aa658829ecc5d90baa49ec138826f008a4f62aecc06f00e252e21a5c34b0eea558e2bb8194aa8b28dc1538a208e9f14fc29e8b5c86c71d3c1b14fdf8a7e14f46384e7d879605345b9d1891fbe0eaa1b1ca3306c639f45b9553faafe551495f85db0baa1b02a9dc5ad0b421baa906c19f034a4832a97c667288d52067388d5ca8ab27944f582ab13c148362dd85a924194fce4b783b523014f768af82e0a643278c15389e4a59700a46e5526b879605342d98e3f1ce1432684190c91e9242ec86290ab0bee1652909c3e128c1435e17089f89cfb0a945024e4b8a7e14f429d8c9298bf05ac012851d01e10d2e2bb834b2a5d228e2ae83d7284d168e29684ae86970d2c94d4367a78a0d9c1a98a0287170c0c36791fa86970d2c2d18c5f114615c41fc868f1c5e0f2c3a3814d231205e41c58e632ac50e2e736926b07164592451c57107f240fc86b868f0eea0dec25481b507961d1c0a683f923121a3c71787750ae2392c11b94a50d7e52047318aff0da6459408086cf114603c2725c3cb0e8e05341fc91890d1e38bc2b882311cc61b0473e916498bf168c1a583cb0e8e05341fc91890d1e38bc2b882c70e2e317c1d580d72426392c8fd521386961a3c717903f0dee1dd41a3836f2426514c53b8a7114de14fc2ac93eb27ba15ea909d6030556282caa38a129c97053408081631c951ef641685108b470d2c3478e2f0796040c0df80ad04da0e7c18392cb04e10d2e990834b07961d1c0a683f923121a3c71787bd058e0eac9098c5f0b4654049f94c5f8d1e15c462f94548b47034471f85b50b464594090926aa7e705341e5874707f20b1c1d5871723120cb42ce8e3f251616d42d1953b29621bac0808306a4270b1c3478e2f0e2e1bdc9f9834706de484a3a7c74f142e0ac44ff47bd8d1e54fc1a583690f7a4a6a909c74f2c051ef63de9212aac745941649562a9030f2c3a3814d07f2462434785711cc6459408095d8a4270f2c3a3814d07f2462434785712426398ca40553b879605348c482e705ea0eac0b58e3f02f214742da953a8f7b0d2c3478e2f0dee040c3de960307aa58641fe880f0f2e1d3c0dd83050db61ce2b0cc3b1076a28aab01ca412a8e28e23dec3cb0e8e05341fc918902061dd42b8817906f61a3c71787bd0e361c5486b85772c064b0c03e816b0a1e147427c5605854e28aab01c011037608dcaecc68f0c461afc2de86eb08f64f643225547876a41f2a91c6270f711ef63ba83f90ae20dec0dd810321ae1a3c71783cb029a16ac71f8e710e5252943de816b0a3f147c25247bda58608da1a5c3cb0e8e05341fc91890d1e38bc2b887bd058e) (q (ReplayFast.packedGroup 6 0x50bc7874b29a57e150a251d523094604fc4f68a87165205ca251d0c5215611642515297acc24a5c50a4e8186d228124b8d3931c9625c4740911b04b63d529a0c21503f6425a96bc0b9241d49ae05c92d6a4d315dc28740b98a861af493480630d261a2c05c86c9024e530c9359668a57f1af4236526b830a59626aec5bd0492357290dc3c905ea53728f3c72723cd431e9a088a8994f329c2be5073a76a2132827c43d1e72502a0dec397071a0c02093d3bb03de0fc40938682817302e42b98063069615dc0de96030a861af4349868b047608f40dd877f07860fac341818500e648548e482c723f616e40908f8588fa129a0dec0b90ae6053c03185770a861af43498687037a0f0c1f5920d0d060614839850f0a12129c23481290246106423e824f004a39c42188dea837b06f42a14b17803a02d22a1c0630951128e7c290ab1e92413c86340b98816558c2bb834b030a1dfa04ac01b001a02e2031c06306961aec35e8693012a59a420586c90f6a128ca6186c92cb1128e25184a1288e392c20586c90f6a530c36494470792030420181852c9a528c03795d90a8610d458b843a8a8711a42a14e9383ee08347734dfda7fe1d844f283db13d134261a5877e9703067ca9241bd8d260d8a04ad26900c61a1c34586930d7a1aec1a585772cd2100c0de818f07864834250926b2c4237f404a94810aa6506c6788d631a1240b204ace4b2436053425184a1018215dc3da94c3162e143c04a9426962f0534234841d110e17845c083050602156c0798163074615ec29b884d109e1314a11883909b22c5a0ded66924d20f0c906840300c60a44343868b09421af435d814f030a39c40de941b1d2608f495f541b88d2105c21685bc837b018c1488e7124d2483425184a10d7a15dc2aa92bf047608f40de8f951bd60b1ca689530a57f1ed4a619658a52b221c2345269881659a288ec5290a66129284ac53f0a7a2e9a801c9e9286627ea4b8d00312e250ba801ca872866296a740ca2d2866286a6ebc14f2a3d1916a56821704363822031c6450aee018c33394472666063a2a1c5770a1e150a141cd21109d018e0318577031e1d54b34840b0806392c32283c9050603041a58dd7242e39c474094d501a6379c37596551cc614a42b591712a3a59aa740c5770eaa59a420186450792018c1a582831c96102c6eb92171ce2143ca518e81251a480435f86eb1edb411c86b92949baf15dc2879057018201bc03895d90a87150c78790e72176400c84a90ff089a085c9344543a57e12c42a140638c8a59a4205840307f60a0c1a580db01a2035c0c2817907921a84a9f8dd70d92018a6ebc6a10d7e4f04031cf6d297215dc2878dd7223a3c3c80190950402018c140941aaa7f54fc05b5523aa4643bc2269106aa4b068c137552388a61164870551b8a7e14ec4d854c98bbe19ca749d3bf29023a4c24c542f952612c45434c5f879647d49b28c5ea7933c3c801813f21754b2e3238054a57f27bc9458a929edb50147b69362a52f53244f0528b87ca5182655ccab0a01435eb1c8a06a193435c4f15073a08e596282bc2e908661e2c2f08304a08f411c10b82191e2d411e77a821b218934767228d07199239fc9658e7a812b0c2c16395d901ba02541d58e45199239ec6f08e05208e589a322d0570aee1d543228195031e0f0c20185731a3a4ca42b98e6302f2035c06880db219218743119073239208cc0dd93652a49432606b80db0d8208ec75091c9058e5492839c2c729720cfc11191ad0601347682b86450aee06541e1818f02f2035c06d857308060a0c1a593291a39411e10c965a9a3b4a2c2bb850f0d42347435f8ea12c7e07bca5c90c91bae3c3c09f90029a3b15dc28786c1208e0b1c6eb90bb1e1e3d5410b8d1c9baf5924b3185432cce25c6258865da8662972322d057257e580c1e585770eaa0a0c28780c10696191492f84750aa64a5c360823b0cc619749ea80710efe46dc201818502c24a343d381dd03c239c4aa6872523f6471c27e88b911b614eca8e4645a57e0f2c2bb875520ae0d2c3bf8403030a191435f8ea125ba08ec11e80710f4e06ec0de86730e9616d48398b73058e034c8e446458aee0d2c3bf81850806415c1e5928b257e1d54141850f01821b04a9186451bae439c7aa89712235191636086230c3a580c1e582c72bb21914069942f03ba0cf414e838b074e147c8fa956d253d19161e5926b2c424f2406e80950c894afe82b82832a360f2c92f84750aa64a5c360866327aa4afc0b091b6aa3715dc82b82830a1e0d2c1e580c10aee1dfc0c2928b2cda1afc75092dd2a360b1c1658dd70e4a479a96ec5db25ba19cab36c6c1208e0b1ca13528baa7e4a2aa13cdd72176446c7878f55042e096c4fe4dd79c96375c2a1855d284e12c41ee8a5ca08f484c31790470b5a1baa909c5d50bb20c022a1ca5b14fa29ec54385432865415e2bb834b20ae102c90956538ab6211aa0dc5f724994a5e35f91730929484e2bb9652a0af0dcc3bf502b8a7e14ec63c4fdda34e1d427a0c80910210a0e14186270aee11a4236966906e608f444384752942142256fca2d14860a9c53c4283a8364a5c56f84690d823d041414adfacd24a5ca0d834b0d7e186c3108fdd0aee102c201818f07924834b24857301b6034406b81791cc612948aa936503de009429684750b7a) (ReplayFast.packedGroup 6 0x1134712422b8e921d1ca4a41d58456075422393bf109534ae1408c089a4f38643998eb89097212c22784551c39212e720844b1c411e46722844b1c4908ae0ea822b088e010490e422b845e08846f2822b1c123634187839d074e07d402081d5088e39241d1833b10964b8414d8d3904fe14a40c18b270fc220a42fe80672545075611781d51c92075411793110442266c6f241d5a622488c409822b03ea07543c88d271032361a693c5f125de20646ff47918442075498892231af659446ec806508810756110965103ea4c4440981d50f22359c0eb81d904f2349c91181f510261ecc0ec830b03ae09e46b385330e9214a429087470a5e34ac3968605110a34f2695c4e1088622146994d27861608ac69388851a55349e0fa9311102649b44428d428f2307541109311244611046ec41d5acc600040fa822104564c44aee88672356204c69380672cd659c40ea82811ca21814b1c8e1d1afa59a424092e50f22393467f8269258507560fa81d506162212b38c3a70e920e743a38279053a0754302830b0e5a59be2798e449a4f0884b31822f2622488c1d3839d1a4e0a74035804101021814b1c87490e8e1194b36c4f30e45349e6ec80611a4e59b443d5663844208ac98892231026598cb358dd900c2349ab35cd6700ce34cab31d66b03ea598c13c966f00ce07541888e58acdf0e8c1ce833d1bb205e4099966d89c2489ab31c3a3073a598ab35cdff00ce3742b34cddd00ce3902b31c33d1109596e3998e04a62321941158221045e07d4aee8e091bca3924988822f044207d411588652bba37947248157045e3a6472482211bca07d43a4874705023a446dc830b110158e63a58749033e105c2f285bcac4f224439a8ea2abbb5774b1396512c7209e4b2d8dd91baa59862e289051bb9596e0ab8e1d239a1ad47205639aca258e46ff8dfb0b8a241470156518bde17c46ec56398e961d1c44896390c0a1a7c35091cd1c5a35dc71e56398e6638e472c85c5120a39cab13c74b0e92067c20b85e50b7a1814b138e051c2e4b4c3978e12ac4f1cd4b1387331d0d589e96987331d655776aee8dff1ca2043c39a8e1d1caa4b4c72255ddabba384439a8eab2c4e38c49698e82ac4f17144828e6aabbb17bc355810f0c32170caee8f6f1ba957767b78df125a63782618ce491c521134666485b8b8a170c71a44c3890e172461884c289c717f40fb84e310b610da041c06d044a020a066c259243d017e02f820304fe033279fc2591e7d352625a86511a91576eaed8aad0cb22a3aaedc6550ca62a42adfc5ff0c0e08daad7c06509ca1112ab6c449090e17242208001245103362f880ccaaaf0e7cad751a981f652dca72451987b214fc28c4e9d8cf2377a719c3ef1c65218607d93770f6346a466947af822e48441a694b4836717440d945938d5a1f6a019c03304ae3a743d787b10b261f5c43047af89c63a743d787deaa9b3c740a08fc6a7cb0c2c409887ea4cf00a4933537b80b2499e100807890eb17f49334863891a00d443a8862994f4dec9f245258a4a1642258ca8309622a3a0dec3c3037a1032215c55b194d06ce0d9842aaa7f12dc53d5531800a44b416c90c2a3e70f148f95525873210329f6c11707ba58ea98fc55102d537ce1e481b51be533ae9bb931f02e514661da8cf52cbe213c42c915f0f3a4f4439883fc8907222c9e843838dc615243a084c70ab24fb4426884f1072457c26b87510e9a0e0c241851885970b2caa48cea911f0ff43de8810908b2114447551f8d3215c4252551d87ca4ea2a59c3af2b7d500e6bc86e92805526e0388972a09f526c827543d87c6597a90dc14d2966148490d51bb87ea46ea4cbc061132d373e1018dce87730ee4a1e54dd81a6555a9d9c2d12bb91a5e34b93b2a9a30e9402a8647072609caa56c02d000932ce1f28cb295a7554c569542f8ad6129aa11c563284518d622486348bf7019c2fd4d498a7e35229c4c3d9271150b61e591f526ca0c1aa13c3df180507b61d981eca12f083c0fb9096a5b70544aed52d7aa0a2d924d2c5d5134941ce2ad90730af54b1e1ec83d507a6303a95fcf0108aa3c5a801c301275a0bfa6fec3bf0ea1150e29f8541121914361da92da83db45fc0ae40b98c0232aa031c0b90aee064c80185430d261af40f680b900c60d2c2bb850d27221422286c40b079615dc6fe82c70a194a5e29484a68a1b143c23488870a1a0bfa6fec6771c9637f2801c0b924f137f693590030af621348ad88a11bfa4844534526b8ab615744fd51e7a31e0b8286bc3d71975428e039929ea12b0e7c6904f6d85c228727b2d65113c93476b01862e965314a429984aa894715ac27c41eda146128c05c8063069615dc96b85430d761a4c3458b29031e102c3648403288e34740f781ed00e60b1c19f94451eca3db268ed4c3212a3472862c67f05fd428e03194aa8b4714942d14d1da9864a5a4b8c013001202d23e5c7cb0af921de4e28a131416285485189e08947150c343868b0d261af435d926b0172018c1a58577031e064c2018b2909460f2c23a8553285a12549c993bf2059128e8238577031e0f2c3aa8677094621dc0b0957b1ce247ec16391c72392511411d90d723cd128e79e90571c9615dc0c783cb0eaa25c40b58d1d058e0eac127801308fa129c2ab856b258e15ec19f884d0dee456c450875b0946)))) (q (q (ReplayFast.packedGroup 6 0x37ec2e28355239a24143508c091c310d5601793bc81930d5411680c91d0a04fc6ca87331d660bf6279827a819308b431c82fd028204fc6b08d4701921ccc6b846398bc61d243794355845a087c1aa87351bf50d560fa822d043e114c2f7805b25ce0d5213dc7490e8e09ea1aac5ef239a1cd4350949484f71824391422d83ea08b413d86391baa3764b308867235609ec11681d5196a18e46ea845906aa07d43ef8df110d64b140178d6b1a9e012c17a810b01ca35ec02b80788c7309ec6ec827b03ea0d5411681d5196a11c66ee87df1be2170c229805b2c72013c6e989051bda2194435860524464b146fa885500f235ec01593b71a9d09ee2388865102607541aa827b045a07d43ef8cd90e5e337431c830b065a4ad465646398e921d1c4408cc123963352238c1d506aa09ec11685f103ea11c43ef8cd90b8618649218cc488e31ad4662427b845a09ec238845300b24b62238c27b1026219411685f106aa07d43ef84710533390422d829884f708b413d845b0a0b114c72044718b86395213dc3550fbe07d402c8355045a14146b385f103b20c2c24f827904f611c46a08e55110a35fc6ca447186aa08b4282805904f621ac96281f50f6617c40ec830b0e5e18e4017937a84f7216c0fa80590f6617c40ec830b0e56186435a8e6f0e5e18e4017840f093e0abc13d81f500b21ecc2f881d903324dec3d192c5235635f423893128c731d243a38e39110238c2238c7470dce1b8c36f880308e218e4452875d190a0dcc61f47df8e921f7a282c059045a17c41aa81f50f66141473586b517de0bdc17a8eab1ada170c0158bf38c324cac9bd4bef80b21ecc6b38d3f0be207641858747181e3abc7288c4f24ce344c2cb8e9f17e6219491188750236364c0378bee989f1e84911934710e9303e02c87b30e921cbcb178eaa97df01642cb808f1d3e47845f980e510d635b496293828a0b08b46b3963903ea17c402c81d906aa1d243028bef25f2499c60785050e561cbc6278d430b2e58bc68b4d438e9258bc7514c4f8bca1d2c17b81b51d46345c24986728a0b08b41aa80590a0a2fba607c05924ce0c2c6a18e731a361ad403c802b1ae20bd42cb813917e62194911887509c2046c6078d9897df58e430287491cb21cbc72a87df85ee58ba395c6b117e50c5e205872a845b313c1aa822d03aa33346f2805903ea1d243a38e651a7a1f7c7488e491b722fbc185802f005200ac4408e291a16359474c808f062e44fc6c647df8e8e17dc14087b30d5a49343ef83fb100a13042bb877f1d3534f62999296989f0d5411681d513050d560ea83550475303e03780e5248d268e3a487470e461c94270830b1b6926160ea81f500f2260e2238c0e86ab38444c281d5072a14a41ce83a30a5e260c30e86010c3e0cf44d1835509ee4c44206889686ab0e541ce87471a7a10341aa8c53189e31a63808eb886ab1d1c1aa8c690e063ae269ec7470ef61df40c4813293474efc4d14c09a62239824d1cd3d2622267472e4983833e17646048e11130a07543a587492c7216f44c18e1d005e268c8a8c4571c81268e0fa87490e8e268cb3787229347376402c8e5928be4cba4c1c39d07464544226926d067a4a8c1d1839d067a07d43a392c925e2189c4d1870313054bc66fb93111bc14b26188898b0e0236d2951c1f51bea4a8c31392c91ede3aba951c35b130549b68a8844d03ea1d243a387230e4a1384279830b1bc236d66da8874a2a307d43a487471baa17f48a88e390e461c9427084f3061634f443f92f328d545466ea85fd03ea0e741d186f7265e0c4419e87e110521d1c4c5805b0e02110c2288e2098134a8c708898503aa33346608c092c72454465e4c09996a17f403381f5074e0e743a383a30c0217fc19e8cdd053a3354936831105021f84604882925e1454620e8cc1196a1d243a3966919ba4544b368d3ca2a317f403381f50e921d1c39191510e4959a66608cb503ea0c446dc8cc108923312b31c029005633a2b28c5e52bbb1d2437555af8e5e54ec7094e119c2237ecb1c92a31c121874a4ace0526223862708c1d50476075465c8dff089a37440fa94950bfe3842a4acdd103ea5254708cf6f1c2152560fa92c90d7a3862964c74b0e8e1a7c13c8156a5470754306823a9aff17c402c88651026488c964887e9a5712349144c63827e3632630c45308b23872607d3bf186126161d1839d067607540fa85290a5e08ec11589850bd218742ff8501181e3a1c9888eb8981f3a9c1ce83a3067634ac63083a7073a0a743a38dd91ca20c446074c61874e0e7414e87471afe35ec6f6831309ca3024631867918c135fe3a3926d06221f8441495af1b26303e1408c0998121c046074d2b874e0e7414e83a3067637446bf8dff1c220c5c2728d2a933b38f42268ce0930b067c1d1839d0676075411d85d904561d2c3a496390b7a08ec95185290a5e14041d1839d067652544ce95dd130a337472c844d1c7126163a3898506220c5c6bf55dd996a37642268dd4a92b0e8c1ce833b03ea111c31392ef262237dc294852f0a021d1c75c8311130b262c3808984a6231d1c2c7877aa5df37446bf8dff10ae385a951c3a3073a0cec7028de10a5214bc2808d890e8e0c3c4c589850e023a1a4cec5290a5e14041d1839d06761d1c4c1899d13461c4470b8df5061e366269eccc91c8a) (q (ReplayFast.packedGroup 6 0x21d438687110f0e2edc3268ba88dbb00e436f8e290b8238843a58749033e1b742de86090c0a375415e8e308dbb1b7c01c8e290b8217bc3798e210d5e186443287a3082203243a48943115a24f432687870dba1bac71a46df80721e8c064874b0e92067c2ec828d0dbe38e430085bd128624f432889408dc317fc88e46df81921bcc01c85d9051a38843a386b3176a30bc38187011b6a3752146ce3d03931af488e40398f46104437980c90e961d243a3819f051a00e436f85c9039217643708487172e2e9c49e893b175248a42de88170bd217fc300861b174a1a943248eaf0df21e1a370c1c90bb21b7c14687a30de603240cf95dd0e961d2473787c709aa24d45d6893f0ca216f430d8baa83931b7c14680390f461bcc06481c90bc61b842f7870b1cde13545d68ba30ca2476a385d2e5233e2dfa370ce651d2a121c26a8ba283931b7c2e4828d00721e8c20886f301921d2c3a48747033e07243708e65090e2e9c49e893b175248a45d286490b7a205c35285e910263a443c392610c0a379474c870b10fd1b860e486df0f46032437084870d5e2e92370c5ef0dbe0a3437987490d622b220e4c6df0b920a3401c86f30e921a840e485ef0c32476c43384d523564b9437041c98d421b7c2e4828d00721e8c37980c90e92067c7328487172e24f491484691036010443981c904a24d346f58e908dbf0a343d186f30e961d2436f8e690bbe19ac35088bd1cca17bc564d1db09aa1b863758e6e8dbf0a343d186f30192350c5c78ac90dc2173426a8b99127e30247468ce90dbd3026064874b0e92067c3d685df1a1616f430d866a959303cc06483950a42026c244816b174603ec5644b8f8bde2e3c35a8594971f0a346a180c90dc213545054b87a4c244725bfc5ef0d5e4732370c0c91d461eb468b46df8de6032463087ad19a2016c0178def26250a360648b8726021e8c37986df1cde0a343708d0316fe11a43e34b7f81924c047378b7f1cd2123449a4b7f8bb21d2c45e866a926b2e9c3718ba28dc303249808e6f0b9a1e8c379874b074e1d241ce819f0f5a39a437085d90f8e24d44a185bd0c0617fc6ee829d1cd60a045bf49358e961d2473b8c090c3616f4371893e8f8f2e643718b9e8dc3104473284690bde1ac45cc8935173e2e5c30c86e10c9a1f1a146c6df170e012c0648c0f0f46398414680c92602012c3798b8f061239925c7ce031cd239bc2e685ef2c4e219c8d580351a0601fc009867e806b00d4695428d81924c0473785cd0e96177c33588bd1cca0a3473586bb1ced0a3637980c9051a37740368f7c917b1afc73b46df970e1e8c3a58b8f090e122436f85d9117a33a433586b9223933a62ec86f301921d2c3a4819f19d216f430185ff1bd2353e7b78e9e99d324e42318e7e917b03242ec86f30e961d240cf8c610f5a334401794891d3e17fc45e85bc98c31764379874b1946343c017866b0d72522468946df8912121c064930118c2353c36f8ce901921eb47068cd1027e4c3c6c74d4f890e3184064804b08d2353cac181069a9f1224064930102c233a667b8d170e6a342a630c0c926021bcc4c282f50bbe3a8c6308c84971f2e1c3d186f301922e5c5d18b8f203e31866308468971f1e8c0648ba70dc62e3a654c5330a5234d403f4b8f970e03243d186f326021d2c5c78e950bde32a475187ad0bbe19ac68b86a10b2932a62e285ef0d5e186443388652356488cab64b8f9c26032449e874b0e920e741d1819f0bb216f43018601067a37c47598311171d2e1e3d180c91abe32a45c38ba301922e9c3ef923c9953032424384891ad21eb46744b878f46357c5c387490dd6357c37980c90e961d241ca83a3033e35bc1818c850396004402080470b7a32a42348ce90cde17fc6b64b8781920e541d185df0bc654a46b48d6f090e2e8c5d386e9170d351e911874b0e9224e42de8609103237526a1c5e32bb932b66568e289a831d243a3860906561c92656cd6b102e488c656860910323792656c7490e8e1c8c39284e1065621d46f24c85973e2e643748b8498c30104607c2f52bfd2fbe3978cd89723382437b8529073a0e8c2978d8d0a020cfc272831317212616025939a93073a6c3978eb690ab081499747d9840237da3d9c28116f91bce22386f30f660ba43ec885508a211347104855998a112465e47d98de6111c3d982e91982454470e47b3888e4efc3d1c0c90a66148424b87ad09291cae6308cc1089632f2282d2430a0a3312379c4470dbf032404343379c4a39142248e60838b03241d38395038a072c2ef8272845b1ccc3978dfb0fbe38d20eac7351cdd03260ea822d01920cdc10f8dff027e361c0a087d91ab518e67048dfb1c26354c35791b486ab00bc9724337866e0324116821f1bfe1cd472a4337819208b41118e4883ab03240ea8cc0819303240ea822d0446333410f8cb90e920cdc39a86eb19b10cde116822303aa0324666821f1972178c39a8cd8819308b411181d50192260c116822301921d2c3a48355082e17949308e91066e20944028e65110e12046d1433786aa58e42f4833686ab08b411180c900b638a40178355045a088c4c2435580b61e849118355267e3a621aac05b04f6138427f40c9845a0324b1c860906aa1cd439996511d650d5611680c92c72182410f95af1c2d032622985ef00b608b410f81f50192) (ReplayFast.packedGroup 6 0x17a46b18251082e1bcc3a587491caa356c2e1802b04361ad404482991bb221a493087ed1ca20aec983813b04f234cc6c38329280901860cc8cc0805306646608199006a58e401486030c1239246ff87331cb100a60cc80c9006a358c1289639005239246ff8dd90bfe085c02c85931ca100a60cc817b006a58e42f486f3019239343d68cff1bfe376401480610e660a0472c86051ca106663a58035082e1d242f28b87033107162c7831683331bcc01a9639038a0a340bd85e901920d542ff86051d1a37943d68201033249ba1aac05b006a58e42f486f306aa37946f68441104a20146d184811bc21174174435582f600d4b1c80c90de608047b78e9f1d221eb430083551d5e00a42fd428d8dc233320e2c6f3038a0a3465a8cd504063dba146c60d006a58e4305817b01921bcc3a3805b04360a34238807900520d543d68d4e88e31e849f28c4e86ab3dbc689428d82f603246f48ded0f5a19bc67941c5806a58e430281c504360a346fa84710e663742146c0352c7218140bd835500b61bcc146937a86ab183401a85e5019200ac0cc87ad027235a439989851c190a3637992f8833300d42f280c90052598c4c28198838b00d4b1c86050192411466e873319720bdc5f7417b806a58e42f486f30a6614a40bd81c5009e333435785c1198212943038cb5040641c2027c0350192013c65441c5806a1b84b1c41999a16346c3998cf682f705ec03a80352c721b84236819882f705ec35780c904360714508417b819200d40e29639223a1814303819908ba05ec37987471c92379474c86b304022ed45d787111b71071601a819908ba191c9cc817b0a1106669df803482f700d49df80c9006a358c44385330a42191c24d80ab2c72013c20b85290a5e067c0bd911d0c0a1404a1d806f0d3603720bdc035110e140c22e80c91ac614cc2908647093602cc0559639009e105c294852f033e05ec0cc86050a0250ec0c741998a520e7430584f30306063a0bdc0352c72179420b80c90e960e9c3a48529073a14bc93086090542140403991e1024a07aa044c2090be21ad45f940398502018201ac17b00ea00e43d180350de6032470e80891c9211a40cc8e4d0f5a33fc244821b172d066601a8e1d011239242e2803902f601d4234840f0f461bcc06485330a52121c1aa8c89132a2e5c40b821d041237fc6ec87df0e1a395472886370bd65502044c17b006a387401780390f461bcc064819f0bb2066472685c9090e48a440d8873011209441468e51038a1a84620428d8d4a4d32044c0351c3a00e40cc8e4d090e05ec01786f30b9248a440b88130bb2103c064874b0e92067c76291e3002216f43008603011239646ec8e5510aa0bdc6ff41c58e961d242ff85bd134e1af472e4199806a1e8c14686bf1cb905ee01a80c91982010465440cb8a6614a469a40898bd217fc30086031ca239646ec86370d9606643c340618402016491840399c8200d601a803900c239940448e6f043608641018cc51c0637749c692448113086c10c8cc50112380a030d11d006a176401c80c90e961d240cf85ff0b7a00443a587490bfe1bc42998529094e1ed46ee820100fe331201ac17b00721e8c37980c90e9614cc3a485290e8e067c88e80350bb217fc37885bd0022478c06580610d3e129c3da80db038a37a4100807f19a107161ce8747090e26b48ac892480c30e9c1ca86a10d7a09cc0e2848700c235143da87d926be33820e2cd3d0f6a37a4100935f19a1032e3a5895a806b05ec0648035090e122436f8e8d0f5a342a01ac7a30de6032401a828d0dbe3a3469e86b3190e07142344035a23a032401a80cb0f5a342c2f186dd19c9032e350911d02f600e437980c90dbe3a340308d390f6a379410081c5199901862e48061097a18d4418882f0006149c8d59223262a55b40658599054a196a36fd11d0a6614a425386dd807203243da86dd0436071465a46dd840600e22f1c5330a5233e201ac5e302f61a8431c911d0f461bcc06486c7235e026c1d3839504e61d243a38e8d1a72172401a825b0f6a205c5fb8de5244621d4270870124a23a622f1d11d0d76177c88e80390192178c6fb82011bee00e41018ccd00721bcc064820303fe382404489851d2a260c6b28cad1d3118e603088788bc714cc294870c851b1d2caf8422d8a4e4d320bdd11d1a7a03240bd8e290bb21d243a585ff0f6a3754378803904023df465e417b8072032410c821b040637ec65e8dd500da05ec11641c580d23df201cc7a30de6032401c8e210bc6355c980828d1c5217bc42d81c519f61eb471686af0c3221949118639259e34ba31cc0611041071604d828d019200e42f18d572602012c0e282f50c710a3601c87a30e96176436f8e2d051a19aa31ccdfb1c6a1cd471445e380721e8c3a585e31c5a177c335911d0d7638f22f1c0391c421e8c37980c90e961d243a3819f0c8e1b7c71485ef0b821abc30c88650c7224e45cf8b97173a19645ba86c10bc6351c9308e390e1637522f1c6f30192178c0e08c851c6918e601c86df1c5217bc3798e2108ca11a436e85a10bc61f1c71c86391346375231cc0f3271a0bf431c813d1b051f1e01c86df1c5217042f786f31c421abc30c88650f46032429985290e8e1c2c88e8dd50e1b1ed425346dd8dbe00e471486dd045b08b471c470ba446204c208819910fe))) (q (ReplayFast.packedGroup 6 0x160a011c9bd11ca2ea40114325934e22ca011c4d508360c9401185a70b721bac36e870d0b6a169c336914f0dc623ca20dc3250836160c01187770b4e16e437585b50cda23943b286770e1a04e428888530f321adc399872f0816435220dc8df12150c962c181851731031e4cd87d30fa9008e40284d5030a031c2c18805064a1d1c2b889a711ca05348bc85a70b721bac4d684d5079a008c00c841b13121d942848501025e044446d8511109e457c47991611af2058c1bf89052c76246a4c4c14d0e8e45e44d3832511ca26b41f6876d0dee142417c84f3176a26249f68928976b236c2d385b90dd6144442881630f2e1b8c39c8fd3027a405226ac5831732160c40283250f06105c87685a70b72256c375912d02c6236c26a8fc2937b160c0638b990b16256a46fc5c11379160e33b80c70b6a16bc34f8bb511ee22e49ff88a90fa222e447b84190b0615ac25380c11941160e45c88f70b5e008c00c85b90e46237c09887010232365c80b8d990b061dea5fbc02904dd2fbe1f29072976f5084a0f472b8e5630c25d7c3bd04b6057245ec8bd138126662ad855d1255248601483a7072a09ba063c471018e15cc2d785b5176a1a7c3a38921032a269c5d7878322452486063870b830a2012063c4710b6a16bc2d3841717de031c23384650c5608c45cc818f0d3e0f1c1f4877b0819031e33b847111ca1c2c490855d133221344508bb727fe0f8406349998e1611c4472857b0a7626625f9c419082e154c059849697df11c40c94bb79142456c23888e50832106c2ae817302ea4ffc08880c10946129c2b88cbb136d2ed620c857301b6129a5d7c47111ca2ea65d488ea975705047d04ba9896a23525d2c3b51c012e8e86b915d28b52e662b880190832007c91a84a4896312c425a953e971f114c77f4b87a9ca03ec8074b7f823258ea49ec3f712792b261b086e50dee120a4dcd20b07f926ce1a5932c92b7053c4ad49b187f6558a4d7d27f109d26b629f853d13511ebe07e87ae934f05342a99178933f046c8d447a386da1e8a4cac4192709264634f84a892fb0ffc1d54961a6b210324adc74729e1255eacb93b109b5250e0a387bf101e0ff24a0d0d7023252d249fc10b02d5127620c84170cce127249ec691054124ee8b4945a924b0f64492493986da3d9a49ac3b514fd24be1e18904924b0ebcade95c092131c0c1ac81d12111241e81282011dbd2416163836d060523ee1da941891a30b1c1b683e7067521ce2f18d4c903f185439e479387c641ca269c0230022105c2699179029a38ec0838d7309aa1b764d885c11211134e3a385af0b721b7426987231d721b8c4e087011369134e36e8e890f26140c1ca80290746008c00884171c7a13546ba810b0602134c3a385af0b721b8c4dc89c1103e1bdc392836d132220be1ec965e903f1d1c4e0839500520e8c1808dcd0836140475c870313062624200846306de37dc67081fb12851e4e41786e3133d1b7620b8e3d0b9a00a41ca83a30dba25f418088730f26111c417479389c2105c71e80291b9a00ec72e85af083600d440b881f24461e4c0d881f510ea37dc6a093730a0121ce3a389b30b5e16e44d7885b8e4631a2417ce5d082e0064008808113391b760148dcd0046004416a82dd021635d22c6c41908363ad475b8536893b154c059849c88e3216c238858c839708bc0e5458d8ace21cc2da85a70032004420b801f0dba119c2c68d9f0b22154433580b700fe08bc138882f11e522f62e089108b1b1b7c2b38419094e16bc2da858d0d3e036c33b80c110e6169c45e862b0efa23442e0891125ee23ea468c9291382504442f8988917b062c3be46dd8dba21ca2c6c3250e8e1ddc497858c864b05342a88324915b26b4170896690e7105c232885a90d300a46df8e8d1d3e36ac687485b8e16234242ad18b12dd20be89c882f134e19644b0482f8ca2194c4ab4825841e07dc84e481b8aca13e2402c8b30fdb170447947df87d24902066c5cb01991f5612c84368f970fccaa5470b8022111c00c80810e151f1e12b8f588f7b15b429b47a3878653ea0d9c03b03651e1e2e089068e1b23ac479865311811c2e20b870b1e023c242248f0e8e17105c385845108ae4382385c41721ce113487f46f38aba0f743e546f1a3fa050a370c54f28691b7e2b38e628dbb16bc2d386288d971164a5e442988524dda32dc2c707924f6a31ad1e71a99182e0cd819d0fc9182628885fb909e1f0c68c44718032004420b846708e211922f2c3c3058e0db469045e38f86213c28845c38f7a22722c4c58f21d9160e2c4858322f11706a8288da8b27164c2bd459987b20ff22c6c5870b1a45e22c9c55911bd149e2a6857a897b0f043e1915f289a2522238c62700fd10a68c78b7686ab1b6c0799220864b1d1c2b49178862f026c47342f7864a4e5215dd51301690a66a89867e851b016c01687d483ab171c30c4199877e194c29f875281ef122407b417b88924cc4a8340c98b8e083c48240618c7657143354035807610a2014c0350052398201ac035005201847324035806a11749df406180c200a47018d4303a901860e280291ced013eb2d8e8680730f048c08b768053013c01a85e501920664014898500c205ec01a96390bd21bcc7248d5b0bfe180c0158e51007237620bdc061019200d42f28029130a411417b81992c72) (q (ReplayFast.packedGroup 6 0x1402208c03b2356476401a86e9036107c601481f11b990af60428e9b1cba0bcc0148dcd173607c611382311bee338443a802d10561ea49bd40859d12397440e82f3010a35046fb87d7005237342e38e5d1346181475882bd1ced021672e808519c2114c0148dcd005a3ae43eb85ef0b8e183420881970e8e07c46fb89830dfa0c2c39a887f1b6a3aa43ee939d0e021bec8ec859f191e193c42446fd9cba114c0148dcd005a17bc2e3874710ae233c38386fd28d6489490f48cf9b6a1c0462946fd84a218344c184530052373401685ef0b8e10440cb87070dfa51ac411882923b24cec43581b10c9e075416a8ea90d4246f242bc747191e1c0c62847358e9218662ed86ea83e3397400884530bde00a46e6860d0e9207c40ea89830d561ac4758831f1d5107c622980291b9a016c01693bc810b3ae43eb82f3010a07c472e8df700d61f5c0148dcd0c321cd471e935b1a3e41e475247358c1a1cd230cce5d0896186471e40859d723974294852f1b3a140427280851bee215c40ec44f1ced021672e82f3044a01b45cd80850896010c71e47d78052083c6e64735a5a6260a30cc04324390bce1798e190c3208ac75c8731119e3ada30cce190e8e3a6c39a8d272a6e3ada179ce5d00220bcc0d086191c3200a46e6874b074e1d241ca83a30fae3a6c30185bd0baa175c2e992131d6e2674754826f05b209645e347d79c321864670881d05e60ce469342f3861638640148dcd0c323384108802d073a1d1c1d18df7067a0cec72e887f0fba47649be8eb71d121f5c27981b105e6171c74d481d827e367230cce191d12186446a881d0052373410583950746233c75b830111b608a491d8b8a91b71d241ce874707460cf419d86012cd9233e3a488ce91ab00a46e6874905aa0b64ac38eb6903b18643a4881d119f1754375481d84563ae470c87311d6d186670c86190faf00a46e682d505b219d475b46199d363a2472e85ef005237342e38e190416233c9698e3d0076112c0d887d723b2207443392290c32224424086a107363aa2467ce9b1c321cd475b48c58b421c8a460c39d07461bdc19e8b8c917b0d7c5d148b981f60562459c01104e609bc04791be900b1064137415380220fbc12282c722e24b340a994d12afe0094aec95b08ed30fb4aa8470b8782027c9f845b9873e0e4417f45b586ca0da45c144af8022177c9b0441980220ea401b4003a6da000c9374325801a4ada011c023064a3d542438f4e864b122c24690e68047446c7ac848921e10046008832511c9004600888cf0046106447b851911e510664ad8b9880470da42bb80110046146c46d88f3076a146483e88f70dee26543c18768882f0da42a08cf52416007e1d9859880330fcc3b740118e1620140088bf3082d004619288e511aa14f40088ba91172105c00c801f083203745cc8cb311ed106619288e511aa14f40088ba911d6105c0118419250a12bc462857107c23a7447b459387ce164a2d7c36d23d5169e2ad8dc68ae70f8c74e454387d2465224ed42b0d6e086c83d4011864a00442b9818e8023127419288e5132a06144cc857b109e457c2a185af138224ac40a898100224fb44c54011882e0c9447280190022178ca1485a68b5f105c19288e5030a12744ca89990af62134450915b0a8609141f4884f22be008c00c8011239e24a48888815123e246caef85e30b4f01fc0314543804616d42d785a70b725884254449d882e0c9447289ad093a150a2b9c023083215cc25248ada18e43e2429c3bd29c9164e1b69362843b102c11e4213843a084c7704557a0ba082c10781f72109105e46080230a3e105c2ab92a50c8e12a40608419094a15c499994a1064a239442989290a7e0efc47e859290a7214c4da89b70a7e4a2a429c1192a3605c23f6c53f0af5155e01184a90182106425285730ae2155c19288e5117226b4a30857b07ca213c4e0915f11591e1e0148db28dc31e543a946df80520964002458d80b632922c2c3a717ed11c6227845b1df90c9601186de83033a4c00240238b0a0c9447280230aa211c42d385b90b1e1bac0c04585864a23942c2847089a7151426380fd28050606269858c80470c9447281810a9e008c3708667082e1064abc8496830306043c389a88d6f08340fb820f1dd50606459832511ca11c42da85a70022105c00f858b0b0a02dc3f68673030245e435b809f11811ade20b86b71a1e121c67d47ed803200dc8bc87d5872a0e9c014826c8f3340641008ed48d6f11c46808d030b1616148bc43258cee1adc011832511aa1a4c46283e30a7a41ca386cf2d09123e6a36ed0ed220a113478a46b78046265447b45e3878624e22e0c2591e85160e1ef8dde89ab178c1dc41cd839a08f220dc5c50076083c98c43258832105c19284952902008c4ca88bd0a72106c01186770b821a4c3c989028837008c33b86930f2625d2192c3250046199c323899511ee23cc20d88a522be14fc3a983bf1181106e2ad80230cee4ffc3b083e30d262462192c0230c8e199c3f68325030a1354479853f08361d4a26ac0230c8e199c3f68325030a265444a88a109aa259c4c982a726ea25e226ac0230cee156c3b083d907c61a4c4b6441b876a0efc4a743258046265433b8911121a24042ad853f077e1a4c3a98903112a0f8c9da40238fda008c2c18747083615d4192441b9732) (ReplayFast.packedGroup 6 0x21c04081f5007e010c29785210a5214cc8e9802907460e5417f839d067e125c19b81c925de362418783131be907266158aeb17aa312c626838918a1032e35f866c80bf00d40328029072a0e8c704805f019608d403681c903aa0bfc9ad8d65005236ec1d38533072a14a429087470a5e342c13691d304ae2f445e98acf027a153473d8d8d0b1e0bf45e68e990ab615ec427915f0e62192a0eac05f0052032c95d82348393017c01480cb046a01b46dd8e0905ae4dbc6b240cb810e017e0148dbb1c12082c1ca83a3047a032c1808e9505b22e1439580291b76017c5b8825904ae0722065c0291b763334016823d1c12082c72480cb00b607c40ea8e290ba205046f18d651a160af474c930f17210af621e8c6283e300a46dd8e0904160e9c1ce8de511823a644d18605057a3a42065c0cb0e5507560148749072a0e8c9d685e105fe1bb20e4cd0b266a3a320e3c029041e080c6d041c5a446489a065c7492c6903269ee880c806b00d40648801019603220d8c20f03ee37920d5c913122e0a9448a40c9806a017c0d58065005206c40e280c9000a41dc6dd8dbf196236b410d805b1b96009c79d40c980521d1c0e38505041e2fb45ba82370192219c43291d924462124000802d10423302064c20f019239a472086b10bde0752064c20f0d6a03240ea86ff1a8239620e3ce651d1a333472485cb041a114414641c580be1d2c2ee866d0d7644720d8c05f00521d2c0d885dd266a19b435086bb038a00146dd8cb11b5a33bc6e1821b0cdd071612b8d0b19461d1467f41b18052043c0cb81b11b7e3a3472686b50e8906c60cb80f7009200a412c86b31b7636b410d805b1e75065e0148cb104b23342087c6df1cd103de01480f7039236fa07bc25904ae343a02fc029074e0e5413693350b0900d60d580350802019201ac05f00ca00a43a58035000a388401d85d1041e03dc73585eb0d56065c425810f0836219c24091d90ce606c42ed8c8b1cdd065e0148005041e388401d825110924764433884b021d03de7108029000a1d2c3a386bb01ee331422c81c504a219c4afc955d090209e47378d85102e204c24f8196838b116435d8029000a00ec3a5874703a6212424087d300c219ac40982790bb6127c73781978e5e167a07bc08300520e9c29983950a4203da01ac05f00ca00a41d38533072a14840f88197006a1aec04180f7892e5262041c0cb26b500d622a8029006a370c107832d007a020c0408ded00d2373c69f4035806a00a417940358bd6115435a874b041e03dc20d81d50902219c8ec843704a219cc2ed80351eee2ca201ac5c5007647640d891ab006a1b9c68b419780ca017c0f884550b8a1ad4014874b074e14cc1ca8521032e125c13686730ce2176c35d81c704360cb42f5810f0b2a219c67781c51a2d0cb60148dc301ee344a0e3c32d19a9065e03281ab00be07c422a86b50e9614cc2948747032e071c1968cd50d76533c14b84a6865b00a4658820f007617143a585eb021e106c43384812356476401a84370362094433985db0dce33620e3c06500be07c422a86b5005214cc29485210a5e00bc10d81c7065a1aec6e1948923c90cb622a8a82838f01940d5819708aa1ad454186b50e8a086c01784550b8a1d2c35d8e510bd6043c20d886710d612048d591d9258a00d421b81b100f2094407e80570ce6176c00881a10a6614a4255808f038a35bc6ca804503b507162088a84832f11540148237032e36841078a06832f11542e286b500520e9c1ce8203173a1aec14e8b7d0502370c66a803b011104e697086f480bf06ac0328029074e14cc1ca85210e8e09bc24a81391c4236a47148e2d0d6a065c2e58259041e07145f58bed17ca254c5ba864d091633ec02f8237197a35040168e39109217b437c81c680bf089402f41c59c5207143c8405fa586375402f8d2e827306ac09c85210a66125401483a7072a09bc221832d0bda17c4425859f090e2f9412c8dc91a8236822cfce731a823772221c065035610060e28e7a865b14842998495109600a41968005090e29ea196c6b10b9200ec12c944e827300a47348dbf1d1a1ad401d85d1041e11541968139239a219c8ec81b105aa19d209cc5ed0be204e46a08de8865b004474680290e961d242f38ea3065a17a42f885bd034237a2196c0291b7e174401d91cd10ce46ac8ec80350dce06c2179c1c51b6507c60e28e248393096c67741ab80ca1d1c88e86bd1ab102160e4863080cb3a240428e9b05e601940148dcd03ee37dc200850a80cb01940428e9b1cba0bcc294852f03e2180411580c7065a13e42cf81ab0c9d07c603280851d36397417985290a5e07c427b85010b3e110c327d2b31339110e1a184428b3f397403280851d360bcc118844399c2114473b41f18a163a22063c7490e8e18043914065810a3a6c179874700ca13840638df7044e09ec6348ba0818f004472e80851d3601943a587490e8e07c475885ff018e16f44d084e10e921d1c42d40c7805237342eb85d31c7a031c75442bd853a1eca0f8cf6f1cb901960428e9b1cba0bcc15e81f11d6217d4032882b273a10048e58df6880314a4297859e80cb21d42218df700ca10046ce41f180220af40428e9b1cba0bcc0148dcd0e961d24294852f0bfe07c449b8b9f258216f475b85bf0bae38f4208882310ea37dc2cfc4011a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44d210cd5db144228a43288a2a80cb09e41fd82510596534403283e9259a09141e183a12afe0e74206821906060bfc0da8265066e538c0cf815325260ae465b86450d3a4a4c33b814d0a5614c40a785850c322e543838bb28c8b14ac29884f70b1e1d5230cd293029e18643818b14857332dc02a8cdb1d2e395c70a84530bde224435892530571186633b852b0a62332cacf81110a022ec45b78b928b0b2b345598ac71996521c0888501159514a62948ecb1fe205047cf45298a523af409f8fb08a5304f409d8ef2863f0a84196829a85970c7c1f4806522de0f0c8c482450a52455c0e08047059514a610c831f04d20c142ed83e9048a0f0c73886ea892b5444633431f80ca45c41f4916f048a0f0c8be826d037e0c7c2f580d32a850c7e1e1824504da0fa403292070bbe39c48c48505250a01c42a14219848a01941e183e904324674a6883aa84330fa40328045259a4b8a07bc0f7063e086410b8edc863f03dc819821b1da903de105958080cb0f0c1d1874900520c0403286190b0902f647c9159121d01961e183a300520c043a486eb0e960e8c1e1802906020fa420680650ef255742c7818903160bfc07986db006a111c1d385330a5214843a3852f0b7e1784909846f092a212403e80bd046a077490a80f72a6e13ec42b8645063e19dc42d88688c8b212c55a431fabaa332c41b831f244204645fe431f95ae2b6c8ee8ad880cb0f0c1d1802905fe0c043a583a70a661d2429083e90c8a058403280bb05420a6c15e831f29ed19161e1874707d210343bd83c3074600a417f80f306021d244318103007e1bac90985db0c8a08f4432486387d20f0c1d1802905fe03cc18087490a52219c08080e5031e1bac0c192130bb603dc43182970d81218e11a855710c5219e1e183a300520c043a488670dd521ae1509553019d219e1f483c3074600a418083a70a6616a490985db01ee219ca71802501a60262433c0290c8a08f44fe486581ee218e5bd8b7929262b1242dcd071c4a218c741485797fe2fe4a828adc90972c8ca498b20817b02f4abf9512909300d4988930908dd20ae0098009016d2086a2284a9022219dc665481d8baa46b240bc69d2509204e2ac86e090031b9c26d47ef8e361c5413b47d787b20da49d4879b003d1ece2ad853b0f2a35e234cd1770d3232ea257c2450536461c257826c8f53091405380d327f51e461b491a88f0f15a43bb83ed0ed91cd6a5a81728e570ecc1b48723a2fe539207fc54701fe255a38ec11929d91a6641d87ce83b31a6434a827680b300b40fd80591a460762133c26104ce0eaa37ec6010daa09da37dc59b25611ba622784b924962082370c53b0af51aae2b186aa8dbf15340f686df007102be21780af092d1b7e04d86471b211aae1f2915b114232843b080c10cee369a344c3b522c2076e8b488fa802300440ed42cb80220b2a337c0111c65195600896548c9f0044a16464d8022399a2f6c0111ab917ae00893648bd3004462f45e780222dca2e5c0111cf9171600891f48243004409045bd802257a22cfc0112bd9165600894368a0b0044aa444ab802237aa24fc0112961110e00894cc883700443f7441180224592067c011019d10060088ec88753004438e439d80222b4a1c4c01119cd0cde00883a8865b00449b0431f80220c7a189c01127cd0bf6008868885e70044a1d42db8022510216bc01124e50af6008926084ef00442de402580220092115c3c312c1072e02081ca832f14fc2ad965f0af60dfc7ee40c78a7e156c3704065808a4e2a01ac065260600d2044c18f02f2140202fc5452805013e0218434806b022402f80350e9214a43a3852f1126013a044c05f018e022466484531c89022602f80c7005233246d98de10b8e00b40448e60818f00d4014805f0c1a4192042c085018e2f243288bce818f19643298c36810b30e45e886551879020e026917280bf017c01a806500521d2c1d385330e920e5429080830456561c04293110d7e09bc13b82bd032e0b5c0639317092a0b6c0028e0305b239ba16dc2db05e6115c6fd82d91c690bce5cf8b750dca096475142db805236a46df8457090e2e5a16bc029074e0e541378b8516e2043c2288e4d04b236b213bc0112c06529a0cbc2bd005232e4658819704ee336215ec029057a32e41058cb0857b00a410682171b4902163a48065006a08acac38029074e14cc1ca85210e8e02142eb85d304de0af4311877d0ef6062c24a81090176031c07b8bd11796541456742bd8e9208acac380850bae174c3c382bd1c0a0b5c66c8e3508ae39ba16bc20b05b2280215ec029074e0e541378e7f04b22f1c5ba8c8b0416384a042c01100521d2c3a4808484570044014874b0e920e541d19213010b08ac2de8603010a08cc31840858c3a0212115c5b11a3907c63a581d58ba619aa0e4c3532add031e01480c71b4a371416d8d4a818f48fc16c82dd1aa5020e02f91f900ca00d40419303072a0e743a383a303920cf437b80c70256075488e86bd20a61df469e85d72426062c060833703e24bec6478b032a0a32320f8cb5515762cccae68b5283ab019429985290e8e1dec35e84a4839308ac03585290a5e487400684f70269020e0329303006a0e741d18083045647e419d4083806a0e741d1833f0106180c114947081070e9c1ca8029006a020c1368d3d00d2) (q (ReplayFast.packedGroup 6 0x4ec77a48bd87e6505a2cac3ef0b29099e0148266815f154c05745bb87ba16ea45cc3af117922be2a388b88e17152c3854869829e518a365c4550d951bf61cb9556824f1ed409341a5834a1bf2432c6b92331216e1e291a0866f0fdc19b45af87ce16ba0d0c3990341072e2ec81ca8ff7198471147e5805237321c4cde707111b661f795b28bdb05447ed4595aaa616522dec3f7297d049e30381268b6f12ac2f645a98742595a286c3f30b79110e2e995fc88030d6c89342f186b6418a0e9c5d3134906c601482f083570f9c5b341a387e6110a0d0c3a70801067e2b687ef0ed905de16786d8817b03042b5956a803b0914b004017937215ea007c8bf017a003c1e28b81002e0074323805502ee062c470864711de231c47a83bb018d00761e28b810346067c13680170166191c02a8177035606c40d1819f078a09b405981a1003a061433f95ef10b60ffc20588651bee09fc6a241b192d625dc42f8185122d06ae0d2819f003a0db48624177834606943a383ed0755005e47781a3033e0f14136809b1702191c47388ae801f22fc00781b11701003e05e88bf119606ac1e881d30c8e199c46181a1001e005c0cf82ab11de234c45d83b50a921d4c0bb889f0f3a0ff41a38081046506ae0d581d391860abc47441ab8c8e199c4698055034606940d583ab03630f343fd41ab8e8e00d443488c302ef0aac47788bb076a152431387532b96227c1a38e1e817b05dc45f81a3033e02f40aa81ab131e06c43e4889f16ee191c8ab897b2b9a26320d8c54d0346067c4a48db1013645ec4bd41ab84f2068400781a3033e23041e287df124200d41369277088e120424981b10342067c0d581571b42074c6ea41ab9b5a074c70e40bd917e06840d1819f03560fa42a188c1078a1f7c3a3892104da16dc2d481a10d26036c33580b3017906ae4658177917e0da43f285b70b52068c0cf88af079a2e0413680b30cd605dc2db85a9115e0f345c081a3033e09b4059866b0356191c1f783f50a1a233c1da89bf10be261a286c9271246247447d85490a1a203246ac3f70755233e0d0945b0c8a20344d589bf22be1524b0646458c8a516a464cd2d19411e663cc81f7041a3b8a432c865004123061f48864916b140c27e486987b20f544bb48678ad21dba0fecee503fa3c2a431c679199506c61e281f50342150c1f48b8110ca3e040d8485b834a067c1e482fe9093026c8e847fb915e1f9646b950511dd0b2e1b782ca8e470c041aa82fe83db00e412d81ec8ddb15a4a0a46459016456c45083588c3314fc1da8361127620522e0d1a729f10e1e4248387232d16ee08b94ee8b630ecc3914359994255849ff412f9e3a402c09d8fc681970d64065812f11690ede2ae87ec825f0d64097834707ae235c9f988ee86b30084465428188ce08c4232425387964c7a065c021034650948e080ca838f042c98f41ab87ee05de0d081a317cd04beb0195cb0042003c00b80810c4e032e46588bf056a23a2010c0cb07da23d42dd80cb07da0f9c2d8872504a6071c1f483eb07a2068400b802106b20dcc09781ab0ac60edc4988703022e3fa413f828102ed0ede0d0819f0e06045c7f181f71fd10d6606585bb07da0f9c2d8872504a60fa40d085c106b20edc484892c86b306840cf89310e060d6484481f720711706b0181c710ce032c1f685b107d20fac2db800f002e007406e80810c4e2642129c0cb07ce23220e3c0cb07d622d40e380cb07da23d20e3c85b01960fa412981c6876f0a9445d425381960f9c1e888c90e86052c46388bf0e061fea0e3c94707ce0fa44b589690e86052c08b81c70f9a55da0e3c3e707d225ac1a682c3076e0f443fa82530fc9043e14282811f05032e2e080cb038e043c2d485bb0dda1d1c0cf885b118e371401a8eb703521dec20586451175043e06585a90b761704376810f10b63ada087c1c7019616a42e085b70ef219b4431861913761acc08748638b5216ec376885b1d4518662d485bb0dda067c329886304b237120e3c0cb0b5216ec2e086ed0b6e186475b81c70ef219b44af8ea30d6639ba0e3c19f019616a42dd85c10dda18646e281a11be207dc49689630e8e259475b8035129625743bd853f0ab6189c40a95cb112a0dc445091111299032e2e0839501960dcc90640cb8b820e5490688690b820db40e385c101961d1c47a40cb8b761d1c2d887250b5218ac0d0819f019637dc0fb8dcc819716dc2d481a10346067c35e80cb053a23046e18da11b920a04381896a918306840fb8df51bd21c0c12c894c90d317041ca81b110ce48340e3c36d038d219e1b995ca838f0e5490689330b761d1c2d88725128a1c0c2058eb8836306840cf81c7036236ea2e0c8670b82258c1e388ff0786252cae689588b83219c20483c710d223040cf825b0b8123060078b1690cf068c0d28867075521a602a88692311215e42b890691274084101906a912340d412b8f4a90d30f1c1e188af11de231c2a6958516ed219e0078017003a053405a803690cb068c0d283c517024b2c1d5486392fe1b944dd485b91de1b944634857841a07dc776484b8586465a424cd79113e1e74a5946458c4e572a30cc94b0dca258a2c2c71f084d14c61f78245054205341e683ab059a0b3c25780a7015a0092295c1b704650cde3488770859707748f542b995561c0c53142658e62) (ReplayFast.packedGroup 6 0x7b64eb8a25003e2a8c1a88a71056a2a840f6855d153e0c36376904083db15341eb82b51542007c1538a3b0d221d041de814b12be0ac48ad8a0d02ea05cc060893d283a08fc530843f061a07b21a8c9d7144a2a8c1a88a25154618d4545801f0aba2a7c2a7920929ea1a54550865311ce026cb0a8d9086a3275c00f831515420aa451d8351153e0d763bb91b286a320cc44e882d0a4d0c56a7a801e8607103c1e0854d26ee057470080e100621eaa0e4c3c3058e3484499401f95460724527801f14762a9446488951af22a520e4c01f14762a944648563039228941538a71154621344af89d7031624a454f41c9803e28ec5528aa303922a841569401055e19e450688a514e2332c0da851513ae0c0c08b8a608607178c12ac18b0ef5072600f8a3b154a232444a880b07ca07244eb952f1516152412a8a71076a0aac1fe960d27a228341a3932484ab2a9400f8a3b119221342b1818b0af62a7a0e4c3c9003e28ec55288c9112a1f044a4937716ee192c04d80f30c8e1b6c13993c1073e283418182ab129629c200fcaa5154607245128255149e0efc00f856306a229c41588a0d06c20c5432281dd14c10d46527818b153e14fc49c4255803e095455082b514e2256449b42558ac6095453882b1141a0c545308349858e0dbc9bc425592ae2a7c29f893083932a8c5528255149e0eec00f834914e2072412283e507de5784aea8a0d10160d741fe434992b624da12ac01f079a05342b1894f14e20c5453095e104aa283415b8aa0862b0ed4888879b2831095612283ef22e24564738892103d20c4a0e4c1c914c1007e55189d7125629c41d9856307ca0954512824506a2293c45587610cee0c548c693c7071a007caea880a862b0f943e6880d19420ff4060834905420fbc530425593ae24ac53883b307ca1d0c0a582b112be28348ad88a106b207745308d05062a2ddc12a843e86a30ecc2b183e5079225348c68a0d114a1f34406875f2aee0ff437b8111068e0d449278a609257275c551892b2b36293a4afc54d0f8222545d78b769257567c512892b153e255c55082b310be2834a088a609257252c1e183e91256213442790952ba925762bb8ed8927320548af893892b714fc1f482452baa56524acc94f144a066444a915f22b624cca288a6092af0f0c3bc894b234124c61f294332c76597c4988a6092a705b493c494f80ca252e1b6894a929b0f2412281b522fa1a3404d864711ce2a8a4a5c85f14c125164a28aa2928f0abc51d494587ae0da49f98a949277061c4eb4939949e566c4eb880d109e574c1db8a71126f062c54f49338f9a2294692957712631bdc496c1110b2524ae2ad89298dc22a52493c369002d104e1f9871f0fe1103e207841292471c7c2c945e18bc210ca48fc695001d092e1258120869f0db403242e385860d3c171491d88ea52823f8c5710fe1246e0bc84a8921715bc0a68475272214dc05788f1899a10421c3c35f070d23362b782f3030522de3b0875f0cee1bdc48548b1875e1b9c48e83fc8f931c7c2804413916223c43e48413116e2332480c3f90e3e515a3f8c76d0ee21a3c3c14337866e1e0a20ac4cd0246040492d44138aba052c20984150e8214fc3f8884f0fd9170629f85c1102922de0c288b691c7074418e47c98f92238a46cc0fd123520fe079892e8e171b8c38547c99202103e207841511b2151c07d84d9107e1f2468c88f0920322c40c588cd9202233248ecf4109b9246e37384dc923311d49c2491780924b4248ac56701b61bd2489c78b20924c7a480c8d9120223c207fc6e701fd24461c08400921f128c9d094450996133435e8465095610c4208490da7625392410c821018205d497d87d10dee22a4a60890ba6ce5282484c369120f0ed4a2d490586d24fca481c65116ed240620784150dc6151491c896e89bf0f0c93244dd89ba144c26f48ff82c2584408548938ae24f2a412c825112523f612f81b091f3033c0c148f7858e0dbc9c393d300490e3e122838f059a09bc8c38047004923d61b585b49193456c45088c891e70fbca0948ef9af2017c44e8517105a1b82230c04308c245ca14cc045053123ae29f92d521f10816100820d204d07e60fc8ef503f640c20fcc1f9040a3b6a472c5672651067e31d957c801f003c0cf41d9801e07623f7c00f0fdd14c6007853082a7003c0a948b3801e22ca008c00f002119be007866e8c9f003c32745b7801e16da465c00f283517a600785e89177003c72345c5801e1712090c00f02411436007850c8b3f003c2cf4505801e1412255c00f0955127e007849e8347003c0d1441b801e106a208c00f0821033e00780ce8753003c1d44389801e0e22189c00f06250bf600782fc85e7003c17942db801e0b6a13bc00f04ed0096007802484170834777402184023b82007c021001d032e0ff820b1da5003e065800f0562232a065c8bb11ca032a474c34b17e1008601088e584a2003a470c1d11fd51bce29e86f291bf507c5db912508b23c5246dc3c924f9235e088952690cf0fdc43348d383721a32467c6c50c761b1a020c23b008208d219ac335065e0eaa003c05d0116001a463c2cd280d1e86154921e80f31144937402d805a1e8403c488b8a7e1b94445881491870034004813481e30ca419080f08f631ec41dc48c18f9a456c8af884d2c1a1acc2be48bf9f66))) (q (ReplayFast.packedGroup 6 0xf34241c51b090511ae2d08601087611aa28dc0ad018215dc4528e4b0a42064c27e8415019e26aa241c577032615bc0bc841509f214740b58103082101860608577114a392c03080ad0a42146c0b081931c9615bc24188eb91e21402241c8ef0dee13ac241882f019e48bc4754521822225fc0b889eb13f214644fd451b8aee018405688f880c3229472583cd0aee1484030816b0326147428d817911de25ec5378a77131e291a477ca9d14ae03f447740618aee064c4c48cfd00c123be5588a9d11de295a030c577032615bc4c48521114a392c1e684830dee140429684cb099a24fc8f4803f00960184aba92fd0c4216da030c27100c25282290c8a51c960f342bb89a902d6064c28e851b02f21054280852113571bdc24149a98202040c2bb84110325269e16383448907269453c8ab1153a1b8c1b48482934b20bca1e8a328cc319a433082769303260401249a38cea495c89d48a5914a4e424d0ca7915622a743448a68932b14fc29d8a9a91d729e453b8a5911d6291a452c8a50aee3cd44c489950166154c287898a914b15dc0c98553114a00a448548a58aee22944c4c179032522964ca8577032615bc79a80b30aa60f340a688a51342042c26689890a02477c9f7891c934302cc2a9842f236d265679a85770326497c080841091f3064c20a84108f3f125c3cf849a8c9b0b1c390864c8a430f340b58521029a0b2447c897522e206fc4ca8270933b1b8c26d499b9f86401c09e90c285db00a41764999a1d21b2c5c790de932b0e6cb23499387b20f8ca13499182520bcc16b809892ff029c4bf498d931a104249fc51d099a24fa47cc3f511f1263e07e88ee9317262c4c6c4cd0945262e8f491b6931319043fd4987825205e4179898185ae47c24bfc0ad05e525d6122897480b3174402c497b8a021bdc4174979899614024bbc0ad036e09c24bac3cd28b925b62d184a292d7132c9584969a7f600924a6c0a71299259e6388c6b1af230b24b2c9e711d627a24b1c53d13ee12d486385a6869727e44f8834b13d1258613682710ba63f3a425ca5d14960d361a6884a9133104409482f305ae2262105c20b2051257e1b9950892bb0bdc20782fd0539256e00a80090215256609d8fb692af542c95249538dce1cfa4a7c0bb1ead22c61af80fd116125360568024929702a4090494781fa050a4a2c6e701fa376a49ec6d301da134249dc36f036a0b1c6eb85b927a651fc123810100490cc619886d52ab524e629b86d709a124de3ba940c90071d1c23a84270ae2141c29b478f8f1e200a498c3bf0629237634986c311ba1b12495c087040d103e3a491ec800f103c0034803881e200a3f9c40f0fe51e3e207878e925336449ea91d091bb191c02a85d3078a216c12292850a86197c11386031d1e09dc3a482f691830fcc455c773265921ae1a99558859309141e683f5029e379c73894d505fa0a844358101259a0b242979022914b02cc9dc489988fa531241fc83f26ed20061b986c88fdb0d9444547cb8f86457c690894925be2dda3d5c2c71a4107261b681c88f3702cc8d1476183ba1d823cac1dd06e21d863e580c123ad1d7e0da917d02c208aa391c53f135e0eda37ec53f06a1149e371902f22990d862c990a30b5d0d2e1ad914883db0c4c1c740c5a2c2462c87c401f954607b400f89f3030e0312181c0fd1001031654f8303018a29c455183610a4e0d2c51d452795420c0c0628a71003e27cc81f852686970314538830306c20d2a181c01f13e60c0c552855b153e061c4eb80c514e20f643958a948d230f240da82c70e45031600f89f3018a06144eb4619878a49f41b683a903824162293c2b514490c0e00f89f306062a7c062893a861b19dc8dd4303861a2a94551801f13e60c0c53883b506c22a846a48a8b2ace251a1b0c01f13e60fe429f89b311262b2452743518f2a2052186caa3060614645384303861a0c0a18ad161234e1b82186c01f030a27ca075c0eb0fbe1bf403981348607275c551831522be192c3718a9485070f0c163836d0505007e00f855d153e031418189d6818b0314551401f9546007c54f81ed060725140c58a7083db275c062d5051529007e551830313ae05340628a3b0a7e07b400f8747076e4fb44278a6122be45c440a8a4e860707b455180c51476007c29f830314e20f5c1868aa1118205d406095a4861b0c0c53883d7018a28ec0f6801f0d2239e40608f710a4d0c0e0628a3b03da0f148c68314818b0314538834b0606031606289d707c214fc1db963b109a04448ad801f03da0f340a6853f24220edc530884f10a2457c3cb8815149e49f42c982c711a20db412382490dee0ea4a9485c5152a078c9f5836b141903160628a71061a0d2e1578aa0861b0314181ca71061a007c30c834b149d03161f0830d03da094400f88dd0eea2a841b0915b02ea05cc06280c306060c56427892886071f0c8af8302861b007c186831515420d441578a7086a314fc4a981ed079a0c54550801f07da0ab42068a0d06e20d4218ac31512b90d86426889883db07b4551430da36628ea0f6ca2503da29c418682b515410c361b08a9f03da29c4512830d003d0d8651281ed14e2007c15a8aa106c228ec1fb86191366293a293c84d0fd90d860f68a71054e28920f6c1ed03162a7c2ae831515422894551853f0f2a06621a8d3ed14c1) (q (ReplayFast.packedGroup 6 0x485c2d6917d2c3d20d626587248c9b1d5420183c5106a23c40c78333866619343bd48f191e211ac41a48f1906a1d5420183c50a1e23c41998b8e91e304ac4bd4835910a1c6c0c7891d08ea02cc2a98f9525d61deca8f8497047620d427e471b91e2143c5c6464dac9a1c7c59995f506810cce0379477251a528c20789fd04da099c199859f0ef511ae3aa812b030a15bc20180d708d6127c26688c70946140408493110e321b240e9864c88d704ac2b78403078a00340db821d0466187c3128b711166103c19693cd0ef5028623593110ad6588c050928d00e22b24119861f0c4a097c4de83ab2c361402050c93f0a021dec3d2871b04761894050446b894613f43d2846b04762d9c11948f1910a23c2050c77b151606d44de85012c360282478c1850ade2dcc201849f01ae13345b78501036a06e43d292eb021208eca039155034902e62b58b9100e201bc5648afb017223c25c8cadb2556181c57d4b8f8a1e2e344bdc97b0ef52e3644284fd170b1e9411d860111e12e0e38f877a90df00f400481b710de2e06138962915152df60968b2296f700240db8adb043a180c1194b79a94a23c25bac00b0a564ae25b9c009036e2dba5b8c39f04920cfc38c827692d715ac9e6871f12d607620bbc4cb02ed2dbe10e82330c3e47225b3c625036a26f2295c52b119902ae05880aa96ab0d0419f822323ed2d4e94a821c8a574f842954b338ada1c7c2808593127d1f262b58f3d0952166c28087c90e422982594c56b0952166c9758500815702ac0598a949647331c0c78b17929a058458ac125118d2b6e8e488f088f715ac25484a726ce11ec56d41778e3205da581c443267923c611d88f104652bee11d82330bb2414a575c2372b7e472256dc60524e12b6627e84cb25012b5e26682d713ad05962aa80b724ea0592569d58f031d22968d188a504dd2b3ead58272959b5534867495992b23fe2565d60f2b212b26038806904752b1e0db8234958b4b6c13b4abb9efa09b2552c5a11ee52a8e2058026954309148ef84af23e206dc96d8024953f05448ea4a95831e100c4664a8b9fce09c2541c1b520b245f253dc82b26b507aea0293bb03d6502ca254a719e3a080484f447f8492009423f8098833f27f4139819f0cd52986320869e83ff07fc7774a4fa51a01bc27e4a3b84da27f44c24a25ac4659340854a0da9c64d7a4fec2730bbe09b24f9d09b04023c524ebc52f2bca0eaa4e0c53329410266012894d013126fe29f853d183d26f626595e526ae09da19ac12505ae0cd24ddc6232bed26e64ad91c4936f2bec63b8d19190517ee2fd86e0936b1194021846c935f15b4a0649ad8bee106a4d5c4ab265126a61e983d51461268603193a3113126361e48e0a9317145c37049898cc2393a4c3c41d0931260607d8c9492f71c7c27e490ba77e09c2478c5d90c51235631186c0914b011c93b48998ad6243c17980d11f09222e021919a8d474494351912890972a7454c85731471208e20885b48bef0544a9a45e988ea129467881d8804f009cab145b5930202ac01241f383e6275407c8a4c886311b423385d70875070e3a3824511a901864bd8f34804f15dc0c9802700c2514c2bb83f91366070a013c577004e064a0fcc369278902869ab87ee804f01843a385770142143c01380518aa6242a013c061004e167406b8051129a10540fc405180c2009c2ce80d101ae01442f481f980c215dc0b3871f038718dc92b85f680a301842bb80270142059c38f859d01ae40fc94484eb0e2a1bdc2b68747029a01440b185370942335a028c5770a1e0f343c180bf03b2070c218805108c601f41bd827104da155c1cd9059140216d44458a128143009c030859d01ae229405084a3099a2532050c06109fa1c7c2ce83cd09461474266898d02d607e40818447014120664f889f90b1b1a244f4408b9522212c54440278aee064c030802709e615dc0b34027804e111c04580e500c215dc40c871f032607e612883f9207e22649f08103007e012c02683770c6e420c81890ab216a3bd40fc858c903301842bb819302cf0fe43f84027811601849cb80e50aee064c1fc903f025622649f080270206012c02683770c6e420c85590b51dea17f40fc931a81430ddc31b84b12175022e030857711e226243c1808b09e6389a045c0610aee23c428e898725621c7c223815504a21e0c671910b13464a1c8f78167110a105484f83f911323d747c98819004e022c0508822930f15dc4788f3500c2143c4c389898d1e147a4c3c5770f0612c489148f1879a23c40b547898aba1e224bdc553016611d43cf47c98ada1f2244cc899093d18de1b48636914b15dc3c18c1107f215b43a3814d0aa602cc79a88a5131611d49014979825a0494012402da44600b247cc1b522ad229620a88a490eb1ed44d3467d84e609c412381c1037e09dc17989788c6f0d6c4c345f7a07e0fe43f8871f27c20ddc33a875709c225ec86590870f061d9428786a111f2436c22390b721aa18dc2fb867d10e9261e1b28c2892f70be41bb90dc91f30fe432f86650fde003c35d8e2e914b497c4c3849e8a4327c46bc89e68a3752cc52a448394de29dc6bc8a4680c3018445285771c96120c663819289072684a198a590a32299a030c061079a120c2904061a4d2146c030852091e325fc0c945218aee1dfc4d1451b80c2) (ReplayFast.packedGroup 6 0x15b45bc823a8143009c1e28577024602841f383710172047c03887a729464a345ce841913fa103c19688c70ef5047e0cf806924b24a344fe811e833f08cc0dc811f83c61dea05cc027078a02841b883e70aee02e413f807d00f61d54591811f044209b41cf83a7066a2e0c19f411f878a0dc41f3807b164601f45c081b9033e1c8419e811f059a25a20cfc56b03ca09dc124819e84ff15dc10ec50f08f5079638c95e283c715ac9e6871703b102e601380a10aee02e40f181e516a61894111821d04e73dd4188421d8ad60f149e681d912c2132c5c841e38aee028405c81e5004e078c316877b078a0dc41f3871f0c5225842e98b7d16a9078e01a8577014202e40f181e5004e0f141b883e7024608740dc81b708320cd45b88b93075609dc166847f031d02e601380a106e208cc11d81b9036e02e41b8823b0c3e08cc0dc856b1e7a12a42cd8f7514c21d9438b859e8173009c1f3857723260cf408f8341059a2df409689688143048c01383c504e6588c05080710f4e528c9468b9d239210648be85ad05a6100c13340a18142009c139812300d22a8c2b5827e81432a8c11981b50172048c13980c11546009c2bb962b1c96289429480a107a20fb4a30926b0c7a27944b189ee814358acb2683c50eaa02840c7427f878a528c58192aa8173048c1398aa3017109ce139827f10ba12a213fc27305162a8c09180270aee1dec0c7875508060f143a3807b1e7a11ec3ad8463238a471c13f823488d70ba4698826e851709cc091828a862315ac2548f3d0b362982139c027080609cc2b584b084ff4eac0b54273804e2a8c11981b508d62dcc223812303ea12a43ad8b0325d60444948867524ae09cc13f8faf210e0504776427f84fe09f46dc8f9706223e1a13fcf8b221e09fc3598a3e84e709cc7c7827f213111ae55180270ad6100c23584b19eea3cf42cd84a90c82533c72988a488d72bec254428baae22ca2139ca3713ca1bcc5184123804e0f142bb83eb04e60dc409589bd004e09cc0958371024615dc235850f09624f22139c123004e0fac2b7814f078a15dc551818502f20a2c93b852b0d6209cc13689fd22fa00a42aa82668c7b2abc25a8a928aab19ac2d9863d05a615542fb46b180d202041cf82d7099a501c28084a302121e9423193228a5715dc013812315461c6a145c28b00fa25ea145cb73127d05960db877b27c221bc1194123804e15dc09183eb0ade060c0c2840b198e053c1e2877b0e8e0eac1458a95132211f41518b0315fe275c0b2428b85162dd2091c02707d6102c1e285770ade060c091812905ae091c663877b10de14aa342c21b04024282327c9211c6d0e7679a80b31475087eaf3821f01b6063c79a80b323be00a454f841a843f0dcc1e282452bce46441f492850fbe0e74303821f25b62e5413b45cba5e636020f8c24529c607c227fc3c5048a2e4c1f483ab05ee172c2a189fd0a0907c61228a0d157500b649081f119c23a6c72e87e50436016c01684fe87370364069885b07d209145cc921b29aa0e6c32745cb831e02b44a685cb059a0de224bc685001d022648e84750ad601a41e294972a1a4d7c7be8185085e125c24c8b9501111a7e3589128811319a428e891f0d3e1814044475f86e654943af4835906a13f2173c1bf05ce0bd4a038410975315ac8278caa9743084c78f4b9f8c4609da31dc63b0bfe1ae434f45db8bb60c1a5ced217251a09b25cdcfc3200e04ec78a4b9992420f1471b840c972f49240b093d8801f0fb40074b958492469248fc3ed123d2e4638c8b9097270f9c2074b9196fa14025c7d3ed14c92dbe0f582f9299d2b163fd82450ad62a843bd93cd0b792a8612291912bce0784562841a83db079c0f68419075522962b687650a0112be1f483c5250a1f7c25781e7164514c63ef81e70a6116d612283c511490e763ef93f70b6902ae1f48245078a4a14055818302522a84aa142cf87d22dbc4908245073a38dc1e283ab13ae0b3a1cecb6f234602c412283e902a20e74349877a96df199c3bd4b678d262dbc0699284859f15ac16780d9238e140436a928116ce150a5c6c6471a192e163aa818f0f521dec5b7c56b07d209141e2869329424a142a189c10a5a03641d581ed238e2d9c36a8500859f15ac94287df0d36585c9a4850083db0b3c0f481ec96cf471ca7f8500928f0d6c4a34b338e3e16ba3dec7470f7926463418123119a11f44c84ae58ba65672182d3711efa0c1246ad01b28ce0b1ca3f48c78ada4f323f3c46d08ce1f262eb8c408eb73dd43e446338c661d1c034840b1efa1d6c23185568f931f24594475b80d2100c3aa863f26be3df49d084fd1aee09c231fc1792c9a0f14442947700de137ca51928d274d18ce3da92548a2f16943194333998e5124466428b836e51ea11fc3c50665056603e80270eea15bc1e2849f121e133416688c708be140419d80f30212592437b87190e42073c1108daf0b6e0c4c13786db24f6235424c823f0cee026c0ac855b28621d6a0acd6490516145c2bd884d109e1f9c3e1815916222c4c572863f06290a2e145815924421f149f48c9e85172c445898ae509b620dc41d87e7113652bc14549bd958e127c16689bc958f06dc01e826d073e26f6950877a92f701a404081b7007a09c4221897b28da50e24bdcac7232650e249fcb85287123c6b118adb251a)))) (q (q (ReplayFast.packedGroup 6 0x7920c1c19f0306265493588ef040215ec426884f22be23240ff4183801e009c0c2811e82b350cc4f4400f8aee060c0c780270806102c0dc8159033e0f140e2800f11aa525c2b58f3d0b3654e4280806d297254da0e2c5770306063c0138403081626540cf926b0af6213445081b902b2003c46a9497060a01b4a5c80b90442018e33b84a8801f06e4031800e817302e44fd4183804e0fac2b7814f0372056400783c508160614b2c81830d7e074c49081c52a76207417786eb26ae0eac26582470a0219f4abf82f2838b009c00781590372102c1f5856f038a018a0c1c02708160fac0078063293e15bc0c1822504f90716a3a8304837326540cf88ef0ab6495c2bd81c5109a213c450915f037208843ac81ff28c20a14100ca411472263c51741ff8a4227e20dcc02724ae19d40ac819f0aee102c0c29659037207cc08481ff0a1e3ed423182171d8105660ac8027001e0f142bb840b031e08b410086bf278205844c64201836a063c364823500da2e74100953b2a2e0b1c59182ff22fa091c2e24201836a1b24100823500da19540538a82845b15dc0ac818f001e009c4ca819f24d615ec4288797109a22840fa86a107f60944477867524ae071411082730c1a1afc31186270e7e25dc28782650872447c87982bf0b92121c11687ea84e7009c4ca8159033e49ac2bd884d114223bc1108677081615ac9558ac90951088683993ff07c627920ffc99511de19d40f9810924ae3ed47e48733038b50f40cb8a4082b3009c007819f0aee07fc28786270442111c2b781f50d420fec12884e1081606140e2806300fa056442e946d095222144754159804e0fac007812b198e03040ac41c58cea07cc08492571f7a3f2415f85ef038a1fa2110c447004e13840fa89950816061411a81b511de19d40f9810924ae50cc7d78db51f7907fe013840b030a06e40da806303fe01b411489a10102080601f85b929a507fe01381850372018c20581ff13761afc30e85b709964f044c6803d242a128a0ffc40b030a08d40da81b98cea07cc08492571f89067e01394f5001d06060c0908b04023bea0c0c21703fd02260f5856b26a20ca4280400f804e003c04481eb07ce08841e2840d004e003c04481eb07ce15ac2bb875504420f149a8836d06520c8408f850126ae06142978b6f05ee1e9c2d14089833e088401383c5132a022420683ed07d60f9c0f182ad041902262bb800f0442067c145850f004e0ffc0c081b901124e420dcc00f04420a2c2bb850f08c615ac013831103723df4034806b0952166ca6d8272837326540dc82e700e22a6455685e3131e294a188c9950ad60884007802705f21dbc48f8379038206e41738a99155a0834a82818513b50b9e25a82ad146d083653293ed13ed06e684b80048303009c1ff8577001e08840cf828b0a1e1d540c0891d272206e43dd929d2976127423489850fb2411479a863f05ce063a0dcc9f3123a11d41a3856b05f21db4a8f891f0d2a0de438a86690382232ca23860d03721acc791820d20fd06e654c8aad0a4e276a0c0c02707fe15dc0078221033e15ac3aa8311030200a40dc85d90f7612a49b494a10c7e4e020dcc02707fe003c110819f06220604443857725fa0a2a0c0c577001e08840cf89950ad61d54013849d037218343dd855b030212a488e94a10af601c431f852d10a2178c280879724ae54ca188c3ff0ad60f1417c876d0ede0de448f81c1093a2b9440e8f81172d0a2e53889a3213e07dc101907522623df40e08069188212a213fc043087508fe03484a880e318f4a198071096a2972112ccc729960cca110c5770ef615ac007822103d64f343da860723fe1d6a110c0270ad6067c11084030816003c2bb8225047e118c319875b04fb41bc2ab423f8c6611ea112d4c3294a18ac2ec81d30baa495c42b419f801e009c4ff8a0b0a76067c5099505131e2714500818513c20f849f6963b1406044449142218aee009c205800f0c62021c2879047140e284425b8613223107961f18a308373290c1568aae833f28444ff8a15024719e43c940b9a7da29a2038ca6528662aba007c577004e01c40cf800f004e0f1403895b5030a15dc0508122801f003c0138071030a588c0a68577014215ac1e295b50e8e0fb43b6876f0d2a1e94b0d87ef075606e492c82370c4a02e20f1c9e51462217c5214123932a048a007c00f004e15dc038819f8142047e08481f30cea495c7e9400f804e01c41e2800f081a0fb40cf400f80e2047c007819f804e01c40c2857701424e441e295b51c96048e93588ef0af650cc1a5884d119228c2007c577004e02842b5844704a20fb43b78695001e16fc0dc81f50cea495c8408f99222a0a3413e8f27044a429208fc071004e15dc05080b98aee143c4d140a1878a1d7c4af4071804e15dc050811f00e20f9c1b88755017208fc0c740b9878a0f9c1b8864d02f226f2038c071023e02840138577078a048c034819f2c464964946818f22fa02e20cfc123110a01f42b7891d08224baca74412388161932038c11f0142009c2bb80710246593497083710c99048e1e283710c9a01a45638080817323fc79a4071823e01c40138577081622144bd4071806a047c01383c50aee102c2018b7b017201c43d28adb20d2180c47888010ade05e456b85008173100c20580b90ef5047e9c880a08173) (q (ReplayFast.packedGroup 6 0x174013827305522a3a0ffd5051511009e01394f500ba2a4c2ad802700ba07fc2bd8185109a0c844f743418ab60c545ab41ff804e01740ff433d9b622f220ffd4f504e62a4c4e9855b0af6213c3e181fe850704ac2c942659526274c2ad865d2b3615ec1418a4a83ff214c54441ed86e608ea02ec0270a7a017425a833d04a207b455681130c6a22744ed882d068206144fb41ed867a14f401381ff148218d417089c922be07b40c289e483ff0cf4128853d004e07fca7a8ab1066618d444e89df105a0d040c289fa83ff0cf429e82650ad60f8c839943d00c650cc33b86f713f207fc53343418aba15ea19ec05d096a14f4013800f142e28a4a7a8a2d07c615ac0079073287a018ca1986770dee278c0ff8a1a866b1dd417c4221a5ae2b0a02ec05d066a0884520405d866a01740078bbf17821944288884f22be48ac3718bbc866b01740078219040208841548aac865f061486442218b860b82100c00f14561444427915f24561b8c5114113955a0b84514405d80ba003c013811329ea170c1974113801e01743ab820114810386288884f0f860d02061ca1b108e299a02ec05d004e53d419a405d804e53d4288884f22be20e442688a122b6003c29e802724d60ccca1e82210dee1c0c2f9867b033e0cf442389f911da590c65086f9022201740898a9b0186164c0708a54867b28ac4f194092c8624b450c4335830a144442787c3001e14f4182855b287a1bdc08783350256164c19e83419a9a211c4ee433d938e135450c43359436299c31a89cc833f067c1708a1a86672ac41708a2c865f309c1708bc2865b1994727428d8b8e114c14643298c0e47fa190c8a122b615aca1195771a4a14b446b431193b63534514430593be21cc51642fb9cea272217bc9df013e28b2179ca2d05522aba177c3cd0739026616b809885db0f3449d42e78eea125a171c2fb05d90b3e3bc88dc85970f9c26f42bf865e585a145c00f003d0a16034935e843f091460d415387de0b2a055c35b2bd500ce1e48152805b07dc0194027815600b40139544805b087c01680ab050a14f4a29868f095203044518818805b02ac10f802d050b14f4007827d2c322b7c2ad892684fb0f541ec8a42844b14fc1124273801e2882116c36907ae14fc1da8016844b0ed4493421d86be0ebc00b41ed8aba48b2055cfdf044a02ac5a8857b109a27ac10e8a78815708940f68577082608b434784a901823f7c05589ea845b3f7c11684b516924fb4621422d971e2d32112c22d001e29e42ad822514ee2874132c3bf0cb2031a116c02d043f003ca45421d87ca0872055d3ed01565182016c577082600b45f8421d8ad6456c450817502e6030408884a90b3619dc3b1850080c7518483980c100c507fe0958caa81c3236421184210f1d001e070800683db483c00781ed148207fc100ca17146e594c52141ff8aee104c0f6800f040226a40ff41ed840208741da83d503d90876100800f2c0908065198fdf0aee003c100877f043a065453c855b07c610ac2b9857d0dee213c8af8a75043e08966388bdf126231aa10fc21f108e29da10fccc701ae034409583f1001e2f8c5f094090dc62f14915841511ee269c32389730d8d087652c810f14f108060078577082600b45f8948e83ff285c1d881ec83e3027c50e41ed86d2223a0dcd4ab1369043e2ad88ac81570f846014071aaca18aa016c02d0aee3424038402d8aee064c1bb802d0aee003c038877f0ad61a3c71791550fde1884360844306c501c62bb8782805b15dc0c980710aee3424038802d0d7a02ac2bb850f274100b608780d70156003c2bb802d0f4a50e2087c577015616743bf40ab910a01c42bb929b0efd01c62bb80710a1e13f497593a080e315dc442821c805b0ddc1b18235209608ea007c027001e01c41e283e9081a09142bb802d021e56d4055410f8aee009c00783c507d201c4206802d048a0f14087839d15a5043e1f48245078a087a055c39d1596063a016c027001e01c42bb802d135e1d54a328b66805b009c00780710aee02ac3aa83e9078a091420784af081a56d40f884e12c1e034c06c84ff006a111c01640ab804e003c03885770eaa02ac06d818f0736003c03880db018246cc72581b9033e4a2c4b240ab80e2003c8d980270aee091408780a12b1e392c05580b8821f01c400791b3021e392c05581b8821f009c1e2800f00e20fa420691b3068e061467e96490222043c0f9855b0de215ea0acc24503d901c60138071001e1dd42bb9465170902ae0078027250a19dc5f78158811701545c694d080e3009c00782450aee022c032836d06e6564cac782cf1c9601c40ff80b88117009c0078577011602ac5c241ff99660562055c08b0ad6009c0078577030a036cb0791bb01565924087867700e214442c1884f148a297cae889cc8117009c00783e9048a0f142bb91c32b4a1a742c280c10a862b144ca9257041a07fc25a808a83ff2654288884f22be07fc3c4837f07ba1d4453341eb9562079628a89de83c72904a048a2e838b279ca0489f8837327ec558872314ad067e4fc81839562217c533410f953a295c4ef82e314d1003e007819f004e15dc0c180a10bc607144ca81e3017205640dc81eb28c241cc060810e838b009c00781852c92060c2f1856f033e32bc0dc90732cbe19dc37b84a9294222149c041b987be) (ReplayFast.packedGroup 6 0xf24163814d0756091c9ab836d28fe186432a859300e647aa2bec1c50a560db41e48017058e14f42ac857b109e53ec8af857d139227744ed8651055a1d3499389c48afb14f42ac857b109e20e43e1884d07921f2c06a8a9a8aab156429e8b7f00c60dfc5208d49147d071600b853d004e15540f581c50a56030e2ac857b109e20e40618a46838b1d1c298801f018215642bd884d109e456c8af8db7030a0712075c017004e03ac00f457986ca291a2aac53d004e07ac2aa801f0ab215ec4278839148e14f4061c0c314dd155629e8185004e007c27fc5590af6213c8af81c500c6078a0f5c0170a7a009c00f85590af6213c3e180eb139e36c452340eb8a7a15642bd884f22be1f0c07589cb14aa240ca7a8a5281d70ee42e089dc81ab052426394e5115e03ec0f540c38dce581a05cc3fb241d005e27f80b9004e030c29e8555003e29a42ac83530af6005c42683810ff21002061c0c309fe02e429e802701aa007c2ac80ea81ab14f41e6801f0ab215ec426884f22b620e486b80d513f62a742b98a1505560adc52182c9155d15ce163836f036a0bfca968dae81ab007c29e85590af621348ad90d7109e457c2b989fb14ae0ebc55895cf0ea603545574573803e14f42ac857b10b21e7452b827d296515561e98a688497092c6eb45218f1a1fca06ac64701a913fe05c853d097b009c00f838f8e0220ba05cc0b9071e29e2257d17514dd1216163836f270e048468a438f804e02e400f8c810a7a09944f5857b109a2104537870122ea535c4d24159953e042a06ac24507e20f340a6918704de2484053815907560a6c06a838e866705348b885091d11030eab180b9818602e4013801f0ab214f4075c57b109e457c19940b98a7a009c075801f1562170452b818501710e162008c6681d714f401389df003e334c42787c31a9a03ac51641eb89b20e1424240b993f602e4031834f148503ae4ef8cd3109e1f0c6d88a57109a1fe41e289df156207ac8c687cb036a290c1a3836d142a13fc53440c381d6030a197c48b1d75041638893de81d714f42ad8027003e15ec427915f04ca0cbc013801f0a7a099400f853d0ab615ec42688a11a2203ac0c289e881d714f42ad857b030a213c8af884d11420714a41834f13c9030e075855b0a7a15ec427915f018604144e3830d85c22772082c7c3097a353451540c38a5614f42ad857b109a228468880eb0a7a15ec42787c30186038425789c70bca28aa075c52b0a7a03ac08284b513b6334c426884f11421f0c6888db114ca294c1a78554820b49e429580eb0a7a04142ad853d0af22134450830d107904162ad8579109a228442787c3020a1484a72884a8aab520c51f410593b615cc4e440eb81d614ac93c855b0a7a15ec426884f114251942be84bd0b0503ae295927901d651940824529848a4ea441e837f0cee031c15086470b6904162ad853d0af221344508d11290628c2075c3c524f2053c0138555048a2e4c075866506260bf40f4854281d70d3c12283c507d6053c8d189210b6a09bc41595d70756087c36c804726be03ac08285288aab14ac2ad853d0af2213c42688a122be0f142aa836d0afa1f2c2c1d483139115f6a418a408aab520c0f1452b804e007a290c37f275114566889483164d13fe08d870711c50e9e08d81190e022d1a132c3e516fd043e380943c80c70f845bf402780c6009c1d3810f04ca2a4c28c8a9084cb09940878a6c89bf0efc8b08c6a89ab36c46164265804e043c0318265074e2a4a132c063030a043c3ab964904ca2a42031c10f13de018c08780271c962a4c9f6858514b9018e08789ef1c96018a258c3b7234e0662031c3e500c512764e98db114950cf619e8ad4818b0efc062447fa2be2fd456a94090f562f220cfc3151929043e0cf8027021e0e9e34e830581b612a2126c9031451043e0cf8027001e043c12684b5060a18f451480db2c1e156c1d884a914ca19dc435424d821e003c29e83a7049a28b453483b107a60d4c447424d88fe0ec4126410f801e067c0138305021e12d431e8a750ab6036cb07818509522994188867707be53f2182c19f287e009a087c305033e061453c853d074e067c1828185021e2962182c00f074e1274182853d0ab615f442787c31a9a043c4e644af938e36c450c449d860a14f423fc10f14350e9e0cf960f004d09362ad83d9124d08061b991a0833f08040cf80270aee064c2b6800f126e27dc25a8511109e457c8644201833e009c2bb8201032612d42ae856d001e14f449b824d0af508060cf85770326157429e857d109a456c908856d001e009c49b824d0402211c1fb8a6705660be43ca8a128403009c2b68937001e0864100424d909e457c089419f833e09341d3847e849b0934427915f109a22848ad800f066655dc65093ff1a4a044406086770dee44021cecf6d14ed067e1ce819f049b213c8af800f2191067e2bb8193109a456c2ae9211004e0fa4427915f109a22848ad800f033e0cccad083592baa0a3c126840b0d861b142e98672892f270c04f89e2873b49ac1ce447f873a14442ad84b516d511ee0ee8fa7183510ae014815888470ec45ff4421a8662cfa201c55d0f5d0e9e2ae839d8a7a15ea1cdc56d126d0de612291df29a227f4014895c869740bc40a4291896a28fa139c7c310a5017614891551c7d009e02e8a371c96))) (q (ReplayFast.packedGroup 6 0x1c4408285132cbd05167258003028a009c2bb801f29f2213442788a122be34440e681eb0f02054c5328c57041a310a0a9c00329f221643ce884d114207b42d3824d18e2307c41782b72ba61bdc5d381531871093600194f9109a2284427915f03da169c0138577033208345ef8c130666000c4b341ed98de146464d41eb839a06140f641cd804e000c0a281ed003e53e442688a11a22213c8af87c3039a09340f58c43041a3152126cb0b18e2539c64941eba2be1f0c0a7824d0b4e06641068af503d6304c5ef82c722e20f2401485ac849b31bc20b8b08839b009c0018145003e53e442688a11a22213c8af87c3039a2bb462b8c55129220cc5bb85a701362f5c32391a3180907360018145004e07b400f8a9107d6000ca7c884f22be21344508a8f0b4e0664a7c884f039a0f0c1b682c708fe01946908ae2839b53e442787c3109a22842ad833d039a34ec2948c0083db392c0f6852a841b0f64b0686a720e507b6132800313dd067e1ee8707108505167258144820b344408d8104828b000c0138145033e326464e94f9109e457c4b78c94833f12f40a2c00303da31cc64e8145030a009c0018c990ab22d7c5bf837f033d07b60a281ed0006009c00f94f904ca213442788a122be08340c28c7109be520c5ef82c9182508365ae93a906fe0d020f6c0270006007c13281ed185a061459a41ed8006009c00f8265039e17040c28c70839f17045ae4145ac9e05140018027039e2c1c1c78b0c839f009c0018145039e53e442787c30afe105c4c041cf882e32620a2d64f028907160e287c0832f1d0c1f1943d100e1c243878520828b000c29581e314da05145868b0b0e02065c3718b04828b53e442887970f7e213c8af87c3109a1fe4450820d193a4ddc32580f30db624bc62c811b0e0e0d6c0a2831d0e7a01d40e782090c1a07b4b2e420da2be1f0c68893a906fe056c0798a910c961b6c4978a5c83d7135457a41e3a9f2213c3e1849c839b2c2c2e08ae681f303e41b294b6838b21048ba41918b8a05aa0a1c11b02322cea09bc11b0e2245d2089c3910819035633b88f2802f0abc556400380060fec00b857701aa044c3c191b32915044e06a800307f6005c0e283f90aee1fc437b853d004e007c2ac857b10a21e5c3df884f22be23a409b83690e7a249c30683d503c633f4aaf8111067210f40a28e6d06ee230c03a81cc81ab000c1fd8017038a15dc29e80270226007c2ac857b10b21e7442687f90e8e40fc0a1878301aa06441488509224506460c882af14c9050e81f8027003e15642bd884f22be23a40a181e2838b02e4001419187aa0aac15794b314220bb4529416586de52e20a1c5590af621643ce884d0ff20f540a18927044a0e042008a6682870f541558747044a146c1768a12822726c400140d587a62444a0c40c3878a07041b6905480e30f140e0836d2579000e0388027000614f400f855901a9000e03880c3000503864ea8d4d1445030e0c280170a561564a7a853d0af6213c8af87c3062212d407089c7049a28aa001c00300e2030c29540eb823604644f440c38a7a15642bd884f22be432400b83c329ea14f42ac857b109e457c426915b16fe0dfc10c81130aaa1d4c1c18a2b06da030c1598a1281870fb43b091a0800701c429e802703d6000c061801e81ab15ec427915f0739000e0c28017004e007c29e85590af621443cb87bf109e457c426884122b643245bf811900c636dc1bf94f5022615546a48a2b14aa109c37b82b306ca1cf427481450c1e184c00140718a7a009c06a80eb00e2007c52c85590af62134420811b0e0e12ba038c017004e01c40c2853d0286007c2ac857b109a456c10681651eca01941b9959282cb15642bd88510f2e1efc42687f90792018c4f483db05e202ac383835b0e7a100407986db0c2a0b0418381b513c1050e00f85590af621348ad83ed0aee06143ba813301421e147b2876b00c627a40c889e080e3005c93c903f004e005ca7a92790a7a007c2ac857b10a21e5c3df884f22be21343fc83c90aee0ea408d807112be304427f86f706ae0c740e2814480e3007c1d4811b27c215d41f683c900e20dcc0da816524f6110c3358b030b5638ba038c57507da13fc1ab8143028a03cc03a840b2986529403844ff9426284448189c487532734533890314c90716104873c81d7035400b853d004e03ac00f85590af621343fc8a59148e4fb44f581c507b640fc51941c585861002075c0d5002e03ac29581c5030a14f4ad1820d0a7a15642bd884f22be0e0c4f395cf13f10e0e2ac853d16fe4fb41bf8d4914cd071600b903f24f103ae01380eb003e14f40c284fe8323046c47040d5802e1d1c2bb81c5058e03541a7917110d205340c840d5838a005c3a3853d004e15f406a801f1466018c4f582ed140a167c1568a7481ab15f40e28017004e168c00b859f0a7a15642bd884f22be1f0c42682c707920ea40e089b7096a035457e838315ed035641c87c301aa31e42d6d15f0f863caa1d4c53d0b5a16fc4818c1500c62d320e0c1b50e8e0f246eb824707e60b1c0a79357038206fc1d481211c5e21d42ce45bf95c2018c55c45ad982e018c5a745a395f2167c63e8c7f096a182463a459f87e626ca2bec1c50792005c1b6852b29f615f42c186db030a14f42ac857b109e457c2aa89f7269627e22c1c3f30e8e) (q (ReplayFast.packedGroup 6 0x12c418a8bbc897b05343a382cb16661e9c9c844b5981a2ee42588c0a85e701c49074225878a56d2038c071044a061452089c92a0a28e2112c071044a28ca169c6d705a507b62fd8a4c80e301c40d88071044a07160c28a468363272c52a9505149904064ac8141027e3e92020c235008258b2071ced11df604f476140c39c7e06c204ec1c529c901c6071809d02020614b24828b29f2213c41c82f3018601c407986db22ee27540f68a9a85e70a2cb2494f9109a21042ac82f314ce11fc54d42f385165924a7c884f22be1f0c42688410ff2156425a886126ee25243258b7714be03cc04d86db0c8e046c1ad87071be6238c17944b5939a275423fc4c708ef046c38384e681c70274080818511d2038c55682a91455038e474847308ee541407144778552276a239c9c71446541451543bd955a276c68c8a9885e727144308a0a8203027423f800f0aee0654001857507f21d1c0a784750aa63cd43f885370202141a162d51914dd065e3838a68813b0274112819685070d6ca704197832e0a0cab18003058a105453b83e30a7e497c83986770822540a162c01f2056043a141ca79032f065c0c28283001e0b12141c283003d0b162ad89dd138e0efc18a89d485070f8c141964929f10a0eadd884c84e7276c4ee8199138d065e0c289de82b714cc23b40f58e0e319a04ec145013a065c07a815a848303ec54e415b82b6007a07ac54107c603d4839943d0cf21c041458bfa832f003c179800f0a820f8c07a90730cf228a207ac3e30ab615042bd9073109e19e43e188531531038e1548a98813b0274071801f032e03d42a08bff19a6199c42787c31072327c26380fb115e136404d8986832f007c2a0810e81c7007c071815b956203d64308a9c81c7007c07a83e30e8609041de85410292334c839943d018e213442788590cf61c4432b843f0f86182c0cb80e302b503d600f8cd3109e09cc54d409d844a003c04e80f517fe54145fc40f58a82156ca1e94330dee03d41e0831517b20a0c5f040f597c60a0c5ed409d8902599c12083bd09c215040a487430ab60f8c839943d286615ec33d86f9109a213c21f87c302ba056c04e80f50f1a0b14239868110a61322095c3f9198e231c480871f0256269c1b787b4893b262413b4225844a127451744af8a7628e224ec22514821274007801f0ab20ed418a8a38893b0894520851914860fec23fc8e9291511ee18a8c24887b0a2c50c4225844a295428c8a5707f20fec2bb87f10dee0ed41b4907d1499108e380965e882f00f4953422593620f5420b828b0ab20894001952f002d105e1fd96050a3252344748ade88031c44688903d1b810fae54e8d1114bd0ea61da842287232044416838f8dc228e21c1c85315350d5e3708a9a86ab1b846114341a63a3c8219ed2bf1e1d04de2af813686230f948ad88a1194255dc0608111283a4f0c188433387024612194c11706b646a218ec36912810c461f7847a8023013400842ed87e647ac9b183290ee1067626380fe8337066c0ce843e8593131c4ce429187b221549d441e38cca1b1a0e7c1b522fa2a0c1aa85b8839b140c233419fa1663d3424490c282e32a2c1cf85da81f305341e681c2815703e46d8400380062a4400181cd004e007c0b88a5d0a7e53e442888590f3a23ec3cb80ab0dc631aa0b8c171030a000c548800313a6000c0e681cf004e007c52e820d06b6593ca7c884f22be192c36d8b770c8e1f0c9bb80f31292026c0cf8df30431067eb2794f910a21e5c5478a090e0e207a0b8c145004e007c0e6800302e2078c0cf855927da0b220b8c1e318ae2cf429f8063076e05c4602884f0182457ca7a881705210b260f18b3d16ba2d5c383835b22ea21149f5419f8a26067c3a7429198ae29940cc8bd6849b1424805422d833e144c9f641eb8aba34ea0f1c11b02322cf20e6c1cd1c96009c00f94f9109e457c0018a9112de2a220e6c1cd000629b20e7c003004e007c54885c1149507360e781850399073e12681cf039a05340a287470006009c0f581e316b22d245ae874f16b653e4427915f03320abc58f91711655078e2ae81eb049a051400180270aee08b467181e322b62134148422d992e08b4636424d800627bc0f58003028a07340e7836d0a560a44126884d22b632ec1f082c907960b1c34e84270716040c08085948593307c60e84b1177509362c1834f0db60932148ce4b29f10936426884f22b6457c65d837f07c226fc3a88c1e83d7073c2cf814483c7435cb208cba812b0254abd8130839f07340a28003004e0a440e7824d0592009c0018145039a0a4412681cf29f221348ad81eb03c62cd42698b5683c753e4426915b028a000c2bb8ce303c5093612681cf803e392ca7c884f22be21348ad8747039e2dfc0318db706fe030454887530b8202142988c008523000c013820d049a0a44164c53f0e9e3f7c45c8c38852353e4426915b03d6073c2e090d71859093664b8c6d186a0e1c64841cf839e2cd2106d4f5028907b616381c1079216b20e6c1cd2ac507ae5ae90d718e1078e86b806318250736b2781450006009c00f94f9109e20e48af9279039a07ac0f18b0b03322b5403880c30db603cc8bb8b0483c70f0c163836d03c507ae163836d03d653d458441eb8786078e6908a90839b593c013800303c6007a0a2c003028a2a4a0a9c55b07be) (ReplayFast.packedGroup 6 0x15ec42688a122b60fa4132828f2ba9048e09180a913c5048e09180e90f4608b405484d4824708b407482d5004e02a411089fb0a7e1dd41cd8123003d0886116853f0152156c2bd884d109e22848af90f9167e546458e40c5818a08b407482d5004e157429f857b109e457c42683c304420b1c3d1836d2b42348426f9519162108862ae853f27da08842fd8a5e8443157429f857b109e457c9f68aef0dc611da062c22d01d2031418582c70f460db429f83c3015208842ad857b109e1f0c8af8d2109b22ad2062c0e905aa009c1f480a913660314a828420845b03a424a822d0aba0b54013835706da1e8c42695a1156108b616a8027015215dc116824d8eea0e6c00f813302320932116c2d5004e0d6429d822c86b3316c42f8c9e845b15741f4857b27da2134633915b11425754116828f99420d6400f80c1051e4d0a24ac0a913f112162bb80a9032503a6074800288ef592426493ed1bfa2b42210c4af08422d9209acf0d09ca3ca2074c2d5004e04d48d985770152063c2a981350326102c1e1875505aa009c23b857108ea109c17888030b5203a41c544778aee02a40c7925f0aa604d43a382d5004e15b434e840d269d0e0e2069390826b02a42bb8193026a0e0c2f1447393e2544454e413588e615dc28480a902661c9c1c1900b026a0e9c00f447385aa009c1e180a90aee4e440c7855324be11d406980d9081a17142f587490e9600a4183955d29ee1baa206c56b08ea26b21c4c24511f2197c1c442ef88a2441a139c24505dd06668a3910d09ca4032080c6852975038e08080e282fb06eca3441358aee142489e40a9800602a416a9375004d02a616a802701b60b5401380a9033205f423991b3026905f66fc8484826b000c239827309c215dc2848727227a0b5401380a9033233f40be8e891f2607d40b6814f0aa611d429b80ed026a01cc885909f0bf23eaa18fc61f0c4a09da054c47705aa009c67e82d5004e11cc8d9819908e609cc27082d5004e15dc2848145030a497c054901b02423c741bd90cf042e3a020ccd56305aa009c06d800305aa009c1fa8473078610340a78199048a193c3348e71063d066613985592c9215ec42787c322be0662239c49500050ef63a3877a870715dc3bd42738a56007c16a802701b64e420ccc3bd04e611cc0cc8382892b0b5401385772ace1dea23fc9b52a1911de16a80db004d0bce41a84f884030f0c10040cf87ea105492f80cf01522332050cbab1d9902460508b62804f009c179820d00e202421b0cc9f290e316a178c7470ae212b2050cb6103322c82048c0030786138405083e10232018c28988430dee0bc41f382c706da139c2c985af05fe0c9403980290262006c0a885e706da0b1c1e185392c923cd404842f185e20282116c22d09290bc6031853b0a7e08b462d41538e0e405a050c00308f653e4426884f114220e4050810f0ab2520c1108b65062a0b241df80f31e6a2c92087c10f16d90286a7a80a0824753e44278839109a210427085770a12000c2ac81332016046c59f8315059213a41df80f31e6a11fa050c4e10aee14242ac82f102a60db4091853f0ef653e4867884d109e0dac450915f290612d458c80a11649048e17889f10a76048a0a9c36116ca054c59f43618ab2204c263884d1142210428a8477168d0bc600183c30ab227e429f94f9109e214441c915f0f2e12d417882c706da348427f8361157e2af42b986e327fa2aca1b0c2c707da0f0c270814d1e6a02cc2c1935706c254ec367849c89ff0b1c5908ab5059205342a980f3012249f2178c53f29f2213442084e10aee1424001813305e213a459f811b06b6402c2058ff289d31564263886108ee2ada178c5590a7e53e44268841109e457c25a847f10a21efc41c8f3501e613a41788b3e89d314fc164447f964211fc58e44b583320efc25a409182d647ec2d9809089cf03cc1f0855909c2018c08c85130e6a210c1a386f726c6428c8f54027804e007a062c0c51585137e5ff84df15b90c366a6830c818b2ad45608abd018a2ada26fc5fb17f112f633186c6804f009c25e44c98aba59242bd884f0f864fb462d8bdb10a62bc2013c027041a0f842b5899528c2030437a44bd85e6083403884c9097913661df8dfd062a1b6c55e883f167d1326038820d004e53d42bb800f0eaa11ec1e184d9164a50cca1e879309922c7226cc07129ea27e426ac3bf13e249ac18a44c98dee19dc1f382c70b5e4d0c4e0947882472da40918b6c897b003c4f182a913ed12d618a8b60895f150429d8abc88f714fc29d8b62841b08345174355a0e64d54a30420d80e20bcc0018577031e12bc106952f06aa0edc426855d096a0f9c163836d1e4253d45e183bf08f512d61aa853f27da15745dc83bf062a301a1aac55d096a30341f382c706da53d46138f21109a0d5225ac85f29ea309a106c4af0aee08340c78b2f096a54bc58d44b5877e53d4598855b062a2cb2257c00324f212d41458f350ab212bc079857b109a213c428915b1142210441c915f0f7e12f4703951d099212bc08c8b7f2b720dfc26a86db0e62160c6e08c2489ab45dc3a88c22899330341648c06897b2cbc1648b2c896b279425e8a4310be12d41f382c706da3c8442683b7148108b608c822c897b27942ae84af27da15ec25a884d22b612f400f8cbb06fe290418a8c210aba))))) (q (q (q (ReplayFast.packedGroup 6 0xc52896371551005e00b8a4081731a4c06c84a8815f159c29b4091987230ec20f8c3280cb48dc13d405180062aa2013c701032d003e539800380ca003c01381eb0ab6000c0f6402780062952007c003001e272a001c1eb0ab634ec007964903d6156c2bd884f22be000ca1982108007003cb2480030ab615ec42787c30772000c2ad800f004e1bf45874027801e000c3d989dc8007014400187b1003e34ec2ae960f004d014600780511622263c589400f80a20514001809126ea02bc001809107ea003c032805114ae294c52683d90a7641cc33b80db056a46e450c40af8122003c03281c481230244007806500a205144f38a4d07ca14ec5bf9461023a2fba048c00f00ca014452b402780a20d52007c051028a003c001802707f60cda007c0b9004e0ebc1af8051028a000c087855b2ba6556440688110cee457c41686e1015e003c04880db268502be087855b004e574c408882d0dc2202c45080b900a20514001801f0a2202bc02883ea815f2a644f884b714fa11d467e80db015e252a05cc02702da02e2013c02706a2000c0638051028a03a410e801f02ae06141cf4157804e031c0018051028a544400f80e98d262472063c21d004e01440a2800301d2263c1dd8a99018e191c329879b02cd03a610e818501d104769aa801e81d3087401380e90006047429d8a9913e2288c42f828a823b01440a28553029a11d40ab8035043a009c08e801f0ad614dc26280e90ab6000ca19857b109e20e44a28a9913e2288c145ca5f28220acc505415781d2009c02881450006047400f84470aa609e42bb8475015e4e4448e8383052e0ef46fb8e5d155a28ac1598156823b0e6ca8889f081d301440a28003051603a408e836109690cde9ba920e843b087401383570ab6000c52c8a6f066e1b821abc21d13d629642018a6e843b0d5c001821d241d0e3ea8889ea86af0e6c5374027804e0d5c0c2898f00a21c8c5b24357804e263c0288c7a86830dc4aaa433790a21efca6b894681d30fbc1e6814d048a103c79a80b304da27f4014804b153e03a210ed60f003d07a61e6814d03d103fe12283ef081e0bf407f41e98f521a4c07fc24507de103c8ca81e908560c4c1374071a90e2962001c003043a0cdc2ad80ff00e227241dc87c3109e0e3a10ec003030a0cdc2ad80ff00e228cc1c895d281ff0cdc2ad800300e203fc0c296491a6e27744c789d481ff0cdc1f1855b000601c407f8995043908361578a6e821f009c4c780511539009e0288ab080070d04001820d165e263c5964003804e0f8c0878003076e0d5c00f43518a7e156c1a843578a7e0d5a1dbc02707c6043c29f8422821f0d04013800307c6043c00f847b06af41cc33b891c821f0d04028847b021d009e1a08051004e2ce41aacb6d131e2d921a0c003066e0f941a0801f07ca26541aa4341932a2dfa19bc051153a2ac4013898f14ad0a26144834083d723bc028c05103d60edc03842d58d3a0fdc9cf4167931e288a07fca77131e29ba031c2b51445014602880630aee1fb437b816700a21fb437b8723131e018c2bb83371695014616a800301fe0d941ab81eb00c61d1c2bb841300a20ddca80850f08790d5e1ab801e866f0cdc1e887f0887b1e0c86741eb80c6483a07fd56300c707ac031903f00c603fc0f5c43d03d653d40328a5313ce28642588a5483d707ac21ec063076f559c00141eb83d6018c07fc0ff00050d5e1cd8a9a81ff09141e283ed0e8e15c440b84270d3a03642a187fb154216f433796310cd22012031c0ff00c601c44c781852b36275207fc06300e206144ee80ff1535018e1ab820d004e53d452a89e714a6018c258843c86af07ac1ab800f0b82007a1abc003001e007c3d889f9148227741f08f3506ca03cc8b641eb83d60d5c0018553029a502444d889d107620b41db82f1098a25144f84357800607ac2a9814d13f2157417884c506ae213c41c8945153507ae26481eb2b36271c25889c283d727e40f589dc899353d455684bdab36276a031c9e714aa14fc03144b58b8227e2257c56b12da1a6c17944ad8d261b1224ed2ad1ebe05aa24ac97126b51216035813088ef188c25e42039fae080c7f044218e021c1c62444018e021c1c579439f96c60e6e2ac86e10a761b9c982960686b3264c60c83db18910cdea59916928110cc6a9481a285930d944a9427b8a8a0b22082c55f0209099613d8264862b151ca6c42f78abe503a109c3d70425009e16a802685a703bc16942a18ad61402147ccfd175109ce2b885e884cb0e7c198411d93f22ac408e8a66849b093412d8f3e849b1f1c836422d8d7e11b2110c459042a21b2109c3e507c23062108caf11af22bba0c7c2f7152503feacb87c3109e262c07f415b8e061cf208ec11d0801048e29a815a81d3141420d82a081c31a4ca5040c5818a2e8477d40c5818a563481d40c58422084c83d40bd8aea0cdc60840a981c22a22032c0a90aee064c05e82d5004e000c054857700ca102c032820104e6063a05ec003090a031411680e905aa009c09182210a7e15742bd884f22be154c05e801f16fe0dfc3a987510c8e1b6c4978161272502f61b6853f0aba15ec42695a10f46213c8af824d17f20c541bf80bd28c109363d183bf22c22a72110c22d024603a416a80270152088429f93ed0aba15dc1268c5d12622f72110c53f0aba) (q (ReplayFast.packedGroup 6 0x36c0c3818911ca02a40cfc9cf14de541453b40a9875a0da413e83fd101a203c3e187970e72495c1e480a929ca05c69f989dc80bb246c02e40c393ba277c4ea82831399017606180c911ca15bc0c48cfd0d0606540c380bf094a4e8402e852d0a060a840b887b90c02067c31485d912c2589411c85ce833f067c361423988261b7478284491e19067e35086010dee0944281864704c6174c18992af0e321e940cf889714d62a144e8827d0071067e3dc8413033e07e45488a6d2a8e2a220cfc1f503f2067c9598ea71e4a1f6c77741718d8a15bc252852d054203249d0850319fa017406b818911ca08e40b8963f039212dc35186a50d5245020b8c25b02e2042433a85cf0392495c0f986131f9105c60da823d26b64dbc0b8423d846e08f419587a484b7021c2388a06847307d4043828f0201030e88e80c282fb18745cf40c3829e0eac064856f031208e42c784a9094a455405f80d101ae036c0bc852d05421b540be832306f61e941bb87250bce180406194d30d8a522a0bec14f0756032411c84a902f215bc252852d05421b5406d80d701a2163c05f8503030e239408f8dd70bce415c3d287252a6e18040be808708e2038c171825b140d0d4633a810903e6495c7da4239895205e49d0417d82fa08e212dc1f5125506562c793a082d70f34afd41038cc626aa064c103001e014406482b3070e0cda081c051030a096c06482b32b9a0cda064c16b030a032408184bb04b601441458833113a1604429833682d70324081800f03920ad414540c9820603240cd94f50dee003c1de80512c3205aa081c0c90206066ca7a86f7001e0ef402883b502d741f419b410380a2040c064903f030a003c20a83608207040c12d40c981920614094c25b00a2040ea828336819f0ad40e440c98206065400780cf06a2583c1c18353073633f409484d902d625fc1458051076203241fe416b86a20f2c0b5853900a20ed41fe880d22be1d4c1708647230e0a2a26cc16129ba171220ac2af0391040e0ca84d9082a040c208811d02c226441cc917d0981136615c8cc7032a2c5406888f709810ae619b82b9001e0ef4aa380508983003c1b082ab04a905c61e4827102e209b2104c36f0cb5001e1e084c10ac61d0c00341fb841242440fd905084130854104901c89ab113c78b44c9800a4d047888ee685df116c17744c3860e0b1c1bd44b988ba18c2238c4b913321b2c23844c18ac6460a25ed0af217e12247a544b9933212e422b84491e1512e6781845121c512de8a591430d5e44aa17bc2f727510ebe8b086e3113620ec18a435f86d20d56380833083930724556433187b2329a0e4c1c913ee0d540c389db2a0a2a620e4c4b714ea07245568355031612f2110c77705f1045607e86e706be0f5c1d785632ba64e2439a880d101e22c44a186ff022a1fd43cb802f05ca0b242e8822083930724532833110be2aba0e4c4b714ea294c1988aaf06aa2ab40e484b886630cc452944b7896e2ab225cc18b13b50cc6556833114ea12de1eb836909710cc625d89f706aa1ddc0c589db155a0f0c2608a3f07c212dc53282f9058e0db400f8561023233ac0798330896f12ec25b89f689830d741aa44bb83120d5225cd3f3153112de1aa818b155a276c1e0811706b646a454c41218242570c01244b5ac7e242a258c0fb0e150f7e1d9879085070d6c14140078292194400342838e060f7c3718283066741f4199888885ef40f417b41b78a0606da0b9c56307ca38ac0b9447b8cea4fd221ec54f12ae3642215c6a90e6d108e2a792a488333f2c806813d21a502860508ff2882701d436e845108ae4392201d0931fd6139485343a582a20e9420d43f58232046c5a143a5801200da1c9c85f140500de01b8419074a0e4c02a8647199d0fae1d1802905fd0d36028838305660d3419b43e3a05e1d321dec369001d0ee62eb85dd0d8d030e74580c3046d066e1fc889282eb194421440078782240c21488e7112a00c48ad819b02e6001c0ba43b788ae0eda001c0030dd10ae600182b8876f000c261439f80062d0216fc00305bd0e6e0018c648723000c4cb43838006298a1b0c00314790d5e00184ba86ab000c553435180062a3219ec00309810cde0018a9685e7000c4fa42b380062942145c003144d096e00189d884ab000c507421f800612e210ec003155507b60018a80838b0bcc34593a0836f158c410416580d611a207fc0ff2bbe07b40e2821f079a087207fc21f011e06dc0a683cd02ca07ac46980fe82cb562c1f781b7079a09140a6840f12ea087c04795df03ba07d4185825b04aa1df40b2812100de04c416685050756234c2ee8e771cba38f46fb84491b7105960ee83ef02ca06dc12a825b003e0a2c0c383370566295caf089e6866f0e3c53c42b3917224944fd428b8006003c555892514a1095612a81aa84b706dc10f80d9162d096612a877c836f087c0db821d878a084606d818c83db1a4caef41b7843e023c12281b703d609bc02380b683d7191c332805501fd06deaef821f03ba0914047882b2bae49dcae388b3036e4cf42e98236838b0914af99186832f1c7434c873122d905b62e9933c82cf1d243a5827682af224412c825b1e6d0516a91833c823b000c5398a27054e28f2087c10f175a1b945c4410f8dc61b9c5c540e98d7e2b3a02fc00314a22aa402f8a96818f) (ReplayFast.packedGroup 6 0x9fa1bcc6b3048d0b6e2fa86ad05b50d8607694a886bf0fbc12294e286b354144e3435780c206321aad4ab1ef5024e2b386f50126497216dc2db05810d360c3800e835717f40d5434185c6206a16dd24b05b50b9692582e4867b3fcc85a84e521990cb61968a40866f062c00743358312003a196ca39139228dc2588a168657140c7bd4323a4fa0dbc82c426584ca1cf2032c06522c10c4613c81d70fc220a416043038bae414a180d15b1b6e03047d442f78dc629da179c9c505562722176c55f06a90b96223835685b7111c19e42c3888e48a2160c447088100c622c80308573115c01842b388aa00c203bc07700610ac62298030855b1144018428d889e00c2145c44d00610a262258030850f1124018427b88b600c2132c6170061095630980308003113c000412187e20482081c56b0205092e82484b4848f00bc1db4243842a0a3210fc3d905ed08761d0826482db1ae40b6421ba58e0d62109c4f51279082e28188b683ef158c18841ed82ce22ea0edc0c700be140c21941d180de14020e0c245078a0fa41d541a9899e02a6054800e827f153c00740a1835204fc05041bb86d215e20d7c36914d906ae03381ae835322fc05041a78c06017a0a2c14508de00c20cac4b3006104fe09e813f1d7d064e109916c8323122c9ae418591be00c20bfc13301c505a62ee92328003087c0018831000205a20b1c3b90875054e013801e823b198c16d81672c11032650a8a0b14260a4450240c788da032401840bd897a3d142438f4680bf11a4238803080a3107c018400f82a60ef4007805f043a0f6419b93f300a1017e063805f023a0dbc05e818482530adc0e440bd866e054c1de800f00a2551c37b80bd098104760a981930252017c1e580c7058e05fc82a815303820a2c0c8954f02c6345408e419182a6003c02f81bb056209520b1c05f018e04a41e5874702a6058a0bfc17f00a106160a9819282ff017c19b80f3018e0fcc0a983bd001e25bcaa3889b0dee1efca79936282c7092c08e415380a204a40a9801f02c608740c282f300be031c1b683e7058e3c8444a81d1066e04a40bf805f018e0db41f382c707960534a8c828b26ae51fc123897926c61c8438c838b04ee0584196417f80be031c1b682c702520f2c0a682cb172600a41f5830102c21bac9008191066d058e094805f018e0db416383cb029a49f417c83350e3e231c2b68923117a0724176812d024a0d849c382d702fd054e0288129030a0bcca88821d066e1d1c02f80c706da0f9c16383cb029a15140a98837112a09ec07993d7071654ec8f5859302c60646a8c828a82c745c42b991fe82a704642b0915b10820c648ba913706c1052e0ed8ba4818f0cdc02880c7001e0e0c1e983bd27e5031e0a5840b066e04a40c282f30706045c1ee80c700a2096c37b8153084e0d820a9c14b025206141798383022e0f74028825b0dee031c383801f0ed215b438286e30a8a0d6c3ba81c907da017c13c8153055a09540da816310ba394ca1c8ec71fb23fbc22393ae82c706d411a82330c1a074c829846307c61acc85d41538296031c3ba81948297052c37b83830252061417983dd00a2045c12d83368297031c1f68129030a0e0c3b6856d003e0e7c0998152818f087415c8129030a0bcc42f838280bf017c00782b3066e0e1c028405f818e0acc094805107761d040c8821d030a0bcc02f836107c2052c1a683e7112a456c45093ff02c609541b882891941058e159836500a21b9444d87970fee0eec19b80fd0415017e02f81c902c61dd410e834d0252061417981a72b42225406341a78816058e1a6812900be07241f3818505e60f1c159819123420874a88801f00a21b940d4828b034e058c23d833683530de48ac93f7162d069e15980510dca04a41a683c72b6a095412881a9093a19d484041918436017e15983370d4204a41a6805f06ca01443bd83bb035655a412a405f80be0cdc1a682b30eae0144063889b0fee20ec3cb854507761b9c185836501fa41f446c8303059255a417286cd0c1e18440d3803b0e2607dc44191d90f41017e1598337098e03f402f415d879606420a4c54d07821b8c8b084c71136227441d858109ae057420e8848814b1b8ca424031806227440528a851a3229f2052ca7d006227449f18a84811b1a7447240338586045c143403183da062c5358a85006228d41ea8322806307b401986ed019e00c2019c32b150d00c61958a87006227b40f686ed0e8e0f5c0468a85076a0294a2d94b328320d1c524803314b50296542880d22be25bc53e408da2d62fa2018c279065607b40a78a1f150e061c3a386ed039227445808a8502921d04acd8a4922e221a452d82c107a623ec405880d087e1f0c8af894926ee2e945bb8031011a192412180a486670dbc348432b950a0f64191c36927e629f2177cfd31faa1cbc7e542e38a3a1492154c49713dd0a863868f9e851f3e7c7d18f9d07223d8a141d3bf2005096e1ad86e306661ce211ec55f06bd08e635a9140843753d40e4420f87821b8c68c87c5170e1e5c10d873a84170b9410782c883ef0d843068615068209520e8c77b0bc506560e4817f85520a2a09bc1d1026e1ffc9fc40c9a8b20bbc26a8f08815f16944624021841607dc01040a98a9e11d4057405d895205fc254817900ba15bc252852d05421bdc0648195017e))) (q (ReplayFast.packedGroup 6 0x190c443868c80b301642518059048a00fc0f580b912ea133420d84ae80b300fc19b824503d60ddc02c41eb87ee562202cc00f066e00fc0c380588173003c01f8337079a09142a8953905aa1edc05c877c80b318dc02c416f8266029e393802680b3007c09987270679009e01380eb1fed00fe1e6803f1e6a03fc12283ef00b256b40b6829c80b3003c2a8803f1e6a03fc0b5805906be01fa02cc03f1e6a017c07f9045001e0f341228187263e3cd4053805904dd02b60b781ae80b303fc1f782450f5a07ac14e829b04824cf42ee805e807f053412283ef079a103c01f80ff2bbe4644282403f801e053412283ef079a103c185833704a20cec056804b007e0134172827523a219d41be8aa511ea3dfc103810f210e40dc8588ef921a217c402c439ba3a2003a19dc33706fa0fbc1e6814d073e4a441d1833a8653003c2c780c6861b09149d3918685cb465417e8665230d085e12a834a807718c401d862881971e6410b80ca858301b482641e38c46078a145c4750ad60472132d49b095109369d295a70d8d090692c828504d9073e4ba81df0049062617282c0812f025c04791b081af061c281939101ae036c0bc839b0312108c6c8843d0092208a0c4c4cd103505d616f830d035d05be0ca81c882bf09340118a2082ab18c401d919281830644145409f831207240d7890311361e5c44a915b0ca20d4c0aa800f013e057c07d81f3066a2a7452f89f10eee1e1c1ad83dd022e1bdc65d816f039e007c0608a0b065609920afc189039205d40d7409f839206bc481889d0b0219441a983c10a96055400782df017619c404f8f6102be1ddc1204189801e06241a983c129ea27ec534832915390d4e1de83c107f20d4c381835b20fa0cd44f843f990be541452f43bd800e0724007877902aa0ebe2f1811e86a7003c0c489e8800f001c0d78651001e062421480fb13e10d2e1b2834a800f06bc1f2800683ff003c0c489f8835f06bc536833713a607fc54841af86d206bc4f783d7077a2a420d7c00f0312061c53689d306a629740d78a93076e0ebc54841af801e0624536818713a606bc1ec83f886a7003c0c48a6d030e274c1a983d307f316c454443bda7e62a221dbc3f91156003a1d7d59b1496053c3a381c9056a28848b882af146d08fe85c823f1e1a05047df878b0322441211fd0b9075e3efc09e9001243a010c11f90e4875f021c01f936f0f164b84009806d21ca3e3433f90931ea642e41d7910d220a08bc244802d20b50ebe1599104847f4414159910d075e2a240ca8487091207248898f530d7208fc9ad43af801e42e402881af0316274c07d8fbf06b34c2c9b741cf86e6073a16fc311143a0b7c00f8359145a586451583691446458444f879d0d120e1ca2d8a1b143204ac4f14359862228741ec836906b228aa1d0c41d00ea18340a24359a7e6288a188ca2b1446003c0c5835885bf0b7c50e8a23001e062c4e380a514550b7e51582df126a278a16fca2b2c32003c0c389c7075e288a16cca9113ba027c51541ad8b8e06b2101c6b7040506f66a8964b04fd06ce1db803b20a504de3a385750a6d03565208a67156204dc54d40919056575c098408584520a72033c08f0bfa019c18880dc8077024401d80d52186176401d80d501221754a9885d721da174c894862305b2108c00281b30742021416f902d1ead06ce31185d50ba6176406a803b01220b642eb8423037a06ca16fc3a1129d06f60de91f3225254c404242d98bb20354048803b0baa188c86183bd037a0b7a048c00f0b1e02420d9c1f903760b1ca4e4091801e174c06a85d70c4602442118219223502462ea80d500760244007877703a6495c0dd90c08123003c04880d50ba6163c88d40918c4a4c0c2ec80d5000a104c2ea86250bae105400785d30846188c01d911f05b2439c72f877d006a06cc39891210a2e0244165d059059506ce32986510dc606ca209c03b01aa42ea1d0c48d04ba2882145c3a121d9089e77a90ab051642d2086c28b22150336033810c807700ec06a82310bae189403bd0e71e1e0a2c87f403b8bb2035400281f50462175c01d86250ba6089c06687d32446143c03b850a844f107c875407789c2089c11880d50bae189403b8f071dce019c209407789c2189406a82310bae089c03b84130b1e441220fd10305163c4a1a5c6e50695105631181c881ab188c0e484330c4a06542eb85d30c1a107c20a833713a6003c54486e3229a225444d88a10f2e1cfc39b83470dee1e1c549870314ba06244f7940127fe035451b4415832a003c20a8a890dc625bc44d8797035e1cfa20fc41f001d10ce0078625032a2a4420fc5d70ba6108a20ac42314d9104e22285fd1dce0a2c84643ed80a243b21f5c4c306f90f2677d90c3055a42e2018c03107920ae41598ef6806342a4779803121790f26778827b21590f1e77d90b30572430a1d9cf19055a44220c8c191050e0ab478241919e1a0ae4872403b800a52b401d8efe817b12f40c880bc87630ecc1d889c6865f3c3c1978f18876f1af431843ad8aa2003a18bc0f30411073e18b81ce87433c54145910484734b2c29140bf8d6608e205ac5690e8e153c0a784750a6e02fc60884eb0c0a1b4c394854f030e068c06882730a1610b428392a5001a198405a439f848a0fbc8b88158873711d4a508503116a35dc6cf43838bba) (q (ReplayFast.packedGroup 6 0xfde52c89cf14ee29bc1e0899e87eb47bc05341f183e2273a1f6c3ad0d260ef410884ee83fb4fcc54e41fb83f607f2155c2ab14710f1e09f939303d61aec0c543bd81721b121d9c9f113f216344f5417182e227521d8c0e7104d0bb61d882ec873f0e7c156827b1c910e7e666828d198107f60fe8ed687270ab40fd437582d21b1a159c30b24660a26159828886bf4d6c1cd435d92b6038a144c0a3051106560ca900086ab03d407880a6868703a4252433b86aa0d0c051830a8567028c19d828705664432144c23b051244921aad20500bd0d0605180c0867b0dac740430b86820c2c19e82ad1e3d0d06892910505623c5219ec28d06150cee11d90e5051a43da197c0bd14410a2614491048283050486c432b93f627e41a989c2861b117c027430ba21a09ec786430186fa269c1bd42fda2463c74156910a85cb17fc01d410da1ea043478e41959ffa0a1c803404b832a0fb201cc401084200e4025425d93ca28cc5208a3907ae2412039c25d0ba61afc039938f0cd50b8e1a3823506cd0976051809711160ca2011c0a3035e008c12e804f065109766a882e901460cbc1718f55000a446c12e827105bd0b8e1d982ad09163d4216ec51f04a500f603b803d00ee0b5697081e685a7062c03981b3265101de03b82d31e020a1c78442d380ee0ab415c90e085a32b64251415f84e2057a167d11f1e360ae487942cd82aa13f204bc09721ce438414690ee812f025c87f82892231025e14382b3220d003e04b800e81af035c00742bf8846003a14fc341001d0a76180800e8127024c007429b8656003a14ac355001d02d605a800e811b023400741498292003a13cc4bf001d09d67bd800e83b7076c007426f85c6003a136d25d001d09a621e800e836f06dc00742218442003a12cc8c1001d07360e6800e8417082c00742538f6e003a120c2cf001d08ee2c4800e84670d7400742279252003a111c915001d0876489800e83d7239400741e79f52003a0f0c253001d077e45a800e83af1bb400741cf8f0e003a0e5c6df001d071e355800e83874c7c00741ad997e003a0d3ccc3001d062e6cf800e830f3644007417fa506003a0acd209001d042e8d8800e81eb159400740f18a06003a074c567001d039e3b9800e817f15a400740b98ef2003a059c777001d029e2c8800e8133162c00740738b0e003a038c0bf0d3e449202cc5f50311014e26781d8809710043eb80f4807f01c453c4029801e062c1b681f2804f003c2a8814d048a0f3419b8029004e00fca9c804b263e3cd40b5894d00a60fbc16683ab0a5e03c447a800f1c0a163c70c4053a672168421d81a68097003c0138337030e0f34122934504da012c186403f92b6003c014806d00e60cdc01381e706ea0f340c3931f00b200c2013c00f00520f34122814d03ba009c376803f29fe1d2436a80a6807f003c013802903be25d41e6803f0cea4ecc4a681c6807f0784189868d0446234c17e86c080634d140504027801e00a40f081df03ba25d419b83cd048a061c0a6863706ee00fc01880530a5a14bc1d582930132133407684cf0e5a009a029c00f005209141e68031029a00fc0ee8187066e25d40ef81e100a653fc3a480a787560a4c14a84a880a7003c1bb8637079a014c09991c50aca4c7c79a84f7001e140c90e90490076017a029c00f004e15942804031801e00fc01481dd066e0ddc31b81e103be0f341228187072e0e8c16982bf00622a7c3d481ce8063003c4ba83cd030e4c7c79a894d05a21c94013856509f6140c1208081007600c2013c027003d00fe007802903ba0f340c3814d03860b4c15f8427043a1a74433858f094500a6007803f066e0ddc0598053030e00a456689b928f900a60078029007e0cdc1bb8053079a09140c380a70dda03a4a6189e107262852053c00f007e0cdc1bb80b300a60f340c3814d0efa15a40e180a70142039c21340a785a604ccb0e84f6805300fc19b83770166014c122823b014e189c0148acd03d60962014c00f007e0cdc1bb80530476029c3138233005225d405981870aa202e4a3e85910aca04ca05cc3cd048a458c0ac40a7801e00fc19b837700a608ec31b80b3079a09140c380b9219e2bec14e91630d7e029a05cc03f0166014c19b837704663cd41748637044d02ce0078053007e0cdc1e68245030e18dc1bb80b31e6a163c05c800f0b1e0ddc281817e8167003c01f833706ee18dc0c380b30a06039600f86750266495c0758ff48167003c01f833706ee18dc02983cd048a154405180e50166386c3cf848f078d039612280b988d60f1a053d345230d028e2c7800e80b3163c0714053801e01641e68551014e021cb09858f0cea0cdc281801f2a7201a4029846308be00fc0c3946706ea0914128827929c603941fb80a30aae1c9c0d640a7801e016401f8337079a09140c389750172140c231863706ee007c0998235005203940858a9f07ee029a072c00f06ee18dc1e6931f04d2163c363867524ae3fd486090d50d660fd205cc97500b200fc19b83cd25c2020490e829f01ca3cd405c8377039506b60cc84030be2075c3ee91d9086e06b47dd82dd21f9072e007858f1e6a106411f828d1335039600a8975021502e60e5816d0d190166007803f066e0f3412281870aa202e44ba81eb00b252a403580e501024c7c79a87b704821194313877c8483) (ReplayFast.packedGroup 6 0xbc000808703ea019c1178229046201c49b78069000a00b40364005a6de01a488290ed000a426c7c884e304a2095c0ab8f56805b00b4872908f1f1217f41878fab0232032a016c28720b6424c11f8f8d090200b497a8f5280e300bc04380670462016c000899b00da04f47df82871f7501b685c82872165019e07b805b805e019c02d8087046205a41ba80710391016e14f80232246016c0564067805e010c040806d010e019c230823480b7016c0174067805e0ba402dc04305a900be017860d061500be02d8f1f005e3c543dc8190805f016c78f802f19be3c5401a81910bae016202dc02f00b6449406093171735016e18580c1055a00bc01a85d70f72396c02cc1eb01520b9419784aa805f00bc78e91310562442a017c08302190006803802f00023ff4015900a805f0164017800100f23ff2017c0011ffa00bc02d85d720020ab480592331da1016e0178059a01a0a34800402f80023ff4015818a8003000420e81948003019c09f8481000210746cd8d9d025e3b44017900100b2404c2ff80e9057e11d405485d3271e09dc0f686d1202e40542fc85cd1b7a4bfc161405980b6019c2408058825f019c00084630315011602282ba800304bc000417f80d2017a097c6b5201900060338481201a0004800406780ce402a03cc06701d2029c6a885d7025e05fa033c06700f23b4413d82b9201a1ee47fe407980ce40040ca828d1aa24032033cd9d00563ff403c8463201a400435a800109123ccc1c88f6b2c4a01a4047828525860d344a681f501ba019c01392cd05263faa03cc02b00be01e4768900100b63ff41bc82db2022404c7c08627039104be026812e80f31acc356901102da404a015c02b08be11742408ed12002016c0c4402b88be3b440fd8fa50056400422e900d0bde401c4438fe5042a01e20fdd00720021174806804d03f61204800805b08ba062680685ef0312401a0fdc88708763f942ee87450d5e4042041c083025d07564e6809f14cd03d607a80f1034d06ae486831482c31ee4986828b2725055e0b08494820f12840f640f78512025a011c10701ee021c0ab850b012e08bc14a806926b6008c28f86b902bd055e083804f01ed041e07b80e90dea01a4970804306bd03de07b8107027e03a499484750d72126c98682be820f041c1a08076820f1ee407b402384a601cc01140f78a16031a065c1ab10fd02dea8289f08027032c0fa80f7002609940ea86bf017202dc254851f01a60364acc810700ee08440f4960b02ba049e47a815705bd041e00980a303a9004e06580b701ee180c0fa86bd0d721a4ca2191ff03de049c0098015001207ec0c6835d01ee0b1c1e5810705fe10ec33f836b04b107ee19b85e306d60d420eac0cb016e03dc0fa86c30ba6099425483432b32075410882412a4107562e981e92a41070605c81a6820f0b1cab292130796041a050c1f503d6028415f8f810381028605080a303ce07d47bc81eb014207d406386bd0f91028609f81d5029e053421286472726079c050818c83ab07d40c580b703d607541038f81038205a49df84c903f60e4c14686b71db9081e0c581f503aa142c0f380b708ea03a409f9393057e012414280a1261a4efc48b833b040e13241be839f015217dc275841106024d1443e41d583ce062c05b813f03ea07549c982bf050a117408041d5831607ac05b81f51f02070422f81008383079c09f91b7050a017a09dc40512f902de0fa80b681db03b4077833e816f079c3da81ea81630d3457440a181420cdcb128335080253ac05d808f016e01242da80e9271e075402f40a1866a0cdc05081eb027601a420b928d0d3602c209dc1eb0142124c02f85ff0d7201dc051831f007501de2338076814311d407484a5066a0cdc13482bf00920704946806f00d22484137813b0816028c97a80a082774bd466f8d9b027635ca137c335066e09a415f804903824a3403480a904de0e5c36981cf25d202e418f86c684df012413780a30a1613ac98686c70872073c94e426f818e0c0c137439781520cd419b8269057e01240e0928d00de01a4b11813f072e13441aa80f1081602820e0c3a51242106c0e080ef015102c61f48335078a02c490b866125b6106a18fc0e9081e04fc0d3847508ba09e49c784a50c8e174c7c0831f0d7217fc02a874903da14dc0e786d70cda070431d440f866a0cdc07480bb29d610042da85d302da45543354397808a0e5c9674403ac9a10c21cac0f1053d08161028ece81c303844424297866a1284a3980411f2a0a5cada962301d211941ca809901e2459a042c231066a044ca4883e90d260212200c33701760904a75417b9f5a3ebc7e68fbd1f7205ec7e043b185f24ae421a921d00bd05560aa82e51c850e5ea8a80a885db0cd409941138732044a0c7c18f06d20bb2197c4cb0a1509661388157065d056602d887881cb40240519016817f01ec0634019872e53d400c825906ed00661d8868f01ce02fc00c839729ea23d41db86c50c4205640724397876e0e5a1d8c68f01ce54f21cbc3b101ce100407882590dee4cb41e894f5072e0da41ad8c4516761c74623439781ce1a3ca9e80e704b253d41bd840101e2007c1d8932d07a20e341cb838b01e645b41d94401a9ea039c05f80a7075a0b9e1db818c82b3039c1aa91ef05ce05621fccfed1e5e3fc47f786391ed1)))) (q (q (ReplayFast.packedGroup 6 0xe1c45c89f081a724144f840c994fe27ea062ca7913f60da41eb8092818703ec18d40bd84b60dfc83e409383fa2ac2048c9d513ba05c483e83d107b21bdc82f89de811707c40d74089a9ea0b9a035c06b066a55ca043c165253d01fe3138010804b127c012841107324fea015c135005500ee0f5850b031606cc06340098012132c07882270076028c986830a807703c40f5805f0bfe11d413c805f020600ea03ac01f00ea0d34026ca6f009a275203ac133000204644f8406f803e03ac099872701c901b6008827f02c6221c0048aea804304cc00f801381d60002008c01301d21a4c99480130d2612a4009806d0482519406980d900de063400982450482004434983ad03d2009c1bd81d30b8a535405186550d86537c010406f8022028c256801280db004c349806f00da1b12037c0a3002101b600986930952004403783090d42028c036833d21863bec1e4845d0c3642cc03f824721b101b603789510026036c0c6801101460364069869306f60df41f782c70b8a0f2c043806d060e4b74361407194be1c0c54e406f8172004c34986c302d201fa008c0130d260c1403a80b900261a4c038801119da3df49af91df00630f340c6401180de01d4008822d00e50046018801300e201d405c80e90d261a5c20394ab094a01dc9d080d326ce06342eb8011034a4d4c01383cd071501be00980478d2607aa018c04700ea01c403786bf0172004c0f4802706f604cc0189206808f011c03a407180e201ba043c3ad02b901c603a80b901d2004c34986bf2956147c994807101a603640c6808700ee582c0ae837d024d021e1428d5102ba0df447a825880eb01d407480130d26069c05381ad075a0fb4108824107d21b0ca3985d303420ebc23c407580261a4c074806f0c36021c99487b900ed01be0098693018e12a423f8086804358f433a401380260cd40104067921e0a7a010c33d002600841a6819f04fa019c4e285b11415019e009834d05e6004c010827d067a16c4155404d8fae2a72010c01901ce066c04382fd000a13cc285401381d204f4009813f08ea199ca9792a5094a0084363804781720632010c68b0d7a4cdc22e818a802704f403a804d0d1e004c19b80b9004201bc31d80890a16117404580470172007c35081af065621dc08c836b017a019c048824d0bc61c9c099815302b24012048c1bf064a07cc1504047866e10040238092811701bc0108075027a05cc009833701720134347863b0112142c22e801f23e609c414c882b012207bc19588770232022c46880290cea495c0bd408b8e4e054c102408981e2092c060406f827a004c05c80750d8e19940c8813d002602e4363866502e60c4c010804d0d1e0cdc03a80f1003e017c21d8009064a07bc04583c5065621dc08c836b040609845c980d5013e030a010c075018e01d409e802108060a52010c24b00ed004e026868f027a01d40ab80a3031a0f3400980c9003e03c410e80c0802703140ab80a3009a1a3c0b98075004247fc04480130bb218bc078806e8113526c2cd808900df05bc00f402182ae028c03a8021027a013434780c5031a0f344a88157014605cc03a85d90b6e18bc078801f00de0404ad4825f1ce20604193816f81c605ae08c8000820317641e681c3130a0602062c13d031a0f340ab80a3009a1a3c03a80c50202032400f80f1043a0612062c13d031a0f340ab80a3009a1a3c0b9807503de017c0048887279e0874078801f019203141a383eb01e6064c0714157809a01d407483f50d7a031a037c37b06ce05ba026c075009a01bc20184a8821f03a49d084a9255604b444240e393e227e44fd829113d501be02684a901c6028c07492ab00de03c40ab40e3809a00640b9813d00ea03a419b80b9077a1b0c1328313021e03c400f84a925565934037930b01c621dc05c802081c7022c1e280b9049a098473883ff01c505667678fff1ff60564798410f81720b72026c173027a013408780b90d861994317410f82d601341328173027a01d407483f50c5e4cdc03985d90baa09c477482cf031a4d1408783cd07d655920b5c173009a4cdc03a8340809b013419d802e809b0ef409e8075028a10d4026964d09de05aa0b9c0750b421a2c0c48173032105ae0b5818c8323031c0ed850a83131a2c2d08075095255d4b26843a82e703a430084a509524aac296964d03a2419c2858076827b04f41b181698d1602e436181eb1d4104f61b194f5066e02e409e80a1047207ac343816902ce09dc05484cb10ee007a0b4c13f0cc60ee4952413d86c60cdca7a8311065a0a944e28a1306a6285203fc0e928e6174c9c7827680eb04f4a4b807f010e01d409780a302af007c000811928a901d6a4b8087027a03a437a845f08c601fc09780192b0601d419b946f1a52007c350832b10ee04641b5828f07f205cc01489df153a2ac40a9820e827b525c043807f025e03a400f80190dea12a414a82750582119405c80c9110e209203fd583010e01ac242807f053603c40dc412f81e2511208ec20d1471043652389eb14f229bc2b187ae819b01f403d8024813b158408c80fb0a8e065c1bf81ab23521cc404e40cb87ca06da041c7490351014e09f805305e10206131826a80f3172c06640719aaa358c03b406d91fa3ab2033c2f50211016e02a811c805f028c002402d910e0e0c138400580b6) (q (ReplayFast.packedGroup 6 0x4cc19b807f00224d1404a820901ce1b140b186750b2e059495481312766006a011c00d069a007419b80190189006e00881e30955003e000801d001a0eb41aa887b03cd0036006800f003e006c0008111003a006401189df043e273a00dc00d001e007c00d80fb0045006e00d801e8047007400c804c8037007400c80e70c8e10a453b80158fae2ac2007c001001a06340bc829b0039003600e80e7001a03c40278354801b0074073807f066a000400882ed064a0dc42f182252b6a1bbc33a8041067200aa001c01d0032008a000c00f00020054006801b00060074073864700aa01fc46786c500b20264021813d0d16009401c805700b6178c0c6405b81d2007400c81211e7202bc0834057803a01fc00884432c8a545a01cc02500860074073800f003e04f4323801900220d1c1b9836f00e2086c01c4025803a039c000800f00fe1b14345813d002a003400d864700aa233c02180190022042433a802525da12ac18985df049e015c29780ef00b6545c076812126d5016e09d818d079e383c1bb4057803a039c03f86c50002003c0848675004a12ac021813d00320044917844300ae0dda012c0df2765003e19b805c8003010c000800f010a007c1a6833702d64c82007c001001e000c00e80110176016c03e807b00be0dc4012405f803a000c00080bb0022016c03d807d00be0096012818c80bf003c00180010176004400e805b019a017c02c830d01ce191c02a807f0d8a178c14b405f80223ce40c6837102264fea02dc00300020074073807f119e017c1dc86728057007403f81f305dd0006074800f003a039c323805500fe1b1402c80990086004411280010056063479c83f10942016c03587d50a6e134428386d1067e0dbc92b915280d7000c00e80e700fe190cb12805e80030004015c011001e089402e400181d21bdc021801f0022003c11281e3003a039c323805500fe233c36280590132063479c83f10942016c1a2833f057a0dbc90c800109ca495c88a400f810a000c00e80e70c8e01fc36280430032004401581e3003e01b4007806b043601bc1a68075007201c6037834d0086007c000811b00e2299a03ac01d00fe004417181b50c6d01c6021801f07ee007400c80432a8e01d2037c043003e01bc000811b0232050c5a289f106d2551a037c01d0032010c00f83a7000101ae021801d0032015e19a803a805703a40428003003a039c323805500fe233c36280590132010c00c801129924a3ca3992dd0bba1344007823700fa033423e826d0a6e10444c1806e801f007403f885d00bd000e074808900e2010c00f801108ee120400e80e70c8e015403f88cf0d8a016404c86a10dea01ac007845f005600040cc805709ca000a007c01d00fe004402f800f019902260088477003a01fc36280830955021609e801c80e3007403f80e7002211dc3238055119e1b1402c809900d6445c074801d00fe4434008847701ce191c02a86c500b2026423a84ab24321cbc88a406b81d2181423a81ec8007000c897405d869a010c00f801d003205ba02dc0e9074624e202cc0e9003a029c073804f803a01fc23289b50921010e1ca801c8077054c0374023831e022a00ec0230076010c06980590132007423a80e904f2191c02d401d80b2028c01d80c100b2028c011804301b200740088359046208bc53d804f095212ac35c805d045619d40bb806b00090176011803b003a063412c8cc703f1013e04c80a30046010c06980d9003a00440348037010a063402e84a1009d016601d8043003a00441698077045e29ec14a805900e2021410882dd0c76057a02cc6bf02bd00ee07480430f7245cc04480d301b2059c01d81c10472016201dc0430f7204fc23080d312a2058401d40f781460aca021c169008603da027c0e902ce5824255404381d2013c021813882d30ca4185416180fe05820afc49902bd057600887e682b30db41654157827e10320a8c0f11131014e0a88052827b01fc256413781e225aa09ac3890021025e2328096824f03c42324115829e04da081c0110971040609f82f081cf56dc00840e581e2128a06dc0f12561020e0a8808281b3188c00840d38c3a0042044c6672b920042038c68f01ce209c07494f5076e0fd400c80890a1612a4996838d123208748aa80110e2a05f40eb817f2555007619b834d003a01c4049c09307ca0f5c53c409393d60f644fd407181d2007419b834d075a075c07380a70a160974a2983e107650076038801d01a6036406d83690125036e074834d075a039c05380050a160ec4a2987b92572487406040d981d20cdc1d68a7901ce029c002850b09e6209a069c071003a0cdc069891914f1034e038801d01a6246455840d380e20074069896f12322a72069c89f0f3a2422038c337069a27e406989ea803b0cdc1a6801d00e209740d7801110be544400f8321101620dc44a80d929660a9c1b482df120e092c54d8a6714aa01441b790b3014642aa06cca7714de2964371805109ba120c18b839c80e3004442f807114b2036c07f82de80e3217c00886a106d201c454d8a67022a0d2452a407180220ed49f9864503ba297a00ec337069a036412e801d05be158c3ab801110be036cb0c83690c8a0cc40ee807127e6299a06dc01114ee29bc52c83bf22c207dc44a40d9866e54bc0e382df054e22541628a7681ab) (ReplayFast.packedGroup 6 0xc8c1a383b3135245b2016c00307f6002400a8025031611d43a381e703d6547c034869d0ece00dc080802d0cd2198402986d701020e6c21782d7082200c41d5402d8002219494c80968037006c16f4025804a00b44aa803d073500b600081eb05ca031a012c2bf030e4c340638187057e012416a401d8002522a00dc00103920ad40014019856a0b7a00ac0010012062c00183fb0ef9004e00080ce8013005400c8009002603c4239801e8027000400183fb003200540e4835700c5002600c80030036002400c801280370fec4a840198032559c1a680150006275451c836907aa072c54d4019869a005400183fb003203c4026801e8033142c01a814f08ea04fc00d4015800211d400a850b0032088ca1781eb05ca007494e80f6803b028c05a40098a1611d409f8101285e132c046827329220024946401b89e200ba00cc00100060fec00a8357019e0b7a00ac0f1003e005400c801b00060fec86b87d1115207aca6080c48037000c1fd80e280330054009c0e901e211d400183fb014625448d981010026141cb1184a6802703c4051800307f625440808019003e418400940198266084c830401581e2007c23a813f0146005408a80b51822084c2ce4015869a000c00a89df0e560f7ca6b827c802b000c1a683d906d21f5c0b840038006005400d8003002a007453c8019004a032c4f5402b94de03f446c82c90742051a012c0d7003300040748003002a007409f80190efa029a00cc01900050076001801d0e3e04fc2c2802501e24e4409b80d7149e33c2012c0010006005400e85850142281453b83f3039209540f38a6f0a8a0d2c523812b06de5764b26928d044d00760018015003729bc001801514ee006c00f82f70292273c1a689eb09a60a7400e8a47112a03cc104951905bd00760018015014a273c1a689eb0a8a01941bf86988037000c00a80a11409005600a83370442007c0508335003627844e2809d1415006e0748015066e02cc3f181cf0e8e0f9c1b88225023e0f0c1638201071617b40919263008a042a00ac015003e006c19a83372a220072011c0a5141500860f992570cea04247e44015802a03c400cc0350146001409684ed006e02a200ac18b0142102c00a8409066e0cd400c801d93f202dc4e14019858e006c49987c3003227745098a9b10a622bc188809b036a0e6c06590028033457c1638d2113aa1b8ca63864701960a0c15f4015866e00541b281b0802b0cdc1a8400b866e0062001c00300160cd400a8a6906b627ec08b833713be2a748d483c11561006e19b8cae803359944ef401581660cd400a80f50041005600080e903920cd40e780b30fc6181409f825502aa11d40c58695002a007c736813301d6362c0f64015839e02cc27980048023045c061400b94ee002c00f8a590e0e046c537800f86b602f2005c00314f21d1c00580e901ea03c409f84752722247406b85f72a1e0b42005c00103f2072412a8a6f05ee29dc2a2852707c6273c32980611439000e0748001001611d40078035027e004400f85f714b21d5c0e4800313d6043408b8ccb10c619dc519818d0546497c20d40038002002c0078a590392088c5198003114e1d72008c00b001e00d452c8757007e27ac0a780a9098a0412007c00b14b2003c07a8a6f2a56007a007c00b000200363ab877c80171d5c19a803b001a002c0f580a305a1003695c81eb03ce58aca878157099a020c01a888101b5002e07a80048007000452c81c903f209540ad400180020d3400a800d001e0ed4005801f003a006406440018022000c00080b9002a007400c804715bd004600a801b001e007400c801100460ccc4ef4023801a0da400d8011036a005400783b5003a006401183fd03ca2032011c0010172254400e801907a204d410d40038002002c00f80b90176000c00d800d0002002c051801d003200441b48f4906de1c9c0a98f5a802b003400783b50029006e006800f076a002c00f823d001a003c1da800b003e007400c80231746006c1a680d51671008e1b4800c8037006c00e801914ad006e007801d0032566c4ef400f803a006400d800b003e003c61f800d11722db41a68b13033a327a00dc00f001a002c00f89250fae54440588b36801f003c005801f00362774a88834d13f1006e006800b003e007400c801116260da41a68b6d063a0f5c65d8ba301e61f3c1c083a904121ff41c24015801608f400f400f801a002c00f801d00320052006c0010016007c05c801d003229e41c7834d033d002e074800b001a0004051801d0032071444280e10d2611d400d400b801a002c007808f0002028c00e807f004611b409383c7005a000405c801d00324c840658ade8047003400580d1001d006e00080a3003a01fc23281bd018d003e00780010146007406e817900cd002e00e800b099a0494072400b80220774006800f08360004051801d00fe0044005807d028a478411b400f8002028c00e807f017e0042006d043001a0d3400080a3003a01fc008846d025e049c08786fb04da4e444da847d019a25e44469280801b003400e807f0002028c236400d800202e40c6801d002201f40a84001810a0034007801b0002008c19b801d075a0d5400f834d04ba0b7c153838e800300041a6801d075a0d54192807f079a058c04381c28037003c000800d069a00741d68355064a))) (q (ReplayFast.packedGroup 5 0x54059800f046600441128251066e44e4894801721f612247b0882b05324d7c7e88f230052050200bc003061a221c0818f2320fe444c1219140802300040018015039e003c38f801f066e02cc0d78311043219c405d801105c23d8444a82fb22b60cd418c82a88023000400180bb0ce2086416c8f60801f00541198003066e07540e786f7066a004404f800f022e270a008c35b13ba2a6c52089f907b60042007c1cf0dee0cdc00181d5013e003c4ea4015801229e40048a77002a273ca828a6e802b00540008009000606bc1ce889b0f2e19c40e48a770ca229bc17b801d2366109c34e80a30dee446c2159132802b00041a68003029a0eb40d7800914ee15240e48651002a007c00b8a6f05ee1d3444e880900360be446d871f014609249b387bd098a132c26b84db0a1a006407985d90baa58ca00dc001001227ac00181af14ee15240e4865114b207e41ee811704b60f8c37b860d04aa03c406d81df06c211b200cc41d024e014200bc0090006005400f834d13d606bc53b85490e82291c01381bb07762054519889511361efc41d8797002e00cc52c401780120be4051802a802b00240a6834d13d629bc0008003035e002453b8549039219443a382f705d616ec3a68a4714b222548b8915b063228ca009c001000600640d740098002072415a82df056e005c001836907f606bc004877d076a2e9444e858100260054a7393f301220d3404940138002072400181af00122e9444f879d076a005c00983690b3229a200bc0010026000c1b481c9035e00241da8ba5113a227c2c0879d002e297ca7389cd069a516c4f440178002072400181af00122e9444e8581056a0b7c3288055055e0adc3a383fb002a539c00b89c9069a097200bc00301fe45c401389c4802b000400181c9023a03fc50540138002000c0e481af0296002654d800100260054004800306d2072415b82b5002e284c16f824501f203fc0138aff14ce45f4321801b0b760092004c00913f10056004801513f1009600f80f1039a049c14090b50452420c1578078802b00540c1401b8002000c0d781c900e6012a00cc0ad00a208ec87340158012005400083fb03920abc12e4015802a284c0ee836900062ac407f96190c8900560008128802721c4004c0010006072400982df069a277439583d3056e005c53380ff1425000e00a800900060fec0128019057e10b4217801b288e0634016805303d500b607484750822129a00cc0010006072400c80e90cd200b400183fb00120054012813f031611d40f381eb00ee1a743b3815d03b2014c217841112a2063408092191e6a0f3426586d701e647a400f82671b5e) (q (ReplayFast.packedGroup 3 0x1c0e480ad04aa0044088800501460b3488c401180020724005800310be299c0d7854b2aee218c05587cd148229543e1915f069e05d2007c9dd000f0004001800b0eae06bc0e480070a920cac1f295110ac6007c00789cb102a2254450820b042d003e00081c90016000c3ab832b000e217c4e681af0a921944499915f0e9a1b8c4ea400b801e2ac4007800b0029003e00a81cf001e1c7c00f83370022277454d809d03fd004600080e9002a02cc0078233002208940d18003039e1c7c00f83370fc61d1c00b937f02da177c0008003035e072432880190c2a10940ac80208033008c4e240178002072400181af0ca2) (ReplayFast.packedGroup 2 0x40018005001a002a001c005001229bc0048005033e00040018009000a002c0e4834d13d60e3c00f80cb04aa004c82487b90bc21e2c8a281e124ad00160018335066e002c3ab832b2a22007c065800100160cd43ab8003066e0caca88801f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40279 : (runProg 6 (evenMask 217) (s40279,get4 s40279 0) p40279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h80 h99 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R (R Z7369 u64 64) u99 99),(R u1 Z3 1)⟩,⟨(R u24 Z995 24),(R (R Z4786 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1639,Z5512,Z1639,Z1639⟩,⟨(R u113 Z2603 113),(R Z6502 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3829,(R Z7565 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1155 24),(R (R Z4863 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1924,Z5742,Z1924,Z1924⟩,⟨(R Z2810 u39 39),(R Z6638 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z491,Z4132,(R (R Z7770 u99 99) u104 104),Z491⟩,⟨Z1355,(R Z5155 u126 126),Z1355,Z1355⟩,⟨(R Z2241 u99 99),(R Z6070 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z3005 60),(R Z6841 u44 44),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z767,Z4468,Z767,Z767⟩,⟨(R u29 Z1469 29),Z5339,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6254,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3314 u126 126),(R Z7094 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7494 u44 44),(R u65 Z31 65)⟩,⟨Z1018,(R (R Z4804 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1729,(R Z5568 u106 106),Z1729,Z1729⟩,⟨Z2666,(R Z6540 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z268 u8 8),Z3880,(R Z7622 u64 64),(R Z268 u8 8)⟩,⟨(R Z1198 u88 88),(R (R Z4890 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2019 103),Z5954,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2840,Z6678,Z2840,Z2840⟩⟩,⟨⟨Z550,Z4216,(R (R Z7801 u44 44) u104 104),Z550⟩,⟨Z1388,(R Z5215 u106 106),Z1388,Z1388⟩,⟨(R u109 Z2316 109),Z6106,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,Z6876,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4586,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5381,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),Z6352,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R Z7181 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R Z7524 u44 44),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4824 u8 8) u72 72) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),Z5653,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2719 113),(R (R Z6572 u99 99) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R (R Z3992 u8 8) u72 72),(R Z7709 u104 104),Z300⟩,⟨Z1254,(R Z5071 u126 126),Z1254,Z1254⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5996 u99 99),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6761,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z579 12),Z4300,(R Z7836 u64 64),(R u12 Z579 12)⟩,⟨Z1410,Z5253,Z1410,Z1410⟩,⟨(R u45 Z2333 45),Z6160,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6953,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z927,(R Z4732 u126 126),Z927,Z927⟩,⟨(R u29 Z1510 29),(R Z5429 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),Z6386,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,(R Z7269 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R Z7541 u104 104),(R u1 Z101 1)⟩,⟨Z1128,(R (R Z4843 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1860,Z5694,Z1860,Z1860⟩,⟨Z2770,(R (R Z6604 u44 44) u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4030 u8 8) u72 72),(R (R Z7734 u44 44) u99 99),(R u1 Z408 1)⟩,⟨Z1329,Z5104,Z1329,Z1329⟩,⟨Z2189,(R Z6028 u64 64),Z2189,Z2189⟩,⟨Z2952,(R Z6805 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z708 80),Z4356,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u60 Z1426 60),(R Z5294 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2395 45),(R Z6208 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3235 u64 64),(R Z7030 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z969,(R (R Z4768 u8 8) u72 72),Z969,Z969⟩,⟨(R u29 Z1567 29),(R Z5457 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R Z6424 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,Z7314,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7381 u44 44),(R u65 Z19 65)⟩,⟨Z999,(R (R Z4790 u8 8) u72 72),Z999,Z999⟩,⟨(R u80 Z1648 80),Z5526,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2616 113),Z6512,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3858,Z7586,(R (R Z193 u72 72) u76 76)⟩,⟨Z1164,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1164,Z1164⟩,⟨Z1937,(R Z5759 u126 126),Z1937,Z1937⟩,⟨Z2817,(R (R Z6652 u44 44) u64 64),Z2817,Z2817⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4164 u106 106),(R (R Z7777 u44 44) u99 99),(R (R Z508 u76 76) u106 106)⟩,⟨Z1359,Z5161,Z1359,Z1359⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6078,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3011,(R (R Z6849 u44 44) u99 99),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z813 80),(R Z4508 u126 126),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1477 29),(R Z5345 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2473,(R Z6268 u44 44),Z2473,Z2473⟩,⟨Z3319,(R Z7136 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7500 u64 64),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z4809 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1736,Z5587,Z1736,Z1736⟩,⟨(R Z2675 u124 124),Z6548,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z282,Z3885,(R Z7689 u104 104),Z282⟩,⟨(R u24 Z1205 24),(R (R (R Z4896 u8 8) u72 72) u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5964,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2846,(R Z6688 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z556,(R Z4248 u126 126),(R (R Z7811 u64 64) u104 104),Z556⟩,⟨Z1394,Z5225,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z6126,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),(R Z6883 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z894,(R Z4616 u126 126),Z894,Z894⟩,⟨(R u93 Z1498 93),Z5389,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),Z6364,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,(R Z7207 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7529,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5662,Z1819,Z1819⟩,⟨Z2736,(R Z6580 u99 99),Z2736,Z2736⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4002 u8 8) u72 72),(R Z7714 u44 44),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5079,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,(R Z6004 u44 44),Z2107,Z2107⟩,⟨Z2893,(R Z6770 u99 99),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,Z7844,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,Z5259,Z1414,Z1414⟩,⟨(R u45 Z2337 45),Z6178,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6985 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z932,(R (R Z4754 u8 8) u72 72),Z932,Z932⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),Z6396,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3458,Z7280,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R (R Z7545 u64 64) u104 104),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z4848 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R Z1867 u99 99) u104 104),Z5716,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2779,(R Z6612 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4034 u8 8) u72 72),(R Z7742 u104 104),(R u65 Z441 65)⟩,⟨Z1336,(R Z5125 u126 126),Z1336,Z1336⟩,⟨(R Z2214 u44 44),Z6036,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,(R Z6811 u44 44),Z2965,Z2965⟩⟩,⟨⟨Z715,Z4370,Z715,Z715⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5308 u126 126),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2411 109),Z6216,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3258,Z7057,Z3258,Z3258⟩⟩,⟨⟨Z980,(R (R Z4772 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1581 93),Z5469,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6432,Z2575,Z2575⟩,⟨Z3545,Z7330,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7391 u64 64),(R u65 Z23 65)⟩,⟨Z1003,(R (R Z4795 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2639 60),Z6520,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7599 u99 99),(R u65 Z226 65)⟩,⟨Z1190,(R (R (R Z4874 u8 8) u72 72) u126 126),Z1190,Z1190⟩,⟨Z1967,(R Z5796 u106 106),Z1967,Z1967⟩,⟨Z2822,Z6660,Z2822,Z2822⟩⟩,⟨⟨Z512,Z4188,(R Z7789 u99 99),Z512⟩,⟨Z1369,(R Z5177 u106 106),Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z6086,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,(R Z6857 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4548 u126 126),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1486 93),Z5357,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),Z6278,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3327,(R (R Z7151 u64 64) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R Z7515 u44 44),(R u1 Z40 1)⟩,⟨Z1035,(R (R Z4814 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1754,Z5613,Z1754,Z1754⟩,⟨(R Z2679 u124 124),Z6556,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z292,(R (R Z3979 u8 8) u72 72),Z7694,Z292⟩,⟨(R u24 Z1212 24),(R (R (R Z4903 u8 8) u72 72) u126 126),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2041,Z5976,Z2041,Z2041⟩,⟨(R u24 Z2853 24),(R Z6700 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z560 u76 76),Z4258,(R (R Z7822 u44 44) u64 64),(R Z560 u76 76)⟩,⟨Z1401,Z5234,Z1401,Z1401⟩,⟨(R u109 Z2324 109),(R Z6134 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3056 60),Z6930,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z907,(R (R Z4668 u106 106) u126 126),Z907,Z907⟩,⟨(R u29 Z1502 29),(R Z5406 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R Z6372 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3378,(R Z7240 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3760,(R Z7533 u99 99),Z87⟩,⟨Z1095,(R (R Z4833 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1825,(R Z5670 u126 126),Z1825,Z1825⟩,⟨Z2748,(R Z6588 u99 99),Z2748,Z2748⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4012 u8 8) u72 72),Z7720,(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),Z5090,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u106 106),Z6012,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2927 113),(R Z6778 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4330,(R Z7848 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1418,Z5267,Z1418,Z1418⟩,⟨(R u109 Z2359 109),Z6190,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3181 u64 64),(R (R Z7002 u44 44) u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z941,(R (R Z4758 u8 8) u72 72),Z941,Z941⟩,⟨Z1553,(R Z5441 u126 126),Z1553,Z1553⟩,⟨(R u49 Z2532 49),Z6408,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,(R Z7286 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R Z7549 u44 44),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),(R (R Z4853 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5723 u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2784 u126 126),(R Z6622 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z455,(R (R (R Z4043 u8 8) u72 72) u126 126),(R Z7749 u44 44),Z455⟩,⟨Z1344,(R Z5136 u126 126),Z1344,Z1344⟩,⟨Z2222,Z6050,Z2222,Z2222⟩,⟨(R (R Z2996 u106 106) u124 124),Z6829,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4388,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1444,Z5314,Z1444,Z1444⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6228,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3263,Z7085,Z3263,Z3263⟩⟩,⟨⟨Z986,(R (R (R Z4777 u8 8) u72 72) u106 106),Z986,Z986⟩,⟨(R u93 Z1591 93),Z5475,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3559,(R Z7345 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7490,(R u65 Z27 65)⟩,⟨(R u24 Z1007 24),(R (R Z4800 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5541,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2651,(R Z6532 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z244,Z3875,(R Z7609 u104 104),Z244⟩,⟨Z1194,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1194,Z1194⟩,⟨(R Z1973 u104 104),Z5806,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2830 103),Z6668,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z519 12),Z4200,(R (R Z7797 u44 44) u104 104),(R u12 Z519 12)⟩,⟨Z1381,Z5207,Z1381,Z1381⟩,⟨(R u45 Z2312 45),Z6094,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3041,(R Z6864 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4564 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R Z5375 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2495 49),Z6288,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3335,(R Z7171 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,Z7520,(R u1 Z44 1)⟩,⟨Z1039,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1039,Z1039⟩,⟨(R Z1762 u106 106),(R Z5623 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2705,Z6564,Z2705,Z2705⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3984 u8 8) u72 72),(R (R Z7704 u64 64) u99 99),(R Z296 u72 72)⟩,⟨(R u24 Z1223 24),Z5062,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2051 u39 39),Z5988,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2867,(R Z6712 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z564,Z4276,(R (R Z7826 u44 44) u64 64),Z564⟩,⟨Z1406,Z5246,Z1406,Z1406⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6949,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z922,(R Z4704 u126 126),Z922,Z922⟩,⟨(R u29 Z1506 29),Z5419,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),Z6379,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,Z7254,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7537 u99 99),(R u1 Z91 1)⟩,⟨(R u24 Z1108 24),(R (R Z4838 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1834,Z5679,Z1834,Z1834⟩,⟨Z2754,(R Z6596 u99 99),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4023 u8 8) u72 72) u106 106),(R Z7726 u64 64),(R u103 Z345 103)⟩,⟨Z1322,Z5096,Z1322,Z1322⟩,⟨(R Z2158 u44 44),Z6020,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2942,(R Z6798 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),(R Z4342 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1422 60),Z5279,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2383 45),(R Z6198 u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3229,(R Z7017 u44 44),Z3229,Z3229⟩⟩,⟨⟨Z960,(R (R Z4763 u8 8) u72 72),Z960,Z960⟩,⟨(R u29 Z1557 29),(R Z5447 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),(R Z6416 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,Z7309,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3821,Z7555,(R Z164 u8 8)⟩,⟨Z1148,(R (R Z4858 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z5736 u106 106) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2796,(R Z6630 u44 44),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z471 12),Z4122,Z7761,(R u12 Z471 12)⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨(R Z2237 u99 99),Z6062,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u60 Z3000 60),Z6836,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4420,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5320 u106 106),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6242,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3310,Z7089,Z3310,Z3310⟩⟩,⟨⟨Z991,(R (R (R Z4782 u8 8) u72 72) u126 126),Z991,Z991⟩,⟨(R u93 Z1595 93),(R Z5493 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2589 49),Z6494,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3572,(R Z7352 u64 64),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R Z7370 u44 44) u104 104),(R u1 Z4 1)⟩,⟨(R u24 Z996 24),(R (R Z4787 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u80 Z1642 80),Z5521,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2605 113),(R Z6504 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3852,(R Z7581 u44 44),(R Z190 u72 72)⟩,⟨(R u24 Z1156 24),(R (R Z4864 u8 8) u72 72),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1930,(R Z5748 u126 126),Z1930,Z1930⟩,⟨(R Z2812 u39 39),(R Z6640 u44 44),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z502,Z4136,(R (R Z7771 u99 99) u104 104),Z502⟩,⟨Z1356,Z5156,Z1356,Z1356⟩,⟨Z2273,(R Z6072 u104 104),Z2273,Z2273⟩,⟨(R u60 Z3006 60),Z6842,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z776,Z4476,Z776,Z776⟩,⟨(R u29 Z1471 29),Z5341,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2467,Z6256,Z2467,Z2467⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7106 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7495,(R u65 Z32 65)⟩,⟨Z1019,(R (R (R Z4806 u8 8) u72 72) u106 106),Z1019,Z1019⟩,⟨Z1730,(R (R Z5570 u106 106) u126 126),Z1730,Z1730⟩,⟨Z2667,(R Z6542 u44 44),Z2667,Z2667⟩⟩,⟨⟨(R Z269 u8 8),Z3881,Z7625,(R Z269 u8 8)⟩,⟨(R Z1199 u88 88),(R (R (R Z4892 u8 8) u72 72) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2023 103),Z5956,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2841,Z6680,Z2841,Z2841⟩⟩,⟨⟨Z551,Z4218,(R (R (R Z7802 u44 44) u64 64) u104 104),Z551⟩,⟨Z1390,(R Z5220 u126 126),Z1390,Z1390⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),(R Z6877 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),(R Z5383 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z6358,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,Z7182,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,Z7525,(R u65 Z65 65)⟩,⟨Z1065,(R (R Z4825 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1789,Z5654,Z1789,Z1789⟩,⟨(R u113 Z2720 113),(R (R Z6574 u44 44) u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,(R (R Z3994 u8 8) u72 72),(R (R Z7711 u64 64) u104 104),Z314⟩,⟨(R u29 Z1255 29),Z5072,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2056 u8 8),(R Z5998 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6763 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4308 u126 126),(R Z7839 u64 64),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1411,Z5254,Z1411,Z1411⟩,⟨(R u45 Z2334 45),Z6164,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6958 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z928,(R (R Z4751 u8 8) u72 72),Z928,Z928⟩,⟨(R u93 Z1527 93),Z5430,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R (R Z7271 u64 64) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R Z7542 u104 104),(R u1 Z102 1)⟩,⟨Z1131,(R (R Z4844 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1864,Z5697,Z1864,Z1864⟩,⟨Z2772,(R Z6606 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4031 u8 8) u72 72),(R Z7735 u99 99),(R u1 Z414 1)⟩,⟨Z1330,Z5106,Z1330,Z1330⟩,⟨Z2206,Z6030,Z2206,Z2206⟩,⟨(R u60 Z2958 60),Z6807,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4362 u126 126),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u12 Z1427 12),(R (R Z5296 u106 106) u126 126),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2398 45),Z6210,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,Z7037,Z3237,Z3237⟩⟩,⟨⟨Z970,(R (R Z4769 u8 8) u72 72),Z970,Z970⟩,⟨(R u29 Z1568 29),(R Z5462 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),Z6426,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z7318,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R (R Z7382 u44 44) u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z1000 24),(R (R (R Z4792 u8 8) u72 72) u106 106),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u80 Z1651 80),Z5528,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2626 u99 99),Z6514,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R Z7587 u64 64),(R u1 Z195 1)⟩,⟨Z1174,(R (R Z4870 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1940,(R (R Z5772 u106 106) u126 126),Z1940,Z1940⟩,⟨(R u103 Z2819 103),Z6654,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4176,(R (R (R Z7781 u44 44) u64 64) u99 99),(R (R Z509 u76 76) u106 106)⟩,⟨Z1360,(R Z5163 u126 126),Z1360,Z1360⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6080,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3012,(R Z6850 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z819 80),Z4512,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1483 29),(R Z5350 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2474 80),Z6270,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3320,(R Z7142 u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7512,(R u1 Z37 1)⟩,⟨Z1029,(R (R (R Z4811 u8 8) u72 72) u126 126),Z1029,Z1029⟩,⟨Z1737,Z5588,Z1737,Z1737⟩,⟨(R Z2676 u124 124),Z6550,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z283,Z3886,(R Z7690 u44 44),Z283⟩,⟨(R u24 Z1206 24),(R (R Z4897 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5966,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u24 Z2847 24),Z6692,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z557,Z4252,(R (R Z7814 u64 64) u104 104),Z557⟩,⟨Z1395,Z5226,Z1395,Z1395⟩,⟨(R u109 Z2321 109),Z6128,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u124 124),Z6887,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z904,Z4618,Z904,Z904⟩,⟨(R u93 Z1499 93),(R Z5399 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R Z6366 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,Z7209,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R Z7530 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5663,Z1821,Z1821⟩,⟨Z2737,(R Z6582 u99 99),Z2737,Z2737⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4006 u8 8) u72 72),(R Z7715 u44 44),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),Z5082,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6006,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z6771 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R Z7845 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1415,(R Z5261 u106 106),Z1415,Z1415⟩,⟨(R u45 Z2338 45),Z6180,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6987,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z933,(R (R Z4755 u8 8) u72 72),Z933,Z933⟩,⟨(R u93 Z1532 93),(R Z5436 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R Z6398 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,(R Z7282 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7546 u44 44),(R u65 Z116 65)⟩,⟨Z1141,(R (R Z4849 u8 8) u72 72),Z1141,Z1141⟩,⟨(R Z1868 u99 99),(R Z5718 u106 106),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R Z2781 u126 126),(R Z6616 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4036 u8 8) u72 72),(R Z7743 u104 104),(R u65 Z446 65)⟩,⟨Z1337,Z5128,Z1337,Z1337⟩,⟨Z2218,Z6038,Z2218,Z2218⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6812,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z722,Z4374,Z722,Z722⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5309,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6218,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3259,(R Z7067 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z983,(R (R Z4773 u8 8) u72 72),Z983,Z983⟩,⟨(R u93 Z1582 93),(R Z5471 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3546,(R Z7331 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7394 u64 64),(R u65 Z24 65)⟩,⟨Z1004,(R (R (R Z4797 u8 8) u72 72) u126 126),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5533,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2645 60),Z6524,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R (R Z7604 u64 64) u99 99),(R u65 Z227 65)⟩,⟨Z1191,(R (R Z4875 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1969,(R (R Z5800 u106 106) u126 126),Z1969,Z1969⟩,⟨(R u103 Z2823 103),Z6662,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z513 12),Z4190,(R (R Z7790 u64 64) u99 99),(R u12 Z513 12)⟩,⟨Z1370,(R Z5192 u126 126),Z1370,Z1370⟩,⟨(R u45 Z2298 45),Z6088,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3025,(R Z6858 u104 104),Z3025,Z3025⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4552,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1487 93),(R Z5361 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z6280,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R (R Z7157 u44 44) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7516,(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),(R (R Z4815 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1759 u106 106),(R Z5615 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2680 u124 124),Z6558,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z293,(R (R Z3980 u8 8) u72 72),(R Z7696 u64 64),Z293⟩,⟨(R u24 Z1214 24),Z5057,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2042,Z5978,Z2042,Z2042⟩,⟨(R u24 Z2856 24),Z6704,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z561 u76 76),Z4266,(R Z7823 u44 44),(R Z561 u76 76)⟩,⟨Z1402,Z5237,Z1402,Z1402⟩,⟨(R u109 Z2325 109),(R Z6136 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3061 60),(R Z6931 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z908,(R Z4672 u106 106),Z908,Z908⟩,⟨(R u29 Z1503 29),Z5407,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),(R Z6376 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,(R Z7241 u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7534 u99 99),Z88⟩,⟨(R u24 Z1096 24),(R (R Z4834 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1828,Z5671,Z1828,Z1828⟩,⟨Z2749,(R Z6590 u99 99),Z2749,Z2749⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4014 u8 8) u72 72),(R Z7722 u64 64),(R u103 Z342 103)⟩,⟨Z1304,Z5092,Z1304,Z1304⟩,⟨Z2153,Z6014,Z2153,Z2153⟩,⟨(R u113 Z2933 113),Z6793,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4331,(R Z7852 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1419 12),(R Z5270 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2364 109),Z6192,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3182 u64 64),(R (R Z7008 u64 64) u99 99),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z957,(R (R Z4759 u8 8) u72 72),Z957,Z957⟩,⟨(R u29 Z1554 29),Z5442,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),Z6410,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,(R Z7291 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R Z7550 u44 44),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R (R Z4854 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1894 u39 39),Z5724,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2785 u126 126),(R Z6624 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,(R (R (R Z4044 u8 8) u72 72) u126 126),(R Z7751 u44 44),Z459⟩,⟨Z1345,Z5137,Z1345,Z1345⟩,⟨Z2225,Z6052,Z2225,Z2225⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z6831 u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4408,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1450,Z5316,Z1450,Z1450⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6230 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3298,(R Z7086 u99 99),Z3298,Z3298⟩⟩,⟨⟨Z988,(R (R Z4778 u8 8) u72 72),Z988,Z988⟩,⟨(R u93 Z1592 93),Z5477,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),Z6442,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3561,(R Z7346 u44 44),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,Z7491,(R u65 Z28 65)⟩,⟨(R u24 Z1008 24),(R (R Z4801 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5547,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,(R Z6534 u99 99),Z2660,Z2660⟩⟩,⟨⟨Z247,Z3876,(R (R Z7611 u64 64) u104 104),Z247⟩,⟨(R Z1195 u88 88),(R (R (R (R Z4887 u8 8) u72 72) u106 106) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5812 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2832 103),(R Z6672 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z522 12),Z4204,(R (R Z7798 u44 44) u104 104),(R u12 Z522 12)⟩,⟨Z1383,Z5208,Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z6096,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R Z6866 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4565,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),Z5376,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2497 49),(R Z6290 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,Z7178,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z7521 u64 64),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),(R (R Z4820 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1763 u106 106),(R (R Z5636 u106 106) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2708 113),(R Z6566 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3986 u8 8) u72 72),(R (R Z7705 u44 44) u104 104),(R Z297 u72 72)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5063,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5990,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2868,(R Z6724 u44 44),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z567 12),Z4277,(R (R Z7831 u44 44) u64 64),(R u12 Z567 12)⟩,⟨Z1407,Z5247,Z1407,Z1407⟩,⟨(R u45 Z2330 45),Z6150,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z6950 u99 99),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z923,(R Z4714 u126 126),Z923,Z923⟩,⟨(R u29 Z1507 29),Z5422,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6380,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,(R Z7256 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R (R Z7538 u64 64) u99 99),(R u1 Z92 1)⟩,⟨(R u24 Z1111 24),(R (R Z4839 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1837,(R (R Z5691 u106 106) u126 126),Z1837,Z1837⟩,⟨Z2757,(R (R Z6598 u64 64) u99 99),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4024 u8 8) u72 72) u106 106),Z7727,(R u103 Z346 103)⟩,⟨Z1323,(R Z5100 u126 126),Z1323,Z1323⟩,⟨(R Z2159 u44 44),Z6022,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2946,(R Z6799 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),Z4348,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5281,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2385 45),(R Z6200 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),(R Z7020 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z962,(R (R Z4764 u8 8) u72 72),Z962,Z962⟩,⟨(R u29 Z1564 29),(R Z5452 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z6418 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,(R Z7311 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z177,Z3823,(R Z7556 u64 64),Z177⟩,⟨(R u24 Z1149 24),(R (R Z4859 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5737 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2802,(R Z6632 u44 44),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z472 12),Z4124,(R Z7762 u64 64),(R u12 Z472 12)⟩,⟨Z1350,Z5144,Z1350,Z1350⟩,⟨Z2238,Z6064,Z2238,Z2238⟩,⟨(R u60 Z3002 60),(R Z6838 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4426,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5325 u126 126),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6244,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7091,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z992,(R (R Z4783 u8 8) u72 72),Z992,Z992⟩,⟨Z1606,Z5495,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z6496,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3574,Z7360,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R Z7375 u104 104),(R u1 Z10 1)⟩,⟨Z997,(R (R Z4788 u8 8) u72 72),Z997,Z997⟩,⟨(R u80 Z1644 80),Z5523,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2612 113),(R Z6508 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3854,Z7582,(R Z191 u76 76)⟩,⟨(R u24 Z1158 24),(R (R (R Z4866 u8 8) u72 72) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1931,(R Z5752 u126 126),Z1931,Z1931⟩,⟨Z2815,(R Z6644 u44 44),Z2815,Z2815⟩⟩,⟨⟨(R Z506 u76 76),Z4149,(R (R (R Z7775 u64 64) u99 99) u104 104),(R Z506 u76 76)⟩,⟨Z1357,(R Z5158 u106 106),Z1357,Z1357⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6074 u44 44),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3008 60),(R Z6847 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u80 Z806 80),Z4492,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1472 29),Z5342,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2468 80),(R Z6258 u99 99),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3317,(R Z7121 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7498,(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4807 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1734,(R Z5571 u106 106),Z1734,Z1734⟩,⟨Z2670,(R Z6544 u44 44),Z2670,Z2670⟩⟩,⟨⟨(R Z270 u8 8),Z3882,(R Z7631 u64 64),(R Z270 u8 8)⟩,⟨(R u24 Z1202 24),(R (R Z4893 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5958,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2843,Z6682,Z2843,Z2843⟩⟩,⟨⟨Z554,Z4220,(R (R Z7807 u64 64) u104 104),Z554⟩,⟨Z1391,Z5221,Z1391,Z1391⟩,⟨(R u109 Z2318 109),Z6118,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),(R Z6880 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4593 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z5386,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),Z6360,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,(R Z7187 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7527,(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),(R Z5656 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2731,(R (R Z6576 u44 44) u99 99),Z2731,Z2731⟩⟩,⟨⟨Z317,(R (R Z3996 u8 8) u72 72),(R Z7712 u44 44),Z317⟩,⟨Z1278,Z5073,Z1278,Z1278⟩,⟨Z2083,(R Z6000 u104 104),Z2083,Z2083⟩,⟨(R (R Z2891 u88 88) u104 104),Z6766,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4310,(R Z7841 u64 64),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1412,(R Z5256 u126 126),Z1412,Z1412⟩,⟨(R u45 Z2335 45),(R Z6168 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6982,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z930,(R (R Z4752 u8 8) u72 72),Z930,Z930⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),Z6392,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,(R Z7275 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R Z7543 u104 104),(R u1 Z103 1)⟩,⟨Z1138,(R (R Z4845 u8 8) u72 72),Z1138,Z1138⟩,⟨(R (R Z1865 u99 99) u104 104),Z5701,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2773,(R Z6608 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4032 u8 8) u72 72),(R (R Z7740 u64 64) u99 99),(R u65 Z434 65)⟩,⟨Z1333,Z5114,Z1333,Z1333⟩,⟨Z2209,Z6032,Z2209,Z2209⟩,⟨(R u60 Z2959 60),(R Z6809 u99 99),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z711 80),Z4366,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5297 u106 106),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2409 109),Z6212,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3242,Z7039,Z3242,Z3242⟩⟩,⟨⟨Z971,(R (R Z4770 u8 8) u72 72),Z971,Z971⟩,⟨(R u29 Z1569 29),Z5464,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2558 113),Z6428,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3524,(R Z7319 u64 64),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7387 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1001 24),(R (R Z4793 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1654 u88 88),(R Z5530 u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2628,Z6516,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R Z7589 u104 104),(R u1 Z200 1)⟩,⟨Z1186,(R (R Z4871 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1943,(R Z5773 u106 106),Z1943,Z1943⟩,⟨Z2820,Z6656,Z2820,Z2820⟩⟩,⟨⟨(R Z510 u106 106),(R Z4184 u126 126),(R (R Z7786 u64 64) u99 99),(R Z510 u106 106)⟩,⟨Z1363,Z5164,Z1363,Z1363⟩,⟨(R (R Z2293 u76 76) u124 124),Z6082,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3015,(R (R Z6855 u64 64) u99 99),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4526 u106 106),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1484 93),Z5353,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2477 80),Z6272,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3321,(R (R Z7144 u64 64) u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R Z7513 u99 99),(R u1 Z38 1)⟩,⟨Z1030,(R (R Z4812 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1750,Z5599,Z1750,Z1750⟩,⟨Z2677,Z6552,Z2677,Z2677⟩⟩,⟨⟨Z290,Z3910,Z7691,Z290⟩,⟨(R u24 Z1208 24),(R (R (R Z4899 u8 8) u72 72) u126 126),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5968,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u24 Z2850 24),Z6694,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z558,Z4254,(R (R Z7816 u64 64) u104 104),Z558⟩,⟨Z1396,(R Z5228 u106 106),Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z6130,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,Z6901,Z3051,Z3051⟩⟩,⟨⟨Z905,Z4620,Z905,Z905⟩,⟨Z1500,(R (R Z5401 u106 106) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z6368 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,Z7212,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R Z7531 u99 99) u104 104),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,(R Z5665 u106 106),Z1822,Z1822⟩,⟨Z2742,(R Z6584 u99 99),Z2742,Z2742⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4007 u8 8) u72 72),(R Z7716 u44 44),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),Z5087,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6008,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),(R Z6772 u44 44),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4322,Z7846,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1416 12),Z5264,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2339 45),Z6182,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),(R Z6991 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z934,(R (R Z4756 u8 8) u72 72),Z934,Z934⟩,⟨(R u93 Z1534 93),Z5438,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),(R Z6400 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,Z7284,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R Z7547 u44 44),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),(R (R Z4850 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5719,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2782 u126 126),(R Z6618 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4041 u8 8) u72 72) u126 126),(R (R Z7747 u64 64) u104 104),(R u65 Z447 65)⟩,⟨Z1341,Z5129,Z1341,Z1341⟩,⟨Z2219,Z6046,Z2219,Z2219⟩,⟨(R (R Z2994 u124 124) u126 126),Z6815,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z724,Z4380,Z724,Z724⟩,⟨Z1440,(R Z5312 u126 126),Z1440,Z1440⟩,⟨(R u109 Z2420 109),Z6220,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,Z7082,Z3260,Z3260⟩⟩,⟨⟨Z984,(R (R Z4774 u8 8) u72 72),Z984,Z984⟩,⟨(R u93 Z1583 93),Z5472,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2577 49),Z6436,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3547,Z7343,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7396 u64 64),(R u65 Z25 65)⟩,⟨Z1005,(R (R Z4798 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2646 60),Z6526,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R (R Z7605 u44 44) u104 104),(R u65 Z232 65)⟩,⟨Z1192,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1192,Z1192⟩,⟨(R Z1971 u104 104),(R Z5801 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2827 103),Z6664,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z517 12),Z4194,(R (R Z7795 u64 64) u99 99),(R u12 Z517 12)⟩,⟨Z1376,Z5196,Z1376,Z1376⟩,⟨(R u45 Z2300 45),Z6090,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3037,(R (R Z6862 u64 64) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4553,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1488 93),Z5362,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),Z6284,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3331,Z7165,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,Z7517,(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),(R (R Z4816 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1760 u106 106),Z5619,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2681,Z6560,Z2681,Z2681⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3982 u8 8) u72 72),(R (R Z7698 u44 44) u99 99),(R Z294 u72 72)⟩,⟨(R u24 Z1216 24),Z5058,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2044,Z5980,Z2044,Z2044⟩,⟨(R u24 Z2859 24),(R Z6706 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z562 u76 76),Z4273,(R Z7824 u44 44),(R Z562 u76 76)⟩,⟨Z1403,Z5238,Z1403,Z1403⟩,⟨(R u109 Z2326 109),(R Z6138 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3067 60),Z6946,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z920,(R Z4688 u126 126),Z920,Z920⟩,⟨(R u29 Z1504 29),Z5414,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),Z6377,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,Z7245,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R Z7535 u99 99),(R u1 Z89 1)⟩,⟨(R u24 Z1099 24),(R (R (R Z4836 u8 8) u72 72) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1830,Z5676,Z1830,Z1830⟩,⟨Z2750,(R Z6592 u99 99),Z2750,Z2750⟩⟩,⟨⟨Z343,(R (R Z4016 u8 8) u72 72),Z7724,Z343⟩,⟨Z1307,Z5093,Z1307,Z1307⟩,⟨Z2156,Z6016,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z6795,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z671,Z4334,Z671,Z671⟩,⟨(R u60 Z1420 60),(R Z5275 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6194,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3183,(R (R Z7009 u44 44) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z958,(R (R (R Z4761 u8 8) u72 72) u106 106),Z958,Z958⟩,⟨(R u29 Z1555 29),Z5444,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),Z6412,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,(R Z7292 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R (R Z7551 u44 44) u64 64),Z141⟩,⟨Z1146,(R (R Z4855 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5732 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2786 u126 126),(R (R Z6626 u64 64) u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4046 u8 8) u72 72),(R (R Z7753 u44 44) u64 64),(R u12 Z460 12)⟩,⟨Z1347,Z5139,Z1347,Z1347⟩,⟨Z2231,Z6058,Z2231,Z2231⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6832 u44 44),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4416 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1460 u76 76),Z5317,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2424 109),(R Z6232 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3299,(R Z7087 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z989,(R (R Z4779 u8 8) u72 72),Z989,Z989⟩,⟨(R u93 Z1593 93),(R Z5479 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z6444,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3564,Z7350,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7492 u99 99),(R u65 Z29 65)⟩,⟨Z1009,(R (R Z4802 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1712,Z5555,Z1712,Z1712⟩,⟨Z2661,(R Z6536 u99 99),Z2661,Z2661⟩⟩,⟨⟨Z255,Z3878,(R Z7612 u44 44),Z255⟩,⟨(R Z1196 u88 88),(R (R (R Z4888 u8 8) u72 72) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R Z5816 u126 126),Z1975,Z1975⟩,⟨(R u103 Z2833 103),Z6674,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z531,Z4206,(R (R Z7799 u44 44) u104 104),Z531⟩,⟨Z1384,Z5210,Z1384,Z1384⟩,⟨(R u109 Z2314 109),(R Z6098 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,(R (R Z6868 u44 44) u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4568,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),Z5378,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2498 49),(R Z6292 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,(R Z7179 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R Z7522 u99 99),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),(R (R Z4821 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1786 u39 39),(R Z5648 u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2713 113),(R Z6568 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,(R (R Z3988 u8 8) u72 72),(R Z7706 u104 104),Z298⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5066 u106 106),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5992,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2871,(R Z6756 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u12 Z568 12),Z4280,(R (R Z7832 u44 44) u64 64),(R u12 Z568 12)⟩,⟨Z1408,Z5249,Z1408,Z1408⟩,⟨(R u45 Z2331 45),Z6154,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6951 u104 104),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z924,(R Z4716 u126 126),Z924,Z924⟩,⟨(R u29 Z1508 29),(R Z5424 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3433,(R Z7262 u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R (R Z7539 u44 44) u104 104),(R u1 Z99 1)⟩,⟨Z1114,(R (R Z4840 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1858,(R Z5692 u106 106),Z1858,Z1858⟩,⟨Z2763,(R (R Z6600 u64 64) u99 99),Z2763,Z2763⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4025 u8 8) u72 72),(R Z7731 u64 64),(R Z347 u72 72)⟩,⟨Z1327,Z5101,Z1327,Z1327⟩,⟨(R Z2160 u44 44),Z6024,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2947 60),Z6800,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4350,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1424,(R Z5283 u126 126),Z1424,Z1424⟩,⟨(R u45 Z2386 45),(R Z6202 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3233 u64 64),(R (R Z7021 u44 44) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z967,(R (R (R Z4766 u8 8) u72 72) u126 126),Z967,Z967⟩,⟨(R u29 Z1565 29),Z5453,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R Z6420 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,(R Z7312 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z183,Z3824,Z7559,Z183⟩,⟨(R u24 Z1151 24),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5739,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2808 u39 39),(R Z6634 u44 44),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u12 Z475 12),Z4128,(R Z7767 u64 64),(R u12 Z475 12)⟩,⟨Z1353,(R Z5146 u126 126),Z1353,Z1353⟩,⟨(R Z2239 u99 99),(R Z6066 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u60 Z3003 60),(R Z6839 u99 99),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4444 u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5330,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6250,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7092,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z993,(R (R Z4784 u8 8) u72 72),Z993,Z993⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5497 u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6498 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3575,(R Z7361 u64 64),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R (R Z7376 u64 64) u104 104),(R u1 Z18 1)⟩,⟨Z998,(R (R Z4789 u8 8) u72 72),Z998,Z998⟩,⟨Z1645,(R Z5525 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2614 113),Z6510,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3856,Z7585,(R (R Z192 u72 72) u76 76)⟩,⟨Z1160,(R (R Z4867 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1936,Z5757,Z1936,Z1936⟩,⟨(R u103 Z2816 103),(R Z6648 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4156,(R (R Z7776 u44 44) u99 99),(R (R Z507 u76 76) u106 106)⟩,⟨Z1358,Z5159,Z1358,Z1358⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6076 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u60 Z3009 60),(R (R Z6848 u99 99) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4506 u126 126),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1473 29),Z5343,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u80 Z2471 80),(R Z6260 u99 99),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3318,Z7125,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7499,Z35⟩,⟨Z1024,(R (R Z4808 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1735,(R Z5586 u126 126),Z1735,Z1735⟩,⟨Z2673,Z6546,Z2673,Z2673⟩⟩,⟨⟨Z281,Z3883,(R Z7632 u64 64),Z281⟩,⟨(R u24 Z1203 24),(R (R Z4894 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5962,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u24 Z2844 24),Z6684,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z555,(R Z4246 u126 126),(R Z7810 u104 104),Z555⟩,⟨Z1392,Z5223,Z1392,Z1392⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),(R Z6882 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z883,Z4608,Z883,Z883⟩,⟨(R u93 Z1497 93),(R Z5388 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),Z6362,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,(R Z7206 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z7528,(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨Z2734,(R Z6578 u99 99),Z2734,Z2734⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3998 u8 8) u72 72),(R Z7713 u44 44),(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),Z5076,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z6002 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6768,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4314,(R Z7842 u64 64),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1413,Z5257,Z1413,Z1413⟩,⟨(R u45 Z2336 45),Z6172,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6984 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z931,(R (R Z4753 u8 8) u72 72),Z931,Z931⟩,⟨(R u93 Z1529 93),Z5433,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),Z6394,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,(R (R Z7277 u44 44) u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z7544 u104 104),(R u1 Z104 1)⟩,⟨Z1139,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1139,Z1139⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5707 u126 126),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2776,(R Z6610 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4033 u8 8) u72 72),(R (R Z7741 u44 44) u104 104),(R u65 Z440 65)⟩,⟨Z1335,Z5118,Z1335,Z1335⟩,⟨(R Z2212 u44 44),Z6034,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2962 60),(R Z6810 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z712 80),Z4368,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u12 Z1430 12),Z5298,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6214,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3246,Z7054,Z3246,Z3246⟩⟩,⟨⟨Z979,(R (R Z4771 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1580 93),(R Z5466 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2574,Z6430,Z2574,Z2574⟩,⟨Z3536,(R Z7323 u99 99),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7390,(R u65 Z22 65)⟩,⟨(R u24 Z1002 24),(R (R Z4794 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5531,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2633 60),Z6518,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R Z7596 u64 64),(R u65 Z221 65)⟩,⟨Z1187,(R (R Z4872 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1956,(R Z5788 u126 126),Z1956,Z1956⟩,⟨(R u103 Z2821 103),Z6658,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4186,(R Z7788 u99 99),(R (R Z511 u76 76) u106 106)⟩,⟨Z1368,(R (R Z5176 u106 106) u126 126),Z1368,Z1368⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6084,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3016,(R (R Z6856 u44 44) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4546 u126 126),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1485 93),Z5354,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2480 80),Z6276,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3325,(R Z7149 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R Z7514 u104 104),(R u1 Z39 1)⟩,⟨Z1031,(R (R Z4813 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1751,Z5608,Z1751,Z1751⟩,⟨(R Z2678 u124 124),Z6554,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z291,(R (R Z3978 u8 8) u72 72),Z7692,Z291⟩,⟨(R u24 Z1210 24),(R (R Z4900 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5974,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2852,Z6696,Z2852,Z2852⟩⟩,⟨⟨(R Z559 u76 76),Z4256,(R (R Z7817 u64 64) u104 104),(R Z559 u76 76)⟩,⟨Z1400,(R Z5233 u126 126),Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6132,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3054 60),Z6921,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z906,(R Z4652 u106 106),Z906,Z906⟩,⟨(R u29 Z1501 29),Z5404,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R Z6370 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,Z7224,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R (R Z7532 u44 44) u99 99),(R u65 Z71 65)⟩,⟨Z1091,(R (R Z4832 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨Z2743,(R Z6586 u99 99),Z2743,Z2743⟩⟩,⟨⟨Z340,(R (R Z4008 u8 8) u72 72),(R (R Z7717 u44 44) u64 64),Z340⟩,⟨(R u93 Z1293 93),Z5089,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z6010,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z6777,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4328,(R Z7847 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1417 60),(R Z5266 u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2357 109),Z6184,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),(R Z6994 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z936,(R (R Z4757 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1552 u126 126),Z5439,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2531 49),Z6406,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,Z7285,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3803,(R Z7548 u44 44),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z4852 u8 8) u72 72) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1870 u104 104),Z5721,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2783,(R Z6620 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4042 u8 8) u72 72) u126 126),(R Z7748 u44 44),(R u65 Z452 65)⟩,⟨Z1342,(R Z5131 u106 106),Z1342,Z1342⟩,⟨Z2221,Z6048,Z2221,Z2221⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6817 u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z745 u16 16),Z4384,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1441,Z5313,Z1441,Z1441⟩,⟨(R u109 Z2421 109),Z6224,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3261,Z7084,Z3261,Z3261⟩⟩,⟨⟨Z985,(R (R Z4775 u8 8) u72 72),Z985,Z985⟩,⟨(R u93 Z1590 93),(R Z5474 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),Z6438,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3550,(R Z7344 u99 99),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7397 u64 64),(R u65 Z26 65)⟩,⟨(R u24 Z1006 24),(R (R Z4799 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5540 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 Z2648 60),Z6528,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7606 u104 104),(R u65 Z233 65)⟩,⟨Z1193,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1193,Z1193⟩,⟨(R Z1972 u104 104),(R Z5805 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2829 103),Z6666,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z518 12),Z4198,(R (R Z7796 u64 64) u99 99),(R u12 Z518 12)⟩,⟨Z1380,(R Z5201 u106 106),Z1380,Z1380⟩,⟨(R u45 Z2302 45),Z6092,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3038,(R Z6863 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5373,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),Z6286,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3333,Z7170,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,Z7519,(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),(R (R Z4817 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1761,Z5621,Z1761,Z1761⟩,⟨(R u49 Z2682 49),Z6562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3983 u8 8) u72 72),(R Z7702 u99 99),(R Z295 u72 72)⟩,⟨(R u24 Z1219 24),Z5061,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2047,Z5986,Z2047,Z2047⟩,⟨(R Z2861 u64 64),(R Z6708 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4274,(R Z7825 u44 44),(R Z563 u76 76)⟩,⟨Z1404,(R Z5245 u126 126),Z1404,Z1404⟩,⟨(R u109 Z2328 109),Z6146,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6948,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z921,Z4692,Z921,Z921⟩,⟨(R u29 Z1505 29),(R Z5417 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z6378,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,(R Z7247 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R Z7536 u99 99),(R u1 Z90 1)⟩,⟨(R u24 Z1107 24),(R (R Z4837 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1831,(R Z5678 u126 126),Z1831,Z1831⟩,⟨Z2752,(R Z6594 u99 99),Z2752,Z2752⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4022 u8 8) u72 72) u106 106),Z7725,(R u103 Z344 103)⟩,⟨Z1321,(R Z5095 u106 106),Z1321,Z1321⟩,⟨(R Z2157 u44 44),Z6018,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2939 113),(R Z6797 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z688,Z4336,Z688,Z688⟩,⟨(R u12 Z1421 12),(R Z5278 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2382,Z6196,Z2382,Z2382⟩,⟨Z3211,(R (R Z7015 u64 64) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z959,(R (R Z4762 u8 8) u72 72),Z959,Z959⟩,⟨(R u29 Z1556 29),Z5445,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),(R Z6414 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,Z7307,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3818,Z7552,(R u12 Z150 12)⟩,⟨(R Z1147 u88 88),(R (R (R Z4857 u8 8) u72 72) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5734 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R (R Z6628 u64 64) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z466,(R (R Z4048 u8 8) u72 72),(R Z7758 u64 64),Z466⟩,⟨Z1348,(R Z5141 u106 106),Z1348,Z1348⟩,⟨(R Z2236 u99 99),Z6060,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2999,Z6833,Z2999,Z2999⟩⟩,⟨⟨Z750,Z4418,Z750,Z750⟩,⟨(R (R Z1462 u76 76) u124 124),Z5318,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2435,Z6238,Z2435,Z2435⟩,⟨Z3300,(R Z7088 u44 44),Z3300,Z3300⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4780 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u93 Z1594 93),Z5480,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),(R Z6448 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3566,Z7351,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7493 u104 104),(R u65 Z30 65)⟩,⟨Z1017,(R (R Z4803 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1723,(R Z5557 u126 126),Z1723,Z1723⟩,⟨Z2664,(R Z6538 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z267,Z3879,(R (R Z7617 u44 44) u64 64),Z267⟩,⟨(R Z1197 u88 88),(R (R Z4889 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z5852 u106 106) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2835,Z6676,Z2835,Z2835⟩⟩,⟨⟨Z538,Z4208,(R (R Z7800 u44 44) u104 104),Z538⟩,⟨Z1385,Z5213,Z1385,Z1385⟩,⟨(R u109 Z2315 109),(R Z6100 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R Z6873 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4584 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5380 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),Z6350,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,(R Z7180 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R Z7523 u104 104),(R u65 Z63 65)⟩,⟨Z1042,(R (R Z4822 u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1787 u39 39),(R Z5652 u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2714 113),(R (R Z6570 u99 99) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3990 u8 8) u72 72),(R Z7707 u104 104),(R Z299 u72 72)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5069,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5994 u99 99),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2877,(R Z6757 u44 44),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z573 12),(R Z4288 u106 106),Z7835,(R u12 Z573 12)⟩,⟨Z1409,(R Z5251 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2332 45),Z6156,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6952 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z926,(R Z4730 u126 126),Z926,Z926⟩,⟨(R u29 Z1509 29),Z5427,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,Z6384,Z2522,Z2522⟩,⟨Z3434,(R (R Z7264 u64 64) u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3771,(R Z7540 u104 104),(R u1 Z100 1)⟩,⟨Z1127,(R (R (R Z4842 u8 8) u72 72) u106 106),Z1127,Z1127⟩,⟨Z1859,Z5693,Z1859,Z1859⟩,⟨Z2764,(R (R Z6602 u44 44) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z406,(R (R Z4028 u8 8) u72 72),(R (R Z7733 u99 99) u104 104),Z406⟩,⟨Z1328,Z5103,Z1328,Z1328⟩,⟨(R Z2162 u44 44),(R Z6026 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z2949 60),Z6803,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z696,Z4354,Z696,Z696⟩,⟨(R u12 Z1425 12),Z5284,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2394 45),(R Z6204 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),Z7029,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z968,(R (R Z4767 u8 8) u72 72),Z968,Z968⟩,⟨(R u29 Z1566 29),Z5455,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),(R Z6422 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,(R Z7313 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3825,(R Z7560 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1154 24),(R (R Z4862 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1917 109),(R Z5741 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2809,(R Z6636 u44 44),Z2809,Z2809⟩⟩,⟨⟨Z478,Z4130,(R (R (R Z7769 u44 44) u99 99) u104 104),Z478⟩,⟨Z1354,Z5148,Z1354,Z1354⟩,⟨(R Z2240 u99 99),(R Z6068 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u60 Z3004 60),(R Z6840 u104 104),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4454,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1468 29),(R Z5338 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6252,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7093,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4785 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u80 Z1638 80),(R Z5508 u126 126),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2602 113),(R Z6500 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3578,(R Z7368 u99 99),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40279 ok40279)
