import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s25744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971122617221136) (lf 57349) (lf 57349)) (node (lf 1026919682161262724) (lf 864777994974527518) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027664485213765386246) (lf 738665108900970504) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 13282160193960349040712)) (node (node (lf 13490004103) (lf 12215148598) (lf 13490004103) (lf 13490004103)) (node (lf 129753983303844) (lf 8855337970971087274030) (lf 129753983303844) (lf 129753983303844)) (node (lf 16040845455) (lf 135249997512726) (lf 16040845455) (lf 16040845455)) (lf 1108019665060905138)) (node (node (lf 1187857) (lf 6641539514444890226704) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 131954281152576) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 9445480653445977653284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244303)) (node (node (lf 100615985488007) (lf 6715389547731715719196) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 1269808) (lf 4362575925) (lf 4362575925)) (lf 123709958095064) (lf 3457357))) (node (node (node (lf 1335435) (lf 900827138461597726) (lf 1335435) (lf 1335435)) (node (lf 7046750245) (lf 783720898263105580) (lf 7046750245) (lf 7046750245)) (node (lf 5973286983) (lf 78074720927756) (lf 5973286983) (lf 5973286983)) (lf 16175177963)) (node (node (lf 24740957888523) (lf 954873085252239432) (lf 24740957888523) (lf 24740957888523)) (node (lf 91277957943850287122169870) (lf 7896026217641687826484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7584096273) (lf 107763280150566) (lf 7584096273) (lf 7584096273)) (lf 135805189939383)) (node (node (lf 9731948680) (lf 7379481334988652527632) (lf 9731948680) (lf 9731948680)) (node (lf 1098979476296319124) (lf 117661971955796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272277) (lf 7231952430489609371686) (lf 15101272277) (lf 15101272277)) (lf 3408159)) (node (node (lf 118759605059732) (lf 8264952078723155656732) (lf 118759605059732) (lf 118759605059732)) (node (lf 516127) (lf 1062939682415673380) (lf 516127) (lf 516127)) (lf 1925351) (lf 3391835))) (node (node (node (lf 13221568645) (lf 900814488306286627) (lf 13221568645) (lf 13221568645)) (node (lf 7046897673) (lf 864785691555921964) (lf 7046897673) (lf 7046897673)) (node (lf 128107668906183) (lf 1044912086343614476) (lf 128107668906183) (lf 128107668906183)) (lf 132507192090799)) (node (node (lf 6346382602072256233604) (lf 1597516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365777) (lf 123157382692916) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972254741) (lf 108863999754296) (lf 48933972254741) (lf 48933972254741)) (lf 1720445434319323198)) (node (node (lf 46732801187861) (lf 7379562399781945344016) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 1044920334828765192) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 972885277557686320) (lf 1663131) (lf 1663131)) (lf 3277107)) (node (node (lf 86321998758028) (lf 963856087936237596) (lf 86321998758028) (lf 86321998758028)) (node (lf 141300197744825) (lf 135250333057072) (lf 141300197744825) (lf 141300197744825)) (lf 6778560549) (lf 3285391))) (node (node (node (lf 79187223900077411688054791) (lf 1080959579020197934) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 26941055131661) (lf 116559775957036) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328511995280900106) (lf 7969741115451901263886) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 111225898279995991999184944)) (node (node (lf 96216999387275) (lf 16107462768) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703057) (lf 8855401025763917086774) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 140750776959046) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 7822230220957683957892) (lf 116557896908816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 1071941932861472780) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 8560262136579375169606) (lf 6510338135) (lf 6510338135)) (lf 3506497)) (node (node (lf 352291) (lf 7822194193255813709854) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 1108016360619688046) (lf 55531042086981) (lf 55531042086981)) (lf 7986798663) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 13087408144) (lf 548883) (lf 548883)) (node (lf 3154436103) (lf 109961766567966) (lf 3154436103) (lf 3154436103)) (node (lf 14430052551) (lf 7969741112153366380552) (lf 14430052551) (lf 14430052551)) (lf 131957033582820)) (node (node (lf 900799099506311300) (lf 105564055633984) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 1008901980485681198) (lf 1433647) (lf 1433647)) (node (lf 130856783528078) (lf 7231952421693516349462) (lf 130856783528078) (lf 130856783528078)) (lf 16443662549)) (node (node (lf 26939175854089) (lf 8264852992934283558928) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025196665124454420) (lf 7896161336625625464904) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1071946878650023972) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 10134659209) (lf 8855211860285916020764) (lf 10134659209) (lf 10134659209)) (node (lf 4094074909) (lf 14496784472) (lf 4094074909) (lf 4094074909)) (lf 140752589652184) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 1008895937332641822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 95669054717996) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 9395634188) (lf 57729259986953) (lf 57729259986953)) (lf 132507057823917)) (node (node (lf 42334217707533) (lf 13423108168) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 7896071253637961613364) (lf 131403384971407) (lf 131403384971407)) (node (lf 7718215763) (lf 135251071254566) (lf 7718215763) (lf 7718215763)) (lf 1112522164304265398)) (node (node (lf 5570224147) (lf 8855220860888101011472) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796967) (lf 131955757547606) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 8560262118987189125158) (lf 761931) (lf 761931)) (lf 3522847)) (node (node (lf 237595) (lf 819740899189112860) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 91269867372582) (lf 12819292335) (lf 12819292335)) (lf 1990891) (lf 3318163))) (node (node (node (lf 11074183301) (lf 1008900885470511148) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 8855301941074556616748) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 8560172032700990390284) (lf 119310502109321) (lf 119310502109321)) (lf 16040943791)) (node (node (lf 774704907278172292) (lf 1080980466318344259) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583703087) (lf 7896071254737473241142) (lf 7583703087) (lf 7583703087)) (node (lf 102762089264516544363790356) (lf 108864805060676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8657969249)) (node (node (lf 14295408787) (lf 8265006115321614434320) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 698140415009931276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 1044953867785797680) (lf 6510321741) (lf 6510321741)) (lf 3473717)) (node (node (lf 1302559) (lf 7896161312436369653788) (lf 1302559) (lf 1302559)) (node (lf 17181450430) (lf 1044936279022436408) (lf 17181450430) (lf 17181450430)) (lf 15638241445) (lf 3309941))) (node (node (node (lf 13355786375) (lf 98961147199523) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 123156845821996) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996941) (lf 1044913185855242254) (lf 5167996941) (lf 5167996941)) (lf 141303419347177)) (node (node (lf 9731956871) (lf 6346382602065745772560) (lf 9731956871) (lf 9731956871)) (node (lf 3557187603) (lf 131953610063926) (lf 3557187603) (lf 3557187603)) (node (lf 65426915254295) (lf 140751984918616) (lf 65426915254295) (lf 65426915254295)) (lf 3482023)) (node (node (lf 47832447049751) (lf 131951059927056) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 882790748645785614) (lf 499739) (lf 499739)) (lf 6376054815) (lf 3195205)) (node (node (lf 1400995) (lf 7084333437505344225310) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 78074452492296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 878288798419763216)))) (node (node (node (node (lf 1204357) (lf 107212853313564) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 10603823134) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503909063) (lf 1044909887320358920) (lf 15503909063) (lf 15503909063)) (lf 7449960523)) (node (node (lf 9597722763) (lf 1008911880586788928) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 8855392014166615818286) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583932489) (lf 107763145932836) (lf 7583932489) (lf 7583932489)) (lf 16443547829)) (node (node (lf 1140957193) (lf 7084324422609508073488) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573477) (lf 123158724870216) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287332425) (lf 9445705833427346587684) (lf 53332287332425) (lf 53332287332425)) (lf 3326231)) (node (node (lf 14563860617) (lf 7822203199355556839452) (lf 14563860617) (lf 14563860617)) (node (lf 4362592303) (lf 16510050422) (lf 4362592303) (lf 4362592303)) (lf 843811) (lf 3539285))) (node (node (node (lf 4630585349) (lf 1080971123556745246) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 8264952087519248678956) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745221) (lf 129751768203276) (lf 57730333745221) (lf 57730333745221)) (lf 1957999)) (node (node (lf 81000834017446539126980612) (lf 116553870311491) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 109963242962996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 13288128560) (lf 16309215443) (lf 16309215443)) (lf 17248919773)) (node (node (lf 14161207443) (lf 8264952072126085890064) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 698140414741495816) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 9445777892120896274470) (lf 1810643) (lf 1810643)) (lf 3375405)) (node (node (lf 1269907) (lf 7896071240443822080028) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1044926383417786406) (lf 1581121) (lf 1581121)) (lf 1990819) (lf 3514795))) (node (node (node (lf 1543577607) (lf 11543273516) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 8855337969871575646252) (lf 11745468587) (lf 11745468587)) (node (lf 972888033719779464) (lf 91268994875406) (lf 972888033719779464) (lf 972888033719779464)) (lf 7584211053)) (node (node (lf 17043571204103) (lf 14362001443) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362477613) (lf 954863182198439990) (lf 4362477613) (lf 4362477613)) (node (lf 121510330671253) (lf 134153572876356) (lf 121510330671253) (lf 121510330671253)) (lf 17248952513)) (node (node (lf 12147990677) (lf 7822320286348798918672) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 747682759690207244) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 1071984262045827120) (lf 6241755165) (lf 6241755165)) (lf 3440955)) (node (node (lf 105014031999119) (lf 8855401011470265925660) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 1044942876092203076) (lf 614467) (lf 614467)) (lf 16443547845) (lf 3449251))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 7084369475098456277038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7315496973) (lf 107762072190996) (lf 7315496973) (lf 7315496973)) (lf 140753663541484)) (node (node (lf 96217938911371) (lf 7379400270195359711248) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 954868679756578880) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 135255768875116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178761)) (node (node (lf 14429642899) (lf 7379409283991684235292) (lf 14429642899) (lf 14429642899)) (node (lf 11584834534455200006170) (lf 1044920335634071572) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1827031) (lf 3211591)) (node (node (lf 6778429477) (lf 8855220868584682405918) (lf 6778429477) (lf 6778429477)) (node (lf 117111478853765) (lf 9127198728) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015) (lf 864770297789153296)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 131951999451166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 7969885227341442498568) (lf 4899528773) (lf 4899528773)) (lf 16040943787)) (node (node (lf 13624270987) (lf 12885450816) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 8855446057362144362542) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583932433) (lf 135250937036836) (lf 7583932433) (lf 7583932433)) (lf 7986896983)) (node (node (lf 79724123619464) (lf 8264916043329066860560) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 14227767372) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384981) (lf 972868784883105830) (lf 14564384981) (lf 14564384981)) (lf 3473693)) (node (node (lf 14564139157) (lf 7379508363183486566428) (lf 14564139157) (lf 14564139157)) (node (lf 4228309023) (lf 828752501791981604) (lf 4228309023) (lf 4228309023)) (lf 1925349) (lf 3490135))) (node (node (node (lf 4630683653) (lf 783720904101576748) (lf 4630683653) (lf 4630683653)) (node (lf 7046733833) (lf 819749695282135084) (lf 7046733833) (lf 7046733833)) (node (lf 7047028745) (lf 747674507178983436) (lf 7047028745) (lf 7047028745)) (lf 7449960495)) (node (node (lf 86321394720901) (lf 131952334995532) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 1080962874132234292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 15972810800) (lf 1744981) (lf 1744981)) (lf 17181802716)) (node (node (lf 29139004465171) (lf 819734302119346192) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 85221278351368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 1062950674377408560) (lf 1827019) (lf 1827019)) (lf 3359023)) (node (node (lf 10478164998020038606868) (lf 900805692481929244) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601592) (lf 127553751547952) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7047258181) (lf 3211625))) (node (node (node (lf 4764852231) (lf 900827139535339566) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 1080958476085723180) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296242312) (lf 130851414065166) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129722695729)) (node (node (lf 9961448974183116652550) (lf 15033172003) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62126769446957) (lf 8265096208204882935862) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 127556637229126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162371)) (node (node (lf 14295670933) (lf 963849490866470928) (lf 14295670933) (lf 14295670933)) (node (lf 4362543157) (lf 891797947766325260) (lf 4362543157) (lf 4362543157)) (node (lf 1810645) (lf 9076689898154307928120) (lf 1810645) (lf 1810645)) (lf 3350935)) (node (node (lf 999903581552459918) (lf 6420241643651337650206) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 1153029267149291588) (lf 1663171) (lf 1663171)) (lf 7449944167) (lf 3359103))) (node (node (node (lf 1122313) (lf 900827140072210486) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 7822284274044454305838) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624729743) (lf 828743699055116308) (lf 13624729743) (lf 13624729743)) (lf 7986896947)) (node (node (lf 10671480967) (lf 8855139796094808195088) (lf 10671480967) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 7896161332227578953792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 747687701318516772) (lf 135804250415303) (lf 135804250415303)) (lf 3195149)) (node (node (lf 12282159239) (lf 8264852999531353325596) (lf 12282159239) (lf 12282159239)) (node (lf 1466539) (lf 1044920335768289302) (lf 1466539) (lf 1466539)) (lf 8657838169) (lf 3195211)) (node (node (lf 125906229502117) (lf 8855247890182446678046) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 118756383326216) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9076870068535266164902) (lf 954852740864573456))))) (node (node (node (node (node (lf 90119) (lf 9663963152) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 8855301933377975222302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 6789140484234552836104) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132506789404873)) (node (node (lf 9731907717) (lf 12214362166) (lf 9731907717) (lf 9731907717)) (node (lf 129753983303820) (lf 109962840309806) (lf 129753983303820) (lf 129753983303820)) (node (lf 130856783528134) (lf 747680004737122326) (lf 130856783528134) (lf 130856783528134)) (lf 2007157)) (node (node (lf 9346855575561) (lf 7084261372214724771856) (lf 9346855575561) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 954873077803089992) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 828752495148138532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326223)) (node (node (lf 118208171532423) (lf 7084324429206577840156) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 12349300792) (lf 4362575917) (lf 4362575917)) (lf 1153045214564942040) (lf 3178833))) (node (node (node (lf 1597579) (lf 86866519416862) (lf 1597579) (lf 1597579)) (node (lf 3825606695) (lf 7822203208151649861676) (lf 3825606695) (lf 3825606695)) (node (lf 7047028807) (lf 639588116121894924) (lf 7047028807) (lf 7047028807)) (lf 132507057873069)) (node (node (lf 42333143932939) (lf 963880284506996808) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122137102) (lf 8264961099116549947444) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271052548505616) (lf 118758396592166) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 135805928259798)) (node (node (lf 9731932296) (lf 783705505100316688) (lf 9731932296) (lf 9731932296)) (node (lf 1098977826827436180) (lf 123159530176596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368585) (lf 7305739406784581795878) (lf 14564368585) (lf 14564368585)) (lf 3440927)) (node (node (lf 972878684649324680) (lf 8855247889082935050268) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575607) (lf 1071946881670430756) (lf 12953575607) (lf 12953575607)) (lf 1990887) (lf 3440987))) (node (node (node (lf 10000375941) (lf 900827139401121836) (lf 10000375941) (lf 10000375941)) (node (lf 10920724719606016802824) (lf 7822284272944942678060) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 119310502125705) (lf 1062926485121531916) (lf 119310502125705) (lf 119310502125705)) (lf 16175194343)) (node (node (lf 702640716170477700) (lf 963886874261880899) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688749) (lf 131953475846196) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610133) (lf 127555697705016) (lf 64327403610133) (lf 64327403610133)) (lf 1720445433782452286)) (node (node (lf 10182981059645083369476) (lf 864770298393133072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 1071941932593037320) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920077649821850) (lf 1044942872669356080) (lf 999920077649821850) (lf 999920077649821850)) (lf 3375413)) (node (node (lf 120956816408724) (lf 1008892084881031196) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953567416) (lf 140747891277872) (lf 12953567416) (lf 12953567416)) (lf 15906709733) (lf 3342703))) (node (node (node (lf 9597689991) (lf 11677319203) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 8855401020266358947884) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925323) (lf 828740400520232974) (lf 1925323) (lf 1925323)) (lf 132507192107241)) (node (node (lf 9731956875) (lf 16107044931) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446929) (lf 117659958689846) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426915254355) (lf 127557845188696) (lf 65426915254355) (lf 65426915254355)) (lf 3293443)) (node (node (lf 1237015) (lf 8855401004873196158992) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 1107970729880502284) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 8707908146763358076998) (lf 794719) (lf 794719)) (lf 3522881)) (node (node (lf 417827) (lf 8264916051025648255006) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 76974940848136) (lf 46734412128261) (lf 46734412128261)) (lf 6912794663) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955829489692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 954849988058906654) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 9445480638052814864392) (lf 15503794375) (lf 15503794375)) (lf 128108541542600)) (node (node (lf 1006739467) (lf 105558217089088) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 1080959575597350958) (lf 26941189349391) (lf 26941189349391)) (node (lf 130856783495310) (lf 91270471270436) (lf 130856783495310) (lf 130856783495310)) (lf 16443662517)) (node (node (lf 1140973577) (lf 86871082516496) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593222676) (lf 8855392028460266979400) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 1107975676205858852) (lf 53332287348821) (lf 53332287348821)) (lf 3293461)) (node (node (lf 12416376981) (lf 94568469331996) (lf 12416376981) (lf 12416376981)) (node (lf 4094009373) (lf 15570526312) (lf 4094009373) (lf 4094009373)) (lf 843877) (lf 3391829))) (node (node (node (lf 1089541) (lf 1008893184392585246) (lf 1089541) (lf 1089541)) (node (lf 7046897703) (lf 7084360466799689891884) (lf 7046897703) (lf 7046897703)) (node (lf 5973286981) (lf 101164465455116) (lf 5973286981) (lf 5973286981)) (lf 16175177901)) (node (node (lf 24740957888517) (lf 13422362691) (lf 24740957888517) (lf 24740957888517)) (node (lf 105015105872015) (lf 8265006135112823734324) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 140748629475366) (lf 14430150867) (lf 14430150867)) (lf 135805122822326)) (node (node (lf 10134659219) (lf 95667175669776) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 131956428636256) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 8781623047872106397734) (lf 680011) (lf 680011)) (lf 3309863)) (node (node (lf 253979) (lf 7822239228152575868956) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 828753601303609382) (lf 12819292319) (lf 12819292319)) (lf 1925315) (lf 3375457))) (node (node (node (lf 13221666949) (lf 1080958479508570156) (lf 13221666949) (lf 13221666949)) (node (lf 3020251147) (lf 105564659515436) (lf 3020251147) (lf 3020251147)) (node (lf 128106595131529) (lf 8560181039900245147660) (lf 128106595131529) (lf 128106595131529)) (lf 16040911023)) (node (node (lf 774704907479523460) (lf 14228414548) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416622097) (lf 8265006136212335362102) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632852) (lf 118760409858116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8657969217)) (node (node (lf 99516339626131) (lf 8855301925681393827856) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 9395462156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 1071975465952673840) (lf 6510321693) (lf 6510321693)) (lf 3424567)) (node (node (lf 10551960982613777399830) (lf 8265096193911231774748) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17181450424) (lf 1153022670079524920) (lf 17181450424) (lf 17181450424)) (lf 16443613413) (lf 3252619))) (node (node (node (lf 10134610055) (lf 954862082686615587) (lf 10134610055) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 131952938975276) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710789) (lf 1062927584633159694) (lf 59928551710789) (lf 59928551710789)) (lf 1153054011731837160)) (node (node (lf 96217938927759) (lf 6420169578360718196752) (lf 96217938927759) (lf 96217938927759)) (node (lf 7717953587) (lf 900825483691229248) (lf 7717953587) (lf 7717953587)) (node (lf 65426780905495) (lf 129757942218856) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 10256777044238822162438) (lf 6346391615862070296604) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516139) (lf 1044920335231418382) (lf 516139) (lf 516139)) (lf 778271) (lf 3227973)) (node (node (lf 1466531) (lf 7379481342685233922078) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 639585917098639368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257831) (lf 774708755769425936)))) (node (node (node (node (lf 1335429) (lf 954848888547205148) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 116558836432926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430036103) (lf 1152996279987863560) (lf 14430036103) (lf 14430036103)) (lf 16040960235)) (node (node (lf 11476770955) (lf 1080969474624847936) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 116559910174766) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167980561) (lf 118758262374436) (lf 5167980561) (lf 5167980561)) (lf 16443416757)) (node (node (lf 3288473613) (lf 7379472327789397770256) (lf 3288473613) (lf 3288473613)) (node (lf 134702322573461) (lf 131954818023496) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549287205854937160) (lf 8781695104366632828964) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3375389)) (node (node (lf 14564139159) (lf 7895990175650529263644) (lf 14564139159) (lf 14564139159)) (node (lf 4362592287) (lf 17181139072) (lf 4362592287) (lf 4362592287)) (lf 942147) (lf 3359063))) (node (node (node (lf 1409392645) (lf 10940039198) (lf 1409392645) (lf 1409392645)) (node (lf 7046832165) (lf 8855247897879028072492) (lf 7046832165) (lf 7046832165)) (node (lf 57729259970569) (lf 135249326424076) (lf 57729259970569) (lf 57729259970569)) (lf 7584211051)) (node (node (lf 86321394720907) (lf 116561319460940) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 954862082686812212) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 14496235568) (lf 14430134419) (lf 14430134419)) (lf 140753864851676)) (node (node (lf 14161436819) (lf 98965710602256) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 10402988040) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 882806686598234160) (lf 1810635) (lf 1810635)) (lf 3391789)) (node (node (lf 1269899) (lf 8265006121918684200988) (lf 1269899) (lf 1269899)) (node (lf 70922862534705) (lf 1062940781927301158) (lf 70922862534705) (lf 70922862534705)) (lf 8929278100447367282850) (lf 3539297))) (node (node (node (lf 2617319431) (lf 13087637548) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 109962706092076) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 9529851918) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7584211049)) (node (node (lf 25840603766799) (lf 14362632278) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288702993) (lf 1008906378532192310) (lf 3288702993) (lf 3288702993)) (node (lf 134704470204565) (lf 135253084520516) (lf 134704470204565) (lf 134704470204565)) (lf 17248821441)) (node (node (lf 14295474325) (lf 8855337954478412857360) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558581) (lf 85221546786828) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 1153049056546455600) (lf 15101305045) (lf 15101305045)) (lf 3473723)) (node (node (lf 855771350710796430) (lf 117658213859356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 1062957274601717828) (lf 680003) (lf 680003)) (lf 16443547813) (lf 3187075))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 7822239238048180518958) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 108861583835156) (lf 59928551661581) (lf 59928551661581)) (lf 140753663541480)) (node (node (lf 10671480971) (lf 702640711807500304) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 963875879145537600) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 135255903092846) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 10671546503) (lf 711654508132024348) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 10403102742) (lf 1564851) (lf 1564851)) (lf 14967038111) (lf 3227975)) (node (node (lf 29140078338053) (lf 95668115193886) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571875973) (lf 101164197019656) (lf 125907571875973) (lf 125907571875973)) (lf 16577781959) (lf 900809545336029200)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (node (lf 3288653861) (lf 6715398563727063498796) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964805) (lf 8560181037701221892104) (lf 48933166964805) (lf 48933166964805)) (lf 1071986469458493610)) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 123156980039726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7584096329) (lf 140748495257636) (lf 7584096329) (lf 7584096329)) (lf 7986798679)) (node (node (lf 79724123619464) (lf 8855211853688846254096) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322458773) (lf 14362001484) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272279) (lf 1044926379994775590) (lf 15101272279) (lf 15101272279)) (lf 3490077)) (node (node (lf 14564139145) (lf 810733699934355484) (lf 14564139145) (lf 14564139145)) (node (lf 516151) (lf 882795697320525860) (lf 516151) (lf 516151)) (lf 1990885) (lf 3178841))) (node (node (node (lf 4630814725) (lf 810742494416699427) (lf 4630814725) (lf 4630814725)) (node (lf 3825606665) (lf 7822239236948668891180) (lf 3825606665) (lf 3825606665)) (node (lf 119310502125765) (lf 828739301008605196) (lf 119310502125765) (lf 119310502125765)) (lf 7449927727)) (node (node (lf 95117487743109) (lf 131954482479180) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 12080218164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 16375513136) (lf 48933972369429) (lf 48933972369429)) (lf 16376496348)) (node (node (lf 46731190509587) (lf 7822239221555506102288) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 828747552714588168) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826971) (lf 1098979471933243440) (lf 1826971) (lf 1826971)) (lf 3408175)) (node (node (lf 10478164998020038606860) (lf 7896107269240841109532) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705601584) (lf 129752774836272) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7852630117) (lf 3309929))) (node (node (node (lf 2617434119) (lf 95668450983982) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 11543347244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 135249460641806) (lf 1663051) (lf 1663051)) (lf 7584194609)) (node (node (lf 9961448981879765196810) (lf 15033720928) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 62125695672337) (lf 8855392018564662329398) (lf 62125695672337) (lf 62125695672337)) (node (lf 9002984002601856041108) (lf 129755660517446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195139)) (node (node (lf 99516339626117) (lf 1008885487811264528) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 972862741059141644) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 8707755023276515573828) (lf 14832803997) (lf 14832803997)) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 6641602572536254922782) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 972886381565771846) (lf 1728707) (lf 1728707)) (lf 7047274567) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 954863182198366262) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 7896071250339426730030) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845511) (lf 1153002877057630228) (lf 16040845511) (lf 16040845511)) (lf 16577896691)) (node (node (lf 11745222791) (lf 85771570872336) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 6789149506826970382372) (lf 135804116066455) (lf 135804116066455)) (lf 3244301)) (node (node (lf 14429642887) (lf 86871887822876) (lf 14429642887) (lf 14429642887)) (node (lf 1466523) (lf 1107970730551590934) (lf 1466523) (lf 1466523)) (lf 12987084341976450695256) (lf 3244363)) (node (node (lf 810742502000967812) (lf 98966650126366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 127552476479496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908841) (lf 954870333050617872))))) (node (node (node (node (node (lf 548871) (lf 10939924496) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 7969732104954111623176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132506789388489)) (node (node (lf 13490004101) (lf 13087719478) (lf 13490004101) (lf 13490004101)) (node (lf 1062944631225090188) (lf 954858784151928878) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122059348295822) (lf 882787994900496406) (lf 122059348295822) (lf 122059348295822)) (lf 1675403390463148084)) (node (node (lf 26939175854093) (lf 7379409277394614468624) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 1080973869248512072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 972867685371478052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178773)) (node (node (lf 118209782210711) (lf 7379472334386467536924) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 13154607172) (lf 4362575901) (lf 4362575901)) (lf 140752589668572) (lf 3211601))) (node (node (node (lf 1335443) (lf 107212987531294) (lf 1335443) (lf 1335443)) (node (lf 3288653833) (lf 8264925065921484406828) (lf 3288653833) (lf 3288653833)) (node (lf 4899528713) (lf 90169349013516) (lf 4899528713) (lf 4899528713)) (lf 15906726061)) (node (node (lf 24740957921293) (lf 1080973874818842696) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 100067638165556) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 127554489745446) (lf 1728595) (lf 1728595)) (lf 135805928259766)) (node (node (lf 1543675923) (lf 7822203192758487072784) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 131955623329876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101272265) (lf 8560118003799113007142) (lf 15101272265) (lf 15101272265)) (lf 3473695)) (node (node (lf 118759605059720) (lf 98966515908636) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953575599) (lf 1107975678689460260) (lf 12953575599) (lf 12953575599)) (lf 1892547) (lf 3490139))) (node (node (node (lf 11074117765) (lf 94568939356204) (lf 11074117765) (lf 11074117765)) (node (lf 10920940896786848202788) (lf 7896071249239915102252) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 128106595147913) (lf 9445561705045130936332) (lf 128106595147913) (lf 128106595147913)) (lf 132507192058031)) (node (node (lf 774698310208405636) (lf 963886881576763476) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477615) (lf 864791189114060854) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 135252279214136) (lf 64327135043605) (lf 64327135043605)) (lf 1720439936224313406)) (node (node (lf 10537312403) (lf 7822284257551779889168) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1107970729612066824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1153029265336860720) (lf 1810525) (lf 1810525)) (lf 3391797)) (node (node (lf 120956816408716) (lf 1080949679992700956) (lf 120956816408716) (lf 120956816408716)) (node (lf 140750441922744) (lf 882806692436803640) (lf 140750441922744) (lf 140750441922744)) (lf 16443580645) (lf 3457393))) (node (node (node (lf 10134560903) (lf 11678277678) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 117659287601196) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663115) (lf 882783596853985294) (lf 1663115) (lf 1663115)) (lf 141303419363565)) (node (node (lf 87420906365063) (lf 16107724912) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 8855446061760190873654) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 129756868477016) (lf 65426915254343) (lf 65426915254343)) (lf 3318163)) (node (node (lf 30238650327059) (lf 117657408552976) (lf 30238650327059) (lf 30238650327059)) (node (lf 516157) (lf 1153006726154289164) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 8781713156148537688168) (lf 6510338079) (lf 6510338079)) (lf 3547567)) (node (node (lf 1351843) (lf 8855211861385427648542) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 630578717843881992) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040927463) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 864780749122306076) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 963857187447865374) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512007) (lf 828737101985349640) (lf 13490512007) (lf 13490512007)) (lf 131957033582792)) (node (node (lf 5033287691) (lf 954868679756505152) (lf 5033287691) (lf 5033287691)) (node (lf 61026184060971) (lf 11677564974) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071978770662473870) (lf 11006246948) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 134706483601589)) (node (node (lf 3288473615) (lf 6420241635954756255760) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 116561655005256) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 1153011673150652452) (lf 48934106603593) (lf 48934106603593)) (lf 3162391)) (node (node (lf 14563860629) (lf 6715398554930970476572) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 15838961772) (lf 1564735) (lf 1564735)) (lf 942181) (lf 3424597))) (node (node (node (lf 872488965) (lf 1080953531370700830) (lf 872488965) (lf 872488965)) (node (lf 7046750217) (lf 810742496027377708) (lf 7046750217) (lf 7046750217)) (node (lf 7047028805) (lf 107761535320076) (lf 7047028805) (lf 7047028805)) (lf 15906676909)) (node (node (lf 42333143932933) (lf 13423370312) (lf 42333143932933) (lf 42333143932933)) (node (lf 131404458746023) (lf 105565196386356) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309199059) (lf 12348489776) (lf 16309199059) (lf 16309199059)) (lf 17248985325)) (node (node (lf 12013707411) (lf 7084360451406527102992) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 698134917183275016) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765570287955020955674) (lf 9445705834526858215462) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3457321)) (node (node (lf 1286299) (lf 100066027552796) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 882796796832153638) (lf 12819226783) (lf 12819226783)) (lf 1925283) (lf 3408225))) (node (node (node (lf 13221798021) (lf 11543085091) (lf 13221798021) (lf 13221798021)) (node (lf 7181017131) (lf 900814488574951468) (lf 7181017131) (lf 7181017131)) (node (lf 128107668906121) (lf 666610813397794830) (lf 128107668906121) (lf 128107668906121)) (lf 1080995317913796782)) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 127556503011396) (lf 117112149942421) (lf 117112149942421)) (lf 8657838145)) (node (node (lf 117108525670547) (lf 105562780467216) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 10403020812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 1153040260453302320) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 10551960982613777399822) (lf 8855392004271011168284) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 891820488761327684) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3277175))) (node (node (node (lf 11208351879) (lf 954862082686738484) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 7084360467899201519662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7315497029) (lf 8781623034677966864398) (lf 7315497029) (lf 7315497029)) (lf 1153054011731837160)) (node (node (lf 10671497359) (lf 6715317483540607893520) (lf 10671497359) (lf 10671497359)) (node (lf 92487031301390908245950482) (lf 7822320312737077985344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151174) (lf 135255500439656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567)) (node (node (lf 10671546515) (lf 6715326497336932417564) (lf 10671546515) (lf 10671546515)) (node (lf 516123) (lf 10403086356) (lf 516123) (lf 516123)) (lf 1843423) (lf 3260741)) (node (node (lf 1351717) (lf 783713201681711134) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 90169080578056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577847527) (lf 783715955024183312)))) (node (node (node (node (lf 1597573) (lf 954870333855924252) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 117658348077086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 7969876220142187741192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726059)) (node (node (lf 13624254603) (lf 1080971125838446656) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 8855401021365870575662) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096333) (lf 127554355527716) (lf 7584096333) (lf 7584096333)) (lf 1103514964915290292)) (node (node (lf 3288473609) (lf 774698305845559312) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 963886874261880908) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509781) (lf 9445777891021384646692) (lf 123709622509781) (lf 123709622509781)) (lf 3391773)) (node (node (lf 12416360585) (lf 95667980976156) (lf 12416360585) (lf 12416360585)) (node (lf 532543) (lf 747687708499165220) (lf 532543) (lf 532543)) (lf 106994141370981130044981282) (lf 3408215))) (node (node (node (lf 2483134469) (lf 10603749406) (lf 2483134469) (lf 2483134469)) (node (lf 3825508361) (lf 98967589650476) (lf 3825508361) (lf 3825508361)) (node (lf 7047159881) (lf 140746884644876) (lf 7047159881) (lf 7047159881)) (lf 7584211047)) (node (node (lf 95117487743115) (lf 123156241842252) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 963869282075770932) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 15570108464) (lf 16309182611) (lf 16309182611)) (lf 17181868268)) (node (node (lf 7748434236364146507923) (lf 7084369458605781860368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 738675560167014408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 972878680487821360) (lf 1810587) (lf 1810587)) (lf 3440941)) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568176) (lf 101165472088112) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7315726437) (lf 3309923))) (node (node (node (lf 4764803079) (lf 819750800632234030) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 954857684640301100) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 101164599672846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7584210993)) (node (node (lf 25840603750411) (lf 14362001475) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583703085) (lf 12214435894) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406084) (lf 140750642741316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419248833)) (node (node (lf 12147925125) (lf 109960827043856) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 828747552983023628) (lf 3825655861) (lf 3825655861)) (node (lf 1843421) (lf 1153052355081388080) (lf 1843421) (lf 1843421)) (lf 3506491)) (node (node (lf 999886538786652302) (lf 123155772080156) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 1071964473856475204) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3219847))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 8264961095818015064110) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939107644646129676) (lf 134150351650836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140753663525096)) (node (node (lf 11745222795) (lf 7822122127965194256400) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 1008911876090331200) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 135256305746036) (lf 119311441748119) (lf 119311441748119)) (lf 3227913)) (node (node (lf 12282224791) (lf 7822131141761518780444) (lf 12282224791) (lf 12282224791)) (node (lf 1564843) (lf 85222217875478) (lf 1564843) (lf 1564843)) (lf 1826975) (lf 3293511)) (node (node (lf 55528894341157) (lf 7084360459103108497438) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276696404162) (lf 107761266884616) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16577781927) (lf 79169937760272)))) (node (node (node (node (lf 1597575) (lf 864777994370547742) (lf 1597575) (lf 1597575)) (node (lf 3825524773) (lf 7084333445201925619756) (lf 3825524773) (lf 3825524773)) (node (lf 57729259987013) (lf 8560262102494514708488) (lf 57729259987013) (lf 57729259987013)) (lf 1941613)) (node (node (lf 1155085) (lf 109956263641123) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 131953073193006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510157841) (lf 11140464678) (lf 6510157841) (lf 6510157841)) (lf 7986667575)) (node (node (lf 79724123619464) (lf 94567664025616) (lf 79724123619464) (lf 79724123619464)) (node (lf 828761849185206420) (lf 15033172044) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384969) (lf 1107976775717486630) (lf 14564384969) (lf 14564384969)) (lf 3522845)) (node (node (lf 101165137297544) (lf 7822230220953321111580) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228243487) (lf 891802896575283236) (lf 4228243487) (lf 4228243487)) (lf 1876163) (lf 3342681))) (node (node (node (lf 9463472261) (lf 864785697394393132) (lf 9463472261) (lf 9463472261)) (node (lf 7046897713) (lf 8264961094718503436332) (lf 7046897713) (lf 7046897713)) (node (lf 128106595147973) (lf 882782497342357516) (lf 128106595147973) (lf 128106595147973)) (lf 13503521126143666995246)) (node (node (lf 95118293082253) (lf 1335372) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719405) (lf 116560312827956) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 16509747248) (lf 46734814781461) (lf 46734814781461)) (lf 8658018415)) (node (node (lf 29139004465157) (lf 8264961079325340647440) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 882790748243132424) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 1153022668266995760) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 85837127663780156267462668) (lf 109961632350236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705568816) (lf 130852286480432) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7315693637) (lf 3211631))) (node (node (node (lf 4764917767) (lf 107214061273134) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 7896161321232462676012) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 140747018862606) (lf 7181279307) (lf 7181279307)) (lf 7584161841)) (node (node (lf 9961448981879765196806) (lf 15033172035) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362477585) (lf 116560447045686) (lf 4362477585) (lf 4362477585)) (node (lf 9003002017000365523092) (lf 134153707094086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3219847)) (node (node (lf 117108525670533) (lf 1080943082922934288) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 1044920335097200652) (lf 12416639157) (lf 12416639157)) (node (lf 1810589) (lf 8560262135479863541828) (lf 1810589) (lf 1810589)) (lf 3408193)) (node (node (lf 303139) (lf 7084324430306089467934) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1044943975603830854) (lf 1613893) (lf 1613893)) (lf 7986864231) (lf 3408255))) (node (node (node (lf 9731907719) (lf 1008906383028650038) (lf 9731907719) (lf 9731907719)) (node (lf 130303739076749) (lf 8855301942174068244526) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 10066722838) (lf 14966907023) (lf 14966907023)) (lf 16443662547)) (node (node (lf 11745353871) (lf 6346391609265000529936) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579237) (lf 117660629778496) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 7969741127546529169444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162383)) (node (node (lf 14429905047) (lf 6420241642551826022428) (lf 14429905047) (lf 14429905047)) (node (lf 1400987) (lf 11007123492) (lf 1400987) (lf 1400987)) (lf 141302345474265) (lf 3375437)) (node (node (lf 1026919682631049378) (lf 8264961087021922041886) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276495052932) (lf 135249057988616) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7047258185) (lf 1008895936393117712))))) (node (node (node (node (node (lf 155659) (lf 9664225296) (lf 155659) (lf 155659)) (node (lf 3691372583) (lf 900806791993557022) (lf 3691372583) (lf 3691372583)) (node (lf 12027736550504384708614) (lf 747672308155727880) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1080992019110461640)) (node (node (lf 13490069641) (lf 900825483422752832) (lf 13490069641) (lf 13490069641)) (node (lf 129753983254668) (lf 963865983540887598) (lf 129753983254668) (lf 129753983254668)) (node (lf 130855441318030) (lf 1153003976569258006) (lf 130855441318030) (lf 130855441318030)) (lf 1675403389523623988)) (node (node (lf 1140973581) (lf 711647911062257680) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 13422395464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1044925280483147812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195157)) (node (node (lf 7896026205551422750854) (lf 774704902915325980) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 13288824902) (lf 4094074925) (lf 4094074925)) (lf 140752589668568) (lf 3244369))) (node (node (node (lf 1597587) (lf 954849988058832926) (lf 1597587) (lf 1597587)) (node (lf 7046832167) (lf 8855220876281263800364) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745223) (lf 91268860657676) (lf 57730333745223) (lf 57730333745223)) (lf 16175177957)) (node (node (lf 42333143965709) (lf 13422362659) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 864790089602433076) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 130853024677926) (lf 5839167571) (lf 5839167571)) (lf 135805928128694)) (node (node (lf 3422740499) (lf 8264925050528321617936) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 1008925627905638600) (lf 9076689888258703278118) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3490079)) (node (node (lf 118759605043336) (lf 7084369465202851627036) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953575583) (lf 1153011674963247140) (lf 12953575583) (lf 12953575583)) (lf 1892515) (lf 3539291))) (node (node (node (lf 13221601413) (lf 107213927055404) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8265006130714777223212) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 7305793435686459179020) (lf 128107668906181) (lf 128107668906181)) (lf 16175194287)) (node (node (lf 774704907479523466) (lf 1008922871206674499) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719377) (lf 7822284278442500816950) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632900) (lf 140749837434936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105473)) (node (node (lf 12147925139) (lf 7896071233846752313360) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 1153006725885853704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 1153030364848504880) (lf 6510321749) (lf 6510321749)) (lf 3424565)) (node (node (lf 990878240020267148) (lf 10469605404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922744) (lf 972878684984377400) (lf 140750441922744) (lf 140750441922744)) (lf 15638241477) (lf 3482023))) (node (node (node (lf 11208302727) (lf 900827139937992756) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 8855446056262632734764) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996997) (lf 972855590743572494) (lf 5167996997) (lf 5167996997)) (lf 141303419363561)) (node (node (lf 96216999387271) (lf 5829873768000938803216) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 135254426697816) (lf 48934106488855) (lf 48934106488855)) (lf 3449251)) (node (node (lf 47830836371475) (lf 123154966773776) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 10403037198) (lf 499755) (lf 499755)) (lf 778327) (lf 3178821)) (node (node (lf 1368227) (lf 94568603549726) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 7969624018563054534664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577798375) (lf 734173610343907344)))) (node (node (node (node (lf 1138821) (lf 89620667269148) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1080950779504328734) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 972852292208689160) (lf 118210990497927) (lf 118210990497927)) (lf 131957033566408)) (node (node (lf 5033517067) (lf 963875879145463872) (lf 5033517067) (lf 5033517067)) (node (lf 26941189316623) (lf 7896161322331974303790) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510190665) (lf 101166076067876) (lf 6510190665) (lf 6510190665)) (lf 16443547861)) (node (node (lf 26939175837705) (lf 6715389541134645952528) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025331) (lf 117661166649416) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348809) (lf 8560262117887677497380) (lf 53332287348809) (lf 53332287348809)) (lf 3277079)) (node (node (lf 12416376969) (lf 7084333436405832597532) (lf 12416376969) (lf 12416376969)) (node (lf 4362592311) (lf 15973179502) (lf 4362592311) (lf 4362592311)) (lf 843843) (lf 3473749))) (node (node (node (lf 1409359877) (lf 1080950779504255006) (lf 1409359877) (lf 1409359877)) (node (lf 3825606693) (lf 7822230229749414133804) (lf 3825606693) (lf 3825606693)) (node (lf 4899512329) (lf 118756651761676) (lf 4899512329) (lf 4899512329)) (lf 1080994218402152620)) (node (node (lf 42334217805837) (lf 116553870311459) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 900818886621462580) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 13153894448) (lf 14295916691) (lf 14295916691)) (lf 17248985309)) (node (node (lf 14161191059) (lf 810727102864588816) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 698139315229851656) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 8707908129171172032550) (lf 1827037) (lf 1827037)) (lf 3195179)) (node (node (lf 1302683) (lf 7822284264148849655836) (lf 1302683) (lf 1302683)) (node (lf 864796144030826654) (lf 972868789379727398) (lf 864796144030826654) (lf 864796144030826654)) (lf 1990851) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 11544059948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 7822320301741961707564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874296258756) (lf 9076473702282449567758) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1974385)) (node (node (lf 17043571204107) (lf 14228676692) (lf 17043571204107) (lf 17043571204107)) (node (lf 62125695688721) (lf 109963377180726) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704738771093) (lf 129755526299716) (lf 134704738771093) (lf 134704738771093)) (lf 17248952545)) (node (node (lf 10537312389) (lf 900799095412162576) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 738675560435449868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 1062977062656868400) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 86441664369572064459407374) (lf 116558702215196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 972885282054144068) (lf 581699) (lf 581699)) (lf 15906676901) (lf 3342711))) (node (node (node (lf 13355835527) (lf 1008905283517022260) (lf 13355835527) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 98967723868206) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5167947789) (lf 9932505108) (lf 5167947789) (lf 5167947789)) (lf 132507124990184)) (node (node (lf 11745239183) (lf 7084252365015470014480) (lf 11745239183) (lf 11745239183)) (node (lf 12282405043) (lf 109964048269376) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 140753058660456) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3490055)) (node (node (lf 12282159251) (lf 7084261378811794538524) (lf 12282159251) (lf 12282159251)) (node (lf 417835) (lf 747682760227078164) (lf 417835) (lf 417835)) (lf 15101321375) (lf 3162439)) (node (node (lf 3557138469) (lf 8264925058224903012382) (lf 3557138469) (lf 3557138469)) (node (lf 125908377215173) (lf 91268592222216) (lf 125908377215173) (lf 125908377215173)) (lf 16040911047) (lf 864780748316999696)))) (node (node (node (node (lf 1138823) (lf 1008895937198424092) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 123155906297886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 8560172030501967134728) (lf 1646665) (lf 1646665)) (lf 16040943819)) (node (node (lf 11476787339) (lf 12886237248) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 117659421818926) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510190609) (lf 129753378816036) (lf 6510190609) (lf 6510190609)) (lf 2023543)) (node (node (lf 79724190736521) (lf 7822194185559232315408) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 1008922871206674508) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441764553) (lf 828753594659766310) (lf 119311441764553) (lf 119311441764553)) (lf 3440925)) (node (node (lf 14563844233) (lf 6715425576528734748700) (lf 14563844233) (lf 14563844233)) (node (lf 4228309039) (lf 90170355744804) (lf 4228309039) (lf 4228309039)) (lf 1892581) (lf 3424599))) (node (node (node (lf 4630618117) (lf 13087522846) (lf 4630618117) (lf 4630618117)) (node (lf 7046897701) (lf 7084369473998944649260) (lf 7046897701) (lf 7046897701)) (node (lf 5973286921) (lf 738667307924226060) (lf 5973286921) (lf 5973286921)) (lf 7584210991)) (node (node (lf 95118293049483) (lf 123151745384515) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 1008905279020564532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 15838576688) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17181868252)) (node (node (lf 1220629) (lf 7379517363785671557136) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 747682759421771784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 1044936275599491120) (lf 1827027) (lf 1827027)) (lf 3457325)) (node (node (lf 10478020865789331144716) (lf 105563585773596) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 96718788228421268288241712) (lf 108862053597232) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7852597349) (lf 3178857))) (node (node (node (lf 1543626759) (lf 864786796906020910) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 1008900880974053420) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258696) (lf 118756785979406) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584194665)) (node (node (lf 25840603750407) (lf 14362894422) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416605713) (lf 7896161326730020814902) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117540287063797563540) (lf 118760544075846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303352131776)) (node (node (lf 14295408773) (lf 954842291477512208) (lf 14295408773) (lf 14295408773)) (node (lf 4362543159) (lf 882790748511567884) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 7305793459875714990136) (lf 15101304989) (lf 15101304989)) (lf 3522875)) (node (node (lf 999903581552459926) (lf 131951865233436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 1107993270875504708) (lf 1630403) (lf 1630403)) (lf 9003074085041038983332) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 864791188510081078) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 100067235512366) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681671) (lf 135249863294996) (lf 16040681671) (lf 16040681671)) (lf 7986913395)) (node (node (lf 96217938911367) (lf 8264843985735028801552) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308953267) (lf 12885524544) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881991) (lf 140753998184566) (lf 122610110881991) (lf 122610110881991)) (lf 3326217)) (node (node (lf 14429708439) (lf 7895918118056491204636) (lf 14429708439) (lf 14429708439)) (node (lf 1564827) (lf 882790749182656534) (lf 1564827) (lf 1564827)) (lf 1843297) (lf 3342663)) (node (node (lf 99517413499013) (lf 810734799445983262) (lf 99517413499013) (lf 99517413499013)) (node (lf 954873085387358340) (lf 108860778528776) (lf 954873085387358340) (lf 954873085387358340)) (lf 15503777959) (lf 107212048007184)))) (node (node (node (node (lf 1204363) (lf 900806791725080606) (lf 1204363) (lf 1204363)) (node (lf 2617548809) (lf 7379481350381815316524) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 9445777875628221857800) (lf 40136939708425) (lf 40136939708425)) (lf 62129722466349)) (node (node (lf 15944059559947) (lf 109964249628744) (lf 15944059559947) (lf 15944059559947)) (node (lf 91277957880799342247591950) (lf 7822239241346715402292) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7583899665) (lf 101166210285606) (lf 7583899665) (lf 7583899665)) (lf 13798700558169410289718)) (node (node (lf 9731948684) (lf 7084333429808762830864) (lf 9731948684) (lf 9731948684)) (node (lf 1098979476296319140) (lf 16107044940) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622493385) (lf 1153012772662280230) (lf 123709622493385) (lf 123709622493385)) (lf 3359007)) (node (node (lf 118757323341960) (lf 7896017197248293535772) (lf 118757323341960) (lf 118757323341960)) (node (lf 516143) (lf 1044925283906158628) (lf 516143) (lf 516143)) (lf 1876131) (lf 3359067))) (node (node (node (lf 11074084997) (lf 864785690951942188) (lf 11074084997) (lf 11074084997)) (node (lf 7046832137) (lf 100067101294636) (lf 7046832137) (lf 7046832137)) (node (lf 110514274869385) (lf 972854491231944716) (lf 110514274869385) (lf 110514274869385)) (lf 16175194347)) (node (node (lf 95118293049477) (lf 622659) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 117659824472116) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 17180917808) (lf 64327403610181) (lf 64327403610181)) (lf 1720445434319454270)) (node (node (lf 46731190509573) (lf 100065222246416) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091751) (lf 972862740790706184) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 891820483057057840) (lf 1728667) (lf 1728667)) (lf 3506479)) (node (node (lf 121506572181645) (lf 954848888547278876) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664571351088) (lf 135247849455643) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 7852564549) (lf 3260783))) (node (node (node (lf 4765048839) (lf 1008901984982138926) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131685) (lf 8855392013067104190508) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996939) (lf 9076536752677232869390) (lf 5167996939) (lf 5167996939)) (lf 8657969201)) (node (node (lf 87420906365067) (lf 15033983072) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583834161) (lf 8265105215404137693238) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834291348) (lf 135253218738246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227907)) (node (node (lf 117110136348821) (lf 9664299024) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 1062934733606715404) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 8707908145663846449220) (lf 1826911) (lf 1826911)) (lf 3473729)) (node (node (lf 319523) (lf 774706002426953758) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1044953871208480856) (lf 46734412161093) (lf 46734412161093)) (lf 7449927751) (lf 3441023))) (node (node (node (lf 110510650499207) (lf 1008906378532118582) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119165653132) (lf 105564793733166) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040648847) (lf 108861718052886) (lf 16040648847) (lf 16040648847)) (lf 16443662515)) (node (node (lf 6420178585566483398790) (lf 6420178585559972954128) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579221) (lf 123158187999296) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 8560036937906308562980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211535)) (node (node (lf 118208171532435) (lf 6641602571436743295004) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465551409306) (lf 11141341222) (lf 104465551409306) (lf 104465551409306)) (lf 1153045214564942040) (lf 3391821)) (node (node (lf 1026915284114751620) (lf 100066161770526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 140746616209416) (lf 1630279) (lf 1630279)) (lf 7584161865) (lf 1080953530431176720))))))
set_option maxRecDepth 524288 in
private def p25744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb2127c72f049d0186377806080171b8400546df8dbe002a36cc6d900151b8e371800a8bbf01642ef420383ca080a27ac3db09e9380e02f8e028dbb0f5436e4dbf87aa36fa6e5c3d51b9507160d681c4826b06c409a425b83d2096a10ac1e70429084e0f38212838306b40e041c7835a071a100c1e5040107f60f281fc83ff07940ff421183ce08421fbc3d507ed0ff61ea83fc882b0f5c20a42f983d60be225bc3db096d07ee0f281fa83ab06bc0ea41db835e076a0e9c1af03a50fe61ea83f887eb0f541fa448b8be6122a71cc0711c7136ce03a8db29b730f546dc4e738052169410a4e7182da00a2737c53309113936323866e9bf703bc08f434d88860f5c27c834c9b2714bc29984848e37173472642ad8752364a153c71b06e21ec43aa421780ce079c6fd85f1054e0ab410b833d867a0dfa3e7c69f0e231f3c3884e6d8a7a141a1a1c1e7068617d41094e3d83ce38f2735c4c70f5a1e2e3eb878a9cd336641da4e65879e3992282c67d0a8604c425b44d18a0a1a8a266c4d109990fae1e683ea9b57079c6d54e6781ea00a2732c4e7080936ae1a08daa9cc702542a14e3d8bea38f2730c12502d513ee23e854289170f5c03984fb0829001e00380d8890f121c29c848a8dfb1f4c37e474d8fb61d341b84e5f8ada15fa72ec67b0d451e6e2e186130cc618ba3b7c301098a050a2c5c58b080510061e784008a271dbc3e9879b0a25137e0f38daa89b7136c29884de8f3b0494260816b0a261c443ac879c87f70f541fd4e5b8806396606c87010ee5395e2f386089cab14f429c84fc9ca717ac71fc44b1c7d394601c84c1024a0fac0b587670e1b1f4c3864e4f865e1a7a726c3d5008e0fe2725c319099e1a520ebc1d71c3139262d285a7005137261eb85e7088237222efc5df0805391e2aa8dde9c8b19fc1bf47cf8eb21f3a721c1e7042d39062f4843d1c7f171c3054e3d8686085a71dc09d024537de38a87208ed337dc3b44e398bd61c2a71bc3cf0bc2139420245058b521932281c5030a6e141271ac519095614026c2c3d51b090d362f9806908290d2e1a58373069938ce2e2860a8e031f2c380470f8f821c3a718c1ab0ac60e843608d75039538be2b8840909f936ae03a8daa9c5b05dc2b985009c5715b42c24e299c5238ac64a8235198538ae11c8241191d38a65fd8bf3046e2fb2713c1e5008a07ea712c3930aca375a28fc5530a3e1602711c5550d9e161239bc7c70e6d02662458483013203fa101c5d50405133626685429c43184c3264e1f8122030270ec0f30051386e1d483449b07360c1504e19812203fa70ac5710a851aae04880c48d4f1a9c2d186aa829b053470a45898a5e14cc24141d78aea075a2c3c5890a5e161a3abc7e506e21d943ab43398672385e3ef874b8fa21d2a70ac55b0779384e140828704a6030a0ecc3ad03b138462b785809c1f02440614e0d836606b406144ad895a1a02705c1e904a600a2704c3a50785381e07481209c0b006c2d94e038bc6100e1e784029c030bbc1bf4dff83ce17c42d944f5826213d425b4dfd8ada12126fdc5f100ce08526fcc0631bb937de3ea86f29beb0944158478d8fa21e326f9c5e50c1137c61c883b69bdf1eb42bd4ded870a0ee21f4c3cd07d137ae3e9876e9bd337a46f58ca5043632526f5c233044e322a6f4cc8d196a088464e4de780d212126f2c5e50c0d378e03a84849bc30f342dc842d07d1377e2b685808cfb19f42a14ddd84a2025c07f4ddb8226043461040cb8d261ada063c0c7001e032a6c3c3ab1b0d375e6eb857a9bb31a3c34485b29baf0eec6eac7af0f621d826e9c1af03ad374635b86b90cf6172c2d94dcf83ca00fc2e9831704011b7602583f68db7002c36e86da9b9b1f643d54dcb8b8e0fd2385c1e70682085a372c6e50e15372627c84149b8f0bdc1bf4dc585de0d1a6e1cd6d138e02a44c54dc187aa079402680289b7f17341fa47078faa1c1a6dcc5d5009a0fe204dc1b301351c7e6dc871e9b7b18c415b421983ce08620e2c557038936ee07e82b69b731f6c3d54db782ba053401441578292055c0144db584a20ada0e1c55b038507662ba81af01fa07626d9c1e70bee08626d8c76b0df71f2c37d4daf835a07123b6c76d0e131f043844dad8faa1da26d5c5f7042d1e4e3ed87928f331c543d647338fae1cca3cbc7b10f311b9e37387969b4f06b46d34da98e8e1f4438b4da78aba07126d2c2510565183e2cb86a48c1b18342cb860e8f8b17b435246e98dd21f126d1c361078536861a78d9f86f20aea6cec1e903d60dfa6cdc2510505362e1c78d8a9b331d7438ac7d70e29365e3ae87458fae1d126cac3d907b6150a278c4a709e1364e1778d9184a20dfa6c7c151077936361038c9c9b170b9c19c4d8982b2069a6c3c1af02ea075a6c2c5d107f51d8e3f283b70ddb1bb43b14d838d8636063f0873d8f8e1cf239cc7db0e7104ae09580289aff06bc0ec4d7d895613626bdc1ab05c60e4c1dd81cd1af31d6c6bbc7db0e3d35d63f187278f621c9a3ecc7db0fb135ce1dd8d718fb21f6c3ad4d6f87220e140d482bf077602943b081bb0dd71bac38d4d6d9ada296c053891c9adb0294057895e877f16a42cc855d077a070c35d81510d29070e0d6815303850ef60d681c286cb0efc1b283bc9ad706a42a58385037135a60d585650726072a6b3c4630905) (q (ReplayFast.packedGroup 6 0x121a7ccc55d0d713e4e2ae83bc8a570e0c15f8f9288cf15746c742b98a56119c26442b585720dd415a4f9781de191c15b4f95857a3e4e12482709f23027408d4f8f8cfa12da7c6c15309ad3e2e3638e2a9f1305ec0d24f878aae363a7c2c7df0d813d462aa8f509f0717d41094f81857a3d527bfc4b302693df603682109ef70b0c124861f015e09c27bcc5551c553dde26f84869eeb122c3c383469ee718dc7b8c3a10ad61b0a7b7c74706093db6232809a9ed705440e04f69874a368a76fc5cb1dbe18ba7b3c5571bbd3d962aa86d31c553d8e70b86c49ec30b9c3ab4dbd819a36f27aac38705ce0d540f783031eaa09d27afc5cf03f93d762ab8e2a9eb71b441e54f5983fa174c2e786ba9eaf092416182709eab1d1c39a4f538c8e03bc2444f518d9e38aa79fc4651e7d3d3e10286970695386e1068e1a8c5318a431185b29e9b020c0914f4b872a1b027a4c3591be118561d186149e8f0d141a3817d09a13d0605d8f409e8b0d6416f83b69e8718dc3614f41816a00a279fc0e301353cf617783209e7717341fd4f398d2e058c1a54f3782b2136279ac557038a0ef402180b7028a00a2391c74b0e453c9e2aa8f269e6717c41094f3180da0ada797c7d90d853cb632382b29e5712bc09a4f29843e346a3c8c71d0f213c9e3678f169e4b1b3c2c34ef58aae3bd2791c4ab09fd02f605e8da69e4310442d94337840e0cda78fc51b1bbd3c760ac83209e3714846ef4f1980da00a236ac5570da93c5e31586b88dab1b547154f158ade361a789c2e7040e1bbc788c73d05393be61d68ef89e1f0e843608d7503993c3633e86949e171a745944f0986463c1e1bc828082bf057c1de4f058d7a2f623a8c7510fc53c0e1d283c89e03155c1de4eff8d3a1b0277ec3870a9a02bc77dc14103793be607587a48f2f1e5c3f14ef78ba607f277ac0bd1b5d3bce26c8ef189aa012c3d74eef87460d6c1e14eed809207ea775c1630d2e0d22774c5c903f93b9e1d1835f078d3b962e48ee3807e07fa3eac4450fa906fe0218161035a06fc2a1412b80d604aa17cc12d05f1086603682189d031314740479f80da1e7a3a1c74d0e860c1a770c04302c236743d34edf8b521a5276ec74d0e6209c227bc5d509ed3b3e0248ece9db70034100467f8cfe0be276cc215055a390a385c0710e153b5e02485d3063608024b1c9530812258a3cac79509d93b5602383f69da7175402683fc8c33186412d45998b52166434a44f7809a0fea279c4f709e6150a768c04d1d611f5e02587d69d8b171c76244fb88f213ea3bcc7790de93b3e2e48ecd862a0802765c5c50c0d1f2e2e087ca9d930bbc1a44ec78bd211043054ec5887a0fe2761c5f704291d563c687549d83174c1004ebf85de0ea41a44ebd8b2e07fa75dc5c9088a17a43054d7d82b235f275cc17102693ade01f80671d613ad62e481fe9c2b12ac70a4eb38a6e1602202c4e7084210126d0c5e51b413ac62f585c91d5f390c10a8201055a07fa756c5d504013aae1e1837505051afe3ab86be9d5317540ff4ea79cca139c2894ea5807e07ea751c069088a0222750c04108960222744c0391d113a7e2fb80ef04293a764b28967055f142c4b04219855e17c410c479f855e1e7a732c05d1cc918561af83c284f709ec049c61501253a6e1d183c48b1700dc237858a84e709cc39b86ee9cb315ec3a787ac8b17128c3c287831b5a37ac2c545df80b2177c1498e589d330bbc18e4e978bea085274ac2590b653a4e15b837904ae00a409a80dd8a6e14f424440db81ba000c06d4e918a76150424244d389a60ff2747c3ff090d024e049825a8f631ec42378b9c9d1b0e9c1e44db18b7a022c01b8267016236c41f44e8b8bca170c33186089bc337845cecb9d09453a2626083e69d0f170c3044e85892a25a2741c5b70c0116d62da86570c011ec601b87b09d0316fc1f54cff99fe036273fc5390b0939f62f3860a9cf70e9c0e94e798756074a73bc2f1026939d6323860c9b43199c3034d8b80ce02226c2c5e71cb9344e17a813499ff1c0436f4951898225425cec7790ed51f6e2b781d48faf134c6c247d580d21d923e3c0410f8d1f4e5ce85428fa30ea46d047a38f46323a3e6c57503a91f2e23783e88b17162c1f447c78b8e0fe22f7c5ef08291f0664a843519251ed632e86551a251ec62378de08f5f17341fc47a98a6e14f424247a7816600a23d2c56f1afd1e8e3d18d07044633fa3d1c22b047a33e23d0cddf0ada39ba3cfc5f104291e1e2fb84148ecb17a420a45059b2a1412268c5ed09a106e60d481b8839b06ac0e641bb835206ea0dec1a9037906de0d481b687cb0f341f243e7879a0f9a1f6c3cd07d9082e1a98d8a839f06ac0e741cb8356072a0efc1df041510161e78404880f0f3c20347298eca1ca238ec7650e391d463d8875080c31ec403047598f621eba381c7590e051bde3ac86f68dc71ea437147758f521dd23c0c7c70f011cb63e3872c8e8f1f443a3474f8fae1d3a370c7d70dc11dfe3eb877e8ea71f6c3a942ed8f820bb23bdc7c10f9911863e584608ef31f2c3c347418faa1d02127c7d5049d1be63ea86f88db31f4c36c45958f6a1652296c7a70a591d563d1852c8ea71e7c29647518f4a14b23a7c7a10a5911863bd84608e831de423043718eaa0dc2397c75106e11bbe3a983708dc31d3c1b842ed8e82) (ReplayFast.packedGroup 6 0x29340588e8b169a044c3d887d292c72e043cd84d70766079c0d881b307ae00a401f823316f91f4e01f89628f3701e426b83b303ce29340588e8b0f3e2e045a6837d036206cc5e8846f1d220f5c014803f04fe2e7c1318a5a81630ecc26b81e70a8206c429d81b3016200fc3e940b197020ecc26b879b0162079c526837d06ee09fc7e88ec3056e2cbc4b180ef16bd258e5e8823317351f4e014825d87ae120a058c25d01621ed601f8fc68163079c5268963016210b45ae8263173d02c60f38a4d12c606c40d980b10fa60f5c014802b165e044c131846f173e1ed46f04b2f969e08cc5ae479b8a820ecc26b80790a76170c2f5879b0905258e4b18b56800711bc0014b2d8cd218222c5cb7d045e2e0a26bc3b3170201e426b858b1fa22f4c2e1872b0f371114305458b8f36162c59647d38a8214ec29a853f16b2098c3e94b2d88fe2e1a526c1b103660f5402080288f372e041be84d704fe01e42a0853b17a61e6c2444913929e23c405789128b170df426b827f00f2162c5c0496384c62e6a2c5c3ff0a8214ec241879b17a5135e0d981b103ca0ecc01f80290b162e045a681b30362079401f80291b82135c5c246f9889a182a26bc5350a7e11bc20c889f16fe089c1118b8b1706113476784d717122db426088b28b170f5c5c340b187fe3f42001c419006e128c2c5878500061be405843e78b86198c6f243b397023f4c1d983e7113a01e23b4cbd50ed22da244ec5410a761de674584828ed31e7c5d643e7836206b40d98b5d16822f740168115084a0f3c02a87790ed2098c5cf81e51b82114c5e889b9113a227c050802900922dc41f386f300f50f9e6d686db02760f9a3b4cb5d16822f7408a877900aa109401681b1035a06cc1188b9f03ca37042298bd11372293444f8029009207dc5b88aaf028201ec3b483e68ef306c40d9846f17a237042bfc231173d0ece7e98b8b00f23a2c03c85c3036606c41eb8b2f03ce00a40158b8106fa14ec1bb853f1c820ecc6d58ec31d8e38f415b85010eca3a7c2bf8115082e1de45ea8bcf17ae2ddc32a84e912c619a478247798ef22d6c237895e8ef3105c5968b6317c22dec237865500a2128c3bc807a965b105c4af846f16c22d2432a84e912c619a435e8b648aff14ec29f8501165a2cf45988fcd167e2d1423784e912b10ece03c85c3165e17dc1d9841716a239041d9857f16862cf45a3842b167e372459b457f9ce615fc6e4842f17b21af45eb457f886e10bc5e743b39c822e0403c8bab08820ecc5d7866916aa08ec29a853b0afe2f145e58bc708de3f225aac23b16a92ebe59785f71d0e01e21d9ce4100f22e045968b43167a19542378b1f16760ddc3348b47078a0ecc57b4bab9c822e0403c837717562cb45a18b3d167619542378b050cd22d1c1e283b315d52eae5c0823b17052dbe73e850096a319a43034b378d7a2d12597cb51166e2cb47ec80790b862e041be81b106ee14d429f81b304462e5459d8dc11d9e3b1c59e8b2f09ae2cfc23784c11d160acc5a1829115092d4603c8fd90b862e040d885350a7e06cc08a822504762e545a88bab1b823b3c7638bad09ae2dbc5d7846f0982048c4ab4fd99fa62e045a0822517612f2611d8bc89faf17ac30445138982144a494c9291faa2444161894a9fab0afc166891a9253243449482d9123d2e66118823b1731396e0458e5a9fa72e0411f8b329fa3150429d84828bbf022c08285de9f9f184c6ff4b7587aa0f5c22a405380aa014c0288bb7175236ac5ba4e49836206cc7244fc98af22c72395c5410a7617942f48482880f1cac3ba840680f301e45c04b5f822611bc48a407980f22e32423c08b020a02c203cc37d0506211c03c8b3316be01045c282671f9d2d7e5968041007e2d7c7e44b9d973a0fa203ccb4d021e099c03c837d050611c409189149f9f11cc52d4fc99f92296a6d8c4731b613f360898b2c9ce710bc5ea4e378aca1c7a5ddc5eb04292ece0f38e7297430f5c2464b5f974238dc5af4ba184c6099c5d0484786fa0a0c5d98bbb16a63f345cb8269108d3f361be82831f8f06c40d98fcc97672ecc1be82831f8e3f3c5a8821b044e2d3c75a8b5c9f9f099c423c471108d3f360ff81e50b3a00a27e5c3930771211e0d881b3108a211c0144b95972a086c1188b36972b2e541128b3497a72f4c119822717292f4e5cf821b17612ece1be82831f8e06c40d98bb317a600a40f2821b17412f4e1be828316be0f545e98fcd1f962e827e6c59d03fd3f1e0d881b303ce00a42ce8fc716be3f340ff8ba09f9b0f545e98fcb84c611bc4234fc79f8e0f5413288471f9311c42368b569f8f16747e3826708e2211a7e3c1ff169d38de1328b4e81971564065451389ca144c71b4fc5862e07f27e1c0af03753f0628889549243249428889208c2f185c2a14fbf83d2079c1584fbd9b4e010c7c9418382fe060c0144fbb8ac606a42a5874e9f73095c15b4fb78c4e18842d94fb58d161a442d94fb3875615cc0c28dd29f63168c2cb86949f5f152c7ce4fad875605d40e94fab8ae605dc0ea4fa98ae605dc6e94181875606040e94fa78a963e747d2c7990af53e8e29e85390a011c7e0e682758e3e15ea137c27506ce09ba7d0c5191f193e7e3ec8d7707423dc40e68631019a1232736c5711cda1232718c69702c638c27cec38b014a06ea7cdc0e90826))) (q (q (ReplayFast.packedGroup 6 0x134a724cdf709a538763578d951f6938160528c289bcf39a42694de592c62c8a6f1c1af02ea15fc1d5837f069217d412a80b1042937861c284d29bb7018c035819e96e72dcc3f24dcd8812121a6e4c4df0a0537060bd840f0a0536f66ba81ca9b572cd477581ca9af31c5416b8c5498c707b41924c558eba0eea5f0c1eb17512f7e7b88dbd16790c4e0bb831297032e041564b178ad62c5a5eec1731ce12f6e07c8e1c97b3124c58e4bd7873a07325eac0fb1ccd2f4e0d882f11b2103de28e81a481e303dc0784bd183ee05541924bcf98c63df468b4b6f81a60e745b74bcd98aa3df464f4bcb8a562f2639b8718978f0d5c5734bc583ee383a266c4cd06412f0e16b8a68978336641dd4bbd82ea0c4a5dccd7907752ede6bc81cc976b081c1ab8d1681e303c40144bb1828e00a25d0c3d917412ebe1798680975b0c7c1908bab809207fa30dc4630c352ea61788028974f14f42414ba59b3a3a541bf4b9587222e525d1c06d1c852e7e6d783bd00861aaa5cdcd9906c92e6610382c719392e5e6ed8c29020e314a5cac38f14e92e360888c2897170bcc1bf4b1781a607324e5c9cb09a62c5a354c59b0b2e1aa25c3c2f306452d8e5b1832297070dfc6ce82550b6509761ec825c96fb011c1fe4b7b80ce08425bcc1f7050d2dde140830d06fd2dce37683b896e3148c7c64b6f8ad207325b6c39303992dae1d5837e96d305a42b481ca96cb2d3c0ff803f08b12d8e1bc828496c318fc32185b28c8b15c4244464184a20a02294c6410c8a16ca15cc52905712d762e883f496b70e7c7a144f18ac213c25acc2cb1fa92d5e2558fa08f9715ac787440580ba101201ac0350f950bb60f182ec849f0784127446187a211823a0c3d10e812d561c58b40966b15ac59a4b2d87362cb25a9c5d31f892d4601c8e8082bf156c0af479d874e1e92189c5750f3904b6189812c876717441d94b3f87ae2cfa5a7c04d1d512d262ae86b68f8f112c3e3478780ea1e1a101c04d04052d0e1d08d770fb22d0a5a3c3a71f512d0e2b58b3503961a5c0b18500968315447e14b3b8aa239a47e14b398aa20ee46cc8fc2966f36bc7de80c482bb05740e34b3587421b02599c1590d260c82596c5671dfd29361c182d70769258e2a78f9c913b15ac6bb87d903960cbc36044d38aa2134a3cec3ad01fa076a3bbc6cd0e57158c2bd46ff8ac2152c2bd4185830a39e237bc35706c91bd6076811a8db71b441e446238aea16460768d7e8b1715ec6e686c089e3142c278457f82ea0eac1a2453f85660adc0488f1889f33c1c18f44d3814e06ea20dc38f057e09241da837106520a6a096c12d0cfd0ece02584d286f711143e34055836206cc02a437789f21a9a084c04701910416706807881630074702405583ca01140144053971a00b6058858b0766014c218807900ea02c42c58053086201e41d9806d0059014e0298bb904722e5a029c23f0afd00b62c585410a76123430980b106f614fc1d985f106ee1c2c029823f04622f745b58b79173e0f3c02a81090b9e10c403c8b5d003a0034016808b1bfe080418a831716e21a0409283430512036437f87010db61dcc37a8591168201ec5e884171b71014e058837712c62edc5dc80530472176c5cb840308621ddc0828b530dee00b403d437786ee090411f8bb486ef2f245dc40b18162170c1bb84310836395a058c72b0f3a0dec29f8377086201e40068eb50b86080400e80b103ca182430586230b661a043468ed3081a11423cec5c30a8214ec745860b0882120a218c04508610dde05887790bd61e7459c8b35045e2cec3da8b471d162d0c1bb8b368f3b02c43bc879d172e2e642f587b5174e3a2c1bb8ba30d7a2e923dac5c316591e762f585c3046a08c45da8e8b06ee2cb43ce437786fa0ddc1a18f311c791e767458bc3177a1af45e04779972a2ea45cb821f1671001e003816a8b1702c4599451382fa0682218c5cf04fa07fa058c43116fe019c0588b8100f21ed42c5443181622e0c1118b80816314ec29f81950336063c5a4843103ce38f452685010ef21e743c380b116e62e1c5c48b6d170a2e4402e85128f3b079c526818f033606540d881b3082e021472480291c860f5c1938b73170e2db402e8b851712139c3ce4779833614ec0c7853f1c7a14042a087d50ef110c60c7819b0a7614fc44e84310b8611145b787d4913b22742184b4980c6019c03484310a7615045a447b584fa1ed25a4ce8b09192d161be81ad0366030c063804505012d0620f8402967f06c40d981e700ea00a259ec56b03992cbe4b384d78d9a253220dc4d708362cba598cd7907712cbe03c806f1fa1258e5dc8429176d1f4e03a8ec28f631d741da479b8e6e1d7a3b4cd6d11f5135e087841b8836198c03c85410a76135c5998de30765135e2a0853b1bcd10c65c08b8b044e2dfa20dc66300f201b40318fd887670ecc5d4823f17610ece112822d1771043e2a0853b0911041603c8b81169a04140878b6700c62cca058c3b3016210742188bda87672f345e88427179d02c65ee841b17bd01e61d984d703ce29343cd896300f2108c2168bcc80f3258c3cd84d7016217c410a828917022d3408986310766079c526820500f22f343b485db00b2396a03cc1b30362135c0f3807900522e04058879f169a044c237811f0fed01e65c0879b0cba01e426b83b303ce) (ReplayFast.packedGroup 6 0xcea80fc4b50269007e00f801101852f7e6bb87d917bd192e2b3864a9caf0e1472b501d8812115a7b7c5590956146427d84fe9b5305046d44f57807a030a15dcd770fb22cf47b880cd05751cbe7b7872e857718c415d4bc98cf61a92151c68305452d067ab8bc916810aa61d386da812f0aa404b433987361a7419c8b2ca037173c80a5019841a0ac280bc2f506fd405601f8200860b35dc3ec8a6706f22f7a151c1ed06090a7e151836b053d38d60be85711c69404e1c4854f028206e2808c38f07712f7e1d08bde96d30e645b4500f8e2a06e2756c04d1d592b2e38b874706052a8e8078aa306b22b2a807c35506ae2aaa6d4cda9060d403614182812017011476050098042004c06144d587b60f5426a5007808a010c18e4ff195ce1a74593468782162fc2342cff10eb5076e1d286da836f06dc0ed458d8d0e163434241b79ed206da802c187033d09b61c1826ca00715d46ca5001870609c27ffc017001a03126f2cde50e2522761cd889d0e253ff62b583a103953fee34985590d753fe61d0889c967b0e8459e4ff78c06102c2294ff59fba00fc18e4ff3971616ca7f6c409178715c45e14feb8c62033415a4f779eee0ad25b9cb730d851ba612b8f6c856707a40f382b28cc31ba433043358e460cd27eec31d139607fa325c69d0d891926324864b0b6537963ec8de51e4318c47b84de5873206ac6bb87d9167a0cc4066874d048e0ada634cc4d00e20ac2198c39b0ad62cd419881ca989b313415b46199fba2d2204bc0970c312fae634810b17d506de0db836103b506de23381b69b570e0c1dd4d1b8b9e0c7a5b5c489090e118c7904a678ad60e846bb87d91b55272e18e85d306411bbe34b85068a8b0bbc5b5431b863e173c5d641b793aa379418d81a914ce2a6c4e586c71fe6346c1c580a5049206dc7f682e50a8a1aec30e82710e6e3fac1c886ee8a8b09241c581a90a8a35bc7f54ff385960b045234a678352379418d8f5b1536299c68d838b014a09240db8fed05ca0e7c3a649cb9536379406586b50c3a272c68d4ff18fb22cd24e5c38b014a0b0412489cb18c72f241384347840a0d1a0dbc38b0e261cc40db8c6304d53fb61c5831f064207b409b8fec9fdf09241354fed9fbe06da631c13718c53fae17282ef0e9a0e5c5654fe99dd62bfa6f2cde503b53f9e70c800d1c3d0a861cf863705413f961d38d7e9fc71f4c2434de59dfe37927f0c5751b0d379668d8a9b0d260e7c50b89d5162e1c8438a8de493970e2c4b189ca94cf0b3c1608a669fbf2f241354d1b863629a2661c2371a3509be38c873704dd08ae1158bf3193e08b46614fdd86323e4a7edc6d701953f366cc83b89e532cac24c8b1c9e0f15747c983190d7531ae0b987cc97332e646838f2918212e665cc822d047233e2632c6030cdd31363258e430561304e16e8cac86370c6c0edc1db15fd30060bc8e1a86230de4188828096ef2ddc1408535062e1aea18dc36106352f3e6098d1f043e3432186c30d1f992e666008221180d0c6e704831a953307dc78346bf874e0f1a18dceff063511ae348862d0d690c6e50b8a9906363bbc1e586c70d7d0c6e0d581010da218ac06583c51f321ad41ba838d07460a041418a7503ee0c6c76980d3162e0b1c7078c4d0e5231ac2358c6495330c9c5cc820504263ccc7be8b7b0bd63f6c54c8bcf01a62a6a7edc6d10c5619b254cc2c705c22a6229cc539016e026a7eccbdb0f993f5620584869fa718a430d85b297332e6454d4dbd874215ac6de8f709fa30bbc1a24fcd84f20dfa65cc0c304fd308e64e8c53053232e20ebc1af03ae074a5f5cbeb0222308a7e4c52f0a661232634cbeb020e2f925e7cbeb179e09046344fc79bba3864141429586520a527e2c4090ae2120a7e1c37904fd3e861208cb49ce315c47384f8d80da08527a1c7dd16591afe35f8a749e6312dc2a14f198666327a572c56907422cb40b48dbc8d7f2b944fe832d873a3aa2114c32d046a08a4645432d97de08745f6422b865a08ac1148bfa865b32941208bee852b0e5c19682950d7d3c3e17781751e1e15fa73cc5751ba639e46bf4f0f869217d410a806d03a53c1e01e827e9e0b1a5c3624eff874e0f0a761c2b7056217c46bac0671c8530fe6ba8b5a820730fc607810318cd3aa631b8b171aea3dc274fc56716b539261288dba9b230eb46c84dbb875a36ea5eccbd916212b667998ad89c1b0d0c7998db304223df46f1c0711cd92f0e3d484fe97033e0c6d9821100e2140a56ccdb31efa121a25ec3790645076e23381da88d72b6456989fd0a9a12f4235856b0a59076e0ed8bc3170136ee3238dba9adb1a5c59a4b8193aa076c08080c71ada30a20edc2dd03b60d441ca8ea883b7076c7758b8102b20e5409b8de283b72e040aa81010c56076c6568d9b178e383415641db97023a7c177862b1c9206bc0ba857f07560d240f3837f0bea095476c801d00da3ed40ed8e5b8a5e1aea6f1ce5b07761d7438a8de29d3f04dc1ca8bc71d3e27541c28e69036d378e4ea8b230a9e06e25c0cec317023b0c17783210d221a2c6f18e49872a275454d8b1d142e0e147248b169dd71b2c5954ec3872a2f1c754c9d5163a0e146f34e9f93aa029c58e4e958ae21e1a743c15906493a061ae85129cf305b45ed4e7384b2186a738cba709fd399e20484509cb70e144ea4e579782)) (q (ReplayFast.packedGroup 6 0x359c358c013002a162e7da86ba88fb16240ad83bc83ff158c2c5402b8da200ac233840908fa11e4720866f0c3a18ac31386b10d5a014c0ff8ce506360ff4191819908b1390603783d70cd211047208e0f00f241f40d290cd01e6074283ec06f1c1e01e41eb835d09be41f4866cb8d21062d7c6cd8fc6971b42345c6507d9c1e03f407981d11a1e42ca0e8cbdd03a23672015c40900de00440aa802b06c218546d1819d074e061a015c15508ce102423e8479019a1b1c015866f0c3a18ac31386b10d5a014c0638ce506360c8c1ae8b6509be142483e890d01fa42344a3854b0a8e23d2015c1550022119c204840b00de11f423c83d70cd211040d3819f06ba061c07e81d11e622434063840900562fc4614811121053cc600981f716ee09547da8f0899cb0bc47984b9d8c4e0ff2018ce41173a00c4665402b99662fe408a8b89082e00440158b9d0cde116435886ad009601347988322973b193c3348e4119ca332c23685bd17393cc61798f309f1f06b4865855d1f1e1aea865c1ad0aba150a5f9c16304e90c5618a8bf292b304444ac847108de333a4acc9591272250c2b0838f1bad43266dc8324a18f24744738b55120d4316053896aa1872554247895ea183031c65a8c2917e210e40888912985f031c6598bf9185e338c846843912251fb685f87ed057e1faa85fc2d7059620e285cd007019128063d687b30e2a1bb41b28a0113ba2d544b74bf39b7242e25e6ca7120e22fcc5e68225195942f61ae8d889dc7173c7714eb985e23ae285dcce31966089c65150b9862e137285bc2870502384c1bc9006845b32d45f8822d193942d6086868681ff23f41689078801f003c00680fea1670a1c486909a95d7125c575422984522fcc6478231195942c64f48d499a9234641168c0ea15f069c0d28147030d407e0b7901ea15b15ec3d6871521572bdc5258b55136d42a6288848f163122a645485111195429e064811ea14b26f424789c6a14729fc1688a289763010c5d850a18192048a84fc12f09f52df62e68b7ca13b0bc4191509b993a323410f8bf0a133048c5be8450a12f32cc651821b192541c68388a0493d329c44f45095a0e60b741628920a1270e448295091a1222f8e083810b17c54246610811117d141d60638b9721062d7a343c68718a536c63e990751c8237a213ac56504ea072a62bc6690bd2182c20b84411966315c6728c2f1b62332a83ac0c7121a2e5c6148c2320ea32ba847c393176d24d651b89351f4e269a687c19f062a069267ec155028e2f6a602cd0f180a088411c8c08980b30141168cfc9a1f343c60e821f1a512d8e023804b16c54236089811517c541f664e907d17e12e365c68bf0a0cf419c57e508b882a168c25b50899c260a1c14080430979421e0bb851d09fd2d7e6728cb3185e332c1338b5ea10b01ac0368fd0a0ef417c83b491f843a3232486c90d123d2ea66ce8ba906fd329e149828f194d420e82c840921033f044b050598aee3a7248fd059143a0b4c48f4d2b85260a3c695490d85ba24326a5c2991a9541fe24b890a94e329c471b5061942a142c5094a71a0be0e741cc8a709a83303c2178d4093d341844f482bd13b941f6220822d196941ee15f82d7124123fe47f89d9059623f247fc2bf05ae23fa83cc9dd05a6240a83bc2d111f941d62378922a0e72bec2888aeea0e30d5c4ff506fa0da38dc1cc8935092e2b12836c903092e2802835c39d1c6d41a67e08916a0cf142c57d4947928e41a451b8a4520ce2772834d05f05ba23f24a3c2d105a624d44a3890320cf15a41cc871ea0cb328c5fc82251965418e2988134a0c3417c16282d113b1417e2b283930e3d123629e848c921b0b14168890ca0bb127424b8b06a0b715842765059858e0af4488505781da3eaa82ac019001a0582829cb551b3236aa7a7c5af0b3a1a52137c0af0c3e09bc5aa42fd872215ac36582d9070209245ad87dd0fca1ccc81386ed04da0bf41db47398ad635dc3ec873903961b1414e81631e9d41461d58622968302bc30f8b408cc319843f0433795822cac77383cb1e062a6c57382e706a218dc1648207066e2c9c7068c9c9597050456590128b2315d41d38590a09f3ca44b3473b8c6e15ac0d582e707360b0c81382490fba1c8439d86c503960ccc14e504d85ce409a825c179041a0d2a824ce271dda07025abc55b16ad02c681080b10b65411e05f814f0381385e76082010b9e1ad2058c0b1004603fa620c47f089d192e61c8be5045a310219bc39b0d3a192c70b8336a05f156435c4d818712360277dcf93028a40bc7d64d818a9e3bea4bcc1a9035625e23b1c76316590a7e6c0829e8e4705a419c41cf85ce0d542b5839f0d3a05a419b8723039d41160b190438d2e03343188fa39f461912820c35915fd05762ad80bf02b940fe1cd864a962f0e7c58b430587520c1281ec1ef193540ee64d8f5f9dee3d7c35a5039813a369a81bc1ef191936a61738da8a06b16a4317503383b2285a183c381060d40963659024968715c45a1503187020e0c518502f9f7a03c2816c41300ed40ae6d38fbd166e1aac7dc50298ab63852635cbdb18d600a2813c249070e1b821a3c7210e4a1b8439e82e5068e0a6a812c2e3197d408e2e886949b530e246d49012a043008400d80fe9ec70e5c17382a69cdf14bc7374b73872a2dca19dc39b1ec6) (ReplayFast.packedGroup 6 0x122c5d743ef830a03f433289050c7e190c3338575035e00ac22c845716ea11dc21d847d07de2d84179868d099911f60c28667005603f433286430c7e116422b8477087615d40d789051c3a384a21dc9050aea11f421d895881f303e41fb42558b6609547e9418580560614243431596c630741138c08830b03f4315802b0aea06bc244853308c61aec315866f120a17a470e40fd81fa06143328ffa830b00ac2ba8fe5005615d45c680fd1ff61a4c2ac8669091214f40c28159219213720c2c575091214f42438559062a07640c2890d17312e862cb8414973b3fec34985590cca122429e8ef10ff12e3607e802b08751fe629e853309b110ee2ba8ffb0d2615643328489090e14f40ac84d90876137207ec02b0aee03f43fc8e41005603f433287f9090e19a423381d9018e06145c6908321751fe63328575174219a47ea8b9d1a92116433284871f5a0ddc2ba84890a7a2e843568baf1f6e35fc0f287f89a931ab45c34b9d8aea19947ea8ba10cd21ab45c3845903261f325c3cb9d1da6004c0258b871f6d122e24581d497d70e2c0dc4ba39e5e1eaa489c473195d1fe61b9831e8c370bcc5b041859b6606143c341039746040a07ec61b0c7e191c33380fd0aea00ac3858d930fa608aa385c1af1b2a1aec348868b1bfe08aa012c47d004a3e3a30dc0fd0aea00ac24484870cde14cc2318eff0bd203f42ba81af0d621aec75a86911c3a182c0f48409088236ec465890d0ff103f601585751fca186c32186671e0e07644868f310f9a244c38584f701f923d648680c71a922fac47a4f318aea3f940ec87cd0e16064c22c8b4f01f9186e78380c70aea00ac6bf83750c3606bc24484870cde2e3429985e9100a39e670e86ba9c833eac29342198912121c23184650bd21ac4062402b805619947fd86d10431384e76984f8843300ac10c8d358cce1e7c115490583ca34d210cc2190056120431f864308fe191c3338665019a1b1c783895908a61fec4828f07178a0dd47094bc585022f141414e13835e3c1c5bb8d9d1c3a42240fb8277171a202473c495987aa3b4c1408e1306ea012c79845458aba1aea10cc6d1043200ac32386671f4111f6865855d07b6162a10cc02b0cca3fec3688219005611fc32386670cca03343638f071fce1fec5c68e410a12115c23e90c084331b44015809708fe191c33386650d8e3c1c2a280c704322e3407e8ed308a6256207ec0c7216500ae0158d6701f907460368f8c81fb00ac0af80c701fa2e3483681d1019a1b1c72085091b1103f60e88eff005603f40e88ffb1ace19a47d0c90d1f41074601581d102be033436386930ab2359c0638b8d20da390428490bd02b2376c26c819f095612bc0c3506d8a96152447941d1805606bc2ba80fd01e6057c0ac83611ff615646b386691b2a243486081af0a4611640cf83f103a115160d7854496730e2c59c4d678c563fea694c3db0b5e169435284fc80571b440154d0fa0ba430a490c35d075e359a015c9210c5600ac06686c708ce1fec694906d120b343c2848904a0db03d4128906d1b35343e7e3800f00d6343c7094d298aee119c490862b005603cc69485271f520dd4141906d850201140614d29805624842ba825d01fa361c7be80f3035e419445490951a52426c0cf81f703a1400e0fb8bd106220c727e0c385037534d60f482809a0b15242a38af0981f3e9c4b740ffa0f20b7407f47f99a6a303c11a8d048fe71fcc28887f8920b3f04801848f120a417c4a04fa1995a3e845f848f591ea41ca720c5630af61eac3d68d770e2a390223ec47d074238dc834d07320f641a275cc4b31d71260e1c18395057e0eea4bed06d13060b2c4be506d85ae0b044c750039c3e241a7e0c49d092e387c5034f8d9efa3a5c7644e738a92151c4ab4e41967a431a490c02b12421b7436886c708ce031c5c6895992261fec066890d01fa256483b906d1c3f0e8471b4d67835a15741bf830f0d7524861ae86d100561b1c23387fb018e2e346b3892112b325648394d67a182372c4894921819a243407e907720dd244e0638b8d185232bc5f8842f122523d68348fc11242255c84988f49a5315d412e8cfc974f2e9c28346dd9b720fd436e85d106492f9e2e285c9063d2e8e08a811317cd2d8e112823f1a510fee2e383fa92b30b4483446ab9b4e3ef435549478d3a2bf247fc3850706262a3fdc54b0a92151c4df447d91fe240a07cc04d16c500ae07c847d005616243fd862b0b121aec34586910c060c444a38e0f0506366c1ba837d04aa2e0c80180b0928f16246c748d38a92151c45940f988fa00ac2c480f90ff7114c3f4cb9d0d761a441fe40f988fa234c01586690c0618143688e1f171a16241fe84510a123ad406686c70d7614746c2894701f225645d190b31ce620147da87e90ff61fdc2b183a10a9a1c7a4acc2ef1fba06341a4834b07523e3207cc0fd01f208546b34947971a03341ae8ba311f6152c6b3894720de2fc4614838512b1359e07e90b299cb0e2c1688b3a91a711f401585890d5636ba465c8cb0a16234a23ec47d19ca17e6315866e88fb00ac23e8013001a00546728453008e012c02684570a121b1c3378b8d0d5a0c8c1b9837905de0bcc7db851d0d4e17e410880fd11f6152c2b1857b0f561eb45ef8715218d339601585890cd2180c6728e730d6133962c4800f0aea)))) (q (q (ReplayFast.packedGroup 6 0x24c33286670c8e190c31f84cd09160d841ae8f331ff6025c482812101da03a4071847f09020ebc22b8b7706fa387407c83ef1a5204c423b83151a810fbe0918bb104ee3c2204bc0930cca122c323835d1e66133431f86430cce0094363847b019a03b407480e308fe120404b836112423fec3fd845706ba0ebc1a890b107de22a41878d290052123409144d5871a0dfa266c09308f6120401280e301da18fc32186470cca122c1b0819906ba048c7c983af099a24145bb837906fa09dc70e8322899b199432383af0c7e190c33380970192123600a8013008e1ac40228fb50a6a175c7f9448b812634d423dc121004904c609888a30a16228223bc8a310f22b944104215802e003406441318a1e14444624109959e1a7458740938126119c084835d217a069c0a382ef004a04840748123012242e431589050cde3d045f383d70b4a42643054109804a04840748123026215c4187825d021218ac4828f40821304c436884670126009409181210122042407780c90086011c02281a71c1a399c832909b042a41ca18ccfcd037504c63688093004a048c23381210122042407680ef075e03a406686c7215e0d4423b866908f603245bb837d04ee04c448286bb1e1214bc12e8bb08263048407680e901de42bc7be85c50d5e0c640cf9065030e04c483384fb213242a484d82c5150511ee0088043200911de337862b07dd04260ac86931ace042426d43ef8ac61fec1f7857b14e227a450043efa0ce418459e8d770eb60d9416290a2861f051c75c4215858a0b44510848f143d024e012812308ce048404880cd01da03bc07484770ff6024c177835d217218ac482866f06ba0bbc5f382150a3a05f4246860a842b15dc1778be70c56142436385270882180c2c482150d761a2c6c282551b8a0e342b1871f106d024e23b86d108ce00943fd812101de03b406681230122142436383af061e18743158b7d0126014c0648b8b1b3a00547db8ff707dd0c3e3688025024203b407783af08ee119c3fd80e9019a048c28486c70cde3df423d8199061e15c428e8eb904ba372c24583ee891b15c42f485e7174d0fbe53889e907de2822245c0bb1c162dda1f7cbf1085e32ba187c66f0aee1fec29385630882162435d868b062e0c3c3028603075e14243638a710af60fbc3bc8837170511ee01286d1024203b4077847708ce1fec06685090d8e2f3223bc025024203bc091809108ce05647fd86930a46359c2ac86690e36032426e80450a6e14f424187d31bd10fbe28486c70882040c0668a7113d241c450040fd8ba20ff2012c467004900ae069906a804b0094015810f01fa07e628e90c281fb1b1c07e83ef0c62191c0158577021e19947fd8e73004a14242b1857b0f561f643d6871508ee190c333852703f20d7485b8ed30456114c03a821488ef3dc486341f98aee00941f78665099a3fec293802b01fa043c31f86430c8e199c28486c7075e1a9c246880508ee122c5bb8f3308a60de41be8de907ae11ec73c831703f214c43408b82899b0fbc32386671dde0d84246cf33045511de836890b091a15947d243ef87de00ac23b836106ba121c3378f770fa618ac486822c895b0e4c6f6448d923a23ec23ecb5512bd11de1f7802b090e19bc356862b06360bbc26f822a8877034c5eb43ef804a00ac08184410bd239bc3348476804b0fbc012802b08fa199c3218d89034a043c21d90812106115a21dcb89091a01c476c43ef88fa190c323802b0876040c1f78025021e0d741098d672102123223ec02b090e10ee012802b087611f432387d3021e359c841848d862a32ca245cd6712b111f621d85f9004910ee1eb802b0cce19a42f48e6f087611de71986ba8877009433489050056199c737860504aa16a42c543ef88ae040e3338486806315c427f40258da2009401583ef0206069c0a8810f0c8e00c46c490c120d230ba012c10307de18fc32186470cca00c46c4845708f611dc01243ef8056040c01881a702a20fbc6c48487021e420c61743ef9cde069c0aa8d890fd21162018c02b0cce121c2f48103034a01cc1eb8669034e05440a381551b12043c01884150c8a119436e80c700521fcc5af4031882e420c0188bf886ef14dc24642198aca1c4c6bb810d03990616063909082bf191420a410386c2040a087c687216a04545f44103820600ac7fd86930ab2187433486650c4e1354029810f173a14dc79b410f890e10347ea815f16ca36c415a8f77075238f417784ad1749040e0818667021e115c1b086470cce1994783890d2181043e1b0810308ee11ec31f86430c8e199c33280251e0e43040638c2f211a420a012c40908b200940638ed30fa642ca081c02b090e0d84081866907ae00ac36386ad021e0d742338f7709be23d2087cfd5170e1162081c103005619bc7838dcb20e9040e015866f087a061418c81030a5e0ef483a41038cde10f4302802b1faa102408784890a66118c73c82191196040c62b41858056396c24485330d7503f60c2866701fa00ac1f783770c7e19942ba843b1b261c2a21dc665120a18fc32183d708763ed448284f9064207e430d443b831a1f321bbc665120a18fc3218575035e39e470e85310aba364c84483d703f22d841ae8377175d0fbe1f7818501fa1994482863f0c8615d40d7802b1cf23874298855d1b2642241eb81f916c2) (q (ReplayFast.packedGroup 6 0x7600e853b106d16763a187ca8a77235c058825d11be005436688ad0a1e1d0c412905e87b30d4418240b1802a0e5412e88df0d9a007406d85ab0b4a16741eb83d90b5e3f142438483019a14ec45180b110622cf43e58d7711661d6c404885d05ba214c1dd82ad070221d2451c3d701b6121c066801504ba237c36688a91146148c469905f1061229616e836491370e047a2485d802a0e5412e88df0d9a216616b8daa908703ac7d64831803a20da412c54911811fde0658d670dad1fce2a587771baa157a00ac01511351dce82f8e25052604c2317c5730ee5157e1c287f2804f03343174015802a2394013825d0d92237a013c25d11be125401383d701b6121c07780cd07b2120c2af87f7002a209442e8c3f16791fde2c8802686b70e8c1ad47a38ac62d6a3a1c0cd01b60f5c243462f994e308a00ec0db07ae0f642ba8482802b005406d862b0039186e09b81b886b70d6c76446198ae2141a1f7c7a307de08bc119821b1a490fbe42c821d19850f561cf861a820b03bc15a40238d8e3c0a00ac25d11be005401183ef07a9008e08288a4803b1b44338401587ae036c2c48015004e1864421401587ae036c24380cd07b2120c2ba8589003a142412e88df0b56167400a802301921d0c3fb862f104a20c470f48bb810e048a418c6c70d712096412849510611fde013801d07aa1134091402787ae036c24383d9090615d412e88df0b5616942ce85af004d0f5606d86d10ce500761ea83d708a2113c772825d11be036c2d585a50b3a0f642d78483090e15d400e80278fee076c058401d81b60f5c2438027003a005401180ef1766228c84b425d81b60972459c8850d3a235a450c197077914de3638f7881b714dc46f80db0d9e14dc7bc88de913f33ec68182251805216668b82211a6d20461af8e088a6f216445088110c6214dc45d889f104a24841d085090262151c3a181c3116522ee29b848f115914de41b8859102218c41ea83db0742228c09885490a8e1d0c29b88b29147142445448119022216646084971011204606d88110c322162408c6c701b6005401188591182123c456808710f2048c40880c8912b14bc283487986c20f2a433cd0d1a2a089c68048598d9a226a400c2d303de30da3b9c0eb12191cae237846d18611c061c9868c8d47133c7c945e187220eea240c6c9074204c2201c0870241041624d848f1175036e2d280db082e167430388cb01b716ac2d281050ada237c24085710a5e193414488010a1218c41eb85af10ce216408088430e8621e462e872b19c21eac02c87d90d4633dc2f084030ee61c047b880da90f316ac2d281050ada216432684810a7621e409086d712b2085c7044879820a14bc42c88430902005401190a6908716ac2ce80bd0c5e210c35d4859820a15b442c48678d8e3c0c44a41058b4a16ac32683d707b2121407781051b2a155442cc7f711bd20561c58b409003228c40a47f78fee200424b88ba902b391c46f892111491fde24a87f68dbb152c2a388148d631b7424a86b09087363c0e18f4e904337541dc481196e218ac8178f4e8e87152c2a488108c331b445a486831f3218ac2ae859d0b5e008c7c98f03166e04dc36d83cb1d1a0e341d183510c32392c49088a91086216443c886710420e1c12482e703561d0a5bac55d0f223e625b8c62b0d692d960f782d11a051e463158b368997404c3c884ca96c715645afc6d11e2d1906315864096771b440654b0586b63a6a548c3331ab1107e20f8bfa94e315cc8434a21810e069a50fcd9903710d16177835b07460d12452c89f092a22923fbc4a10fed28061cf813093d3058c6b447e98ac61fa2454c3d707aa22a2082c01d002a04124dfc921115925661d28df492a71f0c38180d89243248421583d707aa24842108cc8929f14bc1de492187ae335c20b85a50b3a182c1ea8423083235721f7c5a507dd225636486cd1129228e2ce85a507ae0f54451490d875a35fa12ec56d04b923d62b6854291970f5c1ea88cb1992108c66648cb883210b466c48c583c2078c37048a9810e1142451c609089d22861eb83d90aea03b424247f3872a0ee2343c471199d0fb626283ec867b0cfc19e45a18b2e168431745bd8d261a1a01bc5bd006d1ee63dc8c7f09d2337a3dcc4e709ca3202261c4c318e212fc63a44c38986130466845bb8aa616021f5cb2b0bfe2c4201dc03b07d516d61488a9087d3125c58f43e587ca36b43dc85b4806f00dc1f440018f721edc6d68deb000101260248ecc87d311cc1f443e58b7612fc23683e48fd31b347a54001883211b42de840300020fa23abc6cd0eee3754808473f8ade0e9c6e9471f862e402a385c21d1a3d1ba65e08d6a8dbb1b744a9848f12b91b7624e849716091ac624d84a1129d1abe6fb81ca8d1b0b646d5468785de0d7478e468186a60eda30dc2490eae2d6a2ebc389037116a60368bba82bf057c243453f842608442cb8eda83fb07ec0fe800d0b2e390a29bc55b16e114d63668eea89f317147eb44dd81ea1ba21bec37d00a6187414144cd9f7e3a4a20dc73f08350e5e1cb8f1285670acc29f448d8ad63e7a245c3cd1ca111ee1c58b3a88ef01cc7ba43ef8b3a182a18cc9c10a1626fa18ac385063104c62b18ba30af503e660a842d1839025e04b8c6118da0a4463340979a56352c68c4093871606ea012c0250d8e) (ReplayFast.packedGroup 6 0x224420d887c8b5b2124148c49710890a160f481e50c560a12133c1010042099c1488bdb00350a463688b7484cf099c00d83a50059099e01381010ffa2f7401381010fce2f7440c838d04ce16b42d3864d020240840f380d318a231641488c5284cf2184364826690332f7408090210b5a169c0f38d9d0c9a21945bf8b6705322e3a374c3850dd1203e7cc900889a73ca436486cd11250fbe4228889101e216c366854b1add07ae1c484d2804f04040108555004e07ac7938b3685c31024517426791c220cc754886483d7009c2aa85a70b3e079c0f28f9303d60fbc0cc8e1083d7206401388b91f0e07ac438883310ca0e0417041eb804e206445c8f870fda0e340f383a903d62384438883305c60e0413383b49033206436988969033009c2aa88971e020f2c0cc8e5e89ab02a429541eb91020d4c4384027917a3de436986c7020220b47a88027103207ac24c889283d707a40f580a71cae2d3426a402783d207945fc827f004d2fe60f481e504fe006a5eec1af17b922e636588e0905b04048044829892e128445c47e7905a1f9c250882897df0e142a881b897d3155470846618cc23dc25f3c50f0dfd0fbe30483ee843f029410f4269894e132a133c75b1aee1f64425426584d230c41338c2504ca30a2425cb3d1fd63dc23ffc5650a960ee418a875b013a35dc0e680cd02390e5e1c8847a863b158c3614027804e212c3f582d90ffd009e3f7889305b620f200dc02706c216c400d83a30b4e1a941cb8027074a07ac0f2831d17ce079c0f28865040e33e468e8d17065e08d46418189180d2f9e00d83a510ca0af44274397872e006a385c1e703ca34343858d3c872f0e8c44042a78fb21d3414686c2804f006c01383a71065009e00d8027074a2192013c02700360e8c440801b071a21c40d582a6804f21c40f3801b0ad60e3439081cd03560e8c44080270c62213c1248387057a0e5a5f2c1ef057a3432153c2e7204e213a03cc2a71df9006e00981e9003607ac01087ed06fe032403c47998af61e640494be18b4e167c304421f83ce079461c8be5043e30da433c1e703ca219a44fc89f181a087c68b402d83d207ac482802d06fd2f761d38d9c97b7004c0f481e5004232e219cc1630671212e16b82e310951ec637087b08fdb06b46ce428f8fda0a3c42b42e18ad62ec210ecbdb02022f7410e835105c12f765f08bdb020208765f3821c923f247c5ee4be780260084062421d83ce07946128c27043a30aa5f0c101064e0b4c02d483985761d6a273d08f06c909a61338c9704c632da133c26904ce3232170c101064e2f74170805b83ce32740f28c8d03ce37a4009801b043e2fc40c7819b01123a8c7508c7d1966105c0ca8cb1195e016c2738c6f0b82122a170c1e703d20b7416382e1107a20e442583a51e592f760f381e5191e327c10d8cac923f079c0f2891f19392f6e04e8da717af2064052884e97ab0d4c6d4422d8752094415b81ad06fe0bd417b822d016e02fc0144bd38d2635f25e6c06b00e6364a442c2b7110a0ac2061c017001a030a598cb3103951cfe00b800d0e7d2ee6177835d06412ece1c882bf20a52ec61c982cb177210ea3e6c0ed0f992ebe1d680eb03a52ea63188486974f2f0c2438ba582c618c46de4ba3857e37c25cec4c9026e0ef239fc56f119e03940ea41c58aae071439f83bc973715844894b8d83de324a5c4cd710abd1e762a587768e7f1cfc490879c970f159421d4b83870a02946bc809296c31b345b04b77881200c2116c25104592dae1288db5045b0ac46cd822d04fd03d612880b701ea3db24a9c9530c79287e1c28a1f0abd2d861ca81fe8997153c0a084ca8ffb3ca43fe4b41810a02040144a2f8f5238ba4dfc5db0b72107430049218122010c00a47a585ae2e6c7ce46138aaa15bc1de81c51f7a1e946e98091002913062f686b90c261d5a01dc5c1098200ea489c5470af52436253856109dd04ae0238b7d07fa174435d4015802a04aa12ac01504a9162e00a858a91cb00545f048df802a33f246bc0151751234e00a8c6a919f00545ee48cb802a3f62460c0151df5192600a8648916700545b548ad802a2d82454c01517a9228e00a8bda81e300540784895802a2e92159c0150565221600a8fce90eb005479a4629802a18a2294c0150a51060e00a818282af00540ab485d802a3eda429c0151f6920de00a8db6906300547704825802a3d02266c0150999202600a8e0a8f4f00546ec4757802a37422d9c0150b6500a600a80288e87010421f83f88dbb01041fb461986a640422d7ca2f133a02bc55945a58bd635d210cc393070a152c0dd8715043231522cec0150752094417782ad17a606cc1be90070052421480c43db802a02e43d343d796fa408c35d425d922630a2116c0150b9e3f3a02ac01500aa01e206dc6cd15ed02c611680b117f6089465240b1847e089c5f7401d86b20b441b240158162005428489be802b036c2ce85a50b5e1a5c418801d002a0e5412e88df0d9a0f5c1ed88cf0a8e09d40b188951b1d036e2ce85af0d2e20c400e8015072a097446f86cd01b60f5c36e905f04ea03340b18e6c8b5f007405885ae8b3b20c400a825d11be1b342ce45a5803a02c42d285af8a3226fa2d2c6970b4a097446f8015110a233c43a85470b570e041a987568b4b00741eb83db02fa186229dc35d1d7d))) (q (q (ReplayFast.packedGroup 6 0x222202ec5530ade14842c0405982c61bba028c5251bbd01366bb87d91ffa3ce459a404983ee239201fc12500ae1b62001c057011633fa000c00319da0124669842d000100de4a78dd2800301745fe800319da01640008cf1009a32a4033803719e6000c6768b910862173c01f8ee3197a30cc1008eaf04f208f42fb8cc519be0c3419e85df16f60aac62d4037997a000c6768b91047e089c11e8bfd1952085c6624001800633b465e823f044e08cc11e865917fa32a464c8cc51b9e33d4028800319da01246698b91042e33cc2ec800119be110c01b4001800633b42ec80490002334a028c05117fa0176001823719d901460018ced00b201440018ced009232f411e8405198a339c6e7818f032a1ee426d84c30a062c22028c00319da32f42028cbd19ce01440268ca90f0e138474a806703ce0124669800319da16e45c884df0fa60c9c1d4808902fa38d429d80ef1902140462d80570966122c0148c7710621372028c00319da00fc200404d800633b41138cbc806f0f946734003800632a411c803717fa0144673819b006e2ff40288ce703223204226804d000632a4662834b06562b3a028c05d00a231da02ec03717fa3aec66f804d000632a40248cd31c061dc46d685a91d1101460018ca9006e2ff475d8cdf0bc601340248cd31dae33d425f8ea703123202026c04919a601740018ca90472012466985c91d8e106466f40378006219201ac0751d61000e0018bfd006e00d427b403797fa045465e403580062ff471c8c8100a20124669842f021a31dc01c807b0de636b45a88cf509f200d4619871f084d00d60248cd3006a00dc64c8cf10c562d4a001c04919a6043463b803917223adc64c804d000632f462d8c330092334c2378263108e1bec117876b198a00d40cd805d8856339a001c04d18662e4475b8c9900ce2eec2f58d75021a31dc3cf8cbd19e6098c0248cd3022619540018cdf0faa111471a80ef00ba339c0cd822f198901762158950809b01246698b911d6e32642e08067177617ac6ba83a9064e043463b803d009a1e7c152811705663a8c6c58cdf082e11340b78ce7190201742db404d98b600f40338bbb0bd635d41d4810d009a0dec66f84451cea13321bdcc8100ae01246698b911d6e32642e085eb1aea0c9c0868c7707fe10642db8ce703360dea2dbc7b9091501365c88eb7193238e402645a988da11bc6788431186504362d4810d0b523b3c213c427193116a61bd84f717f90dee5c88eb719320136662822f197901262d48bfd009233b40268e531951013665e804d009233b410d8c991d9e088c6624059993208cc65e4049809a0164024841706f6337c2ed85a917fa112467385b7190239943ba87bb1d06197465e45b78b522ff40c4804c86f716a45fe837b087e012467645a9809a08dc676842719323b3c27bccc5047632f2213c231197908e642f8c98846f08fc65e4059876633d2024c04d00b233140248c99047204360ca8bfc809317540244059809a012c11b8c990baa13dc0ac8200809b32f40268ced00b20434202c23d10c104360268ced00b219740868cdf19ce109c2ed85a919321d0c6e78cf50b6e18043db8deb080a063c640474399da08f4662410d80b216a40868c9880b301645fe45a9809a08cc676440184663262086c5d50e850166026823f19d9013665e805919be0dec5fe804d0462326202cc5a918b6016465e85c718ee043443385e50c160ffc5c884170896111c5fe8ce7005e0894654807b0de237ac20087b900e238e47688cc5045e3262433ce8f0b5316a4031806d17fa21966548225197921860cd8cc48b5316a465e404d809a3b122d4c5a919321f1c5fe8b911da2089465445a990be32a42d48cbd10c208c45fe80410111218665e844b10c116a607785a890c308c45fe485f843632f2000c001137d216e2e285c30d6521661af86a690af07542978dae90ab0494197816a909f06c4412837c85630ea47df83a904a20ac4106884f104a06c480b484f875209441be8dc716d521261c28dd6908b142c48648338a322f4a3f6c1af1b210fb601c83ec8f471b243d146138fda184a416c5c920291ce61cf8738852b0a6414a42fd83560bf2414c5711edd20862b888b2903305548014255915a095240bc3a30db5203e255851716ed202e1c988588ffb20842bd428587de0a123f3c84f120a213c31582848f23155c78f46eb967a0a4c7b844d385ce1c8a148c551062908860f388670522347c1108d528523086c1198d30850b07940f38be11bd100b6016801a84cf32ac64d821b197d087647086c90a6e236a013c0210202009c133821d1b4e0a14363880f09a615743c8428584ce225c14882848b5b0d4c173830685230a4441482d707de213a20dc4670d290a46148821d0aba04040108b3707df18ac4824291997e009c13386d6851f0e141c985650776041c5db421d850a08744144285804e236a10ec267004e040400981e50042087432080c1050a2f5c614829105ae125c44442858202004c01080c11122205c42482d71c090876080900904ce009c142841b043a04040f38bd707de309c14784971122205c0db884910fa0e54437835308f5106e142821d04ce009c5eb85ad07de106c42f88571016215485f838f0d9a414a1f7c3ef1169106e5a5841b092e205a20dc38b16aa1c5437584970eba) (ReplayFast.packedGroup 6 0x141e983d103560e4c3a985290eb605ac19783b88ab7235428588cc89ef0f4c1e881ab0ea20e842ea40e581ca3eac0a781450c9113361e983d103561d3c26644ef8d821b0c34b863109ed13b62b984ab0ab606b40ea8daf1cc6060a1d9c7f1092e222a072c1771f523eac0e0837301ca0ef483182b286d31b24471404b80961f5c79d85448207206c7c983691132040c46a85db0ac604dc40d8153168e233441a81ab0c510da62ed86cd0ac6206c08184ed1f261b342b1813702a2054c277886d0bb20ecc1b4882706a63ecc43d44ef879a0f4c30044ed879a0f4c7c981c3026e1804461417f96fa15120a5c4b302fe052c73b41039036176c0818f930ac20f341e983cf026e053c0a981450bb222c426487890f2613bc0b183d307a2099441181ab0ea5040e0818497100d040e0e1810286db05bc0bc82b28207169c6d38f9302563ef405981450bb213b408188270c9219441338e7b10f6223434e86cd06d9040e7c98da7080a01f409b809d079a0f4c1e884c90f1e1e0436c882308ea1254247861d105e207c0748f99081a040c22946d99f26369c05986879f7a16da276cf93028a04dc7de858b079a0f4c1e788c710561324328878910fe1e4c2b3869d09d917662c586870bb2231a32cc64910ad169e2d386590d0f151c2a488b08cb3169c2b486590efa1e243d583cd07a60f446d38f93013a04dc26488b108ea0ffc2bd46598ad206ac1e983d10ea5169e2b481ab0b160f341e983d1118e22dc7c9854d026e169a324c0e50c9119467d685b90c93037c01341d3875a03c40e94629879a0f4c1e885470b4d18062a384c90f1637ba2dcc0e503010ece1e983d1035639621b6c56107a60f3c82d85b90dce0db47c2436987a60f442bd83b30f560da43a943b387a60f443fe836d1cb104ae2ae812b0382012c1d983fd0b9a15122efc6cd0771176e2c588dc8bb3153445b450d8a1a13222dcc3d3079e16e22c5cf650b1622622c1c5550da6160a2c5c58b117d175629485c189d22cd22d8c5550b81162e2d8858b1e49170636785828b73110c3ca45b18b62238a2cec1630f990fde193859c87eb0fdc1fa800d1741169e3aa84c88b17162c2d885a68b1715ac2c586c70b7206ac28485b1079a0f4c1e8854d0ea61c4c3c484c70d06238c7938b4910a22d5440d458b8ad606ac28485b1079a0f4c1e885210b82155c2c587530f122e742dc45c18a4217042a8854d10251706290856b03560e5428483d307a21d4c22185290e261d6c3c487dd166a0f341e9881b119a2fbc2af9013098e04dc1a8832f10e61a0c79e88828b17162c1e6854d11921b3c7cc8dbf19a916e629088cc8b6f051414245b387a60f442b38751165916c62c58491115516a61718e568b4f20d411b88e28b3f14945f4459d8d4e1a740004593859637c21f9c409006239c45e184b10966199c620822107e608722c7c40914e116162b785570b09162e2aa80508a5306ac1e983d10a5a1ca40e544f9819a07343e587270d2e1f8c79084f7881239547e244cd8726164c2c787dd0e421d7459a81cb1c9e3f2a261c087023513062048ba6897f15cc791448b872a09241c187b08897094417a82811b36011401344459aee1f64375444387a20f4c3a744318aba40aa213cb0f0a222c8220dc06f0ec9089e2aa86ba821b04341134405828a0aca200cbc103750ffe30e86c71f310fbe1b98d9e8027004c42743e5802624821edc0130e7d0dee0098b40867b004c260422d802608b20e2c01303890c36009859c8567004c1ed40158026005212ac01304a90aae009858a854b004c46f42858026234a133c013119d099600988ca84bb004c460423f8026192211cc0131041088600988ac843f004c454421d8026228a078c01301e1085e009862883d3004c29441838026060a0abc01302ad079e009885c83cb004c42940c1802620da03ac0131049016e00988748077004c3d3402d80261d5a014c0130b65009e00980288043391435b401b8ca2195c6a840138026006c155891e803708e444b40138036169c2cf801303d20794010802d04ca1ed43058281004e016c060803b0896079c41e87ef00ea22241698c3d08da310a0f3c01b04ca169c3da802703ca07a414080130042016c060859f0c1600ec22582ab196e30a411f825d17ae245201dc02703ca07a42d3801b04ca1ed4140805b005a00ec0098021018220f43f7880d05a6087a02dc02d112e169c2cf82650c16021c01dc2ab0075009e233802d004e0aac44b4027804e225a016c01b078200b2013c0270077079c0f2909a804f0ec41b18327061a016a00dc01b03ce079410e826680370a941f780270036085c142870b032a00ea10bc5a70b3e006c110860b010e0a9200dc2b307de006c7928216861b169c2cf81e703ca021c3058de885670fbc00d82a5056608847a882168567169c2cf86f885570b443f342a5804e20142cf85b1054a070c20d8b48854b0fbc009802121410a861188c0a850b006c3f782d10fd509960f281e71bd100ee63d81e703ca2f3c38582211a3e34342d3859f0c1638fc20b844d088a35146a68d470076178c3b38deb1cca063c6434263873e360a11fc1e504c908e6142801a846f15bc711423384920a8210bc217112d089e3958c2c842f1b3446d418986b2339208ac0af17962d52086c72b0d0d01d641e880d015e)) (q (ReplayFast.packedGroup 6 0x25bc58b898e8b1f27d458b8a6c87e716dc2c7841f081205dc28e8a7107e614c478b441f8062107c4a1848f1281107e84087fb083e1dda351c961202623ea2c7c5b70d463c5c298858f20b91a8e2db803120ba1a8c352c49715ed1a8e3fd86a30ac60e543bb87ab0fb2147427746a38a1205dc1f945d383d6175c0a08af087d314741f444638ab2118c232803b02ae13622dbc14d0ddd107e3d68715083e2582214c8ef202624b220fc8fb202624ca20ec4290b6e107420f45b799b210cc5fb4429999233342148bf489fb128450c44ed8ae213b20e3c50907d242020a7c027017e053c0e344ed8f52141a1f4c4090dcd057617182cb1539053625083e88063174c0ae84ab0eea15742db81ad0aee13b40a685711c2a118c232803b082200c42a489070d4613f2018c171006105360a685d3825616dc2bb84ed0ba6142484086a50a52242c8408509081213f425886950b4e113a352c55d0d160544394800d02f63704207808103461d9c1ae86a48ba716dc73987750aee1ddc3d5852908ce16ac49f85d3125624cc4858381088a38922d5c777064e16ac49983810ee11dd62db894c8ee30e543d587b31ff21bb42ef476b819a1302394c151061e1ca23b3c5970bce0ff422a476597920c8a3abc49d15d5026e299809a8eab13ec018c0310a0e142434b8b608ea3104c5e146f785ba1bda3a1c4b11c5d18661c086188b5727ec2d589fe82e305ec0b8473f89422ae2395d07308121c2a394c1c7017f02dc05f45d3835a09441d48dc70ba61b5c5a48f990c5a1a522e9c62b0c8215142e986948e2318ac6cd44ff82f613fc034819e89fb15c40188e3109f916de0e185b70e1f151c2a48b188b6f16dc388904707423e4c6d38145016e009c0bd84130e16142482f81ff0e1e04c2388d04703860e846828f931b4e051405b802702f6104c385850903fe04c471b870f8d2e18c40668e6c8e17140c34b87cb019a2f0a37dc4c120e513b65a485450c561b5a0a6c14d02ba087427646f98a8e152450545b78b6e1bd624b8a1082e305c401346f3881e1142377ce8512bd1bae28e802706f63e22373c09902f639c2276c15d09d916de82382859f520dcc7d5817701e60a142db8f7e853f081c1648637053e1e8a2c1cf93079615b40cc858285f304b417c85450dc7166c81a46df8d922ca2328c18d0fb515fe2bf8f510ca119ae10687d08c270eb4309465196522c6c24c89648aff07d4593443196921514332843088030e14200455b8a8e152458a41f58ab625920e8c2ef06ba1fb47d68175075607442bf40bf817e009a0f9c1f303ea1762294cf93029e14a46d3462982d614e6387800a83a718b4312802881e33c2c5704037875a0944823803703a603c413385391afd00de0b68145006d0c1e6cb8306851f0e240dd4219851e08622ddc5210b75176e2ab904700b60ef400b85b68bb3162c2ca45d5887600fe6fb8fae800b001401f4003800a000a2d9c0050dbd002e002800a8b2b00142ca458b800a1b8a2adc4971635044e10c8113051d0d1e1d081ab162e034c12487cb0d2e0d1a296c7d91ad9112e10b844a8a5302dc2db44f78aba2d7a266c395059a35cc5ad4443874e15d43558d7e87af2dc4315846b0d16088412a86030cd50cc61d081ab1aee1f64198874c87a7412464643d18aa20e84148889d1f810da639087dd166a3ff4081c69702c60d6a002c3690206176c2a581a907a60f442b18e59000a13dc46a83d307a2176c0818fbb0fba0da40028b350d2e1c847fe81631ee2158c2a58b3d019a18c40d48e59076714247d14005800a0ecc5a3883487670ecc00281030bb6152c1e983d106d206a42b18e590a12110c38e883511aa16cc441835f02ea16f40d083d710e50ece00285db0ac60da4081854b07a60f447dd81a91cb2142439087dd0ab62d1c41a8f71167a3ff48228b34800b0ecc29488350bb60f4c1e881031f761f743f4854b06d206a42b18e59070a13dc0028711099914a62ed856306d2040c2a583d307a23eec0d48e590a121c843ee881d1ee213dc59e8ffd166a18c444780cd02c61a5c7d143b38a5241442ed83b30bb60da4081854b07a60f447dd84430e3a1d742c545298a52176c1b481030a960f4c1e88fbb08861c743ae852d0b170e141ca8fc10776044c403452d8bb6158c1b481030a960f4c1e88fbb0352396428487dd10ee1fc41cd85b3093a223c27788868a53176c2b183690206152c1e983d11f76110c38e87dd0aea1f340768623071a1b0c318848908ca099c04186f5013a02ec7e08093107d0da608184430e3a14a41b488bf0d8e2d544288b5f0ab22334809887910e50da61b485da8a53176c36688988887040c2ed854b03520f4c1e885630a590f5e09b85d6879f12ac5a143cd870a05a42b48b308207162c08188dc82ff365c2d641039036040c0e1855b0386176408181c302fe012c1e683cf1f26369c7de814507ae3eac048802700de33221ebc5630a1220d40d583a10a52110c2ea81630fba1c843638b351ee2410c59e417f8206070c2ae8509079a0f3c6d38467081205fc3638629106a29c425883d7199118a62b181ab074214a422181630fba35b428146018b4e18222eacda71f322df41e6857919a905fe7cc83cd079e369c5be8cc88097012c5ae817f0381170e1598da68b4f17142e185448013104c01840058012) (ReplayFast.packedGroup 6 0x1c541d9436b8c3e0b641c1905306d61ec23f3c07f024119163228b368faf1b3452547c58d9229aa322c0950c891eee3ec8d771ffa212c0b18dc88a6b0ea470040e181c2039c01341f98aee14d40fc47b992fe1c044d147b7870625aa33ec1ef13cd071e07781c68c9b125450c45cf81de0ac201ec11f024200f406444118d92275a1bbc571089619f42a1864d044210441bb44ed8d922a7219ec409073a07340e580cd02c6121c2e7833d09d91ed6235868b044219c23d8cb55015e318a3d3c2bd206d1e7e15e8d8c8f2b0e7c826478f8152029c4c547818e6e3e522ecc2210bb10cb61968b1e8efb02a4862477582c63fb210ac215023112362478495162501663ec8d770ae212347fe8b350a7a01623b7c8f916aa246a3b3ca0f0936281a2efc9c5093626e2281c3950bbd133636584cc879b0e641e6403980721dba167c2cf0202140a1a0c34117011d960d6902884670b0c11947558a162e6a221c59108850fde27083f68e571b343f947298aae01422dfc00f0afd00d659f803487db16fc1f6471f87262cc2384c62b0d7508e6344868f047117b61c2877287d32c1c24d8b1e85c337341f485ed05c11b9e1c8839313e119b600789148cb3152c1c287fc876715943ee87210f5a2cd47b88ffd167a15ec34b863102c603341d94507874210242b88d770fb207340e580cd02c637343d486311e0a141a326c1e50d6d185e5808607892a2bda2ecc6030ce50f8e2a48a8c87c30f8c1f085d88473088411c45e58e12002a145c28b0e99172615f891c8ae7092403c41d58d221ad20c1c3831745056e03a811e82970884737409b8ae6052c04d80b9016619240c181d4813715cc0a5815b0cb2060c324809a80f30e2c0d482e700f1056e0ad81c085b7257431b8922859f0b3c53e82db14390b3e16782c11491026e6bf8375013636ba281c2e316b20b5c513444b8ae2183c78642f784a20bda018c05308960df2007c5030062003c100c3c907960dd431582010505140e01886d1001d0d0e6a68d2d043634421a0c7d306860d0428145a98d9225a225fc63714010fa62048e9107d1113e2d3860687d310242b88dcd0b9e1ea425f400f8dde00c42d48f03001d018e7cc855d00c50a961098f330bd619b2100c62b16e21c7c140400fa0ba16a401883c90ae20e9c00783e8831f1b2450c406582e2113a031c02103a5003e03285a900622d1c007818f00c637e470c8617054a21e4100418f806201945a3800f08fe172428e818f08ae399c745860507fa3f1c0bd880e8b9300c42d4864d0bca3a2c30585c905020dd41e4464d8b521ac431586748c2f377470c827e831f14742cd40658b5200c408783cb031e066c7f6806485ef083417b805506fd08b64ac820d045917ce10785f2889718745a242f785ee083c225460f8ab238522cdc45708a2171c6f940898b36183a032cb97007a022400b806500d2364c5e188a11ead17ce350834a8b9f10246c945a980621b440a644ff9b663df479982111f06378a25fc6170c990a9614185cf04fd00c62bb8031054a2cba227c51d16ed0a960188231892e036a0fcc6c9160100c6018894d00621a920fbc559106501ae227804108ad00c6018872900d61d5412886470e561024243830f043e32fc0fb8a99193608c45ff41c78c8e3dda018c0310b5207e2018c06b0062056474087290eca12ac3aa8b930b5215c427f81c71d2e32ac1d782a508120fa432187c517922e2c26c8ddd1b250a9649582070be5071e7d984be80631d9434b875519d200c42d4806b2102102437381c706a205dc7d582a503411d963b28755019601aa3b2c75519d216a484084090a0605dc0e347558e521cac035830f006215c40128409010a0dec040862b101211945e284848e5716a486147298b521bba373c8fb17121fa22f9c937091e24e22d5c5f30bce115a25fc4ab02b20c3c0bb8fa91c5a099425f837303ee17cc3b245a98dce01ac39485a90b56152c08987110c5602745a282ad072a41c418a45a98e5216ac08983950e5616a450c472b8942283a394c14d1c921b9e2d583850dce0e541dd82cb0e17125c54646e78b561d6c3ae87610fb21c543ac8de1072a16ac2a5849d0ac61ddc583850909dd178627785408ba7128424b89c48b5700c42c7c497138d15064de8511139d145e16585e08853152c2a389ae883f050450f43f39f623b2a035c5b708520fcc28b84ab16ee00c420f862b0ab21aec347868900d510a6214905d129910a6018905d0852107c1f985b70c56156435d868f0d1209542a0893f0d4238d22a0d06d0b5510a620f83f30b6e15c401885090c56156435d868f0d120954208806b1e4502662a58549138d01ae12a8411044215c411c872900d6026220fc3f30b6e18ac2ac86bb0d1e1a2412a82210822121c0d7817710510fce2db80310ff60fcc2a0841f08121ca42b181c70af61eb438a89610b1e10a20e3c5710a12242c0e38ba50e15107e2a0841e8b1f257c47d893302822fba2a0c03107e61fec2db905d08121ca42e985410ac615ec3d587ad1aee1c542c7454188121fec2b88395026218c47e280990b12121c29e854100d61d522e9c0310b6e4174204872907e6174c37347298c56191c3208d9b090e011470746e7940a14242b883e9174a1caa2e9c5090812158c1ca84ef0fc61c9c37a8ba7019a2cf22c7c58f0ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x204c6848e7d0d7a342a03cc2f502923caa005c3d30016039436886db1e0618541c68ac113aa2a6c1248ae7164601e458e42b78d0a157a072caff01ca2c72073c85d2025002e1e9855d1f26369c09b809d00161b441e586b91e0618541a8861d15822a6c1c38ae705ce0adc3c08748801706d418580e7163a002c57f46f19f622d221e9c3d316551b160438523034d18a650b8ae703563dc41d08f608bfb1e543ee453b87163dea1e9c3d30b22028a1e9ca6907a614ec7b480a28a770f4c233853a8b5b1a9c7f8800087a7285c2fe80a3074a3c0c3638b1d05aa0f4c2d689d48bfb18a42fe425b84b609ec1df46298c2a028a2fecac115ce1cec54d453b8a7627522d6c38b0c3e2d543d88713048e2f7a2a8c09d023d0f4e16a83d303de2b0229dc86d1639116622c803a86070c0c3e8452d824a04fc001447b827618a21ffcf9103750e5e1d882f28607081412242f3a0822b0215bc1ef060509b612489830f3609b20f2c0a301ca002c43d81e5153606a408088d900090476074811c8547147422841e58c561b1c5b886710c8618fc0f28ac0823315440418118853b0d7429641e38f6a2dc207bc08701ed002e07280a30016078c43d8b710d063c5c2ac8ae717aa2c8a0f1c2fb00162a8c5ca838101ca02f4051862b0d8e078c4ea81a9054615645738a1705ce0a743ee8b2d0de10a763a2829d0dc10a8e17d8aa315362b9c4328363058a081c63c8d1720aa084214ec2470545078e3638b95070218ac0e489d50522219c04e875b0506091c1988ae68017028c072887b03c63c5c2978d87142e3c5c2ac83931536002c59141e38146039443d85fd0d8e06a41c0862b020207241c990410522219c04e875b0506091c3a681e3000a2a6a08ac37905e62212072ca6901ca045414e903306160e4c5e38ce4853b29a417d8aa306c62d9412ccea51dd207f4115411581ca045414e8a6910860e541d48ce506a22b0450b82ef0ad62d543898d770fb23ff459e8163019a14ec7e88e1b0d2e083c3628631056e3ee412c887703ca2ee214eca69022a09c61ca8188822b2754073c55d077a369c202807d01ce0482072ca9b14d20454072830b178e0afc1cb40e594d20bec08a8391057e0a74072426b82ae067a072c27101ca1b1c1c082fb13aa2a8c573855d077a2d2481c81370d0609ac2d640e5857e0e0417d89d515462b9c50b858b01ca2c9a138c249057e0e041c881ab04e21b1c4ea8ae71b4e3e64173809d0c3a3b72138c1ab05f62a8c57381830f2a1d72135c249057e1d243a287370eba09c41ff8182822b09ac53485fd04920afc1c88bb316aa11ec08a86c70e260d4430e8d770e722cf431880cd1cde1ae2005c2c5001509ae135830b93aa119c560426b94d227542ae83bd1b4e027409b838104d63e645a4861d0d0614ac39a8747208207bc185426b84920afc1c086c72082060c3ae873303de09aa14ecaa308f50a5614a829c8147028c58e43b784a2203a1b7c0e9004d0cee2b5839f02d21a7481f833b0fc20dbc78840a395fe2cac05183b70ec6173c5e3476383b20a2405e810113aa02b450b459581de100a2a8c6230f9a0dd40b6817304ce01d479f43b7814602f41db835120822f1c4438a170a5a2b021dbc2df0d96028c05e83950b2a17f450b89d5070a0edc3ad87d90aa2162c378d057164d154653a8e9f0aa117f68288a168b2b02f4443458b872a1d8a051c0a3165514b61d58f0e814714b405189d486371ab418d40ad835602b22a8d05715bd14b60e1846708031b5c43941198f9a03b40b6817300ea0462176c55108010a661f084c883e30b4482940ad870a1b2c1ca855f0eba231444140a38d960dac534407b8a5a1eea005c38510a5001616283850ad60e541dd885d0eb61d743af884b17de35dc3ec872d014602b47fe81cd1ee22cd40928057000a18ec31c82970532162c00586f10dc20cc433c859505da07c41ac8245048617f403d48878ad627541c284cd1535220e2b583850aa20e542af83150e3e287c3ad80ad024a35dc00181cc910318dc1668d54802b00540d2480f90860eb4407487f80fa009a43ec0e92059166e043851d081239542cd487b817a275243bc14702aa009a43ac55d1b1e070c439cf991dbe2d22438c2531e7d21be28e8fec90db205454d48679f960ee41c889ee90cb2b040a08b2290c307840f1874c90bf0bb400546a98f9a03b45e68e6f0bde364a2f3c5e70d52182a42ec3950e261c542228c5490af2d54389839507b22ce20f4c6b70d721a4434581e903ce19cc2f582b490a7404c1ac8e6890a302bc7ef8b54909f03345d4448b857e0d4c173848a909715447e0459b8b363f12423c0ed023d20fe71d81ba907b1aec7fd900c86230c44806483784a20ea480b445988b217a4228483592be2c6452d8963138d20ce25089069063095c013482f96aa29aa415cdf7215520a60f78c248bb3156435c86b70c4e188434485d900750b3e1678928904f27c416c89d8904b260c4c548239766279a151c28105461aea410c57b0f5635dc5b48acc8a6b095c29a481f965a24fa40ec69d03fd206e4a38acc9027190c339480f81d631a45d7407f81d201fc08e47e781d21f9a406cb2d13fd201e2c88afc900b16444db47f3872a2e0a3f8c383070a261a01ac0ef0c8e121c726803505691fbe4ae8f9d14b11fb616a90368fd7) (q (ReplayFast.packedGroup 6 0x16ae24a8b1a8ae335dc0e68d69019a058c43745518f5a1c542a88fc0881312ac2b88409010e11441f8806508ca038c242459b8e8a14b42db84670c2e1d942f6850903ee2c942888b130812021c22b84510b8e166c2d586088bdb0e740fb87fb0bda275a3b2c52d073a15941668735070a0eec24a875b1aee07346b480cd02c621bc1f44745813614b42338703143225ec1c287448e83279c4bd8bb314211c0e04d8a048dd71bac16682bf13c91bae50182c313b918a63be8a10818b011c06280950ec914b602c8a6e8207152c1c985650f561eb46bb87151ad207346b5852d1f8100560aa80e30029023628e8a2080b3026c04689f300b205d40818a970616142c2de8a92820713b454e86290a120d8418781f7152614445418a2102aa102437580e3174d01660ba84ed00b2119c54b899515ca152c1d081ff14ee040c13a443f9cba3f2435d405989da119c0fb87970aca0d842bd87ab1aee0e840ff8ffd0d2e058c02c835b1b6629dc7fc8f18811b026c04689f30e061d0436380cb087e2a5a3a0ca970a162a4c2de8ae514ed1c0e53f86cd03ee15942848a930a222a0c3818467010e26543a08a7706ba05f40d181371ad61d8e28387128e83119c4ca81011526151c431839502ca1d6c1ab84ac82cb15946bb8ff91ad2073418a8a1f02ca1d8a381c5650f620f8e283875a811b1e0404d87b513e602343668a7e811b29fc54b83e3072615940d5864f20be09d402b816914ee16f454981ff0262129c34d8e59011a184431e87bd0f861d04381849701b11ed604d89f30aca13840fb886314fe2a4c1c985470d9a07fc2bd905f04ea1eb402b871508ce265432c8d6b1f82049442a813f011614e23d8c00f1256202c51447978a96151c4c84781953a125454647638066000a39fc395077518a6250892a82b73f84185409b81361644314409b82b6026c2df800f1fc2075e3538001014f1a74552409b8136056c499409b82b6029c3a4809b02b60aa455640a782b61cfc314815b03ae1b4406380a71349075e31483a71f261b445ba8da70d7e005c0c581d68e7f125c39f40a7986a029c0528a2c8e931b24561462982b6026c556418180da060214ec7ad0ea908a675a822882b7026c3148591053a415c0ad4629813618a4330472b87ee24fa330c6a5129918a61d38da283a3142c4e7415b8d4e206c00040df8d3a24fa04dc09b14de1b3404d81d101be03b482b90510f9a05b40b985c302b6267c4cb897f0706198206fc1d10a960e141c88847013a3f0438a875d058a0eea04dc0df03a2026c14e830b952e0fdc53b409b81360c2c0bb8629010605542848995033a0d4439547458ac6133206fc1d10232037a39cc9d70e6b12544e346bd87060afc7f740df8d9a037c23386bd11fe26b482b866113a51af606f86bd147e0fdc82b8a648d7b2ecc56a83f720ae2c6a314c30b02aa0c2c0bb8083033d07460e8892b03a21c2a21fc50b152507460e8893305db125c55d41d1876215dc21f8b2f087e0bb40e885b68b930b342dc41d1801e359c23381d10afe41b41c885c9070a0b1431445c988ce23ea176c3910b92119c1764685a0da16e46eb838311d10bb647d876905da257a21fc6cd087e16dc23385bf1ace0b2c1c884970ac2271c3428b18887f10fc1d88230887f15d423388ff0a2e1d7438a843f092e20d221fc09911fe0b2c1c881f70d26032c0ac8ffb0afe128435e80250cca15846eb85090a1e125c3fc84db160e10fc24146f394c2144452946bd93ae35bc53546858a1616e2278c69d165a1e5c2784661858a0d5c2c546438a961b343f9463f8eb21d52314c5610776375c3ad850b0fb217ee596893a8b73152c424433585ce081c5b48169066903e62af80f8801b004400681868abf10ac21a8437182d0fae05d8b78852313fc64e41e5872a0a42033c56b0a0d00d6077823f0569002e00580670402002c033862b006a07921e9c07d0677147437941e583ca2bfa08ec11d10110cde0d0819d010e149a0f1c62b03c50aae315830f00ea03a42098f9b1b2618fc32182aa83cb002c0f28119142d00d63208711008a00d2164c2e71595028e2ac86890e11019e051806707960d8419b40678146019c1b0800b1b460dcc1d38f690c2a09cc7558819063e2b9c5958a9b142e2c9c31b82c9040e0cea18fc30f063e01f403a431f816a0c3c0b884ff10fa01d2139c6ad17a20c7c190827d028e21c4013811d80fa0472033c00b014618541398251074a03bc4ac8c4d00ce0482139c0a307a6027436383eb1656028c2c8800b0c2a09cc5608a9b142e0e2431b8f730c521f74123871508f63604591447b8ab220f21f5c5910d8e002c30a8b2b04fa18745738ac11536285c173863705920d543918661164e17ec1f584ff010e2e621e9cb2b11762c742488b1084031b44100430b9f560c3c32441e583ca2c72139c87b001507a61c5824913061d6c19880e58a9e0e2c3ad875d1aee1c5459e8ffd1f8206e402b80ab014211ea005c00b07a603940bac6d110f1037e1778fad02ea16e41ae80df10ee0522082ce6f020905267fa819c820b03bc0f4403b8c8e0412005ca691582002c2ac81c307a60e1c07282a90da21b6c78186b90c2a25e47ac838d0c3a275401d82e715362c7412480af03de09ca01dc6d10ab21ae431086b700761a243138a7503de0af468685d90442) (ReplayFast.packedGroup 6 0x152c2b282d90d1a1ba43ad875d027e04ec6bb87151ad20734049816300060334453886f11a10c8e1c5854b0aca15ec71287ad05b21c54178cb55163d08d67b48616830b158c1ca860882b315942bd87ad0f5606ac13a8e37118a1d3402b885e81ff142437d402f805e05ec07f81591ff61a4c7718325097a0c8c0cd837305e2136c7618041043d03fe017857701fe119c0c29081046a3a720c2c0ff005e05ec0ec828920da242c2b2857b0f5a1c544b088fb1006247449f827301260e6409d813f03090c3e7fe8003167903fe2338f6901fd0b860e889d283ef3ebc38984a11aee2ca45b48ae8822b0b8453240ff81fe04541bd830f005e0f340fb9072879b00bc07f811506f60c3c08981f70a810dee833857f0226074208ac1d9022a05567b48a0481ff119c7b480ff0aca00bc0bd837b1f4e1fec4d689b707320d5c0aa437b81fe0d964c58113149503fe017817b03b23da407f907106ca066c659436581fe32b20bdc2ef06ba05ea170c50b14c108d618781f785c20dea0c2c275000638da0bdc2291fe904564bd80718c86279a017c07106c205ec4a6811500e20d841ae802f03ee05ec0c28acd073241cc28484670aca031c27c9090830b01c41b0817b129a01c41b0802f03ee119c0bd8429022a0d742b28935073238dc066818482f704542b2802f08ce01c41ae8351072605ec2848235123a0e0c1dc871f0eba058c38a819f026e35ac47d4235822a044c233858e82f70e4c2b2865902f623a4168868482f715941c981f70ff6055632c857b0ffa1ecc1c186ed0dee260208ac02f03ee119c038836106a207642f68432805f01c41ae836106a207642bf8467005e14240aa817b02b23fec3498559033e136c26c8b4f0b9a12bc191818706e6376c08a417b8a16074483383cd15b905564bd854b086500be23383610afe15841ae835102aa00bc0bd8935073205a4240827482f715841c98659135a15840b488ff0e3d00be349815909720d8417d80ff197632cc6378bf1032600bc63e812502861b943e4858c82ab158411a8155085220820aac561072605ec0aa83650cb21d8431f89aa846b03fc2f6857b0f661bb41b28234886725ec4858a050f4a279a11ac9dd181e240a0bdc3930ac22da40b48d7704ea1c7c3ad85470706229448b415585ba0b44487414782d21c7a038c1d9046a06940d3814702aa08a4038817b0866390c2cb85eb175638a2170c0c709b9090626f8e430bd6115a115d0610a162b9456e422985de3004170887680e3061c1158071045108d62bb82351ed21b5c5ff8cc7047632fa11ac50903b2382429a8467046a058c01280cb198e1fec83883a104e908d60ce8155004a2ffc6638241046a33bc75a8c9a8d63202c47d45358aee0bbc60085bd05c221dc0ce8f3d1d32272c0be868b169e149c1d480551fee2252170c1b30a6908ae714822b00e2061c72180111d7905ce5d7817302da210c07583ad01060b821f6c50f0a162c3201cc12507da1db401c466d8a3a02140d1461b8a8e1d542538e6a8ba715fc2bb906703a2142c1ca854b1d3a2e0c530443b887632ca240c54b136d10ee65190bb20ca086c7728c92886708a411543eba01e1eb21b4c4251ac10c7e2198cca85c320c462642738716152c0dc42638aba14142a241518bea397208ec4bf143103c60788175023903c608e80150c2a1a9c00085ab01e105261c5854b0aca06ac31b87a307aa36f43ee82e502c61c5430d8148802b04740ba8014811b031c24b88fb123a02bc5aa8c450e261c547fc8369127d005608e808d0a5a054408e801506c2098c00786151b460f2c1b9837504e60fac18f828284c707dc233839d06c2098c24a89d7105e15942a487130e2a35dc3d681cb0af6058c2478509034a021c1618b0a84c7152424b84950fd61dba0a8c0150136193200ac11d002a02363638878802b04740ba811d0a5a098c58f81f706c205443fd84bf06c214243cb808d010e005417042db964a0b0e2888b1282a30c3c0a88f6b016602e4159817100fa0672131c7650a5a119c13181f70ff5098e00785650876257416d866d09020924161850904c61dac358443b8aca10ec25087210ba61c543f7477d873a15940e68e370e4e152c2a387e31ee627323b2c09b14210f96041887e867b0f940d242ab89fa242a08ec11d0afe14b404d82ab067a285436681ab0202119c4e988d10009166e16285b8867b047457e42ab963604763b286cd05561d94296859b0efa119c187833d023a16fa19ec1f70a92125c3d887b70a120cf42a08bb30de50cf61ce856506791ede2a482c511fe38923dac48f13091ec60fb8565088a420448e83e3130511161ce85650af61a1422287aa8efb0aac3b2852d0b36119c3be479796321444583477d861e07dc3be811d03ee1fec1ce81ab0fe2271c1d988c5163207a452d4781873a1dca19ec087004a0cf439387e309dd1df62b2800f0fe22ec447989570cda1fd40f447658556166c3b284670efa1b1c0f1477d81b6159485587130a0e1c0a3b2c1f70556166c2338d05061e2bdc24b894d07661c5408e90aa8e8b00941eb4703891e2bba155c7030d9a026c296859b0e06119c3a2830f0e82047631582ab07d604741414745801e1d02304cdd70b721eda2f6c54b0a8e25d22eac4951065166e0fc859a8b8f15944a585d51369166e2cd8b290b36))) (q (q (ReplayFast.packedGroup 6 0x1f6427788f083db151c2b0850b034f0e041d88dd70ffa25f41a988ec81db41440f681d901da164482b81a68557158c7d4838d06e605dc7d5854b143e196409b85091efe0aac0cf41a78352026c0d38ad714ba2a3c2458af8834f06a40d3822b147629cc5d98ad084572cb46b8861883db076404d80ed20a226ac0f69057139107b659687e50dda186411540ed8a8e076404d80ed20260e2438a875d03da026c1ca835907710aae041864881db16440ec905720a203b44e9423586a626b20d3c1d920a229e456381a71e8508ae2c889ae84330afc0fbc3530b1507b62c8802f03da07dc0ec862320ae41441c68af3148a29ec2b98ac883ef026c1898aa883db06a42b0850b094e05640a090510f9a058c2788ac5146e071e77e87130e2e1d4c3c682b881db056407686230f9a0e340b181c70e62211c04e84f1130226344d381ef0d79071e3ec8793063a21143188e8e836b3f8449d85fd0bf5069e5218795158d05d634e89ac82b3076404d4151935a04760b484f0811b0d141ad8151175900be04681c3011a047417d802f013601643a08a11140a125459d8a18823b0bec0178059073a023407886931ff616f430e811d038605640ba8983057e09b43ad81ed1aee3a1c5b48351135a2ce456a41758b7a2b344158b6882b30bec01780f1011a16f45728a3e823b02341b08b3306e60f0a046c2fb005e026c08e808d08ce25ea08ec4670ff60bec01780f109c2023423382e1023a01642b0857b0f661bb40ac8983136d05660468467131505264c1879b0d790476017808d08ce05d43fd82fb01e201641ce811d09c20b843be80cd04ea058c1ad834509a23f8a08ec4e105c21fec13a81691359023617d802f01e2138404d808d20c21bfc3d986ed00b208d44c18a0505f600bc07884e101360234830854b00b205d408e408d85f600bc02c80f109c2069c0ac850b011a419c5d98b18811b0bec01780f102b2142c046835d034e01640ba8149164905660468327034e0e2c17d802f00b209241ce854b01e238dc37f827501aa1eb40b38715012602ac0ff869902b1023617d802f01e2138404d822b034e0bec0178059073a02342a580f109c215dc37f82750f5a1ecc0b181690e2a1bb45aa8beb130604dc5628361066d069e17d802f00b20e74078856109c204540d381750b36292a0d3c2fb005e03c42708115034e01641ce854b04ea058c71b80cd0ac206d452585c914d506d61ae82ef1dce0d6c1a284d10bea1f4c18d843e834f0bec01780f100b20e742a5827502d228fa01fc03f16dd023617d802f01e21584270809b011a41840d389e6811b152c0da82fb005e03c42708059011a07dc2e984451299023617d802f00b203c42a5808d06460d7417782c0811b06d417d802f01e2138404d808d20c21bfc3d68715218e3ebc4f3408d8a9606d417d802f01e215842708059073a071c04681f720b21bfc13a87b302d21bb44c1893483ef152c0da837b0055023617d802f00b203c40fb809b0da2086417d8361005e01641ce854b036a03c4270809b0456023413a8169127108662a584e1045600aa0fbc2fb005e026c15582fb005e03c42b084e100b20e7419281f7059e0d1c10c90590b710d1e2a581b520ce171c0158815128507de19282fb005e01640fb835d05de03c4160c3a3071613842bb83651d3a0b041a343658dfe299c3d5432585f600bc02c854b01e20c8e2708115005624720fbc1b505f600bc078856109c2026c02c81f720c21bfc3d68715046a3e9c863423585f600bc04d89e683ef152c270839d038e08d40fb893e846b152c270857702d209d40fb8e9c838f0e742708115005609d40b4890e834f3e9c48540559f223f02017c0550b7a00bc0e380550aee3da47ed41038a1e26f2072c1a7033a14245f9405588ce076407289e701ca040c4c581150de63da402a8365149628fc48e8393070a021c1ab87fe845329ac0aac49514b5040e072898b0aca152c2bd815501ca0a240898a61109a040a0aac0e51ed2292a072c0e5046a07640728155045214240ec815520c20e545088b550ac61c4c3ec848f09de2822114c1d9064501561ae822917721a2c17789cb1d3230041d4817d0be6015444a43238f3a1eb4161c71516aa284211ac1d912f5068e5aa817b8e2a1eb43ce413f941e0b640c2413b94320dac50840e58276039409f82e10a8205ec4d682ef06ba08a40be823482f70c9c0e3858f11f504fe07289cf01ca04fc1c983830aca151c48987fd0f560d443b883051359039607282c307260e2c0bd8add05de0d741d48a670eb6068a0bdc39905850396161839307160a2419285090a1614441cc817b11a203940d1c2d1077505ee191835d02fa08a40bd81a286471594567832315a90e661c5828903c21d6c1ab8fca864b044c1c9838b0a9615940d5857b0f5a231408143238ec62d52161cf69058641cc8338f690aca1d8c85542c38a963da42b290ac83c3152c089839302ca078419840d98226152c1c9856505b21a34374875b0eba35dc38a8d69039a024c02b8125015602840a180d90dfa1c1211ac66d1fb904ee09d8738827f3da44db413b846a04ec59281130726152c2b2828905b21a341b586e90eb61d746bb87151ad207340498125015622bc001413b846a0e4c2b282890646142c288813b05862ca458f8b550ae21c4a09dc1130726) (ReplayFast.packedGroup 6 0x28454981e11632215c56e41bb9ad207340f486c0814307841c2854b072615940d58983057e21743ad86e9037635dc3ec8861027a04e40508d69039a1b0427480d70a7239820f0c1ab091607820f4c4e9049907861c2861903c21d6a0dcc35916c905ae1c2854b072615940d585b90cb215ec3d587ad0e2a06e40dd82ff04c21d320b2c39302820b4437440078236152c1c98101005e001c43585af1566212c5d987130a5a059442b8a9e800f00bc0b585110a16001c5d9886903d1001e2a5864f0a5a001c5aa80af10ae1c541e883b31541001e1c2854b02022abc00380870e260ffa003c3851aee0784003416b8726159416885b88237262c08d89ce828f0d4c0a3411b82360e0c3fd83930aca06ac1278983057e09243ad8e251aee1f642858d69039a015c24586c30d8205ac3a6863b04bd052615f814908e209b2127c11b049e35dc155424f8236093c155c75b0039093e6b485650726073408d83830c9e04041278755049b1f6402b81ab0d861b042ee824d0e9a05ac198825f85d61f3a126c24b049a254a127c7b30dda0072003c3930aca35a400381cc82d706ac198874d05d205aa0c2c17b01e61fec127818504be0aac52c8a5f20261c4c38a8d770f5a35a43aa848f02c6298c7f68a5085570aac24a8a5485570e4c0a082df0dd1097e079817b0ff6093c12f8b250ff6093c0c283930aca404c0a087130e2a1ba46bb87ad057e35a42bd875502c614441558a8110de2a52155c393049e1fec0c281410dd20afc80987150eba18642b287ad0e2635dc6b481010af614443aa81cd000e0ecc42b8ae084bf06141c283930e020dac16c875d0dd21c5424d814103762c0c04e84c2830b00bc0c28a2d092a28ca0c2c565005e06142bd8ac30e020dac24d875b15662abc6bb850b1ad21dd455a424f849e261c24a8988849f1fec0fa81f113ae1c0424a875b0632177c6bb89e91fd907d601789a3092a266a003c05709461e0c37e870d000d06161c9802f0f661bb46d582d105be28ca0bdc08f027605dc0bd81f5011e06144f08271141506160fa808f13ce404c38a875d0a22260c4f9864720c23734504417b8bda06140bd824e827705dc047813b13cd082e375882681e7023c01785090ff603cc1058a050aca15ec3d6871504ae290c12ed0131455095e5aa827315e20504553420b936e03ce079820a82b320944ca40f382b20e4c3fd85650a120e043fe8e250af61eb438a8759035603cc80981b903760bfc530826106e103ce0ac87fb0a1203ca105c509011e06143fd8509011e05dc105824f8ac6282c2bd87b30e3a2d544f0420b8a1205ee0bd901283ef260c4f6836b13e107d6047802f13f503ce1c98565070215ec3fe87ab0f660d4c3768773135a03cc4ca4177811e25ea0acc509011e06142b281590a9605da0acc3930aca00bc4ce897f0a8e244c1c187710ee61ff40ac87aa830b00bc2f689db05a206120f8c3930aca0e040d0c3590ff905de2a8857a82b314b41a88305132d03ce1c083d91f95013e1f884db1dee013a075cdc30ed1023e0758159011e2d1c2bf408f811e0564075857f0a3212ac0bb8009005e3eac07981571f660d8c0d041b589561464231860e82b305640e1808e82b305640da84971fc20fdc51c415983e205647d784970e261f645968fe115a907c62c780eb11f507b67f08ace836b03ac48e415982b203ac47d81b5035203ac59687dd0f2a076449541b59fc224fa0b9c50f12a9046e01789a481d703ac08d9051036a05cc56641b58b222b120b9c49505522ba208dc0eb072a046c0b981f120a228fa0b9d05115a9046e04781c320a226b2075c08f20ae070c08d8173100e415c0178abf01d629920b9c02f02e6267c4e081b5092a26c415489d0836b06d44c941738c5e274a08dc11b07362cb43ee81730352076404d82e707121b842c88a7f0492292a0b9c11b011e070c402411b8d3a2cb43ef874b03b2026c2ce820a81d7152c0d4839b06a60aac24583151672027454380eb02e6046a0dfc68d16aa2ae20dac9d30352122c53241a7870207da076c3ad035e3e4c2ae825d028a2cdc12b837f0cfe10c417c408f811e03b43558fab1b4e157459b80951f2605147de81af005e15dc2ba844304ca141413181bf08022d2433280dc81db1b64047c08f034e03b45a381d901360e240f68563036a290c53c8faf1f4e0e7c389849d0a121f642778aec836b158c2a583950c86288c28b82cb0eb6375c3ec849d0a1213bc52740ed834e023c07681b503ea3f8412783f71475093e7d787130fb22cb456e41b583b2026c0d381a9011e03b44928965036a245a0f6c08f01da25820d3c9cf011f03b40d3808f0ac6056480987130e2a1f643d68755122614240ec81f5168e07b4277839f14fd07b65a39072811f069c0d4854701da0e140ec809b2026050438987170e2a1f643a3875d0f5a18643aa857f02ee158c1ca8a1f0fd21ddc374831d06a21a5c2ee85090caa38b425287530c2207b41d5834905ca1d34047828d0c7a1ef43df824f0ef6097c34f8677061107b61c2893f0c86145c50d41a79fc2069c0f68b47136d07b62a380ed0ac60b842bd87ab0fb215fc59689ac834f15d46c3856303b2026c1ca8381076203b415c897d07761d6c3ec81ed0afe151c0d385090bc10ae61ca81ed0afe151c47685630c32069c3ad85090a22)) (q (ReplayFast.packedGroup 6 0x702045c0d701fe005c387808b0f2e15944af83e31015035e0018f931b4e101403e8145038604ac7de80ff002e0e0c1e9879701ae1c3c3c08a8c81af038409040ab812a112a03cc17f00f1022e1c182d11c4902162858b1880f30e3c34040178706023c0178563002e040416b857f0dea0e4c4058bb1092e1d6c3af8d770fb21cb46b481cd16d2058c0668f710fd218c434b8abb151a2b5408580850fa1005e2b1802f011615fc00b807912be15242bd811b055624ca045c0030386000c04783830156022c2ad80030ac604ac7c98da7080a01f406b8509084e03666d38f93080a01f4228806f0805022e387808f000602ac2b18f931f7a369c0a2840500fa0e0c06b850b0a1e022c5498b0d01c2100a06bc3930aee417c13a87fd019a058c1a884030a4e0692055c56307061be4830857b0f661bb47c98da71306101450a83f716c2140c4ff89f30d2e0d44825408b87260e0c4c1808b0ee502861c981ab0eaa129c28587ab0ea61dcc82f813116c209d422e845f00ae17744a9408b82361d6a042c20503de0d64121407987061eac3d986ed13061f647e58351103e0c144954071872a1ff2003c0eb1869000e03c8003019a01c40038b3d0e421c5457b8b55149501e6003818480e326dc003c003019a001c03880790aca0e4c08981cd0e421c5423e800700f2044c038891c80f3023c038807913be125c47e4079811e001c038854b005e021438a875d00f102167ce90c680f30074480849713ed01c600383850352000c06680710aca0e4c0e687211aee1c9c38a875b0fc635ac25683bb01de01e404282ff14523dc414686e0810b0b1429640798e2a2d544c18a8c80e303cc0478007000603bc04582c30eb900ce0b78078800f000c066800702ee15941c981cd1aee1d6c358898a800f000c0bb8565019a0e4c0e68d770eb603bc0ac4003800e000c0198911092e2902019c007000600cc063802f129a02946108757092e2f8c553808503f620a2001c08f0066000c08980708007001c48e8007015600cc01780a105a2000a050c54b125e2d542b287130e2a35dc3ec87ad076635a43f4857b09d22592001c3930aca0e142a581a91c4a1ba41dd80a1000502ae0478007121500ce2c7803280ab125c4b94033800e23ea00bc08f1215001e003802f0ac6005c0c289b715ee292c1d0854b03560e2c5aa87130e2a35dc3ec88610f5a0ecc59e8ffd166a3dc42bd8a7f01ae03542ee82970c720a4c274874d10a22aa4174813a800f005c019800701b2021c08180ab0a9204941c2812710ba0152093c16b1451049629184090ac60e540178995131615240d58383057e09244c18e250eb605246bb87d903ba35a40e6805701aa1fa47b8874d0bba13a431c81270cf207cc4cf40ab8206105c1ca864f097204043f889c70a962a343c08a5b0a960afc4c186e90eb61d742518d770e2a1e146b48fc10e0e049405580a10285040e047874113e5036600b8007027e057c08180d9176606ac080848f1082001206cca290a922d5438987151aee1f643d683b31ad21e7406c8a9682d714b41c28565072a193c0808b5502d61c4c6bb87d90375040e2a4899503120e043da82bf130638943ad8103091e14241e789ba831300bc247899882bf00bc3f889c70a962a343c08abb0142296a09fc017011e04fc0af8823091e27aa0afc48f12e104fe047813e82770bac0f940178066100c01d8647007a121c00b84650bee057a06cc4e90fd100ce0198b010066181a049c5650a9615ec25f87ab1aee3ff43d687150a960e2c1398093015604946bb81ab074221841874033831229ac0038033027603640c489d7005e14240d18a8b16aa1c4c6bb87d9079e35a43f484e91529068e5d980a1157106260aa813b0e6a152c1b587010eba126c38a8fc1013a130c58340d9827603640d18a6b005e2b0c1c98189163d05ee1c2817a8347275c06cc13b000e1cd425c80d902a905ee38f84e9056d03661c2854b05120e4c2b281ab0202036416c87010dd2000e3ad875d027a04e46bb87151ad207347e088c5000504fe3a089ec81ff023c50840f3811e279a019c00701fe03cc019813f0a9615244e2413f8aca05ec2bd87ad0e2a0bc45354033813200ca079c08f041605dc07989e50dce414c50740f3811e03cc24a89de81e7023c0bb81f706d603ca07fc007005e03fc09f854b0a9227144cd898705b21c043ad875f0bbe35dc3ec872d0a4635a42048163138205a44d4835903de3dc43f486310ca61a5c181413f81fe0e4c2b2857b0f5a1ecc38a86ed027e05ec2568359005e06fc519417b83e207d209fc0ff006715942bd87b30dda1eb438a839304ea417c25c868d006503fe047813f02ee03fc4f281a3141d04fe2a5854912e503fe04789e702ee023c1b5813e81e71d843ac86ff141a1d9c28c8408806707c4019408b930627ca019c057005e1ee441d8d6b1f8200cc092814301161792003c02f01e6001c0c2817b01fe26bc5218af104ae1c4c6bb87d9091e2bb42608ffd166a13a457c40ff82f6001c0c2850b01fe2bf20bdc007030a1594214802f0af61eb438a817b135e095c521417b800e00bc0c28565085215ec3d6871502f506160478a0482f726dc12b825c823735dc3ec85c11ff9001e0bd81850236001c0b28a6103c3152c0a08359143d05960178a34800f046c003816502d6) (ReplayFast.packedGroup 6 0x2741418287048e36e437082ff02ca043457b41658ac602d41c482fb00062dcc0318631105a17e20afc48f14210566287807713f502d600180bd016904560ab83510d8902d64e390a5000604540438123017602d407f8065024e046420180cd0a9225ec4ca89d302b226dc30a8025135a073c4d24159a0be1f2c0e8803302e90096012887882ab148c1354151873e0a9a0a1c35d061904fe1c082c51e91049e128864701de3e5c1d48f76824b01b41b740658966019208ac739017a000a07fc8bb0fce01d207bc1710a0103ce16681a681e3142c30d40e58d96220205cc3790621023e1d89040811707e47f4401589c2005203dc1b1106d01de17d80f080b30bec02c406d816a21c2031c3850ffd00360d68062800f0edc04d4003800600bc00386d103b6185465f807715b2086c655400784520034001800700da16dc36885d8801b001c03685230006070c04780870806048c049835f001901b6036800300f6000c01781ef00ed01ee36881db197e0af429640778da240ea036c06d000e00bc2ac8f5900ee040c30681ef029232542ff87c10a12049c58f40778c1a070c4d281c303de275c4de82d50bfe341a036c00300da001c047802f0da215640ed83cb0d6e2d4c4fd8be513e501b603b806c809f07ec7138eed009d01de00381c3011e00bc03b81ef05aa25ec1378a1080ef12544fb406d811e2862003c00700da2474039c49714b501b6001806d000e023c3688ee700e614243798115018a0032039c06d000e000c01786d11ebe0f2c77381db145228fc1038ad91a3e0d0c680819b054101b60038a6b000e055200bc3890039001e00b8003011e00bc03686d1000e06b42ae8da71e062dd47cc8b491dce1aac7ff8211012a189c310807300ee31740698377061501de017904913f619f44f9808b13fd01ce4998da70da23e4c7738f990c3a027409b8f0312563e0449f4007800601b43688017018e001a036c14d002e25a400b849512bd00762a3814101fd005e001802f002e142403d861500e600740438403209201b4072401d802e0074039c00300e601ec30a80170a1200bc2858077010e100c05c8abf209201b40704077802e01cc001807b005e41240ed807681cb038455e401d805e2c3455e8509003a07bc21584370f8232443e38bec81c307bc5f68c8b044a3232049c087067a288203dc00300e6005c284808f005e076c36886151ebe003403b903d157901de2888076801b021c2018123012203240218047033e399c006407795061e9c5584073802e1424001802f00f6024c04381ad1f263ef46d3812b10ea051405982b300e60d7c0c583c105f20dfc12d80e1081a115403b85eb0c0101ce7c981451b4e0acc0958087034a01cc2284093802e056416d407b8126050c09f8125002e142400180f701ca0d7c0798b25010e0e1c24a807b150a1cec568407b8a9601ec389883e81e7056459240e581ee050c00b850901e6021c1d080e481e7000c0a180f7012604fc09280170a1200bc1d080e5010605440798159892a1e5a0a8c3a30a2604dc0b0827305ea299c38940e58a96159407281a5026e058c357827281ef024c4e740f395b607bc1aa8259191d024e00b8511028604fc0928387000605240a880f706a20d7c079809315d103ce24a80f281ef054c07b40f386a20d7c0794153a0261c4c6bb81631ff9054609280170a2205244eb87ed005e389c45d4149962612545834143811e284c0018177035204fc0928017011e144450c8a090292158c0a14149870e0d441af89ff0cfa0b220a1c3871c1203dc4f9817d07aa0b9c4ff413f802e04fc5928b21092a021209fc50b0b562ca209dc9770a1625d2092c02f02072b0c24a8aba8173021c28e84030246024405c8171033e10141e9840f07fa181422b406d80da090207fc56507d615ea00bc003011e00bc00b81db0da21b6c30a83cb1ebe0e341a8810301fe049407981270f4e2652092c13b142103fe55d89fb024e2692079c38715aa271c58c809385ce07bc56540178126005c062848d07d1024e07f810101e6049404989d6824b03fc079810101261cd2079c0ff020200bc07940ff811e193407f411d901a285200bc1250006023c08e81db0da21b6c30a83cb071a005c081cf93033233a200bc02f002e04ec0938102827725ec50989f30ae627fa00bc9fb024e005a08ec08f024a193424a8b2900062c9408e861515d1049e2b28549015e1e62092c08f0006284430a8b1b1632047456a40938aca1fec2bd87ad0e2a404c0498b248207273c0a889d281e72b0c04989a48117081c6804017933a267c08e89968007022c24b80170006253206bcafb07be2bba001c0031f26369c202808b002e123c3f38aee8117005c57b401d84063a94774855e802f005c52d801d002e125c48e401d800600741c98565002e070c7c98da7080a296c2a4808b0702035c06286f30341035e03e811520be0334090408b802e059200ec0f3002f040c045801701ae00bc092801d0eb615942838d0e824b125c499410381ae022c047907e81af000c0458017070600bc7c98fbd1b4e02cc202817101ae031408183930aca15241ac8fcb0ffa1d6c2848d77039a03343a84103891e2ac206bc003002e022c04780c5091e2822038c56300e103167c98da7080a01f40e1812b0675022e00b800301ae022c0a98b57018a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c58283c504420dd41528bc5012d00ee049802308ce018c02c804d0a5a0e7400a80770aca0084363806716aa1c4c6bb8b690396058c49f836100760bbc0464093812601341764093809a0084499408b828a06bc2ba82650d0e0a1403fc0950a0901ce2f5834a809b01cc026814c80e7013401085a8809b0084026823109ad01360ed804c80cf008448e4063804223ea02cc02112bd0136031823100c61c2c03186c700b22d8c27b8b710d0600842df8497138e013458c40598d8e016403180211f261aac1e58195021d016603186c705f63d7c02c8021018e019c0398b470d4e000403f817513a501fe24b8a5b014a20a2039c021018e18a433e8c2480cf163c5c387210e2a00842a580eb051d00fe2c7803f00e5018e010857700c62cbc01086c7168e1afc773896510b2037c0004063804215dc597802105f61b1c033896500c606b42ae8b491f32189c5ba80ab1b5d018e010906d00c6019403385bf0356016447d893f01d624741c4828f04923d8a033c0210d8e3b9c39540658042242a031c021125501663638ee6804b0e041ac82dd07690086363802100b2018c03280250e910196363802100b2018c1e580251e060804773806700ca14b451a879f1549019e0108abe80c73c0c03b4025804a016436383ca804b1b1c031802500b20d7c0338b471e060bec1e48375071a063c208807f09da081c04580931c2e14fc04180bb016222ec306409380fe0b9c1c4854b0aca06ac276827f013a0a3c3898d77039a13fc1458c9c81170bec3638f5f0f4e1f1203fc6c915d1019e01086de80c7018c02c82fb0d8e3b9c0ed820100ce01961a0821300ca1464378406780b21b1c17d82011ebe018c03f819b01c2019a03fc5790875019e28e8a5b091e294a032cb7b1efa0854108406380b2008417d86c71dce076c1008f5f06161e9c53240598d9a00842bb808b0d8e0164556807701de191c082405980422bf42bb808b0d8e01640318a0500ca156478b90ab0e2635dc59e8ffd019a058c28c84ab0ab221bc11c8ef30d6501960318a0500b226dc06d802115fa2bec0a990130e2635dc59e80cd091e21bc57740638042415c57e40598042036c57e80c50e05013e173824903de0d5439740218d921b1c0278ee700420fdc574404f804207e2026c50b04d100ee1ae82ef03aa1a4468d40218042076c01082010d8e008443c80210d8e3b9c01082a909c21b1c1e583511ebe1a9c1858001014e01343d3803b147d013633e8c8d057a279a01dc39d0669008636686c70076032c01087fb09c22bec83389b7094e01340f187d6809b1b1c0658afb01b60e2c24780af16aa2bbc38c80870e6e01345aa87170f1a1a0c3458691098e08841ee8ff703ce19c2026c6b70d6a14bc299861d1ea63e5402c403b8d9a15e401d804d0a46021c36385591e2e1f5c556804f17190136577848f01b500ee01084e10d8e419c57d84a7136e00ec3eb8b710d06132c556403b804226dc0d48afb094e138483380db085215845568141038d008601086c7004b02f443a40218d8e15740108daf077a0f2c20281951c0d008601d81c90d8e3e642ae8f171692172c01281ad09c215dc0e184671b4e3e4c82486951f6209ec202802100fa0ebc1b687e70a4e182c0d2833f07da301201dc6cd0db22812012c4e1004a1b1c01d80ef0c8e121c3398787088210f406c40258d8e3c0c0fc401d874235dc3ec804d039a3dc43c3884e800f0bfc0a84005800a165400280b50a96001c2b28065073a007401284031176033404e8e37039a142439080930e2a0d841478102804b007430b801d0aee1b5c01280b5070a007403280070aca040403184cd163d018e1c2854b0aca12545618077019602845924025803a15dc36b80b5070a01940038565099a000c05a8005010e001c032839d00c60d4c1c2801d00da152c574878110ba07842848fc1164a0274019855900fe009c35c86b707e2189422c401d800608040018005010e009400e8745155900760128003000a001c05a812707122bec00e901320ce019c3894025804a001404380ff00061d1455d40ff8006019400280b5000e021c08083850c9e15942a58745024e2af43c0885d01423f046b58abf08d212ec7dd83b280cb000c036800500ca29fc30a80ff02920c2a032c52d004b001405a8007010e0e4c1ac8062800f00140438003023227cc08a8615080627fc0668007004a0a7c50c4007800a000c036811501fe004403288bb013a04643f38615016a152c00389ff05ce0e2450a8087023a1f7438a8d81037a284c09b86c502aa0d4419c41158006046408a8159143212545084159800600140438744822b000c003811913e6000c08c8a050722158c0ac8003000a046403680b50a9603fc3f388bb002202740328315022a41820acc0b5000a021c2a5857b0f5a1c5471d828e8293004403241278c56156405187090d1e09541108c64800f001c4fd4005824e00140a44127800a123c1f440058006049c001820102b2057c05a81a90202282454188a715de0014583415f8232000a0acc003024e000c10080030232057c0b580b502ca05620b5c48f15ed0596296854b070a1e04247850f00ee2aea0acc52d073e158c05a8a0502b2166a0afc003023202d42a5815f074205943d683b317ce123c58d4165816a0e24001862b0a9606a438a828f0bae) (ReplayFast.packedGroup 6 0x342b7855700563e4c79385b1173e1942015c00d000e00ac3638584805700ac00680070bb6001c78a81c5059e00ba015c007001a07144a6401780063fc2003c01700062a6c00380179ea2005a003c017000e00340018a170aba0e042b48bb116de1b1c3908f991e2e1ccc30e8003163a13545344017800e005c4f9892b072a3e4c09b81c30056409454e402b8ace0e043638a9d00762a4c4318d7b0eb61d7425380d1019e35dc3ec811b0f16072c7a58f71151a059c34d86990c66153414c402380062a6a00bc007002e00ac0118a1909322842015c90b0047070c1c08569004600ac5a48f9905f63ec471080e512d100ae363802b12d100be0d3893e805715a45ad87e50dda04fa011c55d1f162ec2003c0070046369c7c986d109ee027409b8f991dce187401586d50006249c5128a7505a63d52015cf930da23b9c5a4812d035a369c7cc827b06fe0e3436a80031f2605143688ee709c2369c27b8fff030e3e6430e8137013a00ac48489e313fa0b1c7aa402b8da22d2434184f70aba2e7c17d8fbd03f63b9c0d5802b01a6000c2708ff10d4e313c62f816903de28f2015c003123224f41c3804e8047001c00b80218da6160a00bc00d002b000c794400f80062c8a006c00312cd001e0038f510009001e4a68b0109322bda002caff0007001c0ec8059001a000c00b80608007000c02c8015000a00bc0038f6915ca050c56683850226019a006c015000600bc002800f00b2001c7b4800d0042008c4b781431ace0e542f6802a80470054001805915ca00bc0038005001a00c415689ac80430054002800d004201544734021801a005402c8ae5002e26a424a8ae8802f000c00a802f0286001a001c021002e000c17640179266000e010801700b2005400180070046156403185b680470abc24b8084802f00540028017002a016401186ff0f561f64596804d127d008e00a8003001e1a9c02c800d02ea000200bc007002e008c4088007002a000c2a580590dfe1eb438a828f013a1c443d5857700661b5c00a8003000e09441d485590d6e1ae434481d3041e0aec5de84fc8067005400180070a96016437f87ad0e2a0a3c04e87110f5609441d485590aee1b5c35b86b90d12074c10782bb177a242a011c023002a000c00b8559001a001c250806313ad008e00688fa802f00343fd8015002e0e041ac8070802f016400b800d004600ca00bc0171022001a00bc00d0046001c5de803e801b005c00680150006001c01b86f480c30fdc4ff400d802e003402c801515ca0132006c0150006001c0308059002a2b94035800d000d01ae2508ae880c306b407a864704a20ea46e38da5041e0bdc10b8280801b005400180f50aba09442bb83a900f601840a7859701f6003411686d680c303d42ae8251035a0ea403d8dc706fe053c11f820d01f60fba00bc015000a005c003806103b616da030c1ad002a15dc001805900c21eac03587f7126501ae00a8755055e39cc3bb894480c3001c3ec8061055a24ca00bc01705f6001c2ae80150006018e315870904a24032030c015103d005e00a80050b6d001e02c84e1000e056c00b4059802a001404b4007802a000c00b80071fc204042df83f7009b125c56a403387ee1a9c0008175009a2b72003c007002e164400a80031fc21cac2df4007800e018c0808015000616fc1cf8563002e026c35283810596024c3ad875d0ec21f6438a86c30d82125c31c80991bae13a427284e3138e06a4374828f1f76218409e8139013e041c08884610b660824030400780c601dc00a8005000616fc00b809b20da01644a6822b0ac623ec49f862b014615647d680330d7608743478255000e1e7428481730c06102c035400783520e041cf87ab0f5a1ecc38a86ed0bae0eec00383b880b30054002800300b216fa03bc015000a1bba026c0150099018e0318016809b013480940178042005a015c015027620744b640178056005c37a402b9216005e00b80770056023400a80a116c6000a050c015125626540898a7e812f008c2bf408d802a000c01580170aca01dc00a8b631ace02343308bb102260e044d2408d802a16fc5b18d670aca41b447d8933129a0e043c0835902f500ae0e18017811a005400185bf012e00ac2968995002e2a4a015c015000616fc3fd8497010a00aa04bc015000616fc04680970a5a249400b88ea812f005400185bf0ff60e7400a8ae50aca24fc157805911f638dc13a81ff026224cc0b1869705260d6c2dc894c811b008c2bf855d00ee0054001870907421a0c046870b002a125c06980850e1e38da046c3a10046005473990591c6e09d40ff81311256257c4b0880300ae059c34d86990c720354046407780ee286403b85d481270e0428b40778dde01dc385408d87c203c203bc015092e0cb2033c015005e16fc2b0893f02d20d5c38f4065870628d200bc0150a16005a031c0150a52000a02cc01512c21a8c026c715053900fe00a89b7140a2bec833801680770e04495815d0e7d008e00a800f0005008600280158042125c00a80da8043005401084d6802b0054010814d0b51005600a804d0046026c37a8064802b024c011846706c20134296807700421b1c00a803f08d62dc43158f170d160f141ba8bc502950056049802306c2119c026852d002a01dc59d80210d8e15dc157803b08d60f5c5b8862b0a4e)) (q (ReplayFast.packedGroup 6 0x8640d382d91539016e77c8f1515d229dc5ad87dd0e6614ec56a40558ace0e541c18a6f15862a9415f82490d9618dc5ad83d50b161f841948f10809f0e0c4d289ad132a275c3658218803b00c4027801d00aa3d4450c8a110d960daa02acf5100aa04041fb856d1ef216ec363828900b60d64030405b95d2215c58f405587262b0c16c86cb20a62aea00ec395003a27ec4f985671ea228643658b5b0fca1bb444d401d8062013c1c185691ea201542aa8537070615b402885bb003a2a740738b2480ab29bc2668ac2809f15544d2897b009e26547a889d70d9601541d486cb05b20e540778ddf00a226f40f78359113617fc3ad875f0fb21cb459a8f71048a1a5c3188205090e1f441f7819308ed013e7a889d705fa187c4e3404b810e1832018c0310096013c4d28abf15860e142b383f7099a2a942e78a6e809f000c005855502323c6c0274055935a08d4269404f80aa2ca44e98b210d960d6402740558006002c2aa80550d9601446ef850900ca016c12880ef0b9e37ec0908f7700fa065c0c88ec30bde01d41b987a90269016e36585670702018c00e8995139e271c7b982cd094e15341ef87dd0fca1e2c37684c9098e0c046f8401d8d96159c1c0805b099a2a4c8098351061600743894065942625ec5088a090282129c2a783df09921e243ec811d1d3e173c4f94063899a2a0a030c6cb009e02b458c405b8d96159c1c0804f099a2a4a02ac0030ace0e541c0800b0aaa2c9450c89d720260fdc3898ae91aee073406682b1153a3e2c42e404f8a9e107a025ca35000600c4005804b1df23c540278a6514d628fc0798a28809700c4001800b0aaa013c78d8003001615544f380510095013e3658a6a809715ac530898b20261c4c52d854d083e0d441a9801d147d00c60018f51001500b6003857f0f2200a60188019000e15fc0d6855d1b4e169c0e18029005a2d247d8859900b2113a016c0070afe00c42d380291b4200646d3855d0d561912014c1c30062169c2ae80070afe14740148b491f6216640164029800e15fc28e80310b4e1b5c3348603077e151401484b10cf638ba018cf93006206540cc81c300aa012c001804f162101665ba86ab012a0dda016c02d0e861a5202ac0070afe14747c9805500630064824803080ab065480e4031806200146098003126206e448c404f81f2157c18f842f1ab901360019030807f000c52382d3129100c600182f28057000c58840198032155c0038f1f0afd00660068f93028a369c05f81c30256001c2bf800317b2104c04082a2800f001c7c3802e800f00fc003802b0aae13840d681c31f26369c3558b37028a3ffc04a856d0a86422c2424007806200ac499800700323d9c015401980b60064823821f0aae0ef40cb810e807f1ca4015403180621b1c7ae802a806300ac00380311e020e9436983c70332161a018c02b1ea200fc015804d000e184c02789ff121600c450c404f870215a40a38ae90e522b3c2488ad4809b00fc0158007159a184c1738a0506aa1c8a01fc1c300563c5401f890b1e2a2864394849f141100fe026802b000e00fc4b4804f14d6412416b9036809f0ea4128805b041a0aec1ac875b114900fe0268381000e0ea4015805504a2016c01f820d009e258202ac04d1f260e4c1c080072092015417183bb0eb60c1408d8199196501563f6891c807f129c1c9856903560e0400383a90aae13840d6825100b6371c00c820d096e00fc027c39305c620e41dd403f92be153444d803f0eb501360e1800700562c047c98137028a013452590490fd9013678a8a0515f6129c2b481ab0752155c27081ad04a2371c57b84b70a9a00fc3c4872901ae1434577403f8ea6116c47a402b80062b0401584e10077000c2d6402b8c2a00aa01bc00315cd00ce0018a6880630b8c0d3402b800e00ac00180310ace001c0028395001a3ca450b8a690006023c32382d7149a1d6c3af8d770e5a2db406681ef0216090c10282b48063000c003855d00c6413a015c03701d900860018a16800f001c0188f8714de00c401084e1006200cc78a80070d4e3e1c026839100760b2c5528567014e00ac56186cb0c6e2d6c3f087e50e7a1bb42ed8a3504920e0c1198183177e0a5201dcf87126500ce01980311f0e001c27081d6806700c47c38007007600fc02780330d8e369c7cc809d0c3a27ec5b787210e6614ac51a403380623e1c00380331ea227e424c89f680670194019404f8062001c02786c71eba00c2027c05b02f23e1c4fd82cb072215a4069803316de139c1b387250e4e0d4439e87e3053608146b6834a809b00c4003803f9f0e2ab201dc0311f0e001c49940338ad22ec2018c007002e00be00181b712cd005e0018ac0800f001c0018a9b002e001e0038f93028a00ac6d381c30aae15bc27081ad0bb61aac59b87db012a150c13186e3096d00ae3678584802f00ac01780070aba3e4c0e18da71f7a005c3638032802f000c00383b107020bec27080310076005c55185930eb61f642b38f4a80771aac7d6403180063e4c09b81c30aba0054165838105f6138438486831f6201e472e8ae7000600542ae87090d063ef46d380b704ce3e4c0a280bf026e0e0417d83ab03020d3c1cb82e5060e164a017c007006200ba019c08b169100c62948f930aba2e7c00283a70da239ec0c583c6805f000c794802b800e) (ReplayFast.packedGroup 6 0xb4c0108004805b1e1c1a54017802e066c723402580d60154665402399c60134666401980460ed200bc00b001a00641af800506ba00b402d8017072a0094011c75d0e2a022a00cc0a700ea0064019836100323a946468361004501d604c8362803b124c00e4071893e0072036c42f003901ae216801c80d3109400e406788460072032c4210039017e20c801c80b310e400e4055886a0072027c5e3009d0126223804880a30404016404f80be101c0ef404d88560072003c64f000d01262908dca807f00dc23f86728063013c20a400f801e02ec7a6401389220072007c013023e002c00980931bbe048c0cb803f002604940058f790d5a048c0498ddf01de03a4423837d1eca01b477a8f2700a23c7c0c8819b0c1a00c402483af15b237a413c800f203500c60cd819100a20d3427d8055000204cc1a5881b064200c2024c00b0ada3c9c5dc82f51a26406c80f853d04fe074c24183750be23d1a01fc00b0026024c6ef803f1e4e012430680268093048c2268027821a2c7c0138cb70cba33aa013c6570099004e005809300a2004a00dc0a1003632da009c059022e04940248027013a00fc074809300163c7c2b685bb1bbe004c07786b90d8e089c7b28ef51e4e183401b87d309f611fc20a84b509ea3ec40ce8351062e019458f89d703ca2c02032c0a117310166024800b004e089c03680931bbe04840288f1f00ae0f940c880b9014604d2026cccd196a196c2368b1e8093002c04980490016024c0138227007e01b479380e9024a045c009812f1bbe13ec267803700a221dc1f940499bbe065c090402784fa013430e8053007e002c7b2806d1dea3c9c04980511e3e01247bc80570d5a009c84e8031003a124457b404d84fa002c7b2806d1dea3c9c049804d1e3e3de43568057004e42740188b0080af01f4703404d8016024c793803f0c3a014c024c0511bbe065c090860d024a427c01b403f801615b401f80490c5a147c1fe4049801600fc2b682270a3e03f201fc7af015a0fe2019c2d3006500ee22b80a5003900de229841d003900ae1ef801c8047006402c401d8056229c0248aef072a00fc01d8955003a28240d5856b009a294c1c18b07006e2c4c16c84cd06d61a3430f8a83137a1d6c3ae80ef0ada3d9c7c98da71aee1f64399809d01662cf47fe8f71166a40040b180570c6218d431986970496122422d8065161a1454060866b004501963bf854d0e9e11d409484a907c1013600e8a090ad600ec4aa804915de00ac77a89bd070a013454184cd1e4e2c4a026c03b12aa00ac00e8a0900922bbc01f80ef056215545678ae51e3e2c3a00ec03b12aa00ac00e8237162501267b2802a807f00ac7a880b680772c1c06580379ea200aa011c6a702120002010c033003300640058615007602ac006803f00420e9402640218016185401d80ab001a008401b802301a6081c1638291009100ee5a38615007501363638037002e008402d8097071237940f54049806e008c0108017039e023200cc00b003100fe05380150c9e3b9c003400f80260122003c0a700c6001c10080a7001e0b74002401f803e01ec1c28068803f0e041c48070801f018c05380990136040400380190c56003c1438711007e3ab429f83631a7234cc2398064801f026c31580c3003e003c32082810422094c7ab8363113d003e04d862b1d5a011413b8ec108f605841b18c791a6634ec262800e807f0d8c61d400781320404003802d013600fc026806b018e019c03a88011d4a3ba40fe864a80eb01d403c807713160e3c6f340078066001c08082d30151001e3688007079501ae040806b010901360268071071201ea033c10100cd00fe16e803e8153031c61480678f1e019c03b40a5817e02f40628c1881271554005406b80d60404016809300f601a41ca8ce481270404016800504e2016a035c1010005019e0358093015e019a035c0a9014a01aa066c5891c55032e24c8b12811f0ed43ae8715002e404c007408b9bc2025a032c08b00ca2ed404740c5817e108c60e40bf817a10d42108c1a817b10e421b8368816f1b2c58940b58a623aca058c5551e3d02b62e8822680ff14cc73f401d83da00ac82b80ad0f9a05b41ed85c300621554365801d059a15bc0d789bd161e0e142c583510c46377c08c88470b760dcc0c6807e815b1644577405d8aaa160200ecef90ade06bc02e84b90b22188c3e690570232211c36c83730b3e1aa46ef818d032601fc00e8a7e80ff42e403f832080bb3be402e8a9280b300cc0f78016800f157436886b90c421adc2e580ad035a001c6d380590afd02b62ae800b077a06647924003800a00bc00140ab8132029e005800c80930dfc46b804901763f0a051c7a90bde0372050c65b0caa19746b2409f970a08f4111822f047633346508c911d6e2fd2001c003072d002e001800a8137000c5514099800606da04bc0031639024e001895a811f000c569408d80062c9a045c00315e902160018a308103000c55b407b80062aaa03cc003147901de0018a5680eb000c5234071800626ca035c003138501a600189a080cf000c47b406580062a22031c00316550186034841480b7000c4ea40558f0e013e23c84f28063000c005801d806200744e98f5116521b2c1b58b1a803b00c400e8f151df208dc02781a9046e3be478a80550a6e159c77c838300b6))) (q (q (ReplayFast.packedGroup 5 0xac2e28c7319ba00e4660402b8052066c0c8860b1cfa011c2f58ad500560cbc1958d2680572a44691401f8052010402580130036017c2368cda803701ac026878700ae17bc20a866f0036168c2cb8b1f006a007c236802b1a5e16d46b24013805201ac02f804b00820014021801308de00ac01f807d164a012402280631896045c03840498faa17bc339403f805200141ee804102420124026806f082a00fc00c404987ba00a401b860d00520f7400280370cc60192021c029000a01ac036805f07ba01040248121008601345fb404980520014020804900a60184409801880a701ac03a404980520014020804d008b0f9c0324043982200fc60f865f163d00c60368bf6805f012c02083f48047112436e40118096048c0908091001e0074012803700de008c7c980c900220114020878721161de427d402380de02440078043080a032200fc46d00d6353a005cd4300ce34fa002c02100160014006400b801601cc02a400b80160064006400b8016007c30e800d00a6008c090804900c1008e03780308017002c306802f0045005e00e80168017002c017cdbf005e017403b4005800a1eba039c6690c1901363ea841b0241012600e804c801300ec00440038092000a038cdfd00050196066800280c701fc001405d816a000a02dc05d000501467a88002809b3c7c001404b8a42000a020c51b000500ee2b68002805f154c00140298a4a000a010c6cf0005007e2be8002803b1554001400980060024043801d19ae16ec012805f199500760048087000616ec0128065009a3322004c003010e020c00e87d50bd2161c00480b5003e199c30587a10112038c07b401f8096007600180870b7600940114019801e168200bcddf0005003600e800d12bd005633a86730242048c23f803f00762df4291871a8007000c053400787f60016020802e8007005400188170009000e04c8002800b001c00a4003800a0084028805b0202007c001839500310036009801d12d100260588008801719a4011400980160024006881700510036005800d0042005c0018cac805300340388062801318540048519005100260be8073095638d400486a1036a067c0d9815680e706941af8029801600a2023c60b1cfa01ca017c047024500a60178029003e016c0068003004200141ca808e804f045c23f866f004d0216042806b00be358a042cd5f00ce356a00ec071003a2c7a040cbf500d2332203dcf931b4e015c202407980f22fd40358bfa80f301640368ccc80ef1ab477940259daa1b740914023804a008a02ac055199a01d602f8cd880ab01ac0338cc880672fec0338bf6805b0d34016402185ba) (ReplayFast.packedGroup 3 0x14024400f80520152005c011002601040148019001e045c00e800b010a196c58f84711892019c623401d805201040088019004e003e0148041002201f408f80550bde00ec2448095001e01ec01e40198032018402a401b8036005400f8029005a0644023801d0042216a016c029008200ae026804b000e004c040401f8052183400dc04b0052009400a8041005200440c8802d00a900460148010802b0054014819b0c1a004200ac04b005200940cd8013008200540268080802b048401b801508fe0016002866e802700a4020804b0026006c035805f19b2007c014805f00260104025801b0062064463f819b032e)) (q (ReplayFast.packedGroup 2 0x1630680788007000c011802f006601a402c8cd8800300a4020804b0026005400d8005000e01340058f5b001e06442d285e70002206c0088d331912355c69082c5066613ac027401186ae2b8c04f8d3f09d63212007c029008200ac002400b80521834002c04b00520094008807d008200a4005800f0bde) (ReplayFast.packedGroup 1 0x3b00b6012c01480030052000402880048003005c014800700020022003c0510019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25744 : (runProg 6 (evenMask 217) (s25744,get4 s25744 0) p25744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h63 h76 h80 h88 h94 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s25744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4036,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z933 u84 84),(R Z5259 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1787 u39 39),(R Z6794 u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2649 u60 60)⟩,⟨⟨(R u76 Z176 76),(R (R Z4502 u60 60) u124 124),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5547,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u103 Z2023 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z353,Z4771,Z353,Z353⟩,⟨Z1323,(R (R Z5747 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2238,Z7500,Z2238,Z2238⟩,Z3385⟩,⟨⟨Z555,Z5090,Z555,Z555⟩,⟨(R u29 Z1501 29),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2483 u80 80) u104 104),Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4216,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z993 20),(R Z5422 u102 102),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u40 Z1823 40),(R (R Z6886 u16 16) u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u126 Z2762 126)⟩,⟨⟨Z255,Z4564,Z255,Z255⟩,⟨Z1172,Z5592,Z1172,Z1172⟩,⟨(R u40 Z2050 40),(R (R Z7413 u16 16) u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3045⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4816,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1356 u94 94),(R (R Z5840 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u76 Z2281 76),Z7578,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3462⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5122,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6382,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2511 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4329,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1009 20),(R Z5455 u102 102),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1852,(R Z6976 u88 88),Z1852,Z1852⟩,Z2817⟩,⟨⟨Z294,(R (R (R Z4612 u60 60) u102 102) u124 124),Z294,Z294⟩,⟨Z1204,(R (R Z5644 u60 60) u124 124),Z1204,Z1204⟩,⟨Z2151,(R (R Z7435 u16 16) u80 80),Z2151,Z2151⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z478,Z4849,Z478,Z478⟩,⟨Z1394,Z6006,Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R Z7645 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3559⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z5159 u102 102),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1639,(R Z6486 u88 88),Z1639,Z1639⟩,(R u49 Z2532 49),Z3823⟩⟩,⟨⟨⟨Z113,Z4406,Z113,Z113⟩,⟨Z1098,(R (R Z5491 u60 60) u124 124),Z1098,Z1098⟩,⟨(R Z1894 u39 39),Z7100,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2862⟩,⟨⟨Z329,(R (R Z4710 u60 60) u124 124),Z329,Z329⟩,⟨(R u20 Z1220 20),Z5694,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2189,(R (R Z7460 u16 16) u80 80),Z2189,Z2189⟩,Z3323⟩,⟨⟨Z510,(R (R Z4886 u60 60) u124 124),Z510,Z510⟩,⟨(R u76 Z1451 76),Z6086,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2383 45),Z7776,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5215,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z6694,Z1729,Z1729⟩,(R u49 Z2589 49),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4040 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z942 20),(R (R Z5274 u60 60) u124 124),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u103 Z1796 103),Z6811,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2676 u84 84) u124 124)⟩,⟨⟨(R Z190 u84 84),(R Z4518 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1148,(R Z5554 u102 102),Z1148,Z1148⟩,⟨(R (R u103 Z2027 103) u104 104),Z7343,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u126 Z2978 126)⟩,⟨⟨Z359,Z4779,Z359,Z359⟩,⟨Z1332,Z5768,Z1332,Z1332⟩,⟨Z2242,(R Z7508 u88 88),Z2242,Z2242⟩,Z3417⟩,⟨⟨(R u76 Z593 76),Z5098,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1506 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2487 u80 80) u104 104),Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4234,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z997 20),(R (R Z5428 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1828,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1828,Z1828⟩,Z2773⟩,⟨⟨Z263,(R (R Z4578 u60 60) u124 124),Z263,Z263⟩,⟨Z1190,Z5602,Z1190,Z1190⟩,⟨(R u45 Z2089 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u1 Z421 1),Z4822,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1362,(R (R Z5857 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u45 Z2299 45),Z7612,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3467⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5129 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R Z6402 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2515 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z5460,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z6995,Z1859,Z1859⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z298 u102 102),Z4659,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1208 20),Z5657,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2158,(R (R Z7444 u16 16) u80 80),Z2158,Z2158⟩,(R u63 Z3272 63)⟩,⟨⟨(R u76 Z489 76),Z4854,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1409,Z6038,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z7667 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3568⟩,⟨⟨Z724,Z5172,Z724,Z724⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z6510,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,(R u113 Z2552 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4433 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z5500 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u40 Z1928 40),(R Z7112 u88 88),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2877⟩,⟨⟨(R u103 Z333 103),Z4753,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1260 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2199,(R (R Z7473 u16 16) u80 80),Z2199,Z2199⟩,Z3335⟩,⟨⟨Z531,(R (R Z4898 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1471 29),Z6130,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2395 45),Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5224,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R (R Z6733 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2604 113),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4156 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z983 u84 84),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1808 103),(R Z6823 u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2693 49)⟩,⟨⟨(R u65 Z221 65),Z4534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5568,Z1155,Z1155⟩,⟨(R u40 Z2042 40),(R (R Z7401 u16 16) u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u40 Z366 40),Z4802,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1342,(R (R Z5780 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2253,Z7551,Z2253,Z2253⟩,Z3430⟩,⟨⟨(R u76 Z600 76),Z5108,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1555 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2498 49),Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4240,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1001 20),Z5438,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1832,(R (R Z6941 u16 16) u80 80),Z1832,Z1832⟩,Z2787⟩,⟨⟨Z270,(R Z4595 u102 102),Z270,Z270⟩,⟨(R Z1195 u88 88),(R (R Z5614 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z447 65),Z4833,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5966,Z1376,Z1376⟩,⟨(R u109 Z2314 109),Z7622,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5142,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z6426,Z1606,Z1606⟩,(R u113 Z2519 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4359 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5469,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u104 104),(R (R Z7069 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u40 Z2843 40)⟩,⟨⟨Z305,(R (R Z4681 u60 60) u124 124),Z305,Z305⟩,⟨(R u20 Z1212 20),(R Z5673 u102 102),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2180,(R (R Z7450 u16 16) u80 80),Z2180,Z2180⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z497 76),Z4861,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1413,Z6050,Z1413,Z1413⟩,⟨(R u45 Z2338 45),(R Z7674 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3593⟩,⟨⟨Z767,Z5179,Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2556 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4458 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1119,Z5521,Z1119,Z1119⟩,⟨(R u40 Z1940 40),(R (R Z7192 u16 16) u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z340,Z4758,Z340,Z340⟩,⟨(R u93 Z1286 93),(R Z5718 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,(R (R Z7481 u16 16) u80 80),Z2212,Z2212⟩,Z3351⟩,⟨⟨(R u76 Z542 76),Z5063,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6210,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 (R u103 Z2419 103) 109),Z3644⟩,⟨⟨(R u20 Z898 20),Z5231,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1753,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1753,Z1753⟩,(R u113 Z2614 113),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4178 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R (R Z5307 u60 60) u124 124),Z988,Z988⟩,⟨(R u40 Z1819 40),Z6849,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4543 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z5577,Z1167,Z1167⟩,⟨(R u40 Z2046 40),(R (R Z7409 u16 16) u80 80),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u63 Z3011 63)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4808,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1349,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1349,Z1349⟩,⟨(R u76 Z2272 76),(R Z7571 u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3455⟩,⟨⟨(R u76 Z607 76),Z5117,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1565 29),Z6358,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2507 113),Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4314,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),(R Z5445 u102 102),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u40 Z1837 40),(R Z6959 u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u63 Z2802 63)⟩,⟨⟨Z284,(R Z4606 u102 102),Z284,Z284⟩,⟨(R Z1199 u88 88),(R Z5621 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2136,Z2136⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨Z465,(R Z4840 u102 102),Z465,Z465⟩,⟨Z1383,(R Z5982 u88 88),Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z7638 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3536⟩,⟨⟨(R Z694 u16 16),(R Z5148 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1629 u16 16),(R Z6470 u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2525 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4384,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R Z5477 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u104 104),(R (R Z7078 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2853⟩,⟨⟨(R Z323 u39 39),(R (R Z4697 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1216,Z5688,Z1216,Z1216⟩,⟨Z2185,(R (R Z7455 u16 16) u80 80),Z2185,Z2185⟩,Z3317⟩,⟨⟨(R u76 Z501 76),(R Z4870 u102 102),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u20 Z1424 20),Z6066,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7703,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3613⟩,⟨⟨(R Z774 u80 80),Z5208,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6566,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2576 49),Z3880⟩⟩,⟨⟨⟨Z141,Z4476,Z141,Z141⟩,⟨Z1128,Z5535,Z1128,Z1128⟩,⟨(R u103 Z2016 103),(R Z7227 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u103 Z344 103),Z4764,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1304,Z5732,Z1304,Z1304⟩,⟨Z2223,(R Z7489 u88 88),Z2223,Z2223⟩,Z3373⟩,⟨⟨(R u76 Z546 76),Z5068,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1493 93),Z6270,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u40 Z2452 40),Z3663⟩,⟨⟨Z927,Z5243,Z927,Z927⟩,⟨(R Z1761 u102 102),(R (R Z6786 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2626,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4037 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,Z5264,Z934,Z934⟩,⟨(R Z1788 u39 39),Z6795,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2660⟩,⟨⟨(R u76 Z178 76),(R (R Z4503 u60 60) u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5548 u60 60) u124 124),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7320 u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2946⟩,⟨⟨Z354,Z4773,Z354,Z354⟩,⟨Z1328,(R Z5754 u102 102),Z1328,Z1328⟩,⟨Z2239,(R Z7501 u88 88),Z2239,Z2239⟩,Z3390⟩,⟨⟨Z556,Z5091,Z556,Z556⟩,⟨(R u29 Z1502 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2484 u80 80),Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4219 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z994 20),Z5424,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u40 Z1824 40),(R Z6889 u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2764⟩,⟨⟨Z256,Z4568,Z256,Z256⟩,⟨Z1173,Z5593,Z1173,Z1173⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z7416 u16 16) u80 80),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4817 u102 102),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R Z1358 u94 94),(R (R Z5844 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u76 Z2283 76),Z7579,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3463⟩,⟨⟨(R u76 Z615 76),Z5123,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1580 93),Z6386,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2512 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4332,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1010 20),Z5457,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1853,(R Z6977 u88 88),Z1853,Z1853⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z295 u102 102),Z4651,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1205,(R (R Z5647 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2152,(R (R Z7438 u16 16) u80 80),Z2152,Z2152⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R Z483 u12 12),(R Z4850 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1395,Z6014,Z1395,Z1395⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7646 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3563⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z5160 u102 102),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z6490 u88 88),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,(R u113 Z2549 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4409 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,Z5495,Z1107,Z1107⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7107 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2867⟩,⟨⟨(R u103 Z330 103),(R (R Z4711 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1221,(R (R Z5695 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2192,(R (R Z7468 u16 16) u80 80),Z2192,Z2192⟩,Z3325⟩,⟨⟨Z512,Z4890,Z512,Z512⟩,⟨(R (R Z1461 u84 84) u124 124),Z6094,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7782,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5217,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R (R Z6716 u16 16) u80 80),Z1730,Z1730⟩,(R u49 Z2591 49),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,(R Z5278 u102 102),Z962,Z962⟩,⟨(R u103 Z1797 103),Z6817,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u1 Z195 1),(R Z4519 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1151,(R Z5555 u102 102),Z1151,Z1151⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7398 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u40 Z360 40),(R (R Z4781 u60 60) u124 124),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1333,Z5770,Z1333,Z1333⟩,⟨Z2243,(R Z7510 u88 88),Z2243,Z2243⟩,Z3418⟩,⟨⟨(R u76 Z594 76),(R (R Z5099 u60 60) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1508 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2490 49),Z3708⟩⟩,⟨⟨⟨Z35,Z4235,Z35,Z35⟩,⟨(R u20 Z998 20),Z5432,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u40 Z1829 40),(R (R Z6935 u16 16) u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u126 Z2775 126)⟩,⟨⟨Z264,(R (R Z4579 u60 60) u124 124),Z264,Z264⟩,⟨Z1191,Z5603,Z1191,Z1191⟩,⟨(R u109 Z2110 109),(R (R Z7422 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4823 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z5863 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u45 Z2306 45),Z7614,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3505⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5131,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),Z6406,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2516 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4354,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1860,Z7003,Z1860,Z1860⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z299 u102 102),(R (R Z4662 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1209,Z5658,Z1209,Z1209⟩,⟨Z2159,(R (R Z7446 u16 16) u80 80),Z2159,Z2159⟩,(R u63 Z3273 63)⟩,⟨⟨Z491,Z4855,Z491,Z491⟩,⟨Z1410,(R (R Z6041 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u45 Z2333 45),(R Z7669 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3575⟩,⟨⟨(R Z747 u16 16),Z5173,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z6530,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,(R u113 Z2553 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4441,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1116,(R (R Z5503 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1930,(R Z7113 u88 88),Z1930,Z1930⟩,(R Z2887 u104 104)⟩,⟨⟨Z334,Z4754,Z334,Z334⟩,⟨(R u29 Z1261 29),(R Z5708 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2209,(R (R Z7474 u16 16) u80 80),Z2209,Z2209⟩,Z3337⟩,⟨⟨(R Z536 u12 12),Z5058,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1474 29),Z6146,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u63 (R u45 Z2398 45) 63),Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5225,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R Z6736 u88 88),Z1736,Z1736⟩,(R u113 Z2605 113),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4163,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z984 u84 84),(R (R Z5295 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1809 103),(R Z6828 u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z226 65),Z4538,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,(R (R Z5569 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u40 Z2043 40),(R (R Z7404 u16 16) u80 80),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u126 Z2991 126)⟩,⟨⟨(R u40 Z369 40),Z4803,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1343,(R (R Z5783 u60 60) u124 124),Z1343,Z1343⟩,⟨(R (R Z2266 u12 12) u60 60),Z7553,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3451⟩,⟨⟨(R u76 Z601 76),Z5109,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1556 29),(R (R Z6346 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2502 49),Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4242 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1002 20),Z5439,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1834,(R (R Z6944 u16 16) u80 80),Z1834,Z1834⟩,(R u63 Z2789 63)⟩,⟨⟨Z275,(R Z4596 u102 102),Z275,Z275⟩,⟨(R Z1196 u88 88),(R Z5618 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u65 Z452 65),(R (R Z4835 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,(R (R Z5970 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R Z7633 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3528⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5143,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1624,Z6430,Z1624,Z1624⟩,(R u113 Z2521 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4360 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1867 u104 104),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u40 Z2846 40)⟩,⟨⟨Z308,(R (R Z4682 u60 60) u124 124),Z308,Z308⟩,⟨(R u20 Z1213 20),(R Z5675 u102 102),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2182,(R (R Z7451 u16 16) u80 80),Z2182,Z2182⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z498 76),Z4864,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1414,(R Z6054 u88 88),Z1414,Z1414⟩,⟨(R u109 Z2356 109),(R Z7677 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3594⟩,⟨⟨(R Z771 u80 80),(R (R Z5180 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6550,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2557 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4459 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1120,Z5525,Z1120,Z1120⟩,⟨Z1943,(R (R Z7193 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u103 Z341 103),(R Z4759 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),(R Z5719 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,(R (R Z7484 u16 16) u80 80),Z2217,Z2217⟩,Z3352⟩,⟨⟨(R u76 Z543 76),(R Z5064 u102 102),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1489 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2421 109),Z3645⟩,⟨⟨Z900,(R (R Z5232 u60 60) u124 124),Z900,Z900⟩,⟨Z1754,(R (R Z6782 u16 16) u80 80),Z1754,Z1754⟩,(R u113 Z2615 113),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4179 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z990 20),Z5419,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1820,Z6850,Z1820,Z1820⟩,(R Z2731 u125 125)⟩,⟨⟨Z244,(R (R Z4544 u60 60) u124 124),Z244,Z244⟩,⟨Z1169,(R (R Z5578 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u40 Z2047 40),(R (R Z7410 u16 16) u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u63 Z3016 63)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4809,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1353,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1353,Z1353⟩,⟨(R u76 Z2275 76),(R Z7572 u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3456⟩,⟨⟨(R u76 Z611 76),(R Z5118 u102 102),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6362,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2508 113),Z3725⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4317,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1006 20),Z5447,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1846,(R Z6971 u88 88),Z1846,Z1846⟩,(R u63 Z2805 63)⟩,⟨⟨Z285,(R Z4608 u102 102),Z285,Z285⟩,⟨Z1200,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1200,Z1200⟩,⟨Z2140,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2140,Z2140⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z466,Z4842,Z466,Z466⟩,⟨Z1386,Z5986,Z1386,Z1386⟩,⟨(R u109 Z2321 109),(R Z7640 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3538⟩,⟨⟨(R Z695 u16 16),Z5151,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1630 u16 16),(R Z6474 u88 88),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2527 49),Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4386 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1091,Z1091⟩,⟨Z1871,(R (R Z7080 u16 16) u80 80),Z1871,Z1871⟩,(R u40 Z2856 40)⟩,⟨⟨(R Z324 u39 39),(R (R Z4698 u60 60) u124 124),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1217,Z5689,Z1217,Z1217⟩,⟨Z2186,(R (R Z7456 u16 16) u80 80),Z2186,Z2186⟩,Z3319⟩,⟨⟨Z502,(R Z4871 u102 102),Z502,Z502⟩,⟨Z1440,Z6074,Z1440,Z1440⟩,⟨(R u109 Z2362 109),Z7736,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3614⟩,⟨⟨Z776,Z5209,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6574,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2578 49),Z3881⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4487,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1131,Z5536,Z1131,Z1131⟩,⟨(R u103 Z2020 103),(R Z7237 u88 88),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z345 103),(R (R Z4765 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1307,(R (R Z5735 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2235,Z7490,Z2235,Z2235⟩,Z3375⟩,⟨⟨(R u76 Z547 76),(R (R Z5070 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),Z6286,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2458 u16 16),Z3665⟩,⟨⟨(R Z930 u84 84),(R (R Z5244 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,(R (R Z6787 u16 16) u80 80),Z1762,Z1762⟩,Z2628,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4038 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,(R (R Z5265 u60 60) u124 124),Z936,Z936⟩,⟨Z1789,Z6799,Z1789,Z1789⟩,Z2666⟩,⟨⟨(R u76 Z182 76),(R (R Z4504 u60 60) u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1146 u94 94),(R Z5552 u102 102),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z7333 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z356,Z4774,Z356,Z356⟩,⟨Z1329,(R Z5757 u102 102),Z1329,Z1329⟩,⟨Z2240,(R Z7505 u88 88),Z2240,Z2240⟩,Z3412⟩,⟨⟨Z557,Z5092,Z557,Z557⟩,⟨(R u29 Z1503 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2485 u80 80) u104 104),Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4220 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z995 20),Z5426,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u40 Z1825 40),(R (R Z6932 u16 16) u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u126 Z2769 126)⟩,⟨⟨Z261,Z4576,Z261,Z261⟩,⟨Z1186,(R (R Z5595 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2083,(R (R Z7417 u16 16) u80 80),Z2083,Z2083⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u1 Z408 1),Z4819,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1359 u94 94),(R (R Z5847 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u76 Z2286 76),Z7582,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3464⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5124 u60 60) u124 124),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1581 93),Z6394,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2513 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4334 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1011 20),Z5458,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1854,Z6991,Z1854,Z1854⟩,Z2820⟩,⟨⟨(R Z296 u102 102),Z4652,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u20 Z1206 20),(R Z5654 u102 102),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2156,(R (R Z7442 u16 16) u80 80),Z2156,Z2156⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u76 Z486 76),Z4852,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1407,Z6022,Z1407,Z1407⟩,⟨Z2329,(R Z7651 u88 88),Z2329,Z2329⟩,Z3564⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z5161 u102 102),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6494,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u113 Z2550 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4410 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R (R Z5496 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7108 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2868⟩,⟨⟨Z331,(R (R Z4712 u60 60) u124 124),Z331,Z331⟩,⟨Z1254,Z5698,Z1254,Z1254⟩,⟨Z2197,(R (R Z7469 u16 16) u80 80),Z2197,Z2197⟩,Z3326⟩,⟨⟨Z524,(R (R Z4891 u60 60) u124 124),Z524,Z524⟩,⟨(R u29 Z1468 29),Z6098,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z7833,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5218,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R Z6719 u88 88),Z1733,Z1733⟩,(R u113 Z2602 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R Z5279 u102 102),Z979,Z979⟩,⟨(R u103 Z1798 103),(R Z6818 u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R Z2679 u84 84) u124 124)⟩,⟨⟨(R u1 Z207 1),Z4527,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1152,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1152,Z1152⟩,⟨(R u103 Z2029 103),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2982⟩,⟨⟨(R u40 Z363 40),Z4799,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1335,(R (R Z5771 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2244,(R Z7511 u88 88),Z2244,Z2244⟩,Z3422⟩,⟨⟨(R u76 Z595 76),Z5103,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1553,(R (R Z6330 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2492 49),Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4238,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z999 20),(R Z5434 u102 102),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u40 Z1830 40),(R (R Z6936 u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u126 Z2778 126)⟩,⟨⟨Z265,(R (R Z4580 u60 60) u124 124),Z265,Z265⟩,⟨Z1192,(R (R Z5605 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u109 Z2115 109),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z440 65),Z4827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5954,Z1369,Z1369⟩,⟨(R (R u45 Z2312 45) u61 61),Z7617,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3512⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5135 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),Z6410,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2517 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4357 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),(R Z5464 u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1864,(R Z7041 u88 88),Z1864,Z1864⟩,(R Z2835 u127 127)⟩,⟨⟨Z300,(R (R Z4663 u60 60) u124 124),Z300,Z300⟩,⟨Z1210,(R (R Z5660 u60 60) u124 124),Z1210,Z1210⟩,⟨Z2171,(R (R Z7447 u16 16) u80 80),Z2171,Z2171⟩,(R u63 Z3274 63)⟩,⟨⟨Z492,(R (R Z4856 u60 60) u124 124),Z492,Z492⟩,⟨Z1411,(R (R Z6042 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u45 Z2334 45),(R Z7672 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3589⟩,⟨⟨(R Z748 u16 16),Z5174,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6534,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2554 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4443,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1117,Z5510,Z1117,Z1117⟩,⟨(R u40 Z1936 40),Z7154,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u103 Z335 103),Z4756,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1278,Z5710,Z1278,Z1278⟩,⟨Z2210,(R (R Z7477 u16 16) u80 80),Z2210,Z2210⟩,Z3339⟩,⟨⟨(R u76 Z539 76),Z5061,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1475 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3637⟩,⟨⟨Z883,(R Z5226 u102 102),Z883,Z883⟩,⟨Z1737,(R (R Z6779 u16 16) u80 80),Z1737,Z1737⟩,(R u113 Z2612 113),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z985 u84 84),(R (R Z5300 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1815,Z6841,Z1815,Z1815⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z227 65),Z4540,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1160,Z5573,Z1160,Z1160⟩,⟨(R u40 Z2044 40),(R (R Z7405 u16 16) u80 80),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u40 Z372 40),(R Z4804 u102 102),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1347,(R Z5796 u102 102),Z1347,Z1347⟩,⟨Z2269,Z7556,Z2269,Z2269⟩,Z3452⟩,⟨⟨(R u76 Z605 76),(R (R Z5112 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6350,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2505 49),Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4243 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1003 20),(R (R Z5440 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u40 Z1835 40),(R (R Z6945 u16 16) u80 80),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u63 Z2792 63)⟩,⟨⟨Z276,(R Z4602 u102 102),Z276,Z276⟩,⟨(R Z1197 u88 88),(R Z5619 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨Z455,Z4838,Z455,Z455⟩,⟨Z1381,Z5974,Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R Z7636 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3530⟩,⟨⟨Z671,Z5144,Z671,Z671⟩,⟨(R Z1627 u16 16),(R Z6450 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2523 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4374,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R Z5474 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1868,(R (R Z7071 u16 16) u80 80),Z1868,Z1868⟩,(R u40 Z2850 40)⟩,⟨⟨Z314,(R (R Z4683 u60 60) u124 124),Z314,Z314⟩,⟨(R u20 Z1214 20),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2183,(R (R Z7452 u16 16) u80 80),Z2183,Z2183⟩,Z3310⟩,⟨⟨(R u76 Z499 76),(R (R Z4865 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u20 Z1415 20),Z6058,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7684 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3595⟩,⟨⟨(R Z772 u80 80),(R (R Z5184 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6554,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4460 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1121,Z5527,Z1121,Z1121⟩,⟨Z1949,(R (R Z7199 u16 16) u80 80),Z1949,Z1949⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u103 Z342 103),Z4761,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),(R Z5720 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,(R (R Z7486 u16 16) u80 80),Z2219,Z2219⟩,Z3353⟩,⟨⟨(R u76 Z544 76),Z5066,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1490 93),(R Z6246 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3649⟩,⟨⟨Z901,Z5236,Z901,Z901⟩,⟨(R Z1759 u102 102),(R (R Z6783 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2616 113),(R Z4013 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z991 20),Z5420,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1821,Z6863,Z1821,Z1821⟩,Z2734⟩,⟨⟨Z247,(R Z4553 u102 102),Z247,Z247⟩,⟨Z1170,(R (R Z5581 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u40 Z2048 40),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u63 Z3018 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4810 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1354 u94 94),(R (R (R Z5808 u60 60) u102 102) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u76 Z2277 76),(R Z7576 u88 88),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3458⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5120,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1567 29),Z6366,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2509 113),Z3732⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1007 20),Z5449,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1847,(R Z6972 u88 88),Z1847,Z1847⟩,(R Z2810 u39 39)⟩,⟨⟨Z287,(R (R (R Z4610 u60 60) u102 102) u124 124),Z287,Z287⟩,⟨(R u20 Z1202 20),(R (R Z5635 u60 60) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2145,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2145,Z2145⟩,(R u63 Z3216 63)⟩,⟨⟨Z476,Z4844,Z476,Z476⟩,⟨Z1388,Z5990,Z1388,Z1388⟩,⟨(R u109 Z2322 109),(R Z7642 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨Z696,(R (R Z5154 u60 60) u124 124),Z696,Z696⟩,⟨(R Z1631 u16 16),(R Z6478 u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u49 Z2528 49),Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4388 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,Z5488,Z1095,Z1095⟩,⟨(R u45 Z1879 45),(R (R Z7081 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u40 Z2859 40)⟩,⟨⟨(R Z325 u39 39),(R (R Z4699 u60 60) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u20 Z1218 20),(R (R Z5690 u60 60) u124 124),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2187,(R (R Z7458 u16 16) u80 80),Z2187,Z2187⟩,Z3320⟩,⟨⟨Z503,(R Z4872 u102 102),Z503,Z503⟩,⟨(R u76 Z1442 76),Z6078,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7748,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5211,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6578,Z1712,Z1712⟩,(R u49 Z2586 49),Z3882⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4494,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1140,Z5538,Z1140,Z1140⟩,⟨(R u103 Z2021 103),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z346 103),Z4769,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1309,(R (R Z5740 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2236,Z7494,Z2236,Z2236⟩,Z3382⟩,⟨⟨(R u76 Z548 76),Z5088,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1496 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2473,Z3671⟩,⟨⟨(R Z931 u84 84),Z5253,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1763 u102 102),(R (R Z6791 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u20 Z2644 20),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4039 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z941 20),(R Z5268 u102 102),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1791 u39 39),(R Z6806 u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2675 u124 124)⟩,⟨⟨(R u76 Z185 76),Z4515,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5553 u102 102),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7342 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u40 Z357 40),(R Z4775 u102 102),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1330,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1330,Z1330⟩,⟨Z2241,(R Z7506 u88 88),Z2241,Z2241⟩,Z3413⟩,⟨⟨Z564,(R Z5093 u102 102),Z564,Z564⟩,⟨(R u29 Z1505 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2486 u80 80) u104 104),Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z996 20),Z5427,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1826,(R (R Z6933 u16 16) u80 80),Z1826,Z1826⟩,(R u126 Z2771 126)⟩,⟨⟨Z262,(R (R Z4577 u60 60) u124 124),Z262,Z262⟩,⟨Z1187,(R Z5599 u102 102),Z1187,Z1187⟩,⟨(R u45 Z2084 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u1 Z420 1),Z4821,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,(R (R Z5854 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2289 u124 124),Z7603,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3465⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5127,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1582 93),Z6398,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2514 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4336 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z5459,Z1042,Z1042⟩,⟨Z1858,Z6992,Z1858,Z1858⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z297 u102 102),Z4655,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u20 Z1207 20),Z5656,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2157,(R (R Z7443 u16 16) u80 80),Z2157,Z2157⟩,Z3264⟩,⟨⟨(R u76 Z488 76),Z4853,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1408,Z6026,Z1408,Z1408⟩,⟨(R u45 Z2330 45),(R Z7659 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3566⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5162 u60 60) u102 102) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6506,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u113 Z2551 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,Z5499,Z1111,Z1111⟩,⟨(R u40 Z1925 40),(R Z7111 u88 88),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2871⟩,⟨⟨Z332,Z4751,Z332,Z332⟩,⟨(R u29 Z1255 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,(R (R Z7472 u16 16) u80 80),Z2198,Z2198⟩,Z3333⟩,⟨⟨Z525,(R (R Z4895 u60 60) u124 124),Z525,Z525⟩,⟨(R u29 Z1470 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u63 (R u45 Z2394 45) 63),Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,Z6724,Z1734,Z1734⟩,(R u113 Z2603 113),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4154 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R Z5281 u102 102),Z980,Z980⟩,⟨Z1800,(R Z6822 u88 88),Z1800,Z1800⟩,(R (R Z2680 u84 84) u124 124)⟩,⟨⟨(R u1 Z213 1),Z4531,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1154,Z5566,Z1154,Z1154⟩,⟨(R u40 Z2041 40),(R (R Z7400 u16 16) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u126 Z2989 126)⟩,⟨⟨Z365,Z4801,Z365,Z365⟩,⟨Z1337,(R (R Z5776 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2247,Z7546,Z2247,Z2247⟩,Z3427⟩,⟨⟨(R u76 Z599 76),Z5104,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1554 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2497 49),Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4239,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1000 20),Z5436,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u40 Z1831 40),(R (R Z6939 u16 16) u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R Z2783 u102 102)⟩,⟨⟨Z267,(R Z4593 u102 102),Z267,Z267⟩,⟨Z1193,(R Z5608 u102 102),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u126 Z3196 126)⟩,⟨⟨(R u65 Z441 65),(R Z4829 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5962,Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z7618,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3519⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5141,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1604 u127 127),Z6422,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2518 113),Z3762⟩⟩,⟨⟨⟨Z87,(R (R Z4358 u60 60) u124 124),Z87,Z87⟩,⟨Z1065,Z5466,Z1065,Z1065⟩,⟨(R Z1865 u104 104),Z7066,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2840⟩,⟨⟨Z302,(R (R Z4664 u60 60) u124 124),Z302,Z302⟩,⟨Z1211,(R (R Z5669 u60 60) u124 124),Z1211,Z1211⟩,⟨Z2178,(R (R Z7448 u16 16) u80 80),Z2178,Z2178⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z496 76),(R Z4859 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1412,Z6046,Z1412,Z1412⟩,⟨(R u45 Z2336 45),(R Z7673 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3591⟩,⟨⟨Z750,(R (R Z5175 u60 60) u124 124),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2555 113),Z3857⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4450,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1118,(R (R Z5518 u60 60) u124 124),Z1118,Z1118⟩,⟨(R u40 Z1937 40),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u103 Z336 103),Z4757,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1281 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,(R (R Z7478 u16 16) u80 80),Z2211,Z2211⟩,Z3347⟩,⟨⟨(R u76 Z541 76),Z5062,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1477 29),Z6182,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2412 109),Z3642⟩,⟨⟨(R u20 Z894 20),Z5230,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1752,(R (R Z6780 u16 16) u80 80),Z1752,Z1752⟩,(R u113 Z2613 113),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4170,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u84 84),(R (R Z5304 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1818,Z6842,Z1818,Z1818⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4542 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,(R (R Z5574 u60 60) u124 124),Z1164,Z1164⟩,⟨(R u40 Z2045 40),(R (R Z7406 u16 16) u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2999⟩,⟨⟨Z380,Z4806,Z380,Z380⟩,⟨Z1348,(R Z5797 u102 102),Z1348,Z1348⟩,⟨Z2270,(R Z7567 u88 88),Z2270,Z2270⟩,Z3454⟩,⟨⟨(R u76 Z606 76),Z5115,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1564 29),(R Z6354 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2506 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4244 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),Z5443,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u40 Z1836 40),(R Z6947 u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u63 Z2796 63)⟩,⟨⟨Z281,(R Z4603 u102 102),Z281,Z281⟩,⟨(R Z1198 u88 88),(R Z5620 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2133,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2133,Z2133⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨Z459,Z4839,Z459,Z459⟩,⟨Z1382,Z5978,Z1382,Z1382⟩,⟨(R u109 Z2318 109),(R Z7637 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3531⟩,⟨⟨(R Z692 u16 16),(R (R Z5145 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1628,(R Z6458 u88 88),Z1628,Z1628⟩,(R u49 Z2524 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4378,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R Z5476 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u104 104),(R (R Z7075 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u40 Z2852 40)⟩,⟨⟨Z317,(R (R Z4684 u60 60) u124 124),Z317,Z317⟩,⟨Z1215,Z5687,Z1215,Z1215⟩,⟨Z2184,(R (R Z7454 u16 16) u80 80),Z2184,Z2184⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u76 Z500 76),(R Z4869 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u20 Z1418 20),Z6062,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2359 109),Z7688,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3596⟩,⟨⟨(R Z773 u80 80),(R (R Z5187 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6562,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2574,Z3875⟩⟩,⟨⟨⟨Z139,Z4471,Z139,Z139⟩,⟨Z1127,(R (R Z5529 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u103 Z2015 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z343,Z4763,Z343,Z343⟩,⟨(R u93 Z1293 93),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2220,(R (R Z7488 u16 16) u80 80),Z2220,Z2220⟩,Z3359⟩,⟨⟨(R u76 Z545 76),Z5067,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1491 93),Z6254,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2435,Z3651⟩,⟨⟨Z926,(R Z5238 u102 102),Z926,Z926⟩,⟨(R Z1760 u102 102),(R (R Z6784 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2617 113),(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4215,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z992 20),Z5421,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1822,Z6873,Z1822,Z1822⟩,Z2750⟩,⟨⟨Z249,(R Z4556 u102 102),Z249,Z249⟩,⟨Z1171,Z5591,Z1171,Z1171⟩,⟨(R u40 Z2049 40),(R (R Z7412 u16 16) u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4815,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1355 u94 94),(R (R (R Z5811 u60 60) u102 102) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2279,(R Z7577 u88 88),Z2279,Z2279⟩,Z3460⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5121,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6378,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2510 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4327,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1008 20),(R (R Z5451 u60 60) u124 124),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1848,(R Z6975 u88 88),Z1848,Z1848⟩,(R u103 Z2816 103)⟩,⟨⟨Z290,(R (R (R Z4611 u60 60) u102 102) u124 124),Z290,Z290⟩,⟨Z1203,(R (R Z5640 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2150,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2150,Z2150⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨Z477,(R (R Z4846 u60 60) u124 124),Z477,Z477⟩,⟨Z1391,Z6002,Z1391,Z1391⟩,⟨(R u109 Z2324 109),(R Z7643 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3542⟩,⟨⟨Z715,(R Z5158 u102 102),Z715,Z715⟩,⟨(R Z1632 u16 16),(R Z6485 u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u49 Z2530 49),Z3822⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4402,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1096,Z5490,Z1096,Z1096⟩,⟨(R u45 Z1880 45),Z7093,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u40 Z2860 40)⟩,⟨⟨Z328,(R (R Z4700 u60 60) u124 124),Z328,Z328⟩,⟨(R u20 Z1219 20),Z5693,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2188,(R (R Z7459 u16 16) u80 80),Z2188,Z2188⟩,Z3321⟩,⟨⟨Z504,(R (R (R Z4873 u60 60) u102 102) u124 124),Z504,Z504⟩,⟨(R u76 Z1445 76),Z6082,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2382,Z7754,Z2382,Z2382⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5213 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6630,Z1723,Z1723⟩,(R u49 Z2587 49),Z3883⟩⟩,⟨⟨⟨Z174,Z4495,Z174,Z174⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5539 u60 60) u124 124),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u103 Z2022 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z347,Z4770,Z347,Z347⟩,⟨Z1310,(R (R Z5744 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2237,Z7495,Z2237,Z2237⟩,Z3384⟩,⟨⟨Z551,Z5089,Z551,Z551⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z6298 u16 16) u80 80),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,(R Z2482 u104 104),Z3672⟩,⟨⟨(R Z932 u84 84),(R (R Z5255 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,(R (R Z6792 u16 16) u80 80),Z1765,Z1765⟩,(R u20 Z2647 20),Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25744 ok25744)
