import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32585 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359067) (lf 107756703318024) (lf 286725)) (node (lf 62125695672361) (lf 1144026468625399884) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308438262509764628) (lf 1144009971320127534) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1657386792662171696) (lf 10402267144) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3154239495) (lf 774711499381112872) (lf 6124994653782087483412) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 1144052852273938499) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 9371909858729212428340) (lf 16980386013) (lf 16980386013)) (node (lf 136905775440055) (lf 2056206) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1335331) (lf 878300895061114926) (lf 9003074039953478221846) (lf 1335331)) (node (lf 4362592303) (lf 7379481350381815316524) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 8855355995265201438784) (lf 15906676901) (lf 15906676901)) (node (lf 1148555360443547838) (lf 1107976778201088038) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 101166412513444) (lf 963870386754863158) (lf 1044943977549987910) (lf 101166412513444)) (node (lf 1477237857281687620) (lf 9298122878036193493036) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 62129722662989) (lf 9371954907919625748556) (lf 62129722662989) (lf 62129722662989)) (node (lf 3457327) (lf 138004682965102) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3309923) (lf 1062958370958917640) (lf 1597579)) (node (lf 12282388627) (lf 123151745450051) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 7084369478396991160372) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867123) (lf 2056200) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5704425491) (lf 963862690173468712) (lf 1044916484390125588) (lf 5704425491)) (node (lf 1116998273120780468) (lf 6641611585233067819048) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17114587351) (lf 900819986669961270) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988264583272) (lf 1130531059751780372) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88255274414894044026257412) (lf 107214061338670) (lf 9002902910864219226148) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 8855247897879028072492) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 9150593972437638709312) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 138004682096688) (lf 3383707) (lf 3383707))) (node (node (lf 59926403964941) (lf 900827140743299136) (lf 1062968272469459012) (lf 59926403964941)) (node (lf 15772262603) (lf 810743596075876398) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 1144037459110920270) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408183) (lf 1071986464089030764) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3178869) (lf 118757188075532) (lf 13221666949)) (node (lf 134702859493557) (lf 1080981571400237142) (lf 134702859493557) (lf 134702859493557)) (node (lf 761939) (lf 9298023803242437673012) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 14496784396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 450583) (lf 878300894926897196) (lf 9003074038853966594068) (lf 450583)) (node (lf 1548443) (lf 7379517376979811090472) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 1008906378532208694) (lf 1892581) (lf 1892581)) (node (lf 1121531563521802424) (lf 1130534358420930582) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 56628003266567) (lf 878301994975412276) (lf 107763280150566) (lf 56628003266567)) (node (lf 1630403) (lf 7896071249239915102252) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 963880277192114248) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490073) (lf 2056376) (lf 3490073) (lf 3490073))) (node (node (lf 129754989961380) (lf 1135012667535679552) (lf 1071984269159415912) (lf 129754989961380)) (node (lf 43435743043599) (lf 9297978763947629002798) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856897071) (lf 1144050653250650196) (lf 62129856897071) (lf 62129856897071)) (node (lf 3178821) (lf 3221340168) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 11006148622) (lf 13356032135)) (node (lf 11437512780695877238806) (lf 1144037461594194016) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056403) (lf 9371864822732938641460) (lf 2056403) (lf 2056403)) (node (lf 69827109511255) (lf 137999849668622) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 18790662152) (lf 963864889196724268) (lf 1071939182068629526) (lf 18790662152)) (node (lf 532541) (lf 1144006672785195048) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 9371954895824997842998) (lf 7315726437) (lf 7315726437)) (node (lf 114852565098911132447113276) (lf 16845668388) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486322024707295297670) (lf 1008905279020490804) (lf 13153894448) (lf 8486322024707295297670)) (node (lf 1630279) (lf 8855355984270085161004) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 112155823816780) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227941) (lf 118760544624710) (lf 3227941) (lf 3227941))) (node (node (lf 91277957943850287122169870) (lf 112163272900684) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1974497) (lf 918829987132964910) (lf 1974497) (lf 1974497)) (node (lf 140203773485231) (lf 9372081019704308629600) (lf 140203773485231) (lf 140203773485231)) (node (lf 3490125) (lf 10066509832) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 393224) (lf 77978150488493595035746308)) (node (lf 11216124826914795126824) (lf 117658683621454) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12617996332616565440534) (lf 9298122879135705120814) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16175194345) (lf 138001863180296) (lf 16175194345) (lf 16175194345))) (node (node (lf 1543675923) (lf 878297596123529256) (lf 82473304375316) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 6715389554328785485864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 9371954894725486215220) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323415) (lf 738671711003901972) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 417827) (lf 864786796906020910) (lf 828753601907441700) (lf 417827)) (node (lf 516151) (lf 8264925065921484406828) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1008911876090347584) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 12349300784) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 1008906378532118582) (lf 1769656) (lf 1400875)) (node (lf 119310502125765) (lf 9298167914032467279916) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792429645) (lf 9372081008709192351820) (lf 68726792429645) (lf 68726792429645)) (node (lf 3244337) (lf 1769595) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3309929) (lf 129756868476936) (lf 1089541)) (node (lf 64324987412517) (lf 131954482479188) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076770979996205891734) (lf 7896026217641687826484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 64329148440629) (lf 81372115009548) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5704687637) (lf 1080956277062172707) (lf 118759605043220) (lf 5704687637)) (node (lf 516157) (lf 7527055300772736909352) (lf 516157) (lf 516157)) (node (lf 193520556818524) (lf 9298059833138968330294) (lf 193520556818524) (lf 193520556818524)) (node (lf 206716307144808) (lf 1107970730417373204) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 99517145063557) (lf 1008913530592428078) (lf 127554355527716) (lf 99517145063557)) (node (lf 1441187619047702576) (lf 7527091331768779194412) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 9298239982621621616704) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 2056240) (lf 3293449) (lf 3293449))) (node (node (lf 59926403915789) (lf 105558351306816) (lf 127556503011396) (lf 59926403915789)) (node (lf 42336231399437) (lf 9150395804158429397038) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 1135043453861691470) (lf 130307497500845) (lf 130307497500845)) (node (lf 3391803) (lf 16846258284) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 91262686642188) (lf 1006706695)) (node (lf 134702322458773) (lf 1135024762163740739) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007711) (lf 900818887158333492) (lf 1007711) (lf 1007711)) (node (lf 139104664461493) (lf 129752774836236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659603) (lf 864785690951942188) (lf 828752501456273430) (lf 5838659603)) (node (lf 1564827) (lf 9297978760649094119464) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 1144014369366589494) (lf 1876131) (lf 1876131)) (node (lf 2056315) (lf 16845553686) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952352403462) (lf 900827139937992756) (lf 1071975469710950438) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 9371810775139363586092) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803303) (lf 1135017065582329928) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440925) (lf 138003206406212) (lf 3440925) (lf 3440925))) (node (node (lf 34637904994343) (lf 1144021520621748288) (lf 1099008065946943596) (lf 34637904994343)) (node (lf 12322920488879339946054) (lf 864786791604420654) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826438324303) (lf 9298167937122211463254) (lf 69826438324303) (lf 69826438324303)) (node (lf 3293509) (lf 675621309442588680) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205152082650513412) (lf 3359103) (lf 135247849455630) (lf 9740205152082650513412)) (node (lf 105015777091751) (lf 1117024659922944112) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956932425629850) (lf 1080962874132250676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260759) (lf 107762541953038) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 156134677839884) (lf 1008913530458210348) (lf 1044936278686892054) (lf 156134677839884)) (node (lf 8389107765) (lf 1144006672785244200) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 9372062982216054931510) (lf 7852630117) (lf 7852630117)) (node (lf 1139548160517701820) (lf 138001058676774) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 57727112241189) (lf 1135006073083625524) (lf 127557845188656) (lf 57727112241189)) (node (lf 98531217821735768159698950) (lf 1008900880974069804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 1135019264605536332) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 1130533262130511942) (lf 3211559) (lf 3211559))) (node (node (lf 1071961176664260774) (lf 1008918477656555596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 9298077843139431333934) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1080995317913796782) (lf 10402881550) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3457359) (lf 118758261948424) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 127555697704968) (lf 1335429)) (node (lf 1466419) (lf 131954482479182) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 9298167915131978907694) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679251) (lf 138004279394312) (lf 7852679251) (lf 7852679251))) (node (node (lf 10109185075051545919507) (lf 864783498371137576) (lf 8707601874500905631764) (lf 10109185075051545919507)) (node (lf 106115288719529) (lf 774711500119310376) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054863) (lf 9372080995515052818484) (lf 6376054863) (lf 6376054863)) (node (lf 9372063017957968363734) (lf 81372115238932) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1466531) (lf 900815593925050414) (lf 118758262046756) (lf 1466531)) (node (lf 1040447) (lf 9371729710346070769708) (lf 1040447) (lf 1040447)) (node (lf 7047274535) (lf 1080969471202066496) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 108862053597232) (lf 3293443) (lf 3293443))) (node (node (lf 11745468587) (lf 1116992774085738550) (lf 15973417070) (lf 11745468587)) (node (lf 128107668906183) (lf 9372026947921477763116) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091627) (lf 139646433132622) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 1071984265065775208) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 15570108424) (lf 4630585349)) (node (lf 11363716799950764785700) (lf 138546787287107) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 136903762043081) (lf 9297978767246163886132) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528306044981) (lf 91269867290636) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10000416900) (lf 1134999476013858856) (lf 972885281584218132) (lf 10000416900)) (node (lf 516147) (lf 8264925063722461151272) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 7896125297933001785398) (lf 1843423) (lf 1843423)) (node (lf 136905775456441) (lf 85222217875478) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6641602578041397330052) (lf 1116988376039227438) (lf 101166210220070) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 8264961094718503436332) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 8265060189303468556360) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 14497022107) (lf 3244301) (lf 3244301))) (node (node (lf 90673421238057828838834188) (lf 107215269298240) (lf 1071975471858434118) (lf 90673421238057828838834188)) (node (lf 12249052438445024641036) (lf 7379517380278345973806) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8855504637150434525356) (lf 1080981565829988436) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3350935) (lf 15973179502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 13153894412) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 1080987063388209219) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 9298059832039456702516) (lf 1810635) (lf 1810635)) (node (lf 1117027414004498612) (lf 138005084798988) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 100065692762246) (lf 900827139401121836) (lf 828753600967917590) (lf 100065692762246)) (node (lf 2056371) (lf 7896107275837910876200) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 8265105215404137693238) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 882795697320525860) (lf 2072827) (lf 2072827))) (node (node (lf 127005875314855) (lf 98966985883700) (lf 14497022000) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 8855446071655795523656) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359007) (lf 1130533261996294212) (lf 3359007) (lf 3359007))) (node (node (lf 61026184060943) (lf 109964249694280) (lf 129757942218856) (lf 61026184060943)) (node (lf 16174915785) (lf 7527172397661583638574) (lf 16174915785) (lf 16174915785)) (node (lf 69826438291503) (lf 9298276023513268551766) (lf 69826438291503) (lf 69826438291503)) (node (lf 3227975) (lf 118757188075528) (lf 3227975) (lf 3227975)))) (node (node (node (lf 111062084173963) (lf 3473791) (lf 1062957271447273486) (lf 111062084173963)) (node (lf 135802102669463) (lf 1135039058432458864) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 1008905279020630068) (lf 8389402717) (lf 8389402717)) (node (lf 113039213249465437307715638) (lf 14496784398) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1279072875734794252) (lf 1116999921515298860) (lf 12349259798) (lf 1279072875734794252)) (node (lf 12953559221) (lf 8855446054063609479208) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 900825484228100160) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544902529118) (lf 138003206160422) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26940786647049) (lf 864791194952532022) (lf 15570108464) (lf 26940786647049)) (node (lf 1035937878814244998) (lf 1144008871808450604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943819) (lf 1080976068271833164) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 1130538759688732742) (lf 3326247) (lf 3326247))) (node (node (lf 1071961176664260774) (lf 1080976073842098252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 1080959575597367342) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974385) (lf 10401988616) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 11006148616) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1062957271447273480) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 139651063988302) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441649815) (lf 9372026949020989390894) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 138004682096648) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 918826693899681832) (lf 9002758786880050085908) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 8855211866882985787432) (lf 136902151184565) (lf 136902151184565)) (node (lf 778319) (lf 8265006136212335362102) (lf 778319) (lf 778319)) (node (lf 9372063017957162926262) (lf 882790749048438804) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 55528357437477) (lf 918841538044854318) (lf 12349374500) (lf 55528357437477)) (node (lf 12819292335) (lf 810742496161595436) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 9150548936441364922432) (lf 7986798663) (lf 7986798663)) (node (lf 3449251) (lf 138004279394352) (lf 3449251) (lf 3449251))) (node (node (lf 15772016811) (lf 1144014371850010678) (lf 8707755023276515573828) (lf 15772016811)) (node (lf 15638143177) (lf 7084360467899201519662) (lf 15638143177) (lf 15638143177)) (node (lf 130307900154029) (lf 1144031961552699470) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473717) (lf 1108013062084804712) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 15972810760) (lf 2483200005)) (node (lf 134702591025331) (lf 1008923970718318659) (lf 134702591025331) (lf 134702591025331)) (node (lf 136354476007638) (lf 864790090139303988) (lf 136354476007638) (lf 136354476007638)) (node (lf 112434676557187077582389332) (lf 16845832204) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12080816260) (lf 783720904101576748) (lf 1071975468502990868) (lf 12080816260)) (node (lf 11585104751533025017898) (lf 810740297540993064) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843417) (lf 9298077847537477845046) (lf 1843417) (lf 1843417)) (node (lf 136905641107641) (lf 138003206029334) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8412526040113556504708) (lf 1144009971319816227) (lf 118759605190694) (lf 8412526040113556504708)) (node (lf 581699) (lf 9371765739143089799212) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 109956800561224) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 138004548485228) (lf 3375385) (lf 3375385))) (node (node (lf 103365704237220) (lf 1080969474624847936) (lf 127556637229126) (lf 103365704237220)) (node (lf 12249124504285601103884) (lf 7896026214343152943150) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 1144037459110920276) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 16846340214) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 15838576652) (lf 4764917767)) (node (lf 65424633258007) (lf 1135030262339436640) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827019) (lf 7896125296833490157620) (lf 1827019) (lf 1827019)) (node (lf 69827109511283) (lf 85222083428366) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 117659959222406) (lf 94563235029036) (lf 9076545764274534137878) (lf 117659959222406)) (node (lf 9224227824150015983770) (lf 8265060171711282511912) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 9371909859828724056118) (lf 1990851) (lf 1990851)) (node (lf 2072701) (lf 1044925283906158628) (lf 2072701) (lf 2072701))) (node (node (lf 6715398561535624495238) (lf 963869287243235380) (lf 1507376) (lf 6715398561535624495238)) (node (lf 918844288368394372) (lf 918828887218683948) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789159081) (lf 9298239987019668127816) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490079) (lf 1130538759554515012) (lf 3490079) (lf 3490079))) (node (node (lf 61026049777679) (lf 1080973869248479267) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974477) (lf 8855337970971087274030) (lf 1974477) (lf 1974477)) (node (lf 132507192090799) (lf 9298240000213807661152) (lf 132507192090799) (lf 132507192090799)) (node (lf 3457353) (lf 101165136265224) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5167751181) (lf 100066497421366) (lf 15838576654) (lf 5167751181)) (node (lf 105015642742935) (lf 1135043456478969976) (lf 105015642742935) (lf 105015642742935)) (node (lf 761941) (lf 1144013269855010868) (lf 761941) (lf 761941)) (node (lf 140204444672231) (lf 130852286480398) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 157236471513102) (lf 1144008874291871788) (lf 1108004265656238102) (lf 157236471513102)) (node (lf 16980091061) (lf 9298239969427482083368) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 9150485886046581620800) (lf 15638241477) (lf 15638241477)) (node (lf 115457101795695841518534718) (lf 1071947981182058534) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101716168335525) (lf 100060793061411) (lf 891820490707484740) (lf 101716168335525)) (node (lf 57729259987013) (lf 1144008871808499756) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930667) (lf 9150548943038434689100) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457325) (lf 127557845606504) (lf 3457325) (lf 3457325))) (node (node (lf 35737416622121) (lf 1135019264605519939) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200348022960848916) (lf 1008901980485746734) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129722695729) (lf 137998775795720) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424597) (lf 118758396182536) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 108856349163528) (lf 548869)) (node (lf 62126769446957) (lf 10939433038) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 8265105211006091182126) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138928) (lf 16844718088) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5301723143) (lf 783718697226534947) (lf 675621311187435540) (lf 5301723143)) (node (lf 9076653869361651925142) (lf 1144052856904466556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 8855446060660679245876) (lf 16980353229) (lf 16980353229)) (node (lf 136905775308983) (lf 698140415546802196) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 303139) (lf 819750793317302307) (lf 129752439291926) (lf 303139)) (node (lf 532543) (lf 7527055302971760164908) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 9298077853035035983936) (lf 16443547845) (lf 16443547845)) (node (lf 1148555359906676926) (lf 1130538757541249062) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127554691580068) (lf 963877534855512118) (lf 1062958376059502662) (lf 127554691580068)) (node (lf 1477220814650114056) (lf 9371909854331165917228) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68727060930637) (lf 9150666036628746534988) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506479) (lf 138005085618292) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3342691) (lf 1098987168514752520) (lf 1335443)) (node (lf 16308953267) (lf 123158389325908) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 7527091336166825705524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306159701) (lf 10401988620) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 172037) (lf 1008898681950502947) (lf 1098959680723877908) (lf 172037)) (node (lf 1116994424628740264) (lf 6715398561528040243240) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1843297) (lf 7896107283534492270646) (lf 1843297) (lf 1843297)) (node (lf 206716307161204) (lf 1130533258775068692) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 99517413531813) (lf 963865988708352046) (lf 1044953871812460580) (lf 99517413531813)) (node (lf 1441187619047702576) (lf 9297969755648862617644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 9298167925027583557696) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 138005084799024) (lf 3178761) (lf 3178761))) (node (node (lf 26941055082509) (lf 918839882200670272) (lf 1071975471724216388) (lf 26941055082509)) (node (lf 15772246155) (lf 7896017207143898185774) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 1117024657037197390) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424567) (lf 1130534364192292972) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3195253) (lf 1062930883167813644) (lf 13221798021)) (node (lf 101716973625493) (lf 1117010366271782998) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 9371810779537410097204) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 16846094348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 712727) (lf 819749701120606252) (lf 129752305074196) (lf 712727)) (node (lf 2056381) (lf 819747496393097256) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 1080963973643878454) (lf 1925349) (lf 1925349)) (node (lf 9187586568371679461560) (lf 1107970730551590934) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88858040197222780681601030) (lf 864790095440904244) (lf 8560181054193896308774) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 8265006130714777223212) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 1008916274136907848) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522841) (lf 891820488761327684) (lf 3522841) (lf 3522841))) (node (node (lf 1433647) (lf 1135014321366990912) (lf 1099005866923688040) (lf 1433647)) (node (lf 61028197556239) (lf 9371765740242601426990) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 1144052852273938516) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195205) (lf 107756703039496) (lf 3195205) (lf 3195205)))) (node (node (node (lf 108862792450183) (lf 3473789) (lf 118758396182542) (lf 108862792450183)) (node (lf 11437512784544503480342) (lf 1144037459110920259) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728667) (lf 98961684283444) (lf 1728667) (lf 1728667)) (node (lf 69827109511223) (lf 10402267150) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 18790645768) (lf 1008900880973791267) (lf 1107967979624464406) (lf 18790645768)) (node (lf 8389140541) (lf 1008898681950863400) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 9298239977124063477814) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703836) (lf 91269867372582) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1384489) (lf 1008913530995081268) (lf 118760543928368) (lf 1384489)) (node (lf 47834058006599) (lf 9150503889449974857772) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150634525732254580904) (lf 1008918473160114252) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309861) (lf 138003206422598) (lf 3309861) (lf 3309861))) (node (node (lf 91277957943850287122137102) (lf 112161125466188) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131956429390024) (lf 8265060175009817395246) (lf 131956429390024) (lf 131956429390024)) (node (lf 140203773452463) (lf 9298276037806919712880) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539277) (lf 747687700647411720) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 107764488110088) (lf 1106053)) (node (lf 11216124835161333678124) (lf 117660831105102) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856248672278) (lf 9371909855430677545006) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175177961) (lf 108862053597192) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570207763) (lf 810740302842593320) (lf 738671705970737172) (lf 5570207763)) (node (lf 106115288719541) (lf 7084324435803647606824) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338127) (lf 9298239976024551850036) (lf 6510338127) (lf 6510338127)) (node (lf 140204310323383) (lf 747682760227078164) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 864786790463569966) (lf 972868789983297572) (lf 1351843)) (node (lf 8523341879) (lf 8855220876281263800364) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 1080969471202017344) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 16845832240) (lf 3195139) (lf 3195139))) (node (node (lf 3154485291) (lf 1008913531129298998) (lf 1062977067757174888) (lf 3154485291)) (node (lf 128106595147973) (lf 9371954890327439704108) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429613) (lf 123151745450062) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309873) (lf 2056408) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3342697) (lf 130856380121096) (lf 872488965)) (node (lf 64324987412501) (lf 136350381572180) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 8264961099116549947444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867109) (lf 137998641561612) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3556941829) (lf 1080956280485314600) (lf 1062950677062189076) (lf 3556941829)) (node (lf 499763) (lf 783718699374067752) (lf 499763) (lf 499763)) (node (lf 193520556818524) (lf 9371846809433940754486) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775554793) (lf 16845537300) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229469349) (lf 1080959579020197934) (lf 9003074047650059616292) (lf 125906229469349)) (node (lf 175926223028272) (lf 819749695416352812) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 9372081002112122585152) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 107764488822852) (lf 3326217) (lf 3326217))) (node (node (lf 90673421238059478307651620) (lf 107215269249088) (lf 129755526299716) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 9297969756748374245422) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 1144050653250650190) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440955) (lf 1130537662861443182) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543577607) (lf 3277175) (lf 14495907852) (lf 1543577607)) (node (lf 6936804533563976614036) (lf 1144031964036055126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844770111562) (lf 7896107282434980642868) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1135043461982863588) (lf 130852286480396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 878307491996762156) (lf 972867689532129302) (lf 5838921751)) (node (lf 2056383) (lf 864783492666884136) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 1008906378532257846) (lf 1925351) (lf 1925351)) (node (lf 1024123) (lf 747687708499165220) (lf 1024123) (lf 1024123))) (node (node (lf 100617059377319) (lf 918833290969448500) (lf 14496874534) (lf 100617059377319)) (node (lf 55531042086981) (lf 7527172396562072010796) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803301) (lf 1144024264971288648) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473693) (lf 1044942876092203076) (lf 3473693) (lf 3473693))) (node (node (lf 26941189316623) (lf 918844288233209928) (lf 15839461484) (lf 26941189316623)) (node (lf 12322848423038629232654) (lf 8265006131814288850990) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826438324271) (lf 9371954913417183887446) (lf 69826438324271) (lf 69826438324271)) (node (lf 3342661) (lf 738671705165299720) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 393230) (lf 1006739467)) (node (lf 135802505339063) (lf 1117024657037197379) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 1135006070466002996) (lf 1810525) (lf 1810525)) (node (lf 69826975162455) (lf 138001863180302) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 156136825323532) (lf 1080958479508570156) (lf 1062950677196406806) (lf 156136825323532)) (node (lf 499757) (lf 8265105207707556298792) (lf 499757) (lf 499757)) (node (lf 7315693637) (lf 9372080996614564446262) (lf 7315693637) (lf 7315693637)) (node (lf 9335178535360133824700) (lf 882796796832153638) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786663433) (lf 1135006070465912884) (lf 129756868476976) (lf 26940786663433)) (node (lf 127008023044231) (lf 1080958476085739564) (lf 127008023044231) (lf 127008023044231)) (node (lf 109412288176133265261412394) (lf 1144026463994495052) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227943) (lf 1071965573368102982) (lf 3227943) (lf 3227943))) (node (node (lf 130853629149350) (lf 1008918473160097859) (lf 130853629149350) (lf 130853629149350)) (node (lf 16309215443) (lf 9371864819434403758126) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374702) (lf 1269883) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3539279) (lf 1062939679260966920) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 129754720993288) (lf 1597573)) (node (lf 3691421747) (lf 138549404860494) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 9371954891426951331886) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896979) (lf 129752774836232) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 864783491928686632) (lf 9002749779680795328532) (lf 10134659219)) (node (lf 136902151184567) (lf 774711500521963560) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523604055) (lf 7379562420672666271798) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363702) (lf 137998641790996) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351717) (lf 900815587818102830) (lf 11006246948) (lf 1351717)) (node (lf 12953575607) (lf 6715425585324827770924) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 1135012667535818816) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 138001997414448) (lf 3318163) (lf 3318163))) (node (node (lf 11611234443) (lf 1135007172595253302) (lf 16376070260) (lf 11611234443)) (node (lf 14564270277) (lf 9372062976718496792620) (lf 14564270277) (lf 14564270277)) (node (lf 132507057873069) (lf 1008923970718318670) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375413) (lf 1130534363923857512) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1099008059235991560) (lf 1409392645)) (node (lf 11363716799950764785684) (lf 138551552344148) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136904298930377) (lf 9371765743541136310324) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528305913909) (lf 10402267148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12080816274) (lf 1134999473396146216) (lf 107762072190996) (lf 12080816274)) (node (lf 516139) (lf 8855220874082240544808) (lf 516139) (lf 516139)) (node (lf 15101305049) (lf 8265060179407863906358) (lf 15101305049) (lf 15101305049)) (node (lf 136905775325369) (lf 882790749182656534) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8412526040113757855906) (lf 1135002774548742190) (lf 118758396264486) (lf 8412526040113757855906)) (node (lf 106115624304824) (lf 8855256905078282829868) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870068535266164902) (lf 9150503904843137646664) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162383) (lf 127555698122856) (lf 3162383) (lf 3162383))) (node (node (lf 90673421238059478307602444) (lf 963875879145463872) (lf 1098997069622706246) (lf 90673421238059478307602444)) (node (lf 12249124496039062568972) (lf 7527091332868290822190) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298240007368015970476) (lf 1080987063388209236) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375425) (lf 16846274670) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 129756868476940) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 1080987068958376032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 9371846808334429126708) (lf 2056413) (lf 2056413)) (node (lf 1135041812513980596) (lf 138005219033100) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117657878806662) (lf 918828892922937388) (lf 7305658333195195957270) (lf 117657878806662)) (node (lf 1400987) (lf 8265042157312772997160) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 8855401025763917086774) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 891802896575283236) (lf 2089211) (lf 2089211))) (node (node (lf 127004935774343) (lf 107214463942708) (lf 127555697705008) (lf 127004935774343)) (node (lf 97926681115941660810297348) (lf 8855337969871575646252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 9150593976835685220424) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408159) (lf 1071964473856475204) (lf 3408159) (lf 3408159))) (node (node (lf 25841409253391) (lf 963880284506996808) (lf 130857453863016) (lf 25841409253391)) (node (lf 1679561) (lf 900815588220796974) (lf 1679561) (lf 1679561)) (node (lf 69826438094895) (lf 9372062999808240975958) (lf 69826438094895) (lf 69826438094895)) (node (lf 3293511) (lf 1062930883167813640) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5167489035) (lf 3506559) (lf 13153894414) (lf 5167489035)) (node (lf 100617327796375) (lf 1135039060579942512) (lf 100617327796375) (lf 100617327796375)) (node (lf 794717) (lf 1080962874132299828) (lf 794717) (lf 794717)) (node (lf 140204444672243) (lf 127553751547918) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 157234323701774) (lf 1135001675037114412) (lf 8781532967083465801750) (lf 157234323701774)) (node (lf 12953559213) (lf 9150593959243499175976) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 7896107289032050409536) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902529086) (lf 1044926383417786406) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57727649128485) (lf 864791188510081078) (lf 15838576688) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 1008900880974118956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 1144026463994544204) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 13288824902) (lf 3162411) (lf 3162411))) (node (node (lf 26941189365801) (lf 1117004868713644108) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135158293) (lf 1116988373153202222) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946281) (lf 16844439560) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342675) (lf 101166210138120) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1071964470836232200) (lf 1597575)) (node (lf 12282405043) (lf 117653516222531) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 9298276001523035996206) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 138005084798984) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 92369916117032) (lf 101165002260500) (lf 1220629)) (node (lf 136901614280873) (lf 9150359772062875484200) (lf 136901614280873) (lf 136901614280873)) (node (lf 1040479) (lf 9298023804341949300790) (lf 1040479) (lf 1040479)) (node (lf 9372058511608756486326) (lf 891797948303196180) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88253503491431971867082756) (lf 95662746484771) (lf 972885282657959972) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 810742496564248620) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 9298122889031309770816) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 129752774836272) (lf 3482023) (lf 3482023))) (node (node (lf 1417261) (lf 1144021519950659638) (lf 8781541999571487998020) (lf 1417261)) (node (lf 1044953874296258756) (lf 7379508373079091216430) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091621) (lf 1080987063388209230) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506485) (lf 1130538761970434152) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 738671705165299724) (lf 4630683653)) (node (lf 134702322573477) (lf 1008923977362178134) (lf 134702322573477) (lf 134702322573477)) (node (lf 1117015867454570696) (lf 7896071253637961613364) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434528969722038816768052) (lf 107762541953036) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 878297596391964716) (lf 1098997066267262996) (lf 1237015)) (node (lf 1564861) (lf 8264952085320225423400) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 9371864823832450269238) (lf 843877) (lf 843877)) (node (lf 136904835801273) (lf 1044920335768289302) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1368103) (lf 1144009973803499566) (lf 1044936279760633894) (lf 1368103)) (node (lf 614467) (lf 7379562415175108132908) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 1008916274136858696) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408153) (lf 130854233006190) (lf 3408153) (lf 3408153))) (node (node (lf 1062952877763674276) (lf 1080969471201927232) (lf 129755660517446) (lf 1062952877763674276)) (node (lf 15906480325) (lf 8264961095818015064110) (lf 15906480325) (lf 15906480325)) (node (lf 62129856929871) (lf 1117024657037197396) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506497) (lf 3221323784) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 15972810764) (lf 4765048839)) (node (lf 65424633159703) (lf 1135030259721961539) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 8265060178308352278580) (lf 2056415) (lf 2056415)) (node (lf 66528440377431) (lf 85222217662478) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1543675913) (lf 107213927071788) (lf 91269531746326) (lf 1543675913)) (node (lf 1548349) (lf 9298077839840896450600) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 8855446061760190873654) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347516) (lf 1062939682415673380) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8486322024707362447522) (lf 963869282075697204) (lf 891820483057057840) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 918828887621337132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835670185) (lf 9372026963314640552008) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522847) (lf 13154607172) (lf 3522847) (lf 3522847))) (node (node (lf 91276186993368266130636814) (lf 1080973874818842696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16175079625) (lf 9298059828740921819182) (lf 16175079625) (lf 16175079625)) (node (lf 140203907735783) (lf 9372026976508780085344) (lf 140203907735783) (lf 140203907735783)) (node (lf 3375437) (lf 891795194289242120) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9887797121270128132100) (lf 131954482479139) (lf 15972810766) (lf 9887797121270128132100)) (node (lf 135802505322663) (lf 1135043458626453624) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369933) (lf 8265105214304626065460) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672215) (lf 138004682096654) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1288081174635397134) (lf 1144021519279570988) (lf 14496743446) (lf 1288081174635397134)) (node (lf 16980091053) (lf 9372026945722454507560) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 9298059838636526469184) (lf 15638241445) (lf 15638241445)) (node (lf 140204310388927) (lf 1130534359494672422) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128104447402149) (lf 107214598160438) (lf 1044942878038360132) (lf 128104447402149)) (node (lf 40136939708425) (lf 8265105209906579554348) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712141) (lf 8855446073854818779212) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506477) (lf 138004280311912) (lf 3506477) (lf 3506477))) (node (node (lf 62125695688745) (lf 1135019269370642508) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308438262509879316) (lf 1080959575597416494) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1657386792662171752) (lf 90170355646472) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539285) (lf 1098969576328445960) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548871) (lf 3473755) (lf 14495907848) (lf 548871)) (node (lf 62126769446953) (lf 13086916686) (lf 62126769446953) (lf 62126769446953)) (node (lf 65426781003799) (lf 8855401021365870575662) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192107241) (lf 16845832200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 783718705078321192) (lf 828744804740546580) (lf 5301985295)) (node (lf 9076626847213796245654) (lf 6420241649148895789096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 138553499295948) (lf 9150593965840568942644) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310421719) (lf 675621316220600340) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 819750800632234030) (lf 9003083047152732979222) (lf 319523)) (node (lf 8523358271) (lf 783720898397323308) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 105558754050112) (lf 16443547813) (lf 16443547813)) (node (lf 9408965512754617893054) (lf 11141341222) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127555698237606) (lf 1008906378532012067) (lf 127557845844072) (lf 127555698237606)) (node (lf 1477237857281671176) (lf 8855446056262632734764) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 68727060930605) (lf 9372026965513663807564) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178801) (lf 135254427000950) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3178857) (lf 13288128520) (lf 1597587)) (node (lf 8929043885775664726162) (lf 131952334995540) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 819754093462863924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415253) (lf 16844439564) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 434197) (lf 1008898686447255592) (lf 9932505108) (lf 434197)) (node (lf 1116998273120780456) (lf 7084333443002902364200) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 193520556818524) (lf 8265042165009354391606) (lf 193520556818524) (lf 193520556818524)) (node (lf 1693419988264583272) (lf 1071941933398343700) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95119098552453) (lf 1008901984982138926) (lf 1062968270321975332) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 9371756731943835041836) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257831) (lf 9371954901322555981888) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 138005219033136) (lf 3211529) (lf 3211529))) (node (node (lf 59926672416805) (lf 918841539252813888) (lf 1098997069488488516) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 8264952088618760306734) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 1135039055815114830) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506487) (lf 1130537662727225452) (lf 3506487) (lf 3506487)))) (node (node (node (lf 107763146588293) (lf 3277173) (lf 90163174998028) (lf 107763146588293)) (node (lf 134702591025317) (lf 1117010363385823299) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007709) (lf 7527172400960118521908) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 127553751547916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838921751) (lf 878301994438541356) (lf 130851816718356) (lf 5838921751)) (node (lf 1564851) (lf 819747496795750440) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 1116992771199713334) (lf 1990885) (lf 1990885)) (node (lf 1121531562716496056) (lf 10403102742) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88859811084653856798556166) (lf 864790088998453300) (lf 1044953871946678310) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 8855301941074556616748) (lf 1728707) (lf 1728707)) (node (lf 108807751456828358694338600) (lf 1080973869248577608) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375389) (lf 1130512371275055172) (lf 3375389) (lf 3375389))) (node (node (lf 26941189349415) (lf 1144019869408149568) (lf 15571026024) (lf 26941189349415)) (node (lf 52232104501263) (lf 7379562416274619760686) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826572574767) (lf 8855446079352376918102) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227973) (lf 14495629320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2751537157) (lf 3506557) (lf 11140382734) (lf 2751537157)) (node (lf 101717107957927) (lf 1144037463741677664) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 963869282075787316) (lf 2056395) (lf 2056395)) (node (lf 66528440279095) (lf 16844718094) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1269907) (lf 1008900885470511148) (lf 10066722838) (lf 1269907)) (node (lf 4094074925) (lf 1080956277062533160) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 9372026953419035902006) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703804) (lf 137999849750566) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 26940786663461) (lf 1116991674574110772) (lf 1044943972181000240) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 9371864818334892130348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579047833768) (lf 1080976068271784012) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326245) (lf 1044943975603830854) (lf 3326245) (lf 3326245))) (node (node (lf 131403384971431) (lf 112155823800387) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 8855355985369596788782) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374758) (lf 9372081028500401651824) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3359055) (lf 101166075904008) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 108863999754248) (lf 1138821)) (node (lf 11216124835161333678120) (lf 123151745400899) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12618104419007622332438) (lf 8855446057362144362542) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132507124990184) (lf 16846094344) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3422740499) (lf 819747494782369827) (lf 828752501322055700) (lf 3422740499)) (node (lf 101717107974313) (lf 7379472340983537303592) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523620447) (lf 9372026952319524274228) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 1130494775867523092) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 878307492130979886) (lf 91270471270436) (lf 1368227)) (node (lf 516143) (lf 9150368781461153497132) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 963875879145603136) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 107762541953072) (lf 3219847) (lf 3219847))) (node (node (lf 7181033515) (lf 1080963977066709046) (lf 15570763880) (lf 7181033515)) (node (lf 14564270279) (lf 9150666019036560490540) (lf 14564270279) (lf 14564270279)) (node (lf 68726792233005) (lf 131948912214094) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 1062977065811017832) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 134154915053576) (lf 1409359877)) (node (lf 64324987297813) (lf 136347495596099) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 8855256909476329340980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867093) (lf 85222217662476) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704687637) (lf 1080971124227833896) (lf 1071957876316946452) (lf 5704687637)) (node (lf 499755) (lf 783718699776720936) (lf 499755) (lf 499755)) (node (lf 23623114846) (lf 918834384776822838) (lf 23623114846) (lf 23623114846)) (node (lf 136905775554745) (lf 738675561106538518) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99517413499013) (lf 1080959575597277230) (lf 129753378816036) (lf 99517413499013)) (node (lf 175926223011888) (lf 819749695819005996) (lf 175926223011888) (lf 175926223011888)) (node (lf 16577781959) (lf 918844280381472840) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 138001864130628) (lf 3178765) (lf 3178765))) (node (node (lf 90673421184014633310388236) (lf 105564055699520) (lf 1044953874094161990) (lf 90673421184014633310388236)) (node (lf 59928551661581) (lf 9371756733043346669614) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 1144052852273938510) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506491) (lf 1108016360619688046) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3342711) (lf 129749620228108) (lf 2617319431)) (node (lf 9002857885867424759972) (lf 1080987063388209187) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 8265042163909842763828) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 138004682096652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118209782145171) (lf 900814488306286627) (lf 9076536757075279380502) (lf 118209782145171)) (node (lf 1466539) (lf 864783493069537320) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 1080963973643927606) (lf 1990887) (lf 1990887)) (node (lf 1040507) (lf 90170355744804) (lf 1040507) (lf 1040507))) (node (node (lf 96218610196615) (lf 918841538447507508) (lf 127554489745446) (lf 96218610196615)) (node (lf 46734412128261) (lf 900814488709169196) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789388489) (lf 8265105225299742343240) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490077) (lf 1130531062973005892) (lf 3490077) (lf 3490077))) (node (node (lf 61026184060967) (lf 109962102210632) (lf 15973679214) (lf 61026184060967)) (node (lf 12322920488879339945998) (lf 8855301942174068244526) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 61030076637231) (lf 9298239994716249522262) (lf 61030076637231) (lf 61030076637231)) (node (lf 3162439) (lf 747678904554258440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 3408255) (lf 14497021966) (lf 2885787659)) (node (lf 101717107859607) (lf 1117024662070427760) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1144013269854961716) (lf 6510321749) (lf 6510321749)) (node (lf 69826975031351) (lf 108862053597198) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 156136825651220) (lf 1080971124496269356) (lf 1071957876451164182) (lf 156136825651220)) (node (lf 8389107757) (lf 8855401018067335692328) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 7527172407557188288576) (lf 7315693605) (lf 7315693605)) (node (lf 2089087) (lf 1130511269750145062) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128487) (lf 1144013272338382900) (lf 130856380121136) (lf 57727649128487)) (node (lf 1035945575462789314) (lf 1116987273641574444) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 963882476215369804) (lf 16040960235) (lf 16040960235)) (node (lf 3260711) (lf 1130534361642156102) (lf 3260711) (lf 3260711))) (node (node (lf 130854635823274) (lf 1008918479804039244) (lf 130854635823274) (lf 130854635823274)) (node (lf 14430134419) (lf 963865983540903982) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788341934) (lf 10401972232) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3162451) (lf 1071946878649925640) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1507336) (lf 1138823)) (node (lf 3691405331) (lf 138546787237955) (lf 3691405331) (lf 3691405331)) (node (lf 122610110881991) (lf 9150666020136072118318) (lf 122610110881991) (lf 122610110881991)) (node (lf 7718199347) (lf 138004547862536) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 900812295390167080) (lf 747678905225494548) (lf 14161191059)) (node (lf 136901614297257) (lf 7895981175048344272936) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 864791189650931766) (lf 778327) (lf 778327)) (node (lf 9372063017957968232630) (lf 101165472841748) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 29140078370853) (lf 900827139535339566) (lf 891813892295540772) (lf 29140078370853)) (node (lf 12953575599) (lf 7379508371979579588652) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 8265105220901695832128) (lf 7449927751) (lf 7449927751)) (node (lf 3326211) (lf 16846094384) (lf 3326211) (lf 3326211))) (node (node (lf 15772000427) (lf 1135007169977540662) (lf 16510287990) (lf 15772000427)) (node (lf 15638012101) (lf 9372080991117006307372) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639757) (lf 1080981565829988430) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391797) (lf 1099005862830047336) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 15838576648) (lf 2483134469)) (node (lf 11363716799950764670996) (lf 139648916504660) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1117015867454570696) (lf 7379562419573154644020) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329300533) (lf 16844718092) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 98966046916740) (lf 1135014319756378152) (lf 1044953870738718740) (lf 98966046916740)) (node (lf 1007679) (lf 9297942731852075089960) (lf 1007679) (lf 1007679)) (node (lf 15101305049) (lf 8855355989767643299894) (lf 15101305049) (lf 15101305049)) (node (lf 136905641238745) (lf 1130511268676403222) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412490009117514285188) (lf 1135002771931029550) (lf 1044926379994775590) (lf 8412490009117514285188)) (node (lf 1597507) (lf 9150404810258172526636) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 9298077857433082495048) (lf 1908841) (lf 1908841)) (node (lf 3244303) (lf 138004280049768) (lf 3244303) (lf 3244303))) (node (node (lf 130303739125925) (lf 1008911880586788928) (lf 14497136710) (lf 130303739125925)) (node (lf 12249124504285601153036) (lf 819750794927980590) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298226494919463764140) (lf 1117015860944044116) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408193) (lf 16846323828) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 1769484) (lf 4764852231)) (node (lf 9002857885867424645268) (lf 1117015860944044099) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 918833285265195060) (lf 1810587) (lf 1810587)) (node (lf 1135043461982748852) (lf 1269772) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 117659959222418) (lf 918841537910636588) (lf 972868789043773462) (lf 117659959222418)) (node (lf 2056363) (lf 8855337967672552390696) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 9150548930943806783542) (lf 1925315) (lf 1925315)) (node (lf 2056435) (lf 1130512369127571492) (lf 2056435) (lf 2056435))) (node (node (lf 100617059360903) (lf 98966985932852) (lf 129754720993328) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 9298059827641410191404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803273) (lf 9298167929425630068808) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 1130534361507938372) (lf 3440927) (lf 3440927))) (node (node (lf 61026049810471) (lf 1008916274136809507) (lf 130857722298476) (lf 61026049810471)) (node (lf 16175079629) (lf 900815588623450158) (lf 16175079629) (lf 16175079629)) (node (lf 110620845065368920025317422) (lf 9372081014206750490710) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342663) (lf 1071938082556772360) (lf 3342663) (lf 3342663)))) (node (node (node (lf 3020005381) (lf 3539327) (lf 130856380121102) (lf 3020005381)) (node (lf 135801968418983) (lf 1144046257687216240) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820749) (lf 1116991671688134708) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538391) (lf 129752774836238) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 157236471185422) (lf 1135001672419401772) (lf 1062968269382451222) (lf 157236471185422)) (node (lf 16980123837) (lf 9298167911833444024360) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 8265042170506912530496) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902398014) (lf 1130531060959739942) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112224777) (lf 900827140072210486) (lf 15972810800) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 1080958476085788716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 8265105227498765598796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244331) (lf 13288562758) (lf 3244331) (lf 3244331))) (node (node (lf 35737416622125) (lf 1117004870861127756) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 1135002771931119662) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 85222083428360) (lf 62129856946225) (lf 62129856946225)) (node (lf 3375445) (lf 882796790993436680) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3228003) (lf 13153894408) (lf 1204363)) (node (lf 12148170899) (lf 117660831105108) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 9372062977818008420398) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 138005219033096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 172051) (lf 107213658636328) (lf 891794094777827348) (lf 172051)) (node (lf 136902151184553) (lf 9297933724652820332584) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101321431) (lf 9371810780636921724982) (lf 15101321431) (lf 15101321431)) (node (lf 2039929) (lf 118757658886164) (lf 2039929) (lf 2039929))) (node (node (lf 88255274378863047984037892) (lf 107214061289518) (lf 107763145932836) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 7896017206044386557996) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 9371909865326282195008) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 138004547862576) (lf 3514795) (lf 3514795))) (node (node (lf 26941055131685) (lf 900825483422728227) (lf 108864805060676) (lf 26941055131685)) (node (lf 5302231115) (lf 7527082325669036064814) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 1117015860944044110) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522869) (lf 15570526312) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 81367081844748) (lf 4630814725)) (node (lf 134702322573461) (lf 1080981565829988387) (lf 134702322573461) (lf 134702322573461)) (node (lf 136354476007624) (lf 8265006135112823734324) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104933028083) (lf 108862053597196) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 188435) (lf 810742494416699427) (lf 14496727060) (lf 188435)) (node (lf 1548467) (lf 9297969753449839362088) (lf 1548467) (lf 1548467)) (node (lf 843811) (lf 100061195911222) (lf 843811) (lf 843811)) (node (lf 1121531563521933528) (lf 1130531059885998102) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 30239724216359) (lf 1144021519413788718) (lf 12349390886) (lf 30239724216359)) (node (lf 680003) (lf 7527136367765052981292) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 1080973869248528456) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424537) (lf 138004682702958) (lf 3424537) (lf 3424537))) (node (node (lf 129753983303844) (lf 1116998271643877440) (lf 130855172161606) (lf 129753983303844)) (node (lf 130306960629957) (lf 8855256906177794457646) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856929839) (lf 1135039055815114836) (lf 62129856929839) (lf 62129856929839)) (node (lf 3522881) (lf 90162369511432) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 101165136265230) (lf 11208417415)) (node (lf 11437260579116744491030) (lf 1135030264486920288) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826971) (lf 8855355988668131672116) (lf 1826971) (lf 1826971)) (node (lf 66528440377399) (lf 90170355646478) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 153933104447496) (lf 94568939421740) (lf 101165136478230) (lf 153933104447496)) (node (lf 4362575925) (lf 1008898681950814248) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 9150593966940080570422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675216444) (lf 1071946881670430756) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486285992611741450374) (lf 1008905279020367907) (lf 118760409694256) (lf 8486285992611741450374)) (node (lf 1026930679425286276) (lf 7896125292435443646508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063176) (lf 9372062992111659581512) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178789) (lf 13154345028) (lf 3178789) (lf 3178789))) (node (node (lf 91277957943850287122169894) (lf 1135017070347386952) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1843401) (lf 9371846805035894243374) (lf 1843401) (lf 1843401)) (node (lf 132507192058031) (lf 9298276029010826690656) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391821) (lf 118757322309640) (lf 3391821) (lf 3391821)))) (node (node (node (lf 3154239499) (lf 136350381572163) (lf 16509747214) (lf 3154239499)) (node (lf 135801968320663) (lf 1144050655733727352) (lf 135801968320663) (lf 135801968320663)) (node (lf 761933) (lf 8855401024664405458996) (lf 761933) (lf 761933)) (node (lf 140204444672183) (lf 138005084798990) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1843393) (lf 810743593928343587) (lf 8781695096670051434518) (lf 1843393)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 9371846814931498893376) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678942) (lf 1098969578946330662) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 128105521160359) (lf 100066497560630) (lf 1062957276547874884) (lf 128105521160359)) (node (lf 57729259986953) (lf 8855401020266358947884) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 9150593979034708475980) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359023) (lf 138004548747372) (lf 3359023) (lf 3359023))) (node (node (lf 62126769446959) (lf 1144026466477916236) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308434414017740820) (lf 1116988373153251374) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577312605488510992432) (lf 91269867290632) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3359063) (lf 11140382728) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548875) (lf 3490139) (lf 127550328537096) (lf 548875)) (node (lf 11215908654132681343016) (lf 117653516173347) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 65426780905495) (lf 9150548926545760272430) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194349) (lf 107762541953032) (lf 16175194349) (lf 16175194349))) (node (node (lf 9961593105863866925062) (lf 783718698635870248) (lf 972859992816402452) (lf 9961593105863866925062)) (node (lf 9076653869361651826838) (lf 6641602578033813061672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 9298167918430513791028) (lf 1826911) (lf 1826911)) (node (lf 140204310421687) (lf 738675560972320788) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 878301994572759086) (lf 130851950936086) (lf 352291)) (node (lf 4228309039) (lf 7895990184446622285868) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 963875879145553984) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 16845684774) (lf 3162371) (lf 3162371))) (node (node (lf 127555698237604) (lf 1008906383028650038) (lf 130856380727406) (lf 127555698237604)) (node (lf 13490512069) (lf 9150593961442522431532) (lf 13490512069) (lf 13490512069)) (node (lf 62129722466349) (lf 9372062994310682837068) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211569) (lf 1769627) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 127557845188616) (lf 7158066364012550996100)) (node (lf 1482805) (lf 131948912214083) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 819754093865517108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415221) (lf 85222083428364) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 696341) (lf 1008913530189774888) (lf 882806691967041556) (lf 696341)) (node (lf 1116998273120764072) (lf 7379481348182792060968) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 193520556818524) (lf 8855337975369133785142) (lf 193520556818524) (lf 193520556818524)) (node (lf 206716307161192) (lf 1098963531162615828) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 125905692598437) (lf 1008901980485607470) (lf 14496858148) (lf 125905692598437)) (node (lf 175926223028284) (lf 7379517379178834346028) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 9150666030031676768320) (lf 16577847527) (lf 16577847527)) (node (lf 3227913) (lf 1269808) (lf 3227913) (lf 3227913))) (node (node (lf 59926672416781) (lf 105564055650368) (lf 14497120324) (lf 59926672416781)) (node (lf 1679437) (lf 8855247898978539700270) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1144046255204073550) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359035) (lf 15838961772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3309941) (lf 118758261948428) (lf 1105927)) (node (lf 134702591025301) (lf 1135024764781297750) (lf 134702591025301) (lf 134702591025301)) (node (lf 778323) (lf 900818886755680308) (lf 778323) (lf 778323)) (node (lf 136905641205941) (lf 138004279394316) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691175955) (lf 864785697394393132) (lf 134150351650836) (lf 3691175955)) (node (lf 1564843) (lf 8264961092519480180776) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 1135007169977630774) (lf 1876163) (lf 1876163)) (node (lf 1121530463204868280) (lf 10067337238) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88859811120682653817520134) (lf 900818892459933748) (lf 1062968270456193062) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487591464) (lf 1117002666804412488) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391773) (lf 118760410406980) (lf 3391773) (lf 3391773))) (node (node (lf 26941189349391) (lf 1144019866924638272) (lf 1071986468182671468) (lf 26941189349391)) (node (lf 61028197523471) (lf 864786791201767470) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 9150593984532266614870) (lf 62129856700463) (lf 62129856700463)) (node (lf 3260741) (lf 129749619949576) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4899282953) (lf 3539325) (lf 14495907854) (lf 4899282953)) (node (lf 135802102669491) (lf 1117024657037197347) (lf 135802102669491) (lf 135802102669491)) (node (lf 1663131) (lf 1008905279020580916) (lf 1663131) (lf 1663131)) (node (lf 66528440148023) (lf 12349300750) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269899) (lf 1008900880973979692) (lf 118759605059606) (lf 1269899)) (node (lf 499765) (lf 1116985074618368040) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 9298276005921082507318) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054572732) (lf 101166211096614) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 22542605918217) (lf 1135006070465789987) (lf 13288128560) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 963864884029276204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052578913616040) (lf 1117004865827618892) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162407) (lf 1062958374113345606) (lf 3162407) (lf 3162407))) (node (node (lf 104465350082726) (lf 112163272949836) (lf 104465350082726) (lf 104465350082726)) (node (lf 5839167571) (lf 9150503890549486485550) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 10402881548) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3408207) (lf 891802890870751240) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 14497021960) (lf 1204357)) (node (lf 11216124835161333661736) (lf 123158389325902) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12618104422856248573974) (lf 9150593962542034059310) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986913395) (lf 127553751547912) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570224147) (lf 819747502097350696) (lf 972867689397911572) (lf 5570224147)) (node (lf 136901614297269) (lf 7527046293573482151976) (lf 136901614297269) (lf 136901614297269)) (node (lf 794719) (lf 9298276004821570879540) (lf 794719) (lf 794719)) (node (lf 135805189939383) (lf 85222083657748) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400995) (lf 900815587817930787) (lf 101166076002340) (lf 1400995)) (node (lf 8523341871) (lf 9297942734051098345516) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 1008911876090396736) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 138001863180336) (lf 3227907) (lf 3227907))) (node (node (lf 90068884478223274941366282) (lf 1080971125167358006) (lf 15839199340) (lf 90068884478223274941366282)) (node (lf 15638012103) (lf 9298239971626505338924) (lf 15638012103) (lf 15638012103)) (node (lf 110016382146554406048989228) (lf 138546787287118) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309875) (lf 1130533264412213352) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 1769480) (lf 2483101701)) (node (lf 11363464594523139899412) (lf 138549404860500) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136904298930391) (lf 9150404814656219037748) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867061) (lf 90170355646476) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 98966046916740) (lf 1116985077504344104) (lf 12349243412) (lf 98966046916740)) (node (lf 1007677) (lf 7895990182247599030312) (lf 1007677) (lf 1007677)) (node (lf 23623114844) (lf 918834385179476022) (lf 23623114844) (lf 23623114844)) (node (lf 136905775456473) (lf 1130494776001740822) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125906229502117) (lf 1080971124630487086) (lf 130852890460196) (lf 125906229502117)) (node (lf 12953575609) (lf 7896026213243641315372) (lf 12953575609) (lf 12953575609)) (node (lf 16577781927) (lf 918844280784126024) (lf 16577781927) (lf 16577781927)) (node (lf 3195149) (lf 108864000450630) (lf 3195149) (lf 3195149))) (node (node (lf 90673421238059478307651596) (lf 105558753960000) (lf 1062968272603676742) (lf 90673421238059478307651596)) (node (lf 12249124504285601153092) (lf 7084369475098456277038) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298240007368016167084) (lf 1008923970718318676) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522875) (lf 1130538762373087342) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 129754720993292) (lf 4764803079)) (node (lf 9002857885867424759956) (lf 1080987066810892384) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 8855337974269622157364) (lf 1810643) (lf 1810643)) (node (lf 1135043461982863540) (lf 134150821412876) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118209782145159) (lf 900814494413422636) (lf 747680004737122326) (lf 118209782145159)) (node (lf 1466523) (lf 8265006128515753967656) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1135007169977679926) (lf 1892547) (lf 1892547)) (node (lf 1007723) (lf 101166076878884) (lf 1007723) (lf 1007723))) (node (node (lf 127005338443943) (lf 98961281417251) (lf 130853024677926) (lf 127005338443943)) (node (lf 97926681115943860034904130) (lf 900814489111822380) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132506789388457) (lf 8855401035659521736776) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522845) (lf 1062957274601717828) (lf 3522845) (lf 3522845))) (node (node (lf 34637904994319) (lf 109956800512067) (lf 16376332404) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 9371810776238875213870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438291535) (lf 9372026971011221946454) (lf 69826438291535) (lf 69826438291535)) (node (lf 3211591) (lf 891794094777597960) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 3441023) (lf 1507342) (lf 5033271307)) (node (lf 135802102669479) (lf 1135039055815114787) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 963869282075836468) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 138001997414414) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 156136825651212) (lf 1116987276527599660) (lf 1107986673470193686) (lf 156136825651212)) (node (lf 1024061) (lf 9371909852132142661672) (lf 1024061) (lf 1024061)) (node (lf 7852564549) (lf 900825483825446976) (lf 7852564549) (lf 7852564549)) (node (lf 69826975227999) (lf 891803996086911014) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 57727112241161) (lf 1144021519816441908) (lf 1769520) (lf 57727112241161)) (node (lf 963880284776317062) (lf 1135001672419491884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726059) (lf 1008918473160163404) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 1130537660177088582) (lf 3309863) (lf 3309863))) (node (node (lf 130854635823270) (lf 1080976068271767619) (lf 130854635823270) (lf 130854635823270)) (node (lf 1089988771729391762) (lf 1008901980485697582) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1144045712696983726) (lf 16844423176) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3227987) (lf 1098968476816801800) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 118760409694216) (lf 1204359)) (node (lf 7717969971) (lf 138551552344142) (lf 7717969971) (lf 7717969971)) (node (lf 135804250415303) (lf 9298239972726016966702) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 130852286480392) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 900827139132686376) (lf 972868788909555732) (lf 14161207443)) (node (lf 106115288703145) (lf 8264916056523206393896) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523604047) (lf 7896071254737473241142) (lf 8523604047) (lf 8523604047)) (node (lf 9150697582724241866934) (lf 138001058529300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 24741763391493) (lf 918829992434565166) (lf 1062950678135930916) (lf 24741763391493)) (node (lf 17114341567) (lf 7527082324569524437036) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 8855401031261475225664) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 127553751547952) (lf 3350935) (lf 3350935))) (node (node (lf 11745452171) (lf 1135014320695902262) (lf 972886384317087812) (lf 11745452171)) (node (lf 128107668906181) (lf 6715425586424339398702) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127639725) (lf 1135024762163740750) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424565) (lf 1130537662458789992) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1099009158747635720) (lf 4630618117)) (node (lf 101716973740197) (lf 139646433132611) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687688) (lf 864790089736650804) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727329169461) (lf 12349300748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 98966046916740) (lf 1144006675268616232) (lf 1062968269248233492) (lf 98966046916740)) (node (lf 417835) (lf 9371729708147047514152) (lf 417835) (lf 417835)) (node (lf 1843421) (lf 9150503894947532996662) (lf 1843421) (lf 1843421)) (node (lf 136905641238713) (lf 891797948437413910) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526037914533249156) (lf 1135014320159031342) (lf 11140464678) (lf 8412526037914533249156)) (node (lf 565315) (lf 9297978762848117375020) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 9371864833728054919240) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391763) (lf 129754721378412) (lf 3391763) (lf 3391763))) (node (node (lf 130304812884133) (lf 1008911876090257472) (lf 8707908146763358076998) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 819750795330633774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007367613317292) (lf 1135030259721961556) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3440961) (lf 16510050422) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 1099008059235991564) (lf 2617434119)) (node (lf 1499191) (lf 1117015865977405536) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 918833285667848244) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 2056204) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 94568939372588) (lf 8781397859094644441110) (lf 963870385950048390)) (node (lf 2056347) (lf 9371846801737359360040) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 9298122883533751631926) (lf 1925283) (lf 1925283)) (node (lf 2056427) (lf 118758262923300) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 107214463991860) (lf 135252279214128) (lf 127005875364007)) (node (lf 1026932878649893058) (lf 9371846803936382615596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136905372803241) (lf 9371954905720602493000) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473695) (lf 1130537660042870852) (lf 3473695) (lf 3473695))) (node (node (lf 61026049810447) (lf 1008916280780783688) (lf 135255768875116) (lf 61026049810447)) (node (lf 1843405) (lf 8265042160611307880494) (lf 1843405) (lf 1843405)) (node (lf 140203907735787) (lf 9150666047623862812768) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408201) (lf 747680004065902600) (lf 3408201) (lf 3408201)))) (node (node (node (lf 5167489029) (lf 107213926793251) (lf 1769486) (lf 5167489029)) (node (lf 135801968418967) (lf 1144046259834699888) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369941) (lf 1135006070466052148) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538359) (lf 138004547862542) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 157236471513110) (lf 1135014320024813612) (lf 1098997066401480726) (lf 157236471513110)) (node (lf 12685058221) (lf 9371954888128416448552) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 8855337980866691924032) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544365527102) (lf 1062940781927301158) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727649128457) (lf 918834390481076278) (lf 16509747248) (lf 57727649128457)) (node (lf 1646665) (lf 1135001672419541036) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 8855401037858544992332) (lf 1941613) (lf 1941613)) (node (lf 3391789) (lf 16845946950) (lf 3391789) (lf 3391789))) (node (node (lf 62125695688749) (lf 1135019267223158860) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262509879364) (lf 1144009971320078382) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913457) (lf 137998641561608) (lf 62129856913457) (lf 62129856913457)) (node (lf 3391829) (lf 891803990382395400) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3260771) (lf 118760543928328) (lf 1335435)) (node (lf 16308936883) (lf 123156241842260) (lf 16308936883) (lf 16308936883)) (node (lf 118211661586583) (lf 9372080992216517935150) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1269768) (lf 2007157) (lf 2007157))) (node (node (lf 3556941843) (lf 92369916166184) (lf 118757188304916) (lf 3556941843)) (node (lf 864792845495992488) (lf 9371720700947792756776) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17114603743) (lf 900819986267308086) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393833) (lf 1044920335634071572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274414891845003001860) (lf 95668451049518) (lf 972886382169604132) (lf 88255274414891845003001860)) (node (lf 1144019871287656622) (lf 8264952087519248678956) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16040927463) (lf 8855446067257749012544) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 130852286480432) (lf 3547567) (lf 3547567))) (node (node (lf 24741897609229) (lf 900825483422752832) (lf 1044953873959944260) (lf 24741897609229)) (node (lf 7181279307) (lf 810743595673223214) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091597) (lf 1135030259721961550) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359031) (lf 16846225512) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 101165002031116) (lf 11074183301)) (node (lf 103916265447589) (lf 1080981569252753494) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 8855301945472603127860) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 138001997414412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 188423) (lf 810742501865848876) (lf 9003056024455457079316) (lf 188423)) (node (lf 1548459) (lf 7084369471799921393704) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 963870381587415094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 1071941933532561430) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 56628540203047) (lf 819754099167117364) (lf 972885282792177702) (lf 56628540203047)) (node (lf 1614019) (lf 864785692092792876) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 1135017065582280776) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473689) (lf 1507483) (lf 3473689) (lf 3473689))) (node (node (lf 129754989961386) (lf 1135012670153392192) (lf 1062977069904658536) (lf 129754989961386)) (node (lf 1062970472097464516) (lf 9150404811357684154414) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856897103) (lf 1144046255204073556) (lf 62129856897103) (lf 62129856897103)) (node (lf 3547567) (lf 91262015356936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 10066509838) (lf 13355901063)) (node (lf 11437512784544503578646) (lf 1144037459110920227) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728715) (lf 9298077846437966217268) (lf 1728715) (lf 1728715)) (node (lf 69827109511271) (lf 91269867290638) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 18790662164) (lf 107213927120940) (lf 118757322522646) (lf 18790662164)) (node (lf 4362575917) (lf 1080956277062484008) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 9298167919530025418806) (lf 1876069) (lf 1876069)) (node (lf 14020088513050138345532) (lf 11007123492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322021408760414342) (lf 1008905283517022260) (lf 1044942872669356080) (lf 8486322021408760414342)) (node (lf 1026932878448541828) (lf 8265060173910305767468) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150666052579048063144) (lf 9372081006510169096264) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195173) (lf 16845930564) (lf 3195173) (lf 3195173))) (node (node (lf 91277957880799342247591950) (lf 112155421147203) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1974473) (lf 918829986730311726) (lf 1974473) (lf 1974473)) (node (lf 140203907735727) (lf 9372063005305799114848) (lf 140203907735727) (lf 140203907735727)) (node (lf 3457357) (lf 1062931982679457800) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5301723147) (lf 774711505823563816) (lf 6051207677487115059220) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 1144052854756982908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1024093) (lf 9150548929844295155764) (lf 1024093) (lf 1024093)) (node (lf 136905775440087) (lf 1269774) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1835200) (lf 810743601377476654) (lf 127553416003606) (lf 1835200)) (node (lf 4362592311) (lf 6715398563727063498796) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 8265060184905422045248) (lf 15906676933) (lf 15906676933)) (node (lf 1148555360443678910) (lf 1130537658029604902) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 128105521160357) (lf 107214598209590) (lf 13154844740) (lf 128105521160357)) (node (lf 57729259970569) (lf 9150548925446248644652) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 9298167931624653324364) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408175) (lf 130856380489838) (lf 3408175) (lf 3408175))) (node (node (lf 35737416605737) (lf 1144026463994478659) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 1135002771931168814) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510992432) (lf 137999849668616) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3424599) (lf 12348424200) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p32585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc0dc53358d0610a21aec33f06b94cce1b287d1810e1cd43e85331898617a2997c5210abd4cb622f845908454cae2af84dd033217640f652c3828a08343b3d2c30ecd4ca615f81e6a64f15a42c752ff8a460d041c892fea64b133c2688026a6134c243e95323883a11a2426c5e504f719cc26e427584ea09ec16c481b8f6221323e4c859103612fa0afc10d02bd1c4e38987c8872f13e41cb53218ada16c298fc26f02bd4c7619b803106a54c6e2b685e8a633181428f85e8872f0cfc1cb53178e8e1d4a98ac19905b14c4e082851b04b6051a1cbc041072d4c46082851d028d0e5e1cb835ca61f072c0a2530d8016005c058530b8f861f3a984c8090edd10ae0e68144885310a422b842aa60f018493053058c2e140c26e52f984b64be2981c519080e0d9a143c8090e510a1614282c5050d4c0627b86b70ac54be608292f88e6b212439a52ff88320dca97ec00f0016034297dc00b01a54be62888057028d0db630b86ad0d2d09561a0836c84a3095415e8250a5ef47ac07b524d80c2493232ac41706d90366229844d06361c0206ac0d9002e0352327c67d250516de32a84c50c9d16ce2db84c30b654bd616182bb0e054bce4318779907e1de2978c50f0a894bbe2838138a5db15b42f3426b8a061932133c26b04ce0b62975c31904fd4ba604980d2a5cf1ec4415411d820600d40d4811ca5cb024c05a52e38b8645d234cc6170ca11a5634a84cd0d314ae615c92b910b50586086852f02c14b8618a92588f5f21d415c87bf0f5d1e8e42987a2a5bf1a4c348827d0849210e42c8842a5bb043c0c98026a583013c96052db8032137296cc51d06cb0ce41b252d78672016c1b352d5809a016c8114845906e2112969c21b05b14b4616082d303714b3e086852b09b9450e026804f22854b368fb8722a59701a43afc75f10b21c923c4c8490f114b262a192c7828a4b168fb8824a587215c3c252c186720d943e6c0690f9a215c39152bf8322079a1fbc3f710c21fe642987f88c37137436a861b08d14af61cb855ca577147c2af52b990d61e9a090c1032486048295bc301064d4ad6170832690a3218435187198e3221421a8c33706a14ace3ae92b190ae1f32957c10302391b6e36586daa55b079c2f452a98daa4aa2955c7310ec14aa630c8468a54f024c05852a58da612843468700a5471bfc13781eea5430c2406080f6a53f0c3404280f8a4fb0c0493e529d85da163436f529b89560ca4374c813102a1eea221c6d3062e127c380852705ea1204374856d01710ee624f929887670ecc22183b8a5331b4c18b8702a52f102c3ff8754a52b120c37440b98da21b9c374861709fa1372059c0b3001e02e2386c04106b11c2e004870d0e154a4e2b883a4a5231b4c339870108ae1872947c4ab0dee4a368f4880a8e7b214c39e528b863a1c12944c4f906ad4a1e27d817b0ac1151e2fb850b0a8d4a16273811ca5070c6c37f528184460b6293fc21b050149f61718328a4f7007406947058da61c121b7c34106dd49e619f810b0086009a1dec4ff077a0d5a423c19103711c4e3898846a4ef39ec73c8468a4eb141c021835aa4e720243e4527190b21d7a1b7c419071a0dba922c38f0ecb148c93647178e2e1d92038c0e700e11d469228750a4df0d041b7526d86820dc2930c34124c149ae247849916d149a62dc81eca4cf0f2c8fac71b0ead1c8639087508fd347d43f452658ada1792931c6d302c214ac2978704a4c314c41b8525f821a058292ec09301a1496e269864ca4b306440f6437586820dd292bd24709554956086853102c1494e0c892518b4206fa418c7c50e63212439847e590d61f923cec84910611c7e38f879ca49f1b4437447c390b21f0a926c53102bd1ff643587fca4971d1c406471b8e361fa23bbc85f0eed1c863909249901612aa923c85d10194916435885a8fff1c643ff52438f9220243b1524189060efa91fc2f3244548f63cb88530e911bfe36986fea4771f0c42c8826a47318bc17486dca46f15b42d752358f2e214c4305233832207a22b3c5210ab915962b284c10acd48c626684d30bc948be26084c30bc948b638e8864a45715dc91152298a4e1a4a434c603107321a44358838907b1c6c41e520b85d6482a913d1e910b5487e173921e83e30a2416681f0a44b043c08882d8a4431b3424b83050b8648841935223832206fa8f0c6cd23c148868ee86f6a3c3170c8f051fb8d9647ea90fc6cb08fe18bc36e521d85fe47f290dd203064d48663da874790be1d1a90bd20306491dce0c892148e131c243b9818ea42b048c909c2f7037148463da879590be1e52907c343068a11a2906c3e70815481e11b9206a41711fc2c286dea413086c903c19105ee0b62902c47f01d9480e42e87b4a4030f9423451ff8e421ff420551fd8426097a8fdc47f0db947e63ae91f790ae1d9a2f6d1dd065517ae2f584cb0bd91ef638f87bc90331c2440c84bea3eb20fc4384781907e1e023bec86b0ef9217642f885ca3df1b348f751f38f6647c64358750a3df12642e183110dee47b607c91eb90e61d6640a8758a3d321ac43451e7857a0a028f2c2f70375478e25f882510ae20628f0c305092e1bdc8efc32923bb21a443587b28e3b1c743a6432d891612aa195c32d05520caa8edc47305c203b2257c48f060603da256c4af087e12b28ecc2ff0655) (ReplayFast.packedGroup 6 0x4d56328864b04364d523e6c7cd06cd4f9e9659394a7cb00bc96593cea7c7012c03453e1893e1c029efc6090ac14f7612180b2a5930fd496453db8e36112a063c06b0286031c385533b899a4cea9e0c50727814ec601f93b0a6f34de408f53d989ee05f435b92baa7af05ec09b53d580ba09b40af53d3807e14141248136a7a30e241ae53cf89ce4e529e6c50700860d7a9e5c78904114f26287837d005e139c20a53c789a6130c32853c589ce142c2fb938727294f0e015804900d149360bc924c86e710641c48372a783010c1ae4415a5ce01a2208c415082211a29dfc093277b090c05753bb89ca4eda9dcc4b9086d4ede1a9835108ea0f9c1da87df08954e060bd93808857145c21553b58d764ece25c843ca76305fc27d93af848604da9d6c51710394eae02f8764a747145c01593a2a7530e542b043a1874215d29d3c5230ac14e9610d8282a747076403493a1a59a05129cfc6bb073215921c8c5230d760e442b1539d8a6205729cdc70727331cb403d5397880612e421d5395806a068c95753938a0a04da9c8c44d084d4e3e260926ca71b130409a538b85ee488a9c4c4fb02694e1e93888270a854e0e0d19382a70b014c0e5851125854e0e27992af24860d4a9c0c52509f648260af815d026e482409a537f858e06fa9bec50702694dee288816f02894de611380b2a6ef18f426e53758e9e03ba9b9c69d08714dc61898332a6df12a43d5880c8fa3015499e81d10fa14db610d824aa6d7066426e5369904e14fa9a8c4cb0b594d2691d853ea68702f4385483189d601ac01b81a700f620c41a8530f894603fa985c51f09ea18142af530989ea157a982c31b05b14c0e24086e2a5bf13fc2d648158ada2052964c4ef06a5328e06180c119454af60618ad0a5471394416408783960512004c009010d1cd629086ab2685002639a8008a53b4c2c1b3528584064782931c8250a7d3b567698ed508d107c618c81f0a4731c443b7520b8f660c9a8f3c85909ca00ec41387c306a521ae287836490bf014c0e5851102892166272854290af4c249884853a3ce0cca425c4ff06b5212612b80d486e714c41b9483f88e612a204bd20f012d20de29792de905f0c6c951482d8a224b222a3c5110a8d208e0869262904301249a8481f8bea4d2240ec04d261d205619f930490270ce4981480982064a12221c6cb25390ee622183b8900f13e495e46e18d961b8208dc1030235047e081811e869f0cdc1a74355866e0d520a4c1050291050e082814286cf0ce41b34145820a0512379c6cd0de51be636686f88deb1b3437a46f18d9a1bc2402c6cb24151efe36592388dbb1b2c36e436986720da236fc6cb0dbd1bde36686f68eb71efc3ad474f8f7e1d3a3a1c7bf0e851eb640a87ac8fc3205440947b1902a1f823a0c8150e811cde3d887368e2b1ec438a472b8f621caa3c7c8090f1d1c4640487108fa720243e947df907e1f7a3ecc83f0fb11e5e42987969003217c40047ab90be1eaa3bac85f0ee9024642f80908fbb217c3ee456b90d615aa3f6c86b0fd91e7e435879e8e1f20dc3874803906e212a0c7c849031d1cbe42c872e8f23215c3c8470790ae1c1a2b5c82d0ad52006417856a897f208c25f47f3904212fa3f8c81f097d1fbe40e84be8897201422547ed9002112a3d6c80708951eae401844a87d31fcc1f447a98fde0fa23c8c7ed07d11e3e3f883e885731eb415c478d8f560ae23bac7a9057108663c782188e6f1e4410c470f8f1a08620c7c775031d024639b809080131c3c00447078e0e0022388c71100111c5638a8008a6cf134c2d753658a52095299ec05526794c4602d9310a5df042c977411d89da047296cc05b25b14bd624f92f4a5270d0c94952958da24a5294fc499253d1c3619f870c86df017c1b743bd867e0ef2944c33f25114a1e29292868133039404c461d8daa187237ec6d30df91c0636987008e071b4c381415d821a05720adc10d02b50e961a183a48273042c09c4137821604da099c10b026504d6085813482b304340ac4359867e0d621afc33f06bd15d636b85748dcf1b4437346e58da21b92371c6d10dc50dce1a08372844b044411243ef868a0fba098c10b02611bae36886eaa3f70bbc8fd435b867e0d6a1abc33f06ad4a9618d92a4a4ab018492a5275867e49d29b1c2cd058e0a020e0c027099e05720dec1bd057e0702964c16d25914d86294926ca6bf15b42d65209863248223a6c74d057220543d647718f621dc2963c26505b1151e0b681050a8e073496352c9820a07342fb92c8a58b4b142a1535d821a09bc297815aa63f043498f46558a5a19523fbc85f0fed4d6e90c8322a6b314bc137836c812f4aa4234809707dd4d5e04a846886a70cdc1a94147820a051a9aac2f905b14936086924c885704142155353a61a49b2926c26d24994d46288930ea69f139428585f70a854c7e297931e8e5320a4404872900d14b9e39592e70a854c8e973872a8843108499152ff80be4bfa1b8c34106ee0dc2947c48d251d4d369988560a69713bc1fa863a8e671cb404388570e6520d64248834a693069c27583ad264d4d1e3b38208a587041496147a790d61e9c15c534585ee094a987c10502d64c3a9a1c6170d214d061e387d126794cfe27a856d0c0a16c299ec515078e0d9299dc4d30bd14ce6086924c903719bc40d8770a66f)) (q (ReplayFast.packedGroup 6 0x6940d38e2f0216009c0d380e701ca0694717927908aa119c1df8e3105a60b240f38e2329e6072c2c68918a9e738c416982c1059211540f38e230396493c49b54db826a042c2638026a70f0b0416981bf1e6e233c9c3845508ce0efca6d54f186060c9a469c0e501ce234c46a8026a9b70b4c07282c901ce079c45d94ef004e235ca6d88d2a9df236c46a94db810a39a41d68e22a70f0b0416981bf1e6e0394073833f24f2009ca6d93869bfb53bc0b281711bf953be765816b1bf5536e1ca818310fe536c0b9816d1d95536e76c81651de54e1e16082d3037e039c072833f004e3cdca6d938709a213240b1817302ca4f7c77954db81ce039493c8ecb01ce039419f802724f20b24a6d8e5d039622ea9c3c0e701ca0cfc013887f24f2060c26b84d105a60b2430492ac919f0b0416981bf1e6e039422e82c901ce392477b94ef004e042c26484d109ae3b6c0d1816510fe53c47a7838b1ece235ca7988cf06c64e1c470876924e24f3c7c686090aba179433d8700a9e7042c1ca8182871749b41c58182a9e30b0416981bf1dee042c76d81651c92068c43f93eb0eba47dc9c38f67248a060a9c3c51d00b64e1aa77c2c105a606fc79b8ef71c920cfc1a08f4f1ece00dc28e805b29e23b6c0d184f302ca4abca77875ca9e33bdc1a08f6700b6147419f8f4f006e131c09a81631c260dec034872329df47dc9c3c0871ce93cde07280e7021a009c26393871c9253bc76d813502f23cdaa77d4ed02e2384aa76c33f1e9e13cc01b83411ece384c1bd94eca7b3013c034538788aa119c19f83bf068253a40d284ed11aa53bc71d8e3d007a4f6472285f90a1e0de40b9938710114f6622a8467067e0efc0d288d529de0b0430488ed0b0623dc37593d91c6d53be19f83ad1eb553b602793e6a9d3131c1a0833f29d2069c46a83ad1da23d0c09a817b1c0e3d2c1be85f929d723441ef88eca9d338bc09a81791c6d539e7258e4909c20b0416981bf1c66039416480e71c6207a40e688bb034a38bc0859279004e38ec1a08e3d00b60de441648bb81ca039c45d88b9004d479e0d28e2e9c9f039c07292791c7600fc6f68e2706fe479c1fa8e4f0a0a38dc0bc94e2a9cb030c07a54e3848a04caa70c07901dd534e237807901de5014a6954df88e2486c36f54dd8f461eda2b8c6d70ae211a2a6dc10f021a079aa6cc4732855535e24686cd08e61eaaa6ac43d0851534e237947ca9a3166c2c884dca99f190432484dca99b1234a09928d0951532e32e86230d455326244848d1a39531e26684c10ca1504e1859412a98b492c25542ad88be116421341b38e4203e20d6c1b3055a06b2a61c607264151863659460a9830f9c1fd54bf8a0a04e2a5ec31d297719ec0f7c4a10e0107ae0f782c703d5110e2379257088552e62ef94aea8c3518436f54b78cae1c02a5ad36303d152ce27d8138a963127ca57c31d0e0552b6297815aa95711c43df409987da0262a54c07920b1529e17a924ea927126c188866d292507860c5808503c151e6a3c8860a94b1714a51c31109361bdaa50c539040245c2a4fc2e5022a08d2a4ec501026950e604d9438a93711ec36f54998d9a198c10987af0de9525e0a68155054552560ce822e90a321448fd5493819603ee37c91eb01f552463c181e0a91f1404099548d8cfa1c02a45c7750f4209723c1c7590f05076e09e81da8de717143795489842608c22fec18b10b6218c3be8779107a07740d581690bf9521e09985050a021baaa09c48d282552160c581f7035d520e23d8442a9030adc0ce8230a46b18dc91a547f8aae061aa3ec39d076951ee32286e6a8f31fe41fd547782aa4baaa3ac5b7239d51ce2ce859309b951162499444a8e30c1437a5447892e511aa37c867283951b617486370db9513624082fb093e0c6c92787010e06165ca26545185f65142a35c191063a07b2a34c4990622511aa33c5250ab951962e286f6a8c7048c0c054618f5a219290bd2170db91c7e119871f0ff5505624d9414a80f11dc35194070db9517e19292030dbd517617d945b89021b9aa2cc583073a1b7ca2bd403075d515629c86a6a46b0ba491a86dca8a71e8c3aa5451890250caa27c52b02b5513629380b8a89705540f354498e9e1feaa23c5c30ded511633086f4a87714e4a1d54438932021407d54418372140409b543f85de11fc2bb86dea87b048c126543b83f6454aa1cc61f049d50de1ce83cca86b026c12853f7898a4fdaa19c5a1249d50c68fa83cca5e7161440292f3035550be29682548fd31fa41e4542d8ba61bdaa15c0a501d948d691a8232a8531bdc3f483cca84f0b340dd5425858e06eaa11c577075d508623b862d0db9507e24b9414a83b18b48fd541b862a07b2a0cc66d0de9505e062825ea82b0c2ca09c6630de9504611487a6a81f084c3d3540d85ca11d403c80ad01e1502e917851f0ac15026292815a8d431a84a03c71910c150163ef874aa8071ec443254018a0a04ca9ffc8610e321aa29fec3a508d14fee3a3873aa7f306e40ca85ac9097010442553f789a616b29fac03f02614fce05d865705054fc60a581e6a7df0a441498564a7db2c2c2e98b90a09f01e42c6904ea1a713ec0994ff796d601e46b24fdb95be02145594fd7a1a63f6c02d80591fad3f6e8698ff700ae3f6a869c04b009a013c86953eb89e64e529f4c51d0289) (ReplayFast.packedGroup 6 0x13840bb837d0a1e4b9c9e1478b80521e2c0d38f650bf205dc41a87690f0e08240e18b6100823a6c736885f1dde036c295925f09d63ada5b0c46708aa0efc7a183ad06fe2d841ef8b4a906b138423380e508ba115423180e70f8649c408e8ed524f23d0c1d6837f06a11e2e23384550a5249b41bb8387077e38040d38831106a3d2c0e185f902ee08249e182870f1538060d38e691ce60eb42fc83df16c120d602488311e9620d40bb81cb26f64b349e1483580923d2c77584e102ee05749f388351da122ee04e8706900f22ec0b884ed272a1d8c1438373071600a4922880727ce4f0c469c04f1cd9201e7b9837b1f0e182428f8f3f0d76201c7ad48bb834e0e2c16082d3037e119c072845501ce22ec76f9279007e04a40bf83bf11a62c5c0528e949beb18dc0568ea691a70eb479548bb91763b7c0d3837307160b0416981bf08ce039422a80e724f200fc27d83bf11a6538c3758df502d63bac7458efd075a0fd45ad4df5951e2a742c186091531234e0d38ee71e5605ac46948bb917605ec72748bb86e6147c1c5801100260b0416981bf01ca0b24073815d02be37d493c84fb21a622ec26985d926564a1c14783771cce3cac418c3ad106137d67678609273e3b5a45dc51f0026039416082cf01ce49e401f84fb21a64b3c3b38e671e56093c1d6863f10620ddc2b14767859e118c98f8766906720cc93983508ecf538c30e45d5a4e21e1a1b9c2d3059207b41b944eb84da3cba1b9c38b05820b4c0df84eb1c0217542fa83731bf622ec6fa87671d9537d62758373117637ec16082d3037e0e2c2ea85f51c0200a46fa8e1324be3924727c17d1d9d06ce24781b29c9300a46fd81871db209b4756804b1c9201a41bf80db1da201047434e498bea1c9c3c488811cb9384e28485310a4a3b4c76c804f09c20df420a4df5950a074472e48bb9bf6058c6fe817702ba149476c437389d60dcc0b18dfd02e205cc0ae85251c1d0dce1b982c105a606fc1c584eb0baa15a470085f509da04743b0879d0b1e1e2410783a71c020b0416981bf11760c84581c3e101fd22ee22e82c91fee1c0c9f6437385820b4c0df838b09d6175470080291c5e37b42768171255e1d748fb88bb06e638c4026842a86e717d471784ed005205c49579271104e0dcc722817d1c6d0dce285854306fe0df471d8e3d1c8201041b98e2701b638b245dc2c105a606fc8f38a849103074410445d59c023b7470b85d50206392c014846708aa05c408e8881150a1d8c45d8ea500820efc7a988d3875a2a3a45dce4b1cf201ac040809d0e2117567258163023a1d8439885d50082385c75280e501b63cec7bf8ebf0972034414880fe8bab392c014846708aa0efc7a983ad1606119c22e845508c601ec03e927689d70e2c16082d3037e119c072845501ce49e401f83bf09d63d4c7258e171d4a0eb40d385d50252029458b45d5951e05ac0bb8ef91f221566292815c89d7115423380e701ca49e41df838b007e0b0416981bf0ad217d427585d51bda389c2ac8e3102ba14242928e4502ee393a2acc16b0ab117560d385d5075a2c0c46b8b0308ba0b240ae852f0e0a2d942e98b588bab069c2fa8e070baa3bac0ae85310a4a3d0c7a5837d02ee2a341ef8a988bab07340b58a8489d717d401f80e701ca49e40148163025217540d384eb1c0e22ec7758767839a145c02682090ece051245dc0e701ca49e441ac1791e5513ae0d383ad09d6207c5818b1710660734939835106aa02b47458df502f60dfc74f45d582c617d42b4803f1bda389c2ac8e3102f639142858e4e8ab3073428b804d028a1dac41a85d51c82388c1e38e3d01b60dbc716438b85820b4c0df846701ca0b2422a80e70716234c085811324f23cdc9ec8027077e0d0445d8e13034e53a47258e3b1c7a38c4a7381e90bea0734722892f0ab237b41bd89149c270d0422a8467077e0b4c1648e491f423d3c7b38e1303d23bdc0e680791231384e28a803702c605ec7098f8d06f6013c03485f72646216245dc2c105a606fc46993d907160b2476d8fa11cea07b445d4e7583a239d276dc2c105a606fc22a846701ce03944699279077e042c01393d902260e2c16494e903d24ea2469c38b05820b4c0df82c911a63c6c0f68e0101ca039c45d938727523e8476d81cd1dee043401384cf02ba058ca7653a99176039407388d7021a009c19f94eea70f22ec72591e783a2388a700ce0123ce392278dc8d307160b0416981bf08ce0394164845501ce0efc19f8027021a07a446b88bb1c024e1c7244e018346069c76d48d791ae07440e58ef891af119c22e845508c6397c0e6927691a70e2c16082d3037e119c07282c908aa039c78d8e331e3e3b3446981a9077e0cfc013810d03d23b8c45d88cf83b2398a1c5c2c105a606fc23380e508aa039c4678f1b1c664f6476681a911a60efc19f8027021a13447718e0102c60e2c08e8f110eba147402d91f7028a235c0428e629c03043477184d1099221fc0b48f170c124ea2469cecd0352039407388d3075a3c3419f8027021a1324771835b072a38040c1816710fd4f667198f1b05820b4c0df80e501ce042c93c8f37004e3c340b18341075a13ac01b8f1129b60d443e58e010e564f62a6dc37b1c014e1e7188e231c5e072c0d288ba9e6f039407394da919f233c16082d3037e3cdc07280e7270e))) (q (q (ReplayFast.packedGroup 6 0x15741c581630d5619146f88807016601126f8c3731bd6387c2758f271be23eb477c8e790a3637b26f8cf050a2e39fc6f6c049103a1dbc143924516c201a26f5c4f507760e541ab484ba55601ea403c2c1059e14940bd855f21a63cdc0af8645007e0a3c12744eb86e615b4303884b100e13aa5b0cf6106f63d1a469c2c108aa384a426c02f005638ba403c4f5298616bc28f82c108ba0b2422a85e507a6157437386ab0e011d9e0b893ea89d70dcc4258ef708323c9c7228e0f1e9600ac3b384eb1db24fac3b18287100e4f0c739480786ee0dec9b08f6489d7383c3b384eb100e1424294852b22863bcc0348b610e45201e2b686070a0216bca61876711a637ac40380491ce5201e28094c3074e15b430387671dee3d2c22e82c900d21c9439187c325620d4425d84ef1f2a3de44038f651d4e100c2f285e90e02052c30b884d0d2d37ae77983d3009a4d840348f650e4614745b0d1f7103a39ca469c10b0582115479b813300262206a6786e68ecf15b40b1816b02e23bcc76c8f33021a14ac2808f370ece004c26e484b8832212c7ce484d8d663cca425c3731096117428f86070ada0b2477e484b8a3e0dcc30382c105a606e4280884b0abe05ec303856d0a3e0b4c16492ac9097147c1b9856d0c0e0b0416981b90a0213ac07380e50216115435586e70b5a212c013884d242a2d82426c0e5026e02dc2ad89d113ba37d44a4484b8a3e042c009884c8bab19cc2f244eb81ce039493c837726c2387c7ad837b1ee510661b982d301ca0b04073841909d6175493c81b91ded17561bb93610baa0dfc1be8dea8bab382c1bc8e0689d710641bb8f2706e613ac469837f06fa17547208e3b1c7a0eec4258f8c8bab17543e68f528bab05dc3e685f71da239a40d193cf0baa22026f4c7cd1e85234e2758f271bda385c6fd85f7034605cc9e787610f1222046f847cd89fe39d2275c4191c3e039c072927906fe3d6a20ccf2701ca039c70f81771c5a49e43e6802b1bd21064275850f009e01a43918287256220a47538e9b080620ac7a984e50a8a12e49b9482ba69e4cf473444199bd2387c7938e2d0f9a039c072927911a605dc78d8e9b10561cac20c4f1b86823c9c169845d05920e3432a926d0e0a14c40f488d709722f4c5ee8bd717b23b5e36685c3062211cc9474e9b9efe4d3c7a3441980564f0c0348e710096106472d44eb8056039c072927902ee3dac7a1934f10520a1c034804d00963bbc75b84eb01a137a67168de906e6234c2b68501021611741648e9b1ec20d0429484dd06ea179434287009d37201c7b94deb9e8e201c7a14de99c5a039c07292791eb6387c7938e2d0f9a05dc015850f2582013c034872325623a9c2488287105247dc39287c306e616e428088d309ca0d4c1a8854508ea0f9c1d383a91bd220847c3856d0b5a3c1429585e50b621a742dc82d30582117416484550dce37ac38086170fda12e474d86511016485425288a69bd30f346f493da8f9b039c07292791e4e05dc1b985771c8238ec0188f1b1c96201c76b8e3d0a1e013c3e64f1b9e4e17dc78d4ed78062201c7d08e3c9c5b3c9c70f817706e615dc16982c1037238b42fb8ed71c8238bc725802f100e38f4287804f00d21c8c9588ea71f423ec671d8ef789fe3bda7d0c04f0a1e379c0bb92c100d2124439287c31c460f049dd4ed79e4e38b42fb8e1f02ee3b5c7d8804f27ca3b7a76bcf2702ee119c22e845508c63b5c4038edd27ca012493b4e2d91a63c9c70f81770a6a0dcc716802b1fee3ec49668ed79f423b5a966c38d15aa479e93081829fef143c0278f4f00d23b5c14388290a86216426f8ed1072639d2716cf2702ee390471784e7005e3d9c7938177100e392c2858543264638b27d8c17708ce117422a84631daa4f940248e6c9f4305dc9f280491ce138b6034804b1c593c6e0bb8f1b06820394073810b004e00fc7c6ce2701b638b620c8e2c9e3703940738e3d1ece143c02792791c7600c4394885891a7387c78d83730c0e17c4793817708ce117422a846311a63d9c7c68ed5278a3daa7c6c5f102ee3d3c76f4f679c5e38f47a7c04f2791234e1b986071e4e05dc07280e724f2234c71d8e4b1c7a00c49a7804f0e51234e07380e524f217c40bb8f4f1ea63dac28788d29e9f039c07292790be205dc28588d31e863c0473448d38056216441482872786234c0344f1b86e6181c2f88f271c3e05dc29a80e501ce3c6c7208f7f0a164f1476b92791e8e21644148287278639c278dc3730c0e3c9c2bb838d05a60b241f083d924da380429881e911ae2a9c5eb8bd117a6060c094812517362c0417394d29e0301ac3e8c3c70fa1015602a93329dfb1c042f24ef78776530a76dcedb0a56149c7804edb9f5a14bc77c4ea7809e0d9a74dc4fd0c2e3ec47828e8b8ada4b3a743c33f06820e6a724c4ff1c9139d61dd83568833039420c80d29ccf04b40dc4e5582c605d478493af1d99393e27f83931c930eec1ad4e1387161b9a700c0e501ce4c925b0c3d30ac122ee27a860b073215721b9cf2706e63e9a403c38d26c11e2e035807a86e70dcc70f438b89ee1ad42ae43739caa0dcc1c5802905820b4c0df88070f1622ec7398415809e17e4270817706fa143c20a48bb809e0ce4014806b106a2d847a5804300823b6474f810302e2047445d875c96c30dec41848358bf2) (ReplayFast.packedGroup 6 0x5dc0b88ed89cab0dcc7588f1702ea3b3428082710016395406d8e8e8b273ccc0bb8f0886e7058c2c983730a4213d4305855f0d5e3cc22c9c37302c613d43058fd686e7164c0b18e1f04e2017402f8ee706e6019c7678271008e3b440b58e331cc6076403593411e213b4639a8ee28b27387c2c985251da1164e76f816304e2002c9c484f5026e006c70f810b059e118c8a18373048a187426e85930abe0a3c76882d3059207b40ad514382c613d476f8271001604dc00d8e1f02160b4c16482cf08c60a0c8a18ee702b607b42b684dd0c7e1872773cee702d63c228a1c16309ea182c2af4edf9c3e3b7c0b88f269fef0b4c16481ed26b91c4e389934a80ab0f1c02a4fd78d624cba7d0c5270bd13e36027803100d24b043928723078a0f043e192b1276e3a9a374c5030dd13d9e8fc92ae9ec30394073810d00c2009a79dc4f3007a4b2c9574f3780ba09b40ac4f2f893603e2795c4e102de150a78dc45d05921c0a77ec47f05de1b7a768cf2702d63c12761c0cb0cda3b0a767cf1f02d63be2752d1f3064d3a7678b837d1e213a6e1bf8f469cff11fc36f4e179c2e3b8c0bb8ef29c2f05ac0b78f16910f126ca0a91eb25411e1e16082d3037e168c164827100c2079c02f85f1008e181c70b88d700560824441888715521e1c039870b017a3b1273acf671c89396625c80fe9c5b00ac20a4e1784e2011c7188e131c950dce00c801b0a3e0dca709c1cd268e10aa707c3bb037d382e0428a909c0f0ea43f64e0189ea1582440c8810b5937f633d84229bf70394016884d277a389a549c4d5098e0f7c1e985b0951b2a341a48a929beb4f2c3b04df19c8a068c76c475f8ebe38ea6f6c683050537ae233845d08aa118c71e81a31da924562b693188ebf068c768411b8ebe046a444cedd1e764ec475244eb81b63aea20cc17b0abd0dce27a82cf08c615b498584dd0d6e1ac430e43718c7a1b9a138c4191e4e13ac1388e451f22383c1b98889122a3bcc0b5804d08561da43b79271050e39cc1b88e01008200fc7a587671db124561a080e501ce04342988027008200fc7a58ed902e24fac3b182871ce60dc61b893c291130dcc20c82711c1e3c9c72284eb1f220b4c07282c10592039c44481ed1ce6074448a8deb24f206e476c81a323ce2a126f5cf27083209c4707837305a613ac164888903da24547228e731f223a7c7a58deb24c23bca6f5c33700d60124015810508561da47bc870b06de022475d491582c605ac9ce8ef291130e347bc4837805605c49c14373883209c41b98f648e4f039401f93bc86e710641388e0f09d63e447228f2706e63d2c1bd8f011ce50dce1b984ff07763de4374c39306ad09c670f82c105a609c40dc83730c1613d42758f27059207b46f586e9073220dc943856111ae148c553816b0e691ba66f58f2705a613ac16481ed01ce03941608271037249e435583730c16119c22e845508c61c9c28485250a46148446b87350dd21c140b58ded156e2acc55585c324ed1c9e6f58f2705a613ac16481ed01ce03941608271037249e4355810b06e6182c27a8df10dd2057446b8727004e04b401f873502d601345508069155a1c8c05691f71d4a4eb472c47359c623be47778f011cbd1c9e46b8889123a05ac77c8eef078e397a374c4eb1bd63c9c16982c903da039c07282c104e206e493c86ab0216066c0b18125024605ec0bf8735004e235c3938901123a24543c483d307ba0b9c103891912520c0c23e83270dd20cb26f8c10b01ca039c1a0838f1be137ae07380e505820b4c13881b924f2042c1b9860b09ea0ddc6f58b610682148c6f8c027024a15826f5c2c105a609c40dc83730c160ddc07380e524f213d46f888370ac2148c469cf2f06f63caa41bc3730c160b041698271037237c42758f27250e235c16481ed021615dc072845d01ce04940918e01004e240446982e7126e1c0c19984b9127a2434494831129bd1aae01580311c7509c627582d3059207b441b827109d60dcc70f83d30c163c9c6f58df511ae1aaa6fac16302d637f42b290d305323b9a6f5c2c1059214940ae817d06651aae1b98deb1c3e09c427583d307ae49146fa860b0d56381c35d8dfb117601147004e0785820b241994dfb8c161aec9f788bb0876497429094d48d570dcc27a8f2701ca039c5b0891512222a9c0138181053a159c3554df581ca039c0858df516c224545538027025200fc5cd80a51d3937d630582c105920ccc6f8c17f273d20de13883d701fd201e92d85ae84e30dcc30582c108aa16cc13886e68e6b01a40278f2e8ab73b74769851525810e2e1c58e371e5e3cac767804f09e64f9a1c5c1711d9d09c61b9860b09ea16c42658e1f09d63c9c16982c903da09c40b1816b02ba157c35b8ee684e30b4c27582c903da0dcc30584f50b62132c79382c104e205742af88d70d6e2a14559833304062a92138c38b071e0e6427582c908ba0dcc305870301ce039427a85b109aa135c01384cb09a6118c2ad88070d261cd441b842504e206040948650900f13ac164838b071e0e641bb83730c16039c07284f50b62135426b80271c3e3c9c16083dd0d560ccc07f46ab88c61174211802901ca05f40bf88d701fe034c1908fd700d21c9c3c482071c82068c76e8e5d27463b2a1c5c3730c1616cc07380e509ea16c426a84d7004e00a42658deb0ac2)) (q (ReplayFast.packedGroup 6 0x1c9439191f7018e1c9c78240c788ce117422a84631c963be493b80c71d7d053622e82cf08aa119c2318fa700c603240a98f431c7a3c9c1e2837304e2011c034872524e21d9c76a872323ee0cdc16982c91cda05340358f6b03da1c9c0e88eef02f6017444193431d6d0b3e03182cf005600b44268e27276238da1e2c1530d550e2e00d92da859f3e9c03180c90716053628f856d0c0a0b4c16492ad04e2006427a851f003615b426e8605059e118c0a6930b078a187431f863d27ae4b442d743c5803213d428f801b0ada137430285d4829b147c302856d029a09c21c5c38b009e0dcc034872323ee1c9413883391e4e018c233845d08aa118c1e2805d09d612ec25e85151c9649dc75f93e700d61c2c044888889d74b0427583991efd13ae1e383991ce10e2e7d3806304e20e54027837300d21c8c8fb8f27019213d43058153078a149494383610ac205f41c543c586c23b4446b93e8872b006400d84f50ada181428f84dd0aba179422e82c90ce61c021b2c60b09720f8a0a9c3951c910326005827080c713ac7b98fa7019213ac138804700160dcc7ce837d0a1e018c1b2802b00d24b043928723050e1f0c9588829078a398c73881531cf2393c415415380ba396c2dc8152878b09c402e83c71d8a054e023813b1f4e140400c801b058211544098edb078a1cd47bf8f471f0a15b430383bb02a51cd60058fa71c9e3d6a1e2c13b1db6143c7d385010016006c1b982cf08c6139442c83510be20e9c79f8179026e09141e2861d1d163eb21e2c01900360b0422a8ff70ada054a1b2c50f06fa0dcc7d38de71c461cd439287230f864ac41b2836707820f147208e4f0d564eec71d47358f0e38da031c27100163e9c03186ab0056393c720406384e2018c287837d008e0dcc034872323ee4ac41b384030e6a205472f473586fa143c138804706e601a439192b106ce100c8fb82c905a6079c03187351dc6205642493108e6b0dcc1be8fa708ba0b2442f87350ada181c2f58fa10e011d7e1d3859389ca0d422adc51d103905360a685e882a702e42d640c989d609c402383731f4e0b4c164884d0ebe01a4392872324e24ac42ad833902a6079c0aa81ed00ba05342c98f171db239147398ebb02064f9c035870b097603241b34593867209c40238373109a01a439192b125a2143c1b385931cba38bc756806b0192032c44687068b2709c4023837300d21c8c958850f06ce0ce439281030b26398c7198eb100d60324385459389ce0dcc2878fa727ca379c7118f8d1f61156e7b28f111bd62024769415384e2156c0c18153008e0dcc4268fa709d61d7c0348723256220542c988cf1e9e20849f285f71c95164e7d3856d0b252056138818302a601740238373109a3e9c275875f00d21c8c958872524e2006478b8ed91c8a39cc75d93eb27ce3c044098f4b09e23e447cc88151f291d7e138800b15160ddc7b2837f1bd1156e42692d109d609c400583731f4e1d7c410855b151637ac7368e0b15092a2e1be837b1ef2393c7a5455b86e613ac426875f1042119c22e92d104e2011c22a846300d21c8c958855b15222a2c4678ed495232a1455383dd07a60bac55894d315512a2e1388047109a01a4392927110422a2c2e381f710123e42545d2d104e2011c73a93e50346382c73948cf9cba4cf476e455b909a2a44555855b034607dc73a48219d3a3c447318f171e3e142c1e392c08ebf13ac42692d104e2011c1b98fa70ada181c77b875f1d3a3c5c786806909ca1c943e183510bd20e9c26094c28ebf13ac7d392d11dee181c2dc837310422a1455982eb1bd61d7c101837b154a2a9c07e83d315622aa4a698aaa90434b444108e751532068c7ed8e5c904307f40fb8a8b061a03f454b8473091e117423184ab101647c48f492a101ee528c54480bb01862a7c54a868d085913ae138806109d6060c16482d303ce011c00583731f4e385c55788211de63b2c7718e31119e3baa557c3871c912086138804710423c7c7c88edd1c963d4c467c37f27c9208642692d104e2011c393876f050e01a455781d9150a20843af837f1be1208678b837f1e191c9e28b842b119e0512275c2c904e20b4c03081e700be011c00583731f4e13ac0c28e1711021c9c78f8f0d1dc6398c78b8e3306fe4e8a393c3730e4e208473c8e731cbe4a8c73448218f0e1c8c14391f710522ad441093ad1f212ad67798ef9269e3baa440c3871d1d1c9e7d383771d1e22041bf8eb30e4e036c74c4aaf9ce60dfc73448819d761c9c06d8e9e8f0f01a49e18dfa89d713ac78b8e3304e2398c0308ee3008e0dcc7d387872746395478f478786ee0dfc7478f0c89d709c40058fa70a0204d40cd813705920b4c03081e700be0dcc22e82cf09d6395446b84990f0e3b34554847d1d362ad42cb888106d614b455782890e0a2a8c7618ab69d370dcc7d382ef1d9e2ac425c83dd154e3a3c74d8f9c9d9f495c36f48818032006c7d382c108aa2202766c5ab07ae2ad4558847f05de0cb492386de9d1f0eec93a4e55859209c4169806103ce385c7d344eb9f4e09c416482d300c2079c1b984eb11ae385e2b685290b27181c2f444eb859209c4169806103ce2aaa1b9cfa702c60dcc70f8e8f0a0209c40058593026e090c70b805d1caa05dc2758e9e9cab0dcc70f8e1704e2017472a4e8f9d1e3c5c0ba8ecc9d1f) (q (ReplayFast.packedGroup 6 0x3cba529ca6514a6170c50743b38766500ca41539f864e47cc786539d8b1a35ea9c3c61f28694e1627d84f704a14e0e2dc81eaa6fb13f42d7487590ea1bda9bdd45304b947b6a518311093647b29b9c24b25e604d29b5cb311716221c5c353438a0216ba0a7c14f03d54c5636b93149faf47a47eb86cd061247c48f493430f4e06240f6535da68201740f353478b862da29a1c30b0936213412c80f6a68307b40f3852b02bd4cce17c947aa663188440c532f827a4252995c667282d4c9616f8328a6471d5498fc73d01bd27a64f489ed004d024610a8090a633216c36f4ee389360c448f891e91dc54bde18d948ca5e7092c282824ea5df062c9604e9b849a140474d52eb81ba1d52973c8730df14b6e43987590e4d06be76281aea5a30c1419452cda88e2da2965d20323f54b2623c80a70801037639e80dc9e8f029c7a352c5860e0c3c67052c18b8e39ca956c71d10e54aae18b8332a547486419352978cce0f9c397c4950e5d4a3e9fd80e2a4c311e493052798c1e1c4a934c4972851498e23c82e124c3029c076525d859a08ec0dd525ba84a0cca92bc6d105ee39140dd8455048a1baa379c3070de53d96804913702ce444a11bc2f7046e3d92903c0a72981481626784d50bc947e63cf825ca3cf0bdc32485a70dc9450e292855e9dcf195c05d8ee6a27716843064ff782ee05ac89d4fd78b72528a7d8ce6d0ea93eb617792049f3b15243624f9987d619d431f8e9c9f2b0c4424d92f729453e4681881731fe13e362b68e449f0b33743308cd09eff3ff4804816d20613de610d827e9ee7402485280db21c93dae8f88f0c9db30bbc23f8ed89ecb06d416c4f6182d62ac27a9c64b04993d3e16681b89e97157c95d85210dfd3d1e17792050e9e51ba7a1c5d31b353cfe2e38da09e671e7c3a24f3190ca1c7441544eb825e13aa795d44f295a1bfa793c53923193c7e8b691690be645aa78bc0c104bd3c4605d82889e1b126c9504f099032498a782c2ff064d39c604d8e70843b0874049824a8e0b1a343824ef98b421452379c6630de53bce09181bc9ddf178c9454eeb8cfa0364373459f8b3e4a52719c497285921d671988749dcf4bdc4264ee3909a4fcc07b4edf83223b7618e85df03d93b6e93494a29db31b7c91684ba9dab0b141254ed385ee04bc323824c9da306240dd4ecb88fe0bbc76580ec9d9b18b4a034ecba45a47ea762c7790e9539e602e815c9ceb192c12745558636086c2aa8e790c9e19f473a92a50bae176c140828307164b3c01280d29d8712649504ebf8c3e1a8a75dc3031d4a1c9a75bd1f301f13ace2b681ba9d6313049984e69859a0afc1698e689d5b0b3415f824c9d3f030c6684e9d843e1872389c71315153a6e126824f007e04d274cc8e511d21372527ca4f14a61372747c58516bd39e610f863f252139d632386be9ce74a7c18694909ce3187c1294e6d8e7a038271bc68b1c6d39a6912936b05b1398e90c832a9cbf0b64912819509b9391617b8e449cbb01744114e5b825e06f272ccea5254139568f983229c97064417b8063240e06e2724c2b703b939160dd8e41846e0b6271ec63b108a1fc271dc5e309b938de34384dc9c671ef41934e318bc20e82717c0cb092a03da713c5832935388e09581868f6319dc34084dc8ef71ec43bd4e1f8246061a70bc191037517662ec85dd09b9382e17792f29bf71b349474df18a223caa6f5c2eb29a537a617294809bcf05b49c24b61861e51920a6c4e3029905162788144956b1254a724aaf85ce50aa367c2f72879021e02980868ad71b3c2b5478f867a1e3a3d4c33d0f511e4619e879087d30cf41f4421982120862400c6cf10011cde08487368e1f04243874709820e1c220c7c107031d2aa617588d2909b126c426481d8616207228ac2f90a2912ee17784ba954b016c9f44a958a0a538a548c47728d92a2e01d92c8950b01049e8485f82da217a32ac3410ca9204e02c88129227010c9be491180864bba487d469251a0cb246bc46f0955234e23e94e0919f11f49ad94e0911b11f4193921929c12226239888385ce12a492594d8909b0c4437a484985de11fc3a3885d01da50e48fd482b88ee029c17780ec9043052c975481d8926506240ac49f06361c023c3c489107d1cd67218e4108d11cbe94b80f68e4f125406180f68d5712a494686f48bab0c649f845158c8a1b92275c2f7284e093225ec2e3284112ee23f80ee88cf16ac94a43c5863a177c37f439589321c0437e82fd0b7250c407c427b8cf209ea131c4fd1d15098613182b104c10d96026937a859f15b40a9c5290bc90536286869f0a890516116811e81934b140a2406380c6387a063c03d09e64aba031cfa700c6182c7d380c9018e119c0318153059e14941bb84f505820b242b0817d02990b3e7d38063018e0ddc167839504e10b3e7d380c9018e119c03182cf02a7054c5b042cf818e119c7d380630192054c79384bb06e60f143058f5b06f63bbc026842b0ed21cbc1bb8365074e39b41678e3d0f1615946f5817f11a512ee7b5837b1ea6393c7bf446780c6031c138805f1f4e13d429183770c16157422e8463059e3cc4358842704a90b3e16082c90d7605361998e58818f3c9c0648fa700c60dcc16980e50592039c1e2814d06823d841c781e71c2e235c4888027008e017c16482d303ce235c487891300d2) (ReplayFast.packedGroup 6 0xa0a0e0c10d038155e695180eeaadf1d1c41551ada45a520a8c0c3030e4d45ee17b916590920b340df515f86064ad28a2c53109b940361888dfaa017402c1bc900ca04f457c1bd9164a02f45ec1bd9180a00f46b480b956f204d400e8a2902702da3fe2800d00720020de4801557785d603b2abac2f90dd555ce16282bb0499025604a80b0aadb042cab94e059c0a3c2aaacc06701c12236175888c9c0b38140bb8f349fe73fccaac4517839a145a8d6d56d233e0dec8d65573821e06eaab8d56d202e55be1bc901eaadb0df41bf919697c311bc2368be0a5a30b8c968556b8a0216d2ab4c8030cdd559e2bb80629c872cec1a48b3e9c5b3d8c7218e0d1efa38b47bd52c389ee13ec126514582d605dc8a245178a2e4b0aab2d1f3264944461829110a4bb0bdc92e48cf85d607fc4674ff785f2533c37546ab891a1aaa7f9cff72aca05b47f955659fee4042885d10b1ff205947f4510b82e205ac8855563861a3adaaaec10b2ab95586247872101e9397e17b8e5eaabf1d1c077555d821a0602aadc74715514c1627f83569d6f123c39080f69c830c0c75b423f847e3902891c6d304364c120b4d1232ab605a40ba8ff8aab73fa40b7910aa247448c8138167228955668988fff02de454aaabd1f12541485e901832aa29307440e59148a2db07648b64f53821604447a9511185c6485a7a9c4db09923d4a25ec4bd05c6486a825d04b0352444230bc24f0c2e39d69798e74a13f437c80280db213d1a5e26c84cf0d2d3b6e8f4819106323b6aaaad3eb2aa74c5c71741d3861a074aaa8caa924324c92aa7c4d9098e1942aa6c2bb0e01234e03c858711a55066056941927d5552e7178c7aaa93030c186953aaa8f0c343934e499e1a1d5c3c085c503f604f47249536aa8b0174212548d822a0804845437388aa52341b95543822a0804889508d81664232975c213014a4f44a9b816725d54f5e05693d727d54f4610982e7014a3c349e8822eaa6f0c440609536aa83037c39c873b0f3e1d1c12f953f8556498273fc2ef10ba53d473f553d818654ee9918726a79318cc9e455398e8a1e4c17380a5155e08cc235861f0dcd54de9bd8f0c83a747c43cf87a701e6074c12e41dd8b8a126c109830b0d9a07dca80818b10da1d4c0ee550fa44e1b7a3bfc47f278a20120eec77f0df2543c0ee553584265402132c2d904ca079aa99c4f509fa1afa74fc0c11d3d54161849504aa6317a494c552f89ea48daa8ec5050c9953dea8e94f7190d5476317951caa5b0a540a593630ba954ae2828652a43b0bfc90e552989421c0aa93c111004600640698288aa4b169c32186e4a4230c2490854278182509aa91c16f226d548630f93c8a7f70c649fd551f95e204545c2551d8c5a31c2a8dd401291e1b92975c30b0936030497580f6aa331a0c069551785ea50d61899434aa2b084c9e4551383b244daa88c2dd0465543e12d80f6aa1b2a446c5550b8cea19fca395509838a097230dc52d0c35530605494c0aa0f3c3433195058eaa3c5e3d18f16aa070c241888ce0aa03062c17287749e2f084c78b54ff8a02061a96dc31125b651129cec79504653b9e18c814b0622126c4108ee705011dde6428887185508a63bb8775045206aa747ce8f1afe2e242c38dd89d1f4e742c18e8ea73b4e745c2446785f6119a1b8c2fb06e153f617d82d8a9f706e42b694f98a0216b29e4c2e727924faaa7bc6331b6d53d62bb81bca81f0c1ca0754f385ce1e4c3cd87a70e3a111455754efa47a2aba3a6c2130e9953b617380a529d34f5c55754e7824e16a40de54e5862e51baa71d22b0f69078e18a82f303c54e7e188939ea9c3052c18c92bea777181c0de4875860a21d27c2d3bb1f09537e26884d70bc953768f48eda8463084c11854dba7d648b454854d5a5462abaa1ac2930665505615b821128293d0e7a1943518254f2605693c89e873d0c60694d38b862fba7a1c5c51e8552d64368747155d526e1828326a92b030c06f546d890651b2a48c4951b9552362bb94a6a9030c54a37c29d066551b62d294658c861b8a382c31b0e094dde24192950dce16542d29376a8a70c4c1488332a87b02b43198232a873148c26e54359e7e376a762c2bd0505234ea428ec511a550b6109874d11a51e363cb878ca473016c91c8aa4a8570c640a5829128561d64439884d2946195c2dc94b4a8570a44188849b01ee02eca12d4250ba9214e189867d10a550a694f8b68a84f0c243cf825d0276079aa12c2cd10414c7e98f8748a8331d143a487a70f2e5252a0bc19d0f4d5056140813b03b94fb69f693ee8e831d043cd480789fa201aa03c3030645500e27d8136a7f747a477182cd1db5078e0c8922b10da3b6a0efc1e30566077a9f9c5eb23214fc627d81bca7db1d3c433921ea43b4fb490e53ef88fe2aba9f6d4dd06454fae1738479015a03b291ac47f015a48d29f4c7b51e0948ae177847f10ba48aa9f3c745155d4f962bb81ba9c5f0c24717522ba4561b7a9edc30b288d4f663a380eca7af1d243cb822ea423032c24a825f28a603da118c323242208c29e8c7970ea9446608a9118a79f06243d353cb862a0cca9e4d23d04654f16432871d155d4ef69dd8ddf0cce372a9ddc6630cda371a9dbc305288d38ee2f08e3aa7634a9c9b953ad85f2004ca6793a9849e00fc12653a389360c4407b4f2f8622))))) (q (q (q (ReplayFast.packedGroup 6 0x7a40b58593839a2a8a299c12905960b4498382888a5b1b54369852d2b91141e36b86d506824512271c6d70da216b41d38def006e164a0bcc57d00021f22021c04302f23d02021c0431e0d0e1e01f93be81270dfc77888011dfe04a4781814d104e20a43e18287012504a636a86d30d6604a2049c03115163a3401f8243016a024c9f18eae859f0de4545412b8daa1b44737404380863882094c52d082e1a42021cf412a56575409491f7104a010c1be816302563ca43b78287009a5694ade82cf029a3942167d5d5025247dc412816300860df428885430be24bc434e804d1e5220b43b782872b4a0b3c72985271c990b3e36b86d30bca57447d7412b9e523d04aea81290ede0a1c8fb882500860df4aee87d325ae100c02695a52bbe119422d845308c204ac1678e6b0e690b3e34e95c106c257547a0817f0da60a340918e7b0d2a1a7c2998ef723ad04aeaea8f4102c64bc42718f831cf639aa021c12923ee2094aea8163008604ac78a85110da63d241bf8859269e577c2f88f811ec60b3c7be41c589ca0dfc98e412b838a4f0409583871e2507164408f6282574f041bb83872bbe3da2021c12923ee20943b495d50a223d040bf816302162004095833f0086141cae0885f1cd638b4727828d05360a5c53581c50bf2150431195d90a4e3dbc34f8f708c4717e4288810505aa0b2c36886d303d2183479281cd0ad224b460c8c17177a1f24331862110a1071636b82d508ca0b5c22d82cb08a63e947b495d90c3607a47d1860d23ae17dc0e6869f182904ae7a08801025247dc412876f050e0134aea851102560ddc1c68f132b4a38fa095d5bd02c63d7c1bf85450d3a4eca094c04d2baa3d040bf8163038a0ddc1bf837d0c462004914812902560a6c09182971eda3c3c7a2842b1eb13db642f9275067e01341b281c30da6042c7278a6b08563c941ec85ea9e4b1b5c23282d708b6114c7d58f6d0c1a186cae1869f1f5d29ae28881050dae119416b845b08a63c4c7918f1d0c3657647928f210c1a183c34f85f32b8e15a453591e2a45348a47358f0ea45310ac7358f451eb357647aa4e6b922238b602182d50586575a42fc4e109c63e944408f6e90031b5436882450d725472311cf150856572a0e2cf412a563d04aea8e2d1e52071441482872bb657547168f2910be39aa0e2d5bd02c601342158511028e095c1b281c32bbe150c2a285f10d3a20040a68f5900620cdc1b281fd038a058c026842b0a22051c08295a70e4a0a1c3e185930c464c727acc6d50da63d649148f5490031b4c2f58faa8c471b4436986330c5a188c3f9839f100221b43798d2b052e3242a95c6d50da20914a954e2d9c5a3ca2aeec5070daa1b4412286529cf709147284e6f848a5472716c163009a10acaea885f2b8239ec2948e6f2b82058caea851110be013421595dd104a20a414395a51cf6149c29492b1028e0d940e18f4102fe0b5416186d325ae17ac3038e2d0726394c0df86670cda244414d8d5cabbb058c026842b2b82010caea8f4102fe577caee85271f46393c7c055ddabbe013421595c12bc214a4aee55e1ab8214cc4408fa2abbf17e46f855ddab820d940e186d30a6617ac2f886071be23ea2aedc0312b4d576636b82d505961b4c29481e70bdd575e72781beabab3d040bf8f9eaba717d470955d18daa1b4c34886930806095c42bc85725ad50e636b86d5068250e2ae7c6d708ca0b5c22d84531eb23d141a0861aab9b148c0c255cb9ec63d247c085292b81572620b869aab8f13842f98540ab8b3ddc7af837b1c41570eae18b8d182a07d469355c38bee3ecaae0c6d70daa042c19f850709b93ba636b86d31dd23cb4288934f10b23cf42f88152ab7f3e8c9a78f50ab7b13942718f56ab770bd437355b982da016c06455b7834a4aba823c015074912ce0d29046882312cc20855b585324f2a8b6c58322d90da602c840706d1032628880c8ab670c0c16e82130646074c3d952e789360c3c94f85d30eb24b9aad8c0a7263e4982ad7c5c51bf54a6e181848f25354bbe04292eea8f70be4240947aab5b029c7d6924b0f0d56ae0609323254104862798120ab5356a48da476b810e1e2c398876aab5340bc1bd91a6ab4b00acad255a7809a56960b58068a5af147496b4833875a00dc419881ea48700f492155a3a60e079aad0c7471f59547ea8f8c82a51b123c255928d1099567e5ba858d1ae1445e809915502e2445a090c12106a9496e179925aa3131abc3589188a487490c1aa4a9d8b0e2a72aced4c501d555ce17895730665566e17a86e4ab3303041848eb6ab2f14f40338384ab2b11fc252924723f5564e7d6931701ed564655793170e4d4c961019324ab1f180441e8810ab1b0bd42cf558b863a1bfaac4c52304a90e862ca83a0ab0f0b741935585810a50c23d7c6cd03161ebc5b05583891212a2960c085258151e6548863728f1560617380eca2b70c3c3555027a04e0dfc1be915aaaff04c4099800b0982057aabcc169112d15561478554aa4b0beca924e31833238c2719c30f1c65051601c8144a9b30b9ca6c555f85a6018c2bb82c1037d17f60fd85fca8c30b8ca305499861652628b6c4711d9d45261858baea2670b84abc5075aabe1d4a275c4f709d5419e182830105fe2f0a831d13320c641d40e69066a26745248b69132aafb0bac077557b8576) (ReplayFast.packedGroup 6 0x95c0a485d30b9a37049988dc282df1acc0bc816f1e0d05e636a86d30a5e09bc349416f8be204ec40095bd0a1e1acc16886d302de101c96b84030d2a095c252931102da3a4c78782cf0f86209c0e240599f161acc02a82d10dae1b54369816f02f2143c29f86910d26100c20d825704de016402d838725ae179c3ea81c30edd01667768e8d1d5e2a2c02c929c8a7f14bc78385270a5e3e2c40082d100aa1acc0b781790da60e1c12b86950806101c96b43879f162004252805b05a20e1c4358407880e1f3a252c4070ed10e1e02d8f8b100256f428782d102920e1c0e28827080f1f0c25243878b8e3eca0bcc6d31e9a3a8454583f50f8247dc958834f0a1214bc2938ef51f26016c96b92d9080605e434a434f8daa1b4c3488693080609bc96b8ef482df1acc02a82d1008610cc12184c1054609bc0b78e111dea57440ecc16b1e3105be7108f0702de57420e2c5330a8505e612b81490ba6171c6df400180aa0d840bc839b1e8200042f8851900aa0b444008f5f038a384470d84e50d3e14fc41388250f864ac416788131bee0e1c6fc41c59e824f740008f411ebe01547cf8031009e200428c82d109ca101c41388290f860a1c03482d102ee07145458f22838b05dc74941799e8200042f8851900aa0b440ec880102f23d3409595bd0a7e209495881c51c1105e6400851905a215642c984e502f20e1c1a78e1b080e20949588624880f17c4168853f0a8605dc20346258a3207121a7c4e50be2146434f83f50a7e20949588df7038b3a9c20193b882f3164c27285f10ab2010c400851906720b440bc8433038a386c6fb869f26922a2a0e2c625263905e627282d10086130428093d502f2386c7d28eff263a48ec6f8417989ca183c34f853f104e1f0c42181c506a60d3c31c81791c29164e02a8559100214641688f971c22164c312c7c125623a9c20183e1086d164e1688a8b070e3a822acc45b0cae11841b0842d2771101e34f8f2283b3195c02a836105a2010c22d84611ef6108c70685591d72101c0ec8ad08ab33d2400085f100aa3dec7a08e0d05a2010c0ec845b06c2195c23084230a321b4c42c8ad715a2209433691f726222b041368ef083b305dc78a40018002015416886d70da63e7c7d98f5f09ca07647d48f290bf217ac2f281c30a5656e478345339c420e2e0b78f0683b3139416886d70da214042d693431cae0e9c0cd803706a21f1406ec7310f163a02000c0dd0716000426080dd1f16076428c805505a2010c16595bd0a7e209c7a087c3086612967da8f5f059e3aaa219c03f275d07664008f4081bb01547cf400180aa1b5c36a810b03b2000426e80dd1f3e2004219438b8bee3ca206ec04302161b5436b84dd002604dc1c5805501ba388416880550596089c0218433048612942fb8e931e1e49e479144a5915a29b40b7828f02be3c1a219c04300aa381445685f71e1503761658043002604dc11382d10dae1b447a68f970c1e1c4c750824301ba3e3c2d68e0507a6225a06ec04308663814456400180aa140400080dd0be610ce2fa8f1881bb01547c785f71e39000602a85050596140426f851905a200047c7853f104a4ac499e8e768003015428282cb09be146419c82d1008615a40008f4d1eae14fc3078827104a1f2495881051152204c7768eb527aa3812000c56900aa076428282cb09be146432b836106720b44021845b08c2000421680bb0cae1b443698433086210bc35f8d5b1ab22b546a28d5127aa1bbc23b84a51e0e3e7c7da880f02de0fd406e44338da2299c6f18dbb1f3e3ed43128f0885973e7c34f8fb48003141426f81d900aa0b447cf85690a320ce4368853f104a4ac499e80011032183c73e40018a3214fc41387c3000228f453389d914de0d4c21995ad1499076628c865700aa0d8419c82d10086116c2308f7b1e92108c27281d90a0214147be8f830be615a4307869f0a7e209c41287c92562041453388131de21b0c9ea8eb883b3139416886d708ca1b5422d84530da21b4c230810b09ba07647be85ad0e6a3c541d380370bee0d4453b8a410f8619849b441d98be615a443d8a77148219843348f0880ab01541cc8f8a80ab010c27d859305960b540f682d100aa38d47268e2503a20f1c5e94055808613ec2c982cb05aa07b471082d10dae119436a82c308b6114c230810b03b206fc9c48013001613742ac850900aa3c8493b8f5510623e8a0ecc02b008613ec2c982cb05aa07b416886d708ca116c22986d108c2182c416853326864a1c1d38509033601547908efb24ee05ac3b5405590a23b94732806b03b20152428cf011cc205ac0e68aa6905b1b5c368860b0b59164e28f93de85a30b441bb93c12b89163e35d843c8a67182c2b0412b8d3a1a7c796812b1ead14462b485f30b1d0b46168837727823d7a168c53306fe042c28885071bfe1b5436b834109ba14a422d845308ca0b5c30d8e1d1c1a010c16582d106de37e4144825b1c3237fc16a82cb03d2380c0b685928a5b17dc0b680531c251446299837f06ee141428084e5066e0b2c168938f008e017c0308df91bfe383470a8e1b1be61444aec8e190ad207644168e1d025209fc296482d820a183c12d84bf0edf1dc40a445338c4614cc7084623821613eca1c453386ee010c16a82cb1ef63cd40948f9b06de3af429993391dea096caec8f931e32)) (q (ReplayFast.packedGroup 6 0x31a1c2c1a320a50da628c836886cb0bc49554121807a04821a9c33f068256a2167c4a1080d008601082698972083e7c58f8706860d1425b84b108d100861678021144508261a98fac838346b4554406f85e65392010c26906ee00841f1802100de12b4406885d1dfa15dc1678747038209a41bb8343067e0efc2268a0511be28a410494d912ae10f442e8efd0aee09a41bb8341067e45ec9c5858f0532248408281fd136108261bb84cf098e0d0419f8345232e55c48cf83630aba46242118a1c80df0084167847f00de082440683650955082642e81c1819228a2037c021059e09a41bb847f099e131c1a0833f00de04142ae869d231212b4406874710ba10cc7d684bb155e47ec01d84ef06aa1f143e38731108a01ec9a5806b0c1e41a2037c2cf095a202c40687e50e8e21742198fad097647ec77e803b09de0d543e2879d0e62207c03d878b00de281424583cc804309a41ec8021095a20343a3885d041212ec77e81a7038108261a0916706f640220e0c47f095a202c40691f10e8e21742198aaf1dfa25344f088d50aee4e2c94f891880430f642f882cf04d20bbc23f84ad101a20443a3885d0fb23eb425d8aaf23f63bf404e84e90aee083c0d3802113ce139410440218be2009400d8013067e008446d89531de64e2c0e0889d123a019c0fc83851f86379c7fa4209891612b440b87bd10221f6440586cb073a110c3f686110f221e14420863b2b2e0822107c33f22c1082610792b7041113961a0833f06c64672271c10702121dd2167c2cf09c30e2c256435185e256d2167c2cf29b6135426784c7004a006c00984d90042258c1a889e9141e0e7423085770b1a3a649c58929094a1d1441544a5a3e24a7a230c47f28ae3bf21a8c2690db2135426784c70682136419f83d9149e283c1a884611d3216bc2c2880520324664838886306fa0f1c232c83d0bf5118650784d9098e133c26a83d9149e09a41a0833f0ee6048c77989290bd239fc2bb85c7233620ec2fd837d20350d4626c84c7099e13545278377067e1584453853b23510b3ea6d826906ee0bbc26a84cf098e0d0426c833f06920d4440684ad12c627b41ec8a4f24c21d3c4338efd100a15dc74c8ef327161584453892903f60412134c26908c2288c16782ef09aa133c26380250036004c26c802107a60f7c4f48a4f1e62389a230c3dd059d116e3a9845385e2106e10d828b1091101e1a083451bf909a61348407083509a613484ad101a10ce3a3885d09760eb477e441b895a09a4406835113cd101e1e982ce871755bc406426984d20e2c167847f067e3d6c7af8407241e121c255880d0e8e217425d8efd067e0d048ce901d20e6458441a91a90732469a203c269059e1b641e9848484d312dc134438b859e283c177847f09aa133c26380250036004c26c802107be0f4c527945913d10e1e3a487f907f10d962458a04869f11fc25442cf869e0b3c4eb4353a45a3bf21a8c74710ba3eb41fa91fa869f274417780fd13420c0c951882a85af187c04d8eca85a31b4c24f920e859f0bbc256880d0e8e49844e84269867e3d6c7af84b1241d090e950897483b309a496341c58ada15bc0f6416f8982132c2d84149814e2ae2095c4e70a850416813900081930bb42c284710dbd024e27881a31bea4e52030c06115e6375c29d8d5280c30184578853715a5018629c853d1aa10166927848101fd010e24095ba8003010c0008913279a0b541618e0e806f0bbc90d8efc805301340b595d2800300047bb80290c463e7a014cf5f1c4200047bb80370052138402c8fb30dae1b4c29485ef0bca070c2f8806107160b44049804d0191016601b8f8b071a015479e40379e5200dc28580290be6138416880591c1205dc2a1882523ee041477680611e5904160e6836480c3010c22d84610a624ce4030924d04de49b41ba838d084d016601484e105a220cc02c8def05a21384419857702ee4d3c41387c305a2010c16a82c3037e2a547288a8b1c56090c9fa405980520b4427088331c7100de01484e100020b447a288331c7d00a60008f7705a21b5c36a810b0682188c0148f4d1f1e1404723850709ba3c6401b8ef50a1214a47c981cd1c2205ac02693a12b4d00a61a086d70daa042c014852909ba14047d44055a60e5762014c10b005214cc283850100a900a609580591e521b5c36880291f464d0c1ec810480530b449a788270f8600a40a480311c29052601484e505a2010c1a98149026a04c42828fa515163a8c1218f38829300fc0538ea280530b44021949d020a00a43af412b80020b440858f511eaa3c3c28085072b9e3bb40958547009a382202cc34105a21b5c23282d708b6114c08580591e5256fc9a785010a0e186c7748faf2a5605347d540599e5220948fb83410dae119416b845b08a6042c02c8fa30a02141c30d8efb1f5e4be4760836f1f01016641387c309ca0b4402185f702922b541c68f7d0a02016427183a700620d420a4c82523ee05241a082d50daa0b0c085853128e606fa0a4cf07039a0d9471041058dae1b44ab540598dae1b44a7c40559c2a05dc78e40019e823e2c4008fb500023ee47c5805505a2010c359805902f205bc77a81051d4210cc26095d103b23842082cf4d09de05e477a805b0a3a041419c86d10da60fd454587c123ee4ac41a792d725b2149c2018f930d2a) (ReplayFast.packedGroup 6 0x11cc01089fb1232123c17984ab103e23da48cc02113f6083c07884d5098e16b4239848f095620343a38aa911ee14fe26a84cf0a7d244e01280130162243605390bc9203008454148e985ea0cca456c5871bd522a624185ae914f0b8c713489d804229ca44bc2e11e0922063a394d890f70b84ad8486b88e2566242fd30f062e216418b8025003652ec069880110be260c4bf89410186218617395b090bf123c239874c90b30bc43e2485188e60b8494d4845864203fa421d261014e4a3a420c0c31d6d20c60618a0a8ab30ddc2ac481faab620323b9d54f0db5035e06b872186424c3a2a1c4a9101a1d1c2a191da8b6b008453d4341894e492c93042cf8042285a06bc4a307be035c23982cf091e15644418948859f0b3c3c68773099e0b3c06b878d0d2e177c00d82f125560a5c0ae86070c120f7c251959b087a091440f42cf81ae0f7c251883113420d4c39084a1086904de2dc83c881af0f7c25180d7026e0d041a9413787be0f6426a84c71342272c95582f305ea23442da904f13b9035e1ef84a3099e131c012801b00260d041a982cf13420a4c14c829d01ae02dc09b815f112e442c84f4341868210da41dc2f105324aaa41ac94d155223023b9c4a308e600843b9899690675364480483188de0f644d247219356122ca5c890d0e424a7a416c2bf25552096238846f13f51a5e18b92990dfe128434b481f86a655e2400c31b052619f476294348f8f0c34ac847c585320cca3cdc0c52b611e3614583648ee75664078474d8e424a82379ced506651b6e17d85a10dc918ee17d94328c374faca2483fa81c7019c0714559887a0d4a1a2c63b202e40421a0c341004a006c1a292a5094219ec068842c892346040619322880f062c0428e7281e303fc2ac84d5099e131c012801b0026136430d84911252101c0788a4f0db60a7414980af114e05744c581fb265d1b6e26c84c7099e13540788a4f080e1244494861b12c60b9c2ac8a570f161e3436d82911316084c18382330f2647a43cf86f32656299451d84a12a611b6e52b84d9098e133c26a8a4f0ab2229c2af81fb0a724282078c61b004a004c05784070922186c4b186db1316084c07846db92c6156426784c70036004c1488293114e04dc0ae8a570f1a553c851909902ca424a09cc5a1294d03c620384911252186c4b182e70ab2133c00d80f1046608bc3c68a57053a0a4c453815d131604f484a81711f9903c620384911252186c4b184c7002603c452b829d052604dc4c58139060e0624a7940f18f2e21843cd871d0c36258c2ac878d01e23eb45578a5d08d6529a078c0f10c36258c17385770b421b6c52e4139a66e03c620384911252186c4b182e70ab2131c012801311d204e40c5874d053a0a440578a571316084c18387730f1a08cc3c9879b0f4e1c742228e91034603c23c6c63314451dce744878d045d1d362638013027223a449489630ab20094453811503e602bc8454407880e297417a861b12c60b9c2ac874d0f8a168437294a708d603b4aa7874523e21dca3e2c4911252186c2ac84d5099e131c012801309b2293c50785e90b8e02bc856474d892224a4474874d09b2131c26784d5149e07dc9778a0e8e9b1244494818b080e297417a861b12c60b9cac692ab066627b453282fd06262aa4366874d13151dce955943514ca3c344c544078db2101a248c77314ca283c18a861b0ab2009400d80130932124419982f514ba3eb43a291f1015e4a844c592a51476034c06190848923186c3c583310ee6299436989630ab2131c012801b0026124414892a5114e04dc51d80d301863a0c841907f02ca045484088e903220762248c49114ae186c4b1898b04264f2451144918ee6299450783150ab252ec1498a3b13161244ad54773862a186c4b1877309360c443e2829d0526229c975898a8f8b186c4b1855906660af417a8a5d08fe564cac880bb018228ec6f6898a8ee7101c52b86ed0d9a0c5430d896305ce1564267802509b21b4417a8773114e514c4c582250d261e2c109830b0cc63aa416c93cf2a711dce17a861b12c6156426380250026058c09b87732b1a27b43e288e9022a01e4057903a8f8b168470b478b804a004c057477382c6295c37684d5099e131c26c8a4f0abe14e452985e523a5186e30d88a7052e0bc42ac80250036004ca29898b01a2030405890848edf062c0fb8e0a8ed70a5c1b2461b8c360a641788025002602c420386c3058a0cca30dc025002602c430d828b099e058c00d815f1316156401280d101824204841816b1f91186e0b18559004a006c30d898b01a20304842461b8ab23a5419f90a71d2e0bc4263801309b2086c189861b26aa39d41259373036a189481f90ab075a27b23afd20329e11cd616e8eba8e630a2c9b8471385c63aea377c2f10c351b0e32282f9049d18ee805837d06fe45e231cc2130cce4842312c343067e16ac9204623a43203b230dc21b0516093a2f3c21b05161736189827e8b2700844fd88f71552163e92584ac8ab3029c5114547814e279a2a1c021014e28ca29fd2230bd114ce1878dfa8a630084519451d814e5672285d24f0dc60be43284509810a41ea283c47d2b2113c67d3920e89df006c13844ed89da27c42c688ec89db160c2c288d4884b127421244e58042270a219c315257d101e0108a5c879b13b4adb40c7834a))) (q (q (ReplayFast.packedGroup 6 0xc6c381401b8b864732009c4d501fa03c4009848f0956202c8f491f10042009400d8b61253e286200dd1e9127a1364a51401389aa006c00984872531004e07e80f1095620343a3880b23e20c5c42f801305e6006c94c85930c4a0ccc250834304de035c419830d253e20c407b402189aa03f40788021091e004c179801b0956131c4078a770e32217c536889d2532113437385930c3e195c35144d581fa11cc07844c7804203f4078848f0026006c255880b23d24b844978b611c6628421b6c3130f5d0d4e145927e86830c3cad7433f862e23a2121d06b2a2645d206bc3152465008606b801300420f7c07e80f1091e11cc17994350c1612ac40591f104860d4c35d82cfa6fe0cca06bc01b0026008407e80f101ae123c239802505e650d489d84ab101647c48f48901059e4a847198906804b004c00d92e0804303f4078802501ae16d4480848d08e612a440582cf01fa03c400991e9282638cc01089971db624da012c01301fa03c42398773068615641ef959912e9004e07e80f10026035c1ec802500420db2012c0fd01e2004c24783d908e617c4253880d0e8e1f7401294eb11b62354441839d1182156446f85150692508a012c2eb1552151c076401381fa03c419f885f0ab2131c1a080fd01e2217c0128013016210f4486434181fa03c419f885f0ab2131c239801b07a62a4c1a0802111ee0bd4927844d25310d0607e80f1068228444f8848b09690d0607e80f1068227842c394a886830bac2458340898f237c4e88a2907a6279c4568a04867f03f40788473067e0f4c24784c713a214c42ac848311064ccc4ab44c781fa03c4239848f094e20343a3880b23d2498415482eb11da236ca2388fa896b01e428e433f81fa03c419f858f09aa131c2d880fd01e20084a6c88350a2a0db219fc0fd01e211cc256880b101a47c48f48747096a12343c5853f0622213407b865701760cfc3d7c28b274914fe29f831108e6511cacc897a8f1703f407882fd062a0c4c6fd84d90a7d1d3618887268e630a74a3f46ff861e1eba34bc2f528dd189600d86968b270c5c37f453f94ee29b4a09898e89e311cc0d944e585d64982107c2d5041d13662e285c31239133e23b83e7015251e2242d109221e05ac7f2401b803609a407843359caa460200dc48f0036035c2428335139211cc25588170f7a0c0c95a89c8896b280455488fa890b11cc2dc900c866b0cd400d847301ae16e4806848f06861d344cd434385e21cc219fc473155e20d219ac3350036181c239878b01ae0cfc1a1896f129a255c24680a70a3a42cc1d690c2877f163ca6c4343803611cc06b8343143225bc245888286db20944fd8a8311ee123429f4343891a220a19ac3d900350b4680e84b520490b06a8794a281430db4380401b899e006c90280a1066a0efc24082d10582493a19ac4cf090a006c07884ad102e1ef419a915f11950cd625688170f7a203401084e50e8e0d0c19f84d924820cd226cc343067e490426c44e589ca227447b84ef86064c92276d193231a1a7c8ca4335895a20343a38aa9066a27c226cc8cb15522692267c01b09aa131c2d78577240a133c078806305a1133e242930e896b0de48184485890a03f4078920510be006c05080f1099e0f4c21e4485a40a03f4078885f00361b4c050844d087a12d41e98484896b481407e80f110be006c25a8317089a1c0432b84730906566c30f848f094e203440787470e321a8c4788aa913e912d626a84c7115216c21dfc6d3093e12d426a84c70b5e0d0c19f920f077e13647d3448589aa131c2d7848509e213662768a7311ee161c4fd44cf89aa131c2d894a70b25006e90288770c4a13bc26a84cf118a17a418e80f107a6123c23984a7102e1ef445a92050da6135426785e9063a0bec0c882d9098e006c00981e709b248240dc44d98322009426c8836916b064426a84c70b5a48fc272802110a20b841028f0503ce22d40a58996918b189490280f110be10f405048b5804222d2168c48105a121de90284d5099e17a40c8831d0da6133c26380250036004c26c84ef004229cc0f382fb05b206e490488378baa48541124625897202822a1d58f0959083e00081ba8143135426785e5106e083c07880a109ca123c239820f0a8603c2050c837041e03c41a980a107a618944ed89a111a20cd610188508143083c0788473003609c426a84cf0bd20c7442f86d307c63a1c19a80a1142227c4476848b0a7f531455440a1898e530c10783e309aa133c2f48837014227844d588db0406161c03c904c866b006c00982fb032206e49c081e68143133c2638e870abe14d410780f108e620dc2dc832d1016203440888170fca1d1c41e87bd0bf6180c2bb83350a7e028219ac2eb034e03ba050c20f01e2122c0b1847303860cd419f88cb11aa21dc17091db073a3c1407780330792231403983ad0296237c0509239227d14fe17d853e906f20dc1a9802112320f4c4ee4919906e0d4c012801b0da20bd42419205252a15dc031920f09420f4c4e980d31227030c87d483789aa133c2f28913106e279a469c2eb11a520de48c82f5062e083c078885f0da6244c1a984c7067e12b47c391a7101a1d1c5548921298640bc199916f20aa20dc49494d9224e08dc4a4492989aa133c2638e870bd2157c0be84329243246417a89130a7e237a48cc20f01e2) (ReplayFast.packedGroup 6 0x9c416c4921920e29e44b48633145d241e48389550c5a259247bc06311ee489248ec0a52919246684c90a302da42fa47bc2f111ee246445dc33105e2043408588bb090a3ffc0b3913091770434085848500460044057810d022a05940b888bb1f992466085810d117e3d94086810f03e6079c47f49078c5e18dc5154901814a4a3c55748fb88fe4f1477e48f7821a042c47b8575916211fc178888b066203f44528aaf091e1d143a791f110ce4a8490f888f0aea22ba47bc331030123c6087811105e655b4ab382d8918b16ac17d956c8b9b006401180d289af135c2688701118a1bf22bac10d0032008c08883130aea173246fce7f27d1173608681110b990f6e268801907b649b246dd1e11425231618e85e8913f2314548401f803e029c00f8105814a255200fc0fd020a007c4aa89ad145e0c0c3b841058046004405781051286498c3a2874723e21ed444f893f254212644a8489f8cc200944b64105803e0b9c9f587470f6a041431b94f1137d041626484db003e194c863401f8972237c0088023015e007c07e89ad014a42a426884c9021a004400c810b11b60f841eb83dd0d6e28941af89cd24da04140c18205113d007e240801904e21b4426b801f11e2127446d83d70c3e0e94900814691e302b408690970216423c17380190046034c84380c3018226048548843052a059c45048ed840a478246fc011004602d44aa88db021e042c05390af0d6e237c474c2fb0371237e0538479117e131c3a4873d021a042c1ee8183128e038c44548db8902135c26486e328ba0f841eb85b091ab030c87348d18046006406880c121e1232e17394d4918b219c3de9586918300440118111021602c412548bb814a22fa45ac49f297122a6247849b0932368244ece41065515d6a8c828088b30aec13f44518b221144381844d08b2493c15f857488a30aec163924f08a215d243bc50d2505217e344878a89cf052c93f41ed83da139c0f34857862a0bc41994837972a2de47a38b92906b4c7c7d648339d4a03da418c1f52aa120a63a39262904f12943a243a183320e82412c6790bc6562a40ad1f3253d20263598700900f1a2434281788fa70c143e4d44523ba00923d8c2e328bd15660c8925903ce488c2ac81b88c470b8431180248f5f026cad0478b89421bf23b9c3050ee30b74394c47f29a91c9699180f68e1b127c24087010d661c0a379d585253d186e16e94f0836f0b849519260828f11e4056861a809b00bc0b3804d1ece051a0dac1b5036e0b62374c6e7089a1154380922504f51aee17d83712a4a493c2cb81788d67149c927856d0171198633e88148cb715b429481788c4b11b425445d987ce122420445b58a061baa009c0131cbd16be0098ff68aff004ca85454580264dda2a0c0131c7514460098e688a1b004c71b427b802609ea273c0131d15098e009826289bb004ca3944bf802617621ddc0130f610ee600994d0872f004ca67436f80265132165c01325b90a1e00992ce84d7004c1dc40b9802602e20bcc01309b9009e009802682e70bc4379414d894219ec37e412b88e21234767412988ee51e208ed22710990376432871d29b1013e02780dd162e160c59040dd8b1a161462e404f98be2c8c2c38c8a8097012c0278c050b86302a027c5d30b8e373a025cd9917da17146ca40399f1600e43128f9e80733e2c7108f41009e1acc0bc8f07009600e47bb850f00023b84017837d2ba213042938fb301ba4e5c75340dd80023b8436b86d10f9e1f4c9388829101204ac0cd85f10be616bc7d4404f80723ddc710837d00023b840178fb90096143c27385350672040c36886d301ba3c1c02792f10d3a0b2c0948257023a4c4442b8fa90ed21dc4330865b24e212fc6af857f101104a601c8f7706fa0004770802f0a1e139c369812902e6199c0a68ea725664aba0b9c8570cc232aa0a6c19b0a6a0b2c34e837d00023b84017850f09ce0ce408186d10cce197475387cf0fa649c43e48829023e15fc09582271f5217c440341298da21b4c6af86631951047636a86d109fa192a06ec0391eee3ca4009837d0a1e000477084e70a6a1b5402792f102560b2c2fb85f91f66098c7d4404f86fa0004770804f005e1ca2025c0011dc205cc79440398b6a3e2c02580391f3e4bfc1cb8ec91d56036c71040399e823e2c02580011dc2139c06e8eab007249c441387610f3a04a47dc80551f66053408e8e56829b14340008ee109ce14d436b86d10dd20b2c2a095c70be24b7c7d4411d80023b8427383a707763ea40d4851081bb0004770804b1f162a1427f870d1f520e9c72b80350352047406e87608073000477080390daa1b4408f8145044e3ed435c826a80973e2c0948fb91e823d7c3b98e2100963e7c0a6836f1d9105360a680011dc200f49f1414d8a1a000477084f3007a1b44392828724e220a408f814d0a8a089c7da869d0b6d012e0008ee10a464bfc35d8ec911763ca40258fa9034a3cea3b9cf5f0ee63e7c1bf8e208ee73e2c312d3b51e8104a67a081291f1516d679480011dc205c471040eb814e03aa2c7c2cd057e092a0d6c1150359052605281488ab3004c2808e8a8a8f003c97d453f9c6647ac94f453184363b8a28ec7b329e11366911826985764962009c269002513562e98dfa8027004c07f44c7814e55da078c49f0df90096170949a8043)) (q (ReplayFast.packedGroup 6 0x1ecc27491e90dee51c42b4866b0cd238f2142c5cd05091f2649583050fa61f2452347d392560c1426d84d10d220b840868111021611fc3e989050c46187c317809b12b2094c15d9526925729fc48fca7d05c2247c3da94f0923f2174a0e8a34903b20745258999112e1ecc8f88e2e903b0c1401287b323d22074a228981283e282240eca43103a264244fc7b323d223423afc2e329e11bd6171875f0f7d15d644f82b124690c7e24792a082cf1bd4aae8043063e059c4de8575051a2644515890985fe06da482d2cb064d0c7e37a861f2aba010c26484db0d3a0c7c326828d120a26fc8fd897110b647c49508499134d24161708303064e1ecc3da91f110ba187c8fd89932542126450946a38cce1a8a47fd29f141121be0609296863f21bc368869d0dea55740218575051a090402c857700c64894011801901a20c0c021831f063a06dc4be891f11ba03040fa90e4863f0c0c086831f05c20c9c3d987b523d21d1c46888f7a4c628d2468d383294522fe461888711f121be37a955d0086231c175869d0992136c328828d10dd22ee81790fb01b642f2446c5df03d10d3e247834e90f311b4acc46f590f2557437a828d0022008c088810b0162094c16d888091170304ad84881a9e21ecc3da91f10e8e498c4be92a10932280a37ac04301fe21e408283030dea22fc44088dc8deb21e437a94f10f6a1d1c181888d01da11e41eb89e2910311e4465487982ce55740218011004626f4463930f136a21e41468943015e02944d68633097242ea43cc2eb10df25c406095b11359059eaae829b02cd1bd616e82df117d131e84390f7045a432a082c0a70209059e021801f01fd03ee07d88b91212080c49540fb81f6231c0fe88ea81f707d40fb89b88087059c189804301f60a6446884c681f7131c0218167062a0c4c18b84d10032008c26d869301f623e449d86f501a204344378297111622da37ac1f3116e0a5caae40fb89b6059c18b831309a21a4c2638043062a0bf4086801900461bd414b80d110f2126c4408885115e198c06090d90396073407d4881821a042c4408663018243340b290d8910323bc0f9893090f3043444088790cc624c4445c13d0182433a440c8af0cc621e606090e290df455c86e825b22611bd6021810b02ce0aec08886f4898f010c0b383130576044408588c3098e223c14b86f58496004401180b08d93132445d44c786260c5448281f3021a042c7b240438086059c18b83130dea2662021c04302ce0c5426388b906260c5448288ff0d9a006401180d101821b243a993a28d930c4c18a890504260b9417e87950eea37a419790dc898f126c0b3831310de131c364893f01fa22244c346c980460c4c00c80d109b60c5c268869305fa1b244b2866301820cbc87746c98d9a084ca80950711dd131e437874702ce0c4c43c801f0e8e131c4af93eb143d131e3a386cd02ce0bf436484c72a6a2552263c46d098d21e649f93eb12f921be0868167093621b417e89170ded06762e980852925010e0b3831506260c5c17e819d008623cc53f8969132621bc49940439116059c18a8313062e0bf4365848f008625b447c899912760ba40c582130eea1d4c950404382ce010c1898315120a1bd600c802301a2030419790f08087222c247847100861a740b3831305fa040400c802311021bd4a51860f0a26172c47b863501a224b443c87f1108255a2496c10d125a44dc12d90e4925b04340e680c121b5245e2dc824303a2073483248f7911611c40b383132b3224fa440c88b02ce0c4c439875911023c3449f4881910221b2472c18b2571222e021801f02ce0c54189831705fa23945308987124a21bc4af419d8c3e00440b382bb0dce120c2358023016e0c54189831705fa1b240ce896d133224ec4fe8a3505ca084c0c5940d00f202b43a28e290f4d06760118011016e222c49f894b00f20674abe488b85ca1b34445891f12fa278c0c5942c91170b94366810b111624144bb818b281a01e40568745282240ea445c2e50d9a042c109886f122e4fac05680790e8a40eca0b903c90df084c36695010ea63c32364c16706260c5c47c88bf118623740eed3eb033b3dac3a240438c3e059c189831705fa2484021819d11f222fc47788c311ca198ca098f1710dd06764908167062e0c4c18a82fd033a259453e899112620b94366821303161e9c3a28aa903ba27ccac68a68833b187c021831506260c5c17e82bb0d921b9c235888b091a067449f86630d5506761728633123e06744be488b92da18cc51a46c994c2261c492895f05ca126c0cec18b2931059e0b388f7033a132426d86d10c9a24847da419d82ce24dc14e819d125a21fa0cec16711ee007c49b829d052624b436486d10da6042c44588b1116e229444782e908e2084c1858ee11e5206740d287a7263124de0b382c3066523de0b382c30f8a059c16186d111ee0a5c7a948f782ce0b0c3688f5302ce23dc0b3892d821a042c7948f0702ca3b8247bc28b11ed24a612682d7049523de457888f09b61b4c2688693116e198c7dc48bb89b6192a0b3c10f003204440b382f5125115d626484db0ca1059e47b892d06625574178816710fe22ec45f4167aaba15d40b3810d021606a42424167821a042c0b381a50909059e086810b20923eec0b39044925f3fc40b5910c925b043c00c81111253) (q (ReplayFast.packedGroup 6 0x9e413982d88443042c013819705964e340ae400980a201ac004409984420262111c67704460a0a1fdc479015a0fea1d9c58d076522fe27b84f50dc522e612293928ab30bec36883190322557c9408558916342a406d900e84630b7411841b5800206d2437c30910dd03ae23c80ea913f07dc977488d8c0a54ba1a9c2f327950b56189835285870b1c16a420f8586083a440c2eb283108a6172822890fb0c1c724426586320992429c2b1282908c617f823090970b7490e48378612541a404c4f529fd1f4e00893ac846f000411b44eb89ea13aa11fc001047d1446149885285ab0b5428847c989424a2c1d088068e53128440387008d27128417a831705b51736111861c85b7202494c4289862e52ea120c10d2a4d0446252880a820b0bec2e640d38512043c085933701a5037648b907b0396453a069c289021e042c06e956d23ca0bec069810b2ada0bec4df810f23ca0414a6d89ac81bb1f24144810f02161f4c06e82bb037103762bb8063021e044416d824101b90b6e36894fc81bb1a4c16d82f7020a037418081fd0e5229c206ec0191266249406e8efc848315dc087810b0b4200641208933124a3bf443281b90e3a0bdc42542418b42043c170830103f220dc12088b1064e1ed490a8747109753640824837860215dc01b47d38aee0a24087810b03720bec17b89bf11f6250a3e4c7c905120434219810b106e26fc3e9874f10ce53d477e4837821e044436882fb2ada15dc03182d906320c744b889c501fe221c14289bc8fa711fc087810b155e484c4a147c98512042c17094f10f6a1eec73f87e10f5e12b412047af821e042c47446f7863a0b62144c043118e059c43f820503f223ac14488b88d93227ca7842898086231c080830311f20434087828911de22fc18c81e685131dcc470849b021a0444170939f1066230c05d868305111a6e79781d129451a4e087810b037100d601a884b255d19ae2e391748cd323c402145ed83fa17b4a52464b842654422e6c5a12ad90406086810f0201135e18a88f087b70fbc9fe428986320a221afc60703d50a16a3d801e84ff0b8423e80ec84a317147ca424180322962082c0d31285040618e888c81a7034c0808955020a476c3a3880d091e1892080c4730606232a069c01914b2257ca6d8a1e8033004401180d3003202c40808105085e248426484db0c96431a080c7af01a6006421784c909b6192c011801101621f24088810b04a61b2443e80fb860606da00cc0d3003203ec3d7810104820434088810b0b9a09fc12882bb05021a3448f42518216094446181c1103a25dc1ea898c84a30b8417f8f0504a22412120c7af01f61f4a080c7af01f61f4c3d78019020103ee00c80d3003e230415d82f701f623cc18182e1048255444fb83d514e252ec46d8a7e848323cc0ff869a81f7007c00c88c105ee0aec069810b297603ec2e688f881f7034c00c801f11820aec17b81c10642007c08594bb04820a140ff80fb02ce0f5444c424187ae20da00cc4d707b6195c0698693003e0a3c008802301620d7c30f82411d9619a400c86f689af135c3e987ae89af0f6c32b84d701a6127426480110046136c088810b0162192caa6825289af0b8418183270f6a1d1c47b83db0cae0b8419387b323e2132408680110046136c088810b0162192c12993a305763c4444043db8cd6034c3d788dd119d006624e80190046034421483db09ad237600f82e10022008c058835f0c3e09044828fb71f720bf4912435f803e04440858253057652ec00f829b051e0d7a467c7af06060b84088810b064e24143da861f0e8e3eb404d87d30f92094c364882b10fb0f5446747af860606dc517469385c2007c147899305fe0c9c3da874710f919ae06982e10d26007c147829b0cf61ab41af8993116229fc17f866b14e223b4509466b8022008c1ea866b01621f221afc47f05c2132400880230f5e0f541af80b10f9220dc1828623120a233c1fa91a6919f278c0e088dc906f27f40e088f88f5f11fc087810b0f5e29d44cc88b7103a081417f88f90f620bdc9f247af860a19a401281b705ee1ed442e8a25100a2372364c2f70d9220744778f4711b91b265348f4714491a4e26884db0d921a4c41b87af0482233c334891e919f29fc01287b323d251c424b8a128f5f20dc14688370022008c05887c90f5e1ecc3da91e90e8e213447b487da4c628ba41bc7d3020a28bc53f84790c451ebe012832b106e07fc45b46c981a60c8400880230d1a0a8415286c901621f240b3410185ee09fa069c0d30f5e040445a82e11d7653c449187b323e223fa080c10108fe0b841818ebb29aa2562080c10f0216484c1818100903b080c90b880482030b8419387b510ba3aec08047d3920e041476547c98222042c9a247af948e1dce1708eba89cf0a34273469b82ce22c207dc10d021e03eca6f81e8850b11fc88892d104a3187c3da87af04a109fe088810b125104064708805147d034e080801f09a2043400c802309b60444142869b051e230415d80d304fd173618282e108fe1732334c3050cd11bde0538a34850b0b8475d82848cd723cc45888cf13ed19a61708111021611fc4828e710c450a16080801f050a0b844c0939f1495173648293870c450a16086828f050904061708101103a24ac18287c910fa29e45218493036e1dcc0128037120a) (ReplayFast.packedGroup 6 0x29c1fc87f50ffa0ffc1a189888a3b0cf43d8440d80061ebc51043ff8cce0cf419c80c508190ec61f58e9c800b0ec425080030e020c744938003000a28321dbc499010a07f444e43b180061a344c4867b14aa1a2409b8a5b066e0cec51084790a3a0ec41dd83ff12c20be48f3810b0772239c372848305d615dc4f58079076e4dd43f143ff88f20b9c1098633015a1c7c1ff43b18006288423c898914aa0ec44b0856d84264f221d8c0030bae17844938a510ae615b437d813714b61b4c19b833b05f20ee4372929508aa27ac16c925d11ce0bac03c858707621deca42451d8006128494c89b714421a3448489888897175c22843d58b4e1baa09bc003141a000c09b89b705de11fc365833d0676126428e413788fe1b2c001833d06720cec1ea8a55051228e424a844b0f561c6c3a98a0d1c5e262409b864e83c3171c18681e087ff0cdc19e80ad07fd0f5600183d514411aee19e833b0d9a1c32349c19503264ff232dc3bb09921e2c18e85290bd113be19b833d08da0fe226ec5db10bd11de19e833b091e4dba1fec5db02990fde19b833d06763d749b74383834608ba193c0a9064d000e07e83f70706000c4d98337067a11e405383f90fea1fec8f8874f01da0aa439343f781fa000c4d743d588ee0fda1c1c00306720cec07e8383138e26a424c800512164a94a5889730b721372002c30d00090e0e07e800307aa268c36683dd133e0cdc19e8339067611f424d87ab08961fb43eb87df0e8a0ebc5548aaf0aee23244a28ef31126019c1c143d5800603f41fe83d513750ff600180fd1352126c19c833b0d750e06a2b9482864f18cc1fe40038d2613bc1ec82e10606000c19387b90fb21b2419b83390a6e0e02277c7af09de2792001c7c90cb613bc1eb83e1000627ba32dc42f0cb51cce01c84688e5311f446544ef89de0f84364470d89361fb2371c357260a140c37146c98f5e289a32dc65b0f5e286a349c3dd0f5e273a277c3a70972000a26ec3c923ea4a82230c2031cc62aa2003c2e126b62aba002c0850e19000e2308003000a1fa424d884b000d0016002830307ba0cdc19e833906760b8423e8693090213747ae87ad0fda1eac3dd87db0fce13bc19483af0d9215dc1e4924f05f62362349c30314621a4c3f2872905c20c0c19c833b09de0ca447a81fd126a51ac09b8a148d2711f4170833706761d143d987db15524fac19483af11ea25ac10285771de622ca002c0050d9a001e07d8a36800b11f4170869280070c0c2308007000a000c19e833b13f20b844148839109627fc36687ad0fda1eac43987bb0e8a1d4c5b0946909de03bc07c873300f5212e1ee833709ba469a41cc49913bd20a623c89e4900f0c741b7446188fe11842c186cb05c6277c181833d06720cec24c87ad0f561eec3f383290bea0f22230c33d0676518424c89df066e0cec23047e98f5e28c23f0c0c51095051e30f81468f931ebc51647b18c66051a3d7c337067a0e1e23c80a7070e498a394c8290f690fde19b833d283a18b41fb470d86720cec24c926701f11b2619b833b0bea0eba35dd4690b861fa232dc49523021d543ff865a8d671ecc3af46998aee48fa349c33d067614763f6851c8cd3160c77e40cb8cce0c24065872e8cb70cf419c80c30811100617892d287fb0ff422084008c9b0be43228eea809b096c02646378c6e46a41bd91b88c6f0dfc1be919c8c0736e46f094db191116be8f891e90d35168e5578f3323f915fe19d833d0f55159e2ca80d282532a440948865088e1f8431245458c0620e4a514541a9ee32146da86371bb91436305856689bb12043e684dd28ca0d5a26ec4810f9a493c37182bb05f2140c34c93e089b7168c91f4011862e0bd4241801089af0a64059446588ca218a16dc5830f61014e0e580530285004600882da89a3004434944c980221ca225fc0110f9112be0088876880f004432d43bb8022201a1dcc0110d650e5e00886ba86df00443864285802216ba13dc0110afd09ae0088544848300442a041b5802214320bcc01104f5059e00884dc826b004425f410f80220eea086c0110771042e0088396820b00441b74101802209aa05cc0110171034e0088178804f00440134057836a04d2021c0572625007e2e9840680230044086810b1eca0044086801f02ca008e0b88ffc803f0044086810b125d00660b58ff08023231c07f801100861ebc0b3401181fa132426d8105003e19340698019137e250c0808011004602bc05290a2820b010c087921502cd034e02181670336034a080c9bd0c5e250a021c8cf0da2040444880430cd2135c462810505fa0c5c44280fd113222ac45b88a508de56ba080c10d05c2040445b824101a607d436488848483040445b82e10606043419487b323d22344442853f1135040646782e10606043408083290f6647c426882850482229489b888f095e096c71791770cf62282268c4d10203034c0fa88db110a040445544d189a2214445244d1915e1344264887f1156157c44a88db8406034a44ad1710a6e0f7444a487f919e0c84082810110fe221416f81f51d76456445092a50549090618d8240919f231c448801901fd231e087810b266e010a40ac81524f9230e95091f323b114262e3850884834a9433e8240806b01ac01a47b188f61ec2460c1271c2d19de24186ea84f3513ca5686fc84e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d21fdc63307f5015e280805691b70b9c46d43f785320fda200c3130801257e16f92848a1b13d428644e78632139a482c2e1120920ce181883292b7202c3128d7091372f8429f889a8dcb112c3724959ab32330a372c2f912a6042c22786e50b3604341dd8e9c83ab0c3478680c104261d4c3aa8f950eea1e8c0ea4957814a564a4aac5d308e637ea4a9c2f902161b9a4a8c6451f32145435e867f021912962478eb7094e030440584a5198925365548b48929747ec307894989763bf403b80730afa162441f434d86920c9a1a5c34d069620fa4a3d2a519591e76247846f095620343a3880b23e203ac9308077055206cc07b80bd0005160630785810af619c63ce8670928b479c1dd4943972607046c344b588de12d24a0c2f7125124fe5b681c11b511fce5578ba08f1f1e3c3f944c9832a132249ec2f90c921b9249dc0a7187107560ea825c926f2e442c18b94926b3e6432380d2805b00b420a492990ba24a2499c2ef22d924c68ac913d02d64052497c4a1254a09e2496c175222524ae11b82450dc924a6a1f9164924f02ec19e4917922e17a2459c0d310be22ca026c51b009924960bb816b2299247e0bb81712251224e2eb891e82b7056ca2785250c19090e44990f081bb0374121453d8a7a1a9a165c2cb0371248e27e8252841f083c1798e450665248617985eb0da60c5c19981ef054606547c6491f862e132248bc1951d6507be2f58fa103dd242ea6386e490d736b44358cc8920f08fc0dc48ff8d1a0b5247cc31f154523de57494cd158923c64788bf291eb13d49f848eda63623b2382c4a10e0923ceacc8cba91e32fdca668bb491df048c2c7921480e3064c03848ed916617a245bd307116d02660668098916f5734411c185116e0602356c4a110464954aa246758cea19fc356885f0dc923ae9d5842291d306441799441247d16b62609350838b0c540c882f3247e1fbc0e285ac91cf4fe40de48e182463ab490a4161a4aa05842144129895a202c8f8848f25422e5c5db81291781237648b8dfa850f45bc817816b2295089618a82f325c210cc1129231245e4c541434225862a06449a092e1002e08923f7c1bf0a0206e22ccc7ef0b31236e10980a504651bee14d86fa872b0e74042839491b302140d9438b87161892088c1110659232e32288cb0d85233e25094b891974ea495348c9a5fa4a9a463c85f0a290a162418284918b090425f489d89424bda1f5c2fb089e0fac373889d249d22de27d855c87ab0bec32183d4916706540df46f78da6064437b44f38a3613cc02648af9f421c0a455c0cf019a009a2d4c44f272116662d4859901a5004e769801287471af412386c4855b01c415683a3066d0e4e1c980448c6f0c141879148825302a409442d18c6e0b42452c01d07da4ff2450cda92826331a44ec5a70ca1226e236846f1ae5226609e825c8047008c88641e9a9b231fa09ac1d90fde04d40f44895836a0f1205ac017001602d2449c0db215d224630f945c911f11e4003467385f6494a228c5df08a252e422683c50cf219cc442810d28c905e6a928178910b05e4ac5487faa4a0e5c1b882410cf2562a43bc6730481217e2d3859701a5214621c916e89d3171ca1b4225a4620892004c4e90011212e262936680130024993483f8e221fca41cc5830b0a2d72414c5570d7d1fbe36a92808f3b200c3f840098f3a1fba001c00300111c5600187148e0f000c38347ef80061fba3f9c0030fe51fc600187f09033000c40c471180061c42385c0030e15207e24c87e28ff70bcca1a47f5a54232fa3f4c0a5014e31ba3f1c30901821f6e05395928fb312e481746f18972469a2e7c5cf0de214641e447d796fe07046bc47c9852e387a3e2d4d918f91eee5578c288f5f12646c947ad8176195c1b68ba28ef71d4c3aa87750f46542238fc4990dd51c3617d836e8df7155c70f46eb8b8e021494f91f5286d1b261ce929f010a174ca1846bbaa0a4a8230ec2f70246086c49445cd85ae09322bfc30503fa477c5b04503a842491c312447780a201f4077c74710ba03ba1ffc30303ea559494f40ef80060bbc23f8fad01de389c044803327350fde32295728713195c1b6433b903e235a19cc65701760db2002c313051614c2001c00508e6123c19c833b08ee12a436582b51016203475b91f10e8e02ec00189c101862abc9508a4912d6265419ec68d06d90cee19c8005091e0cec2398a810d9615fc406883e80070c8400180fe86730cf4002848f067611cc001833908ee12a41fb8f89055e3dd440683890e8e03fc21e828924c228da1dec2fb08ce0d5c98285030dc90cf6002847308ee123c15a833d10820014239833907fe2914999851507ee3dd47c4838907790cf600284730d3a11dc00184391f110cee002848d08e60cf419d86cd26dd14762cd959a89df1afc2a585cd01a50ffe50d83ff12b5103636893330a2a0be4322844f089a166c2c886e902f20b1430e86fd0bb604321ffc00527d602b43a487f909dd0cde33f867501a504de1458856800b000c51080a708f20cdc19e80050fea0fe2002c003000a1aec5314005800604dc52d840d136e0c5c17a83ff14aa1f14001851d131228840028a392aaa258228ec00307fe295409b8a5b081a26dc17a8a21067a1934775814712c10ffe001840d136e288423c800514720cdc19e851d12c2) (ReplayFast.packedGroup 6 0xf7c0454127824e224a143c46f0956203442e8c1f183a110c4b087bf16222eb4179828b0b9104a63348c1e81174c3c00d808b050e04a21b4c46f091e12ac406885d0b7e19a42e74129851211bc24784ab101620348f8885d0252307ca4192a116221fec5e1412988de123c255880b04b220343ce812905e20a641b3c859058a212212cc313052650d415e8ee283af075c14c82f1095a2034237878f05e211bc1a084ad101a11bcacc89391252338a0ebc46f03ae566447841d788de0c340d9956300a212b4406885d0e8e0d048ad8dfb03ae17440848259011a252c6714287a61e022c14384ad101a0a2400d846f06ce0bc414c878f095a202c2d7915886cf11bc256880b23e24a7c987808b05120e64ab180bb095a202c2d780b31ee50a1e04581d1a61e1a0c0e841d7895a202c36683411bf6075c3d382ef077e322a0e8c293062611bc19982bd050602ecab1408ba61e171c00d808b03a20a1c256880d0e8e11bc3ce85130c62128494c889306ce04bc73f4287850e128494c8893024e073a143c46f050e25820e8c08b261e006c0e8420b8b3a396a093c2f30b3a4aac151812703790746237841505e20744250831725561c0414b8657095a202c8f8929f061a203c38c9599094a327c29e8ac283a311bc39584ad101647c40e8408b895a203442e8747261e171c2f8801b08de0c8420183430416123c55485cf039e3bf47d684bb23f639fc36583ab075a49d43d5808b22c1082e952834304ae12b440591f108de4a7c1cc830d08de06cc256880b23e24a7cab1848f23d21b348ad88dd0b5e528c0eb820b260e459c1b485e90fa9144e256880b23e24e8c797805108de0c446fd86ab0a26203442e87472b3202f4481894a8f3b56645e04287895a202c8f893a31e5e014423783111bf61aac289880d10ba1d1c14380bd1296173a3c7c78f0f235664675478f88de1d1c4949599122d1cae237830d03660204256880b23e24a7cab1880d10ba1d1c8f4915b1bf6144c4509599094a02f44bc8659129117a6256880d0e8e202c1778fad2b2a1e9c044860f04561cda1f9d483127e52ac58c420b877e31aa045c20b07e6184404587910f09173e1df8baa839f12b44068747039d172642e8c1f183a520ca558b1112522eb21b3d59906cd16ee23785bb073115ce02e80d08a2f0c5c14588ff274a12d62958e78882b12b440591f1253e0c34acc84a5184a4fb4663415185e2033c47f81510bd215cc1389122875f0efc58a436795522bfa11cc3bf175619a45d341cf877e2aa457e404985ea191428a8ef910b20a641628e9a805704e489d844f089a23ac2d4401b80564c3c3ce801b047212b440591f108de01240e781d1a53e0e620e7c2f5286a12b440591e923e211bc1878e331bf616e40e786db22761ad41b341cf891a3c3465e84b5165501262378631095a073c2d0880b23d247c4a5185b90091073e17a9435095a20343ee8747101647a48f8846f12e2528c395839d0b7201242bb83af06923c345d8404985ea50d428a959b0c1a02cc02486b521790126053872a80570124987879d003608e4251843d095a202c3f2846f22de41dc82a902f039e074401591cd1bf6181c304839923964714245839d082a0f22024d30f0f3a006c11c846f0c6217c41908048877b12b440587e523d212342e786cd0622528c4268eb726de172430980bd0f1d0a1e1df88fc809312b44068747101647a4251843d20ee415403594a3205e01248b78287260e46d41e387d112e20ef4ad44287a2de0a1c28b914a927312b4406874708de566448dcaa91665245e5548b3891e30efc619479d8036171e25183e28b7f12b440591e923e208f41df93a3109a0ce45d345bb895a202c8f48e330682330c2dd83130516246a1b3d16f03a241da00dc239261e0d9c21883df0b7e545c237848d0956202c8f885c70e56006c3ce472b9e1a2eda00dc5eb0036258a2e3c48d0956202c8f48e33068225622dfc2f5286a0f7c237839912c217ac24584ab101647c42df85c7239919c64b78c1886cf08e498783df06cd18c64b08343077e2eb21ccd599077e33241a18c6c86cf0bd44b5846f080612b440591e923e217ac1b383990b7e504c28783430b76174c31845bb877e31a2287c23d1c66330a1ccc4ad101e1c64478825728a60d0c1cc85c306820efc5cf43998b76171c1c6c3bf18d90d9e1bb91cd22ea41ec82d9039071a0e6402491bd23a6143c1b381770faa1cac9e14631877e2e9a2dfc917183116ee5fb8939156e2eb42dd85bf0a721a9c35486310c1e19c24b8caa9160925be5fb88ad162125ae237848f0956202c8f891e912de25ac4b894a3183925c623783410e3e36aa48dc4ad101647a48f8891a92df368c94f8c1492d725ac4b6cbf3121e30724b5c3410b8e36aa4b4c48b11ad246e48b8e33077e3b8c10d8c68922f4a7c6d3479d92361e72478c91711e1259615492611801245e1a0891692c7256494f823c91e323c42e18961ab322f0a48bc5c72b32332211ed599177908e698792a5062e134422782890942128c11c843d0d5a4a64251843d261e0c848a583e30c1217c48b791c51bce41da11cc239261d08ee0f78921122e048c9e3423989420c5c380868509a2115494c852705120bd436883df03de4c6c26185732b36194416c823b047a08e40b9467590be3afcacd450185f6)) (q (ReplayFast.packedGroup 6 0x334067819711125664254880d101e1d1c38c8aa9122e246c58984a1067e0a5c3808a890cae51520cbc46f0a2e2aa4acc8b34819f123c237959906762cda066c48f08de09cc36892a50a2612a4406880f0e8e1c6455484431722086c14580cd080209c40679476819b0a2c10d92a505ea065c0cc82211042139c06780cd0d1e1f4c01342218516086c18a8a9f0a721a9c35486570c3e49fc1b68ead2752055406682208a270cec5c94273891e11bc1df84a9101a1d1c5548b9516461b4c382833d11fe0bc402e81e504e209ca280c48f00360c5423781910a02144c36885190952203c38c851d077a14f642b92570aee392a28ec31509424a6438085e30cae1a1433a451988de145c557959919d2083c6174517891e1d1c40688d68a27006c28082f308de0efc2878857052e006c0c8848f08de144cacc87910952338c56484a11022203c29c883d0e321a9c35486570c3e4a2c1d885b9048217ec09793e48a275664673450fab3230c2280c1370ab2095c247846f080612a4405880d1022203c3f28747107a1c645578c8f18d632444b38c8b073a53843828abd0b7214e41e486a70d5217ec28c8580875f123c18a846f031e202c40691f123d253743a392a1274621340c88aaf155202ec32b83af06da2ccc4878b2a875f11bc590890f1631026600d88cf011e11bc24785010132235c405880d23e21d1c950891707270d0c22140998036023c4678501091e0c541c991f129ba026495082bf08de12a4237880d101e1d1c39e8aaf15522c4c9e58b2d052e029c54480e307be2c9a1c9c48f0915026600d942b119e1404247831523d253749fd88d1057e065c145949708de12a4237880d101e1d1c39e8aaf15522c8c543951b01662c6c04c80a701c6009c85e8393075d1406247831508de064446b880b29ba13564068747155e202c8f892a109aa19cc67544d58ab204dc64844a585263b8a245c46f2491110e5578aa916491056060830912ad0ef6405880d23e21d1c9508aaf1865023e047801b084607041a8828908de123c25483ab901620348f8874725422abc59282591625063e24788d6811f006c047818f082a4fb417781c108de123c1a7959922da203459084531665063e211848f03820bbc8b68b8c811f006c467801b0806023c20a81c300e707041778f4727da0ef49f68f4705de0704365846f091e0d3cacc880b101a1d1c42e84bb01da47ec77e80730756026c04e861f0c4215f49b787a907d21bbc0c7873716720c443d3441585e61054256408f8db2006c18a84030846250c047893e877b11bc5928b19117a04ac1ce85890779023e270848d0d960e7446b880b101a47c48f4885d29ae0bbc7eb831129ba4e8c42691fb0c22023c1f481890bd1108e24782f311ae1056915880c826b0644423955f0fde000409a43ada7fe1efa1b4c58d1bc908f625083170e021a24268844f25324a9414482f511264aac372851d0546141427b823c841f128418b87010d121a142688455128a217c0ca820e8477128418b87010d121a14268845525324a9414482f510be08ecacd4287a666113422782991f32191417a88c710b219fc16286bf1196148c216423d87be060c21e86ac835f2aa403c81ae824f1284093929884731d149f541d78c8a3e6428a8299009204342ab867f0d7d00ae17a85a107be4dfc36d863d02721134227952505ea0ccc92885010d720654211802b0a52034a0e8c115211505465578b168117492c272401b8036022c0a88bdf17d6122c256880b23e24a949508bb28117022c00d81d117be3b5c5f241d188e60c3c26a830f2b5e3592094c473091e23cc1a1888918c1022e00d930f011605445ef8be9091604a45f584a12532176c37281d08253122c37681d717ce226c09441d7910e2ecc1a181d191122e720a8c473261e006c04581d1022235ac6b4815108d613420e8c08b261e006c1b4801b261e0c3c4aa848d1ace221c1438cac8117006c987847101162f7c245823d08e2075c094c23904b20d0c3a28aaf1739022e0e8930f0036022c187847109aa04a412c83430e8a536462a436986d2545c29f83999ac221e465643698a7e35a2143c3431112315211ecbeb254a08e6acc8bb283af11c45f384a9299a202c4068bb323e247a442e93a3109a52ac05d865706da2e720e8c01b08e20c3446c81519ad656644a34129ab3232b2045c30f08e214fc6b38887069e456c75b8cad101a195c05d885d06da52ac62a401b82a20744237848f0956203442e880b23e2022c00d812925422ef43348bc082534c3c144885d0e8e006c1898293047a08e40eb846f050e243c0944287a9b22e9a11ec313057a0bcc77186708473086c7718c1f125219c20a8c1d108de123c255880d10ba022c00d815108de1e74334823c82a34c3c00d808b03a20a1c237848f0956203442e83690d1a1c14987823902a2145a1b4c68d06da08e2143c48f050e0d0c1b441d797e219a45fa41d187324c3c144808b003607440eb43998116006c98783ad073211bc24784ab101647c494f880d10ba1294a418443082a0bcc406955f1252128414b892125311296acc8cc68887566459543ada54a0e661cc848f08de12ac40591f1253e21ac12b85ba8733123c23784ab101647c418680f701764a7c406885d23d21bb41a0884d0cae25ac6d288870f7e143c1b68c688117) (ReplayFast.packedGroup 6 0x6440cd85591dba53642c4825889571d1c2be8d0684cf063c039855903220bcc0e286d30bbe4aacac58f1b04cd063e00d818e855f0f9c93080eb014e0aba245c4e700d1065e1df8c3a831f063c23784890952203c39e94950732065c2378399091212a442082b5101a1d1c1ce936f07ce1fca0cbc0a5173d063e0c7880b101a47c43a3848f08de065c221d29f155e3192039c72100e50ef616682bf049d0ea658381c118110abe1fc82af1c0d0e4e28a86451d3509ce1d483f881af055c06b422195522c1a0d6c2010359033e9508bb880e701cc251822101fe006c237848f072612a4406885d101647c41398443091619a43c883bd019e129e36884a5862a064429e448b9c5e3392221c46f0d0a0e4a139c46f091e0e4c254880d0e8e2abc554885d0886070c245866904e6156442082a924c22de2245c1371919110e237848f072612a4406874708462594420442388de0e621c9c48f08de373c46b833b101620345c191f10e8e21749508aaf0cd233646408dd5062604dc145821b2a2e302c252830d1d6e02ec2f382830a5e1a4426286410d9e2bbc2af943a844301cc00d84a3044203fa12ccc3f168a0bdc2ac922b1a51088623785c9091a08841c9848d08de12a4405880d27f63b6c3a382590b7d0e4e246846f0726235c1a0880b101a47c43a3928d27462abc3d6439388de301424684a92ac6456c40680bb0cae1d1c1b687c484e7324409b8c1e844311bc254880b23d25664a518cd30b720d0419d8bb925c22cba0f4c46f2b32335c4998cd2832f22245d140cda9062dfca558b1c80e7006c0f48073019a065c1108787101620348f887470e9a2532110d4c916822aa43a3880d0bb9065e2378673032e1e1c405880d09aa3b6c2534197a992347424591f11db63c3464b40cd86a211bc24780cd032e08843c3419788de065c2e795170bd1065e24781972a2e19fa0cbc48f06a211bc0cb83ab0955065e2478620819b123c1a8846f03221fec3398423019a09cc3c340cd832e3752039c1e9094603fc247846f00e61e1c40687470b8e03343398393019d03364068747155211bc0668443172a114c06740cd85e648ac06645c788de1722039c01b091e11bc03988890bd204dc64040738036123c237807305ea19cc9e594c50b7f11bc5578aa916fe2c74a66828b165d01ce24781c308de171c2df84a9101a1d1c55480731701171e18a848f08de06442e384a88b930c4442041e983d2006c2e445dd8c4a34322e4c46f091e17742e486752a2e184233acbcf073234722e4c5c90cea19fe23784ab101620348f887471e1a2abc5548c291df22cba33ac4a32a2e03fa2eec48f08de19d433f85dd0d0b0e644b045dd891e177466c467f88de19fc3c3880d0e8e2abc420839905fa2f3c42c8bac8cff34743fd85ce8ceb1724310846f0952202c8f892a1177211bc254880b23d238cc338d1f10fe918862378621095118c636282830502155c2a48e788c43202c4068747155e2aa412c8d1b168230ec147894083d3006c237848f03d218c4254880b0c22533496d84a30c422ee2318c4a50b92566466a41e9891e11bc251888903d218c43388399179d19c6237834307322eb2318c6311a3907a624781e911124b6c25180ff0c630d0c21c8c6f016624320f4c4a50b92128c6038d19068607a43a286218b5e2142308c961073217a6acc8cd88bbb4a848f8848a8b9f37540e08b828b931e1c40591f10e9916fe3eb8dd0894b30746e98399861a21020a8c28b125104a62e18f94811f0c0c72c401ba61e023c0a8801b051211cc094832d1ad504a6247880b101a47c43a392a129b232ec630951705260bc410d88491b11006e0a884730036023c094890f0732545c1498d6927f6078c42d880516b104a60a8848d003604a4047895b062a47c4a6e92a1059a129465a451d869e491c064415182a2023c00d848f08e612ac405880d101e47c43a38719254216fc65d8cb7077e308c178851d0b9e2ca228ec51d245632e22dfc343077e4a9463041518252023c1888151095a202c8f891e92746213405d85bf110e195c1b68cb5288e32b22dfc5bf28d20efc62e45bf877e31520a8cd831dae359a094c1290036023c2398351119e0544630848f1105054624684ab101620348f8874704b24a84a6c8c22825311cc00d808f119e04a42e4848d0956202c40691f10e8e05442df92a10b9f13946574151811e006c4678129091a12ac40687470b920d0c0a88aaf09ca315a2e4c315032212b42e3d4dd101516fe5b194cd165116ee2c38d288b3b080caa845898cd231022c0c2e5042650f22bec80d12d1146614b93ca829f17740a74517a84e1d12289c14b0baa07ac0cc93630d1e1792280c31925a5139e3838722811f023c98744d5891e202c406881723e21ef4950915f0322327464d94dd057648aa253c7471a562abc91582f718850ebe18e84a1295e1c0434285e303220bec42f81be8757202c40691f10e8e4a845578aa9162509ce405880d23e21d1c9508aaf186102665578aa91645023e04c808f00360a24139848f062a11bc1d5951710b20ef446b43ab88de235c40683510e8e2abc6484273891e0d44144846f032e064446b8221901a556c1d54197891e0c54a6e848a819f202c40691f10e8e4a8448b40cd891e11bc26a84a68133123c04c808f00360c5423783af0a02))) (q (q (ReplayFast.packedGroup 6 0x1d1c3ca883d156a102c20480e9045e08cc1e381a303521a7c2ff419f833e2d7c58f926b08fa2abc3a291f125422cc495284ef16f5067e42283ab035a192418b80a505d6168c6b18cb309320c2410992a10ea61d1c3ca819f070603a22d1c47d054e176c66084a106120304a5b85a2835b06b41d5cc5b054e319a0d6c8450c924a9417a83ab28a606b46ba8d7d021235ba0d6c587155201e4153874b15ba1de40d646498c4233fa320c2ff05be0c8c0cf87b48c7b126404746238e8e13946d944bf8e8e4fac5b9444599ba32140cfc0a50426067a1d8c62317c50a1624d9490845308a42ca85a5118a0eec32083b08453120caba8e31050a19242f184be833f1e543a380ed01d208bc11984450352067c11443a1892a1eba135cab1113e2b72120c31d28da1ba413582bd0c7a09041d080d28c7b18f494846e98996178c44246e5aa9630aa367ccdd1c5e371a35cc6ad1c5e1a3a356cc03113e364a348c5950b4a06d2347cbbb113e3302345cc0f113e3672343cba5113e319a342c7b30892555a33fc7270cd919d61dc87008cdb33447618d92879f209c66042cd86c20f3a10fc2c503db0b3410f81ec8c7721bc5b94631822a2b1a280c53f16d1139e3a291f1285113760848b72894f1404633444b89ba1b9206cc44b094e036434584e68c47227c6b1427388fa1fdc13987aa8c430a9c684407789360b8418286cd004a21d43da85c309c6126c170847d060a009489988330c461ecc03b808923e2000c07c4611981a14fc6cd460d8b8a07f48ba45e185f6488a203c4290b52101c92744e9810a13a20bcc31d10fe1134a5787010bc205e22f4cd9d0e3e303a2edcb691b26176c66045e78bce234c1538bee8bcf2da438f8b088bbb0a9c6ce45cd825e1734979457b889203da2b5c20503fa2ac21cfcb3111a62eea0c6c39f0b7a15ec0c6856a8bb7554c554410987ce1ec2083c10702121e9a2e7c5c30581171e2e282c08b1f17141ce858e86df0be41b745bf81aa43922c7c08524d11626a71875e864b0c040fc832485af048c90a88e105ae163a2bec55504a914064138aa8854f11f42c3807915525014a3e42a5854e140415245558a5214f698381ea84a713ec129452f91ce0b34491452b8c5e2412282c67b01e113be06183a887571fec1d543c5867e52e42ef83c5089a56ec9ac81ea839f4bdc22b867d05261fec32785db0bbe175c40081cf0a210ea61d48aae89ab11048ff407388e61354039801b2b3211cc6588caf2b06029c420880d05524f62228c45108825662253c44b12a6130425344e78d0e06d4086893c89ab128c22184ab868603fa253c5db095d110e23980730036110cac1880d0e8e2abc42082a924c2315a221c48f0886316212cc5df04b1110e22194d889134c5c272446f891a5312228c3090cce1cba1f9c3f30e89110e3a3880d0c4a35b2211d5b118e5065e225863b0db654940bc844d032d0fce3fe920c87570bd497b8eeb0c9e11343219321294d0ea6052931e86770bcc95542af827a43520a7c33f05ea112ca5c8451078a1134151814f017109f610d831b0cfa155414783c5086e18c2133c44b0bbe52e444a844d0b3622fc30640cf889604e42d086db01b2033c0da42599dba20bc41640c5818a19b4906410f85f2191428a828f0436166c2c88e9b021e20a2024c645053201242ab86c707be10da110c28d1ef1065e31e86fd0bb6034a067c505037901ce390807281330a2c9b64073819e006c039809908de1224254880d0e8e2aa42378489095220343fb874710160abc59f4099968212ac554407380e60264067801b032e128c061831703d243ec42c843883d30bc406a854704360a2ca2993b0832f02640678073003611bc3c6848f11ae20343a3959915522cba066d59f1b79026625180ff019e01cc00d8099019a11bc24484a9101a1fdc3a3880b15520abc5578b1a819b123c06688d7101a1d1c3e288ad11122c72066c33b16cd026623780cd091212a404c83ab067e07a40cb409988de122425483ab01324bdc14985110cfa193c40084570a560f142eb81cf8a8e39e427794bf0e61026623784890952203442e874710161ff48f881970bbe0f1432b809901862ad420783c703d609f4883409988de0fcc04c419788de0e640e740cd891e033446b846f07550336247846f019a0cfc46b880d032e1d1c11081e98bbe20ba066c48f08de033433e83c50752065c25440cd88de235c406874710ba033404c4197901620348f887470885063e1838898819f063c067930f032e01cc18b82f70036128c06a81e910ae3b7c26a81c483d3065c039831705ee4aac14b8f2b0036035423784890952203c39e880b23e2108c47c80c321ca436c0b580e0832f01cc00d81971dbe129c0f4419788de006cacc819682171b6c09c844b021611342ed9298832f11bc5dc8111197d033e0c7801b019e11bc0cb8489095220343a3959929b23082067c18f019e09641798073062e006c25180d504ce0cfc26ac6d3018643eca3585e10872549435c86e884cf01cc76f81c484b3006c247846f11ae202c40691f10e8e4a843dd40cf831e006c067846f091212a4407873d07325664a4a80a5172d033e237848f019e235a0f4c48f03d1033e405880d23e21d1c22180ce826f04dc07f418fa61e0d0c0c780730036099c0cb846f091212a4406885d0e8e) (ReplayFast.packedGroup 6 0x99c03288e3163e2a5c5c38b5f171611f417380a5155e1d143a491f10e7a1e5c3fc87191e5e4e8c5b480bb017e02f403f80b316e618cc0718327046a210c5a8803d02ea05c438590a10d4a427c3e7854d0722204c84e406584ce0bd4189833328a6563412b86d10362257455d8c5b19120dcc1758aa908fa1b34188849b0e8a47c479793a3017e02f41328c6703120e7403f87a70fda185463882190e22019442141b186960454172958d2a2e02940d7874b0e921de43cb822f046a0adc30f959b0aee06c403c8d7d027e35ba1a5c2e504ce0bd4a29958d2a2e228c5798ad906962bdc3a287490622126c8f887970ff203dc07c80bf017a2b7403f8ae30673029431992c9069a08d4421803d0915074600f80ff05ea5634a29951b03a22c7c5848b5f08fa139c55741d1ab1a07445d284a718b50746a8b8339016607440f98c0f027e2fe219cc2f528a65634558834b0e8a47c494f8adc83a302940e8418d89361b22075c0a5031a037a00fc0eb0672376c5c283b101d6007c19c8ddb108a347c5c28db30516086c18984e51dc61d121d8ccdb1e1a188c3a943ab910e375a00fc0eb108a347c1d58dd71b3636cc5c28c8305ca0ce46ed82f50152007ca8f951b0762336c10993d687630a4c846401f9b661b3417a86972902514c17e8c0d19b6084c440801e875703ac1d58af119062e1409f8db2875703ac64183391bb60eac41b8cda875721140758d1f0672376ca1586108727030cad8433981d62e141758db32b6203040618cdb254a3712159c28b04364b0c2af91430a420b520d5c1ab1e7e304a139cbef027a2b720d4cccb05d656c20cfcc1319c204f457b418d8752135439c413f8c6602b49f5923d293d03ae422813f031a2d0c5c582f50352067c14c8b7305662cc478687530e8e03ac9e5884516860acc59880c10a2a4ccc241816f16be2dcc053864505322e2c24d86cd05ea2c2497685c510fa2a5c34b83f7058a4f34465827321e60fc488242b385320c4c10d82b2833f06a45c5849b062221145a18b8726d60c4c10d828b1dc6213c0cf942b152e14e45b980a70e4a0ce435341a9963e2e2c9a394a3097e21b20cfc5011611063607f818d033e0c5442c813f0352540c1c983ab19ba3c343ac8873288e36721d5c887198251a4436874709ca332a1c9c13f035209ae67080c105d656c46dc419f831a04fc0d4819f2666120c135839307073c343a98747035d09ae60988d31b01067e0d4819f0d1e06b6786875910e6221ca528c0e831b06a407f82f5027e06b418a826b031a1a5ca8d80b30706120c373861f075630ac63884891e190eae48e8ac72a2a2b8a1c1c383123a0eaa0c6c26b0eee540c17283b119ba3c349e880a50ea61d1c0c684448763540c4438cc1288e21b43a393eb199509ae17a8ce11912084c13584831b725484373426b9b02322467080c1046711f41d441ad835203fc17a813f033e08cc24181ad07620a7426b948704d6247434343b1873e227c2e28f95018233021cfcbbb174a20dc6074393873e32ca0d4c0ff068606a2159c2f50d2e0e4a0d7c4e5155235ba0cfc13f033d06a607f831305ea04fc1599517035250ac1d88c85157608040d78c5b29424a54633930b25c506be1758587155206bc3a2818929b90ec6a8b81a928560bd4a8d83b109064a54373859501660294a63948d0bca2b742e190c48763550c1c1cad9054e2b721a5caa915b106a664495171bbe36840d48dcb1b72029427286330e921e5ca4f8af70522144a159c13f01fe067c17a823309061b9ca2994010d0e17ac0d5826b022a44ba0d6c0b30d0e02942f590ad03571714a69419f9826227c6d0418d834603a209fc845033e04fc5a1831716e6029c0c68b31061203040d58b7b09421c0432b954083570304184953a831b193414592a508722dec0f488d4827f04fc0d5818d0942004417581ad054e33044458d8a8467179c1d841ad9966222c6b7418d833e06ac09f8e9f01aa06b42419333031906b609f8317033e06b442c85dd1af906b60d580d51d3e067c09f869d031b10e419f829705d656c486f820115c504fe0d5819f108a326409f8bcb035a33fc12082291a42063468a41ad908a18820c6c86f1a1d04fe422889f1a11024623a80c106121c9406f813f088e1ce439d865d0cca47c40c687f701e60fe403e808101220d2a09fc47501820c2439280df088e1ce439d874323e21e7c0c687f710aa03cc12f826107f2532c03e8081042a04fc1a541ab8956067e422819f090606ac5a18b1f002256ec2438b690c3e06b459882b3254106b605282e7090656ec30f84d116f60bd4a298a97035a2c2412084dd170d06b694f81fb25821d4c15b939c8357067c2418845035a06ac61e8c2b09a256ec3438c7b0dca187c1208755190a1c6435141ab81fe120cadd861f294e15dc2688317035609041c1823319ba0acc3674233835208ca1c1c66d19a20ace3a9879511b508ce66086391b2506ae35c86ad03561d4c34b87950d16236c0d48cc0835b067c2418845035a30f426882eb18f6030cad88c70835b067c07f82f528a6546c24195bb0c3e529c2bb82f528a6134405281ab048202cca468af315d606a456e41ab814a0b94356826b0402045411a87930f3247c43bc8727056606aa0d4c499014a0b94061953d0752037c15884410e721cec39f91f10ffa)) (q (ReplayFast.packedGroup 6 0x134494a81e9087243ec06180c117721a441b6420f818611420efc47108da2ffa0eecbc115fe14745de41d596222c34a668afe828305040ef41c987e649820e3c4a3087a45ba0d6c30f2b5e2daa004c48d08e612a4406885d1bf61b34177812b0dba138c00441ab975606a61c58ba0833b0e2c63c419787162ff20c7c52711d905d60e5914a82d3119c039412789064cca087c0c10ef603cc0e581c729150436a99923682170c0c19a40df8cfa54b206cc30d288502c698d84c1246d02a615894ec812303dc07c807f00a203ba020c04106b5019699d8eb10ca5012623d86f4805715048c9401f803e119c015801f0da203fc252801f01fe02a4015809100920fdc143829910b204b406a8e9f058a1b0c058801702b24374868905d1fb2072c7b04049805602a407f8049003e02440328139089e113406f88a901824a843a987550e8e1e8c06c8c0f15e636d4a9f818e81b322a4950875910e61d543d180c12a060364331826104be1be413982ab0ba656c45fc40df977632cc6658ce119824b1445480a70352174c9738085253e0e7439286570eae02ec38d82cd085903666dc819f014e56c406f82ab23f21ce2024c01f0122479c17d833f062e083c08580491e563d2c495843901b205a45798ae310de2baa06cc43902d22b1a048c2fb052e0ccc163921480cb024466e806519c1024604881ad075502466ef8ddb1826297c6c08db9014e0242062c2c7099102a6255802a814302842b58c0d03f22bc2050cbcb1a3e07ec567404988aa117433a8f1a8057007c07f802b0ce60c5402481792a2e1a5c05080a91575028601580ff003e19cc02483150d2e545c0bc81910142031410992eb284e08e457140c5958e02a61b98224814333846dc82130a2e4faa024c01f005601240508c2b190a221c64483af18f621bc63840a18142012407f802b062a007c0c880a9018a084c41b8d7d08fa509c9f340c5996611f4a6e93e681430124015801f075e3a7c1d080a52b5608cc65940498056156400f402b803e03fc0249517016602840cb802b01aa3a7c84480a50fd22e946158c67033a3222050c0b301b2545c05080c5021a043c0ee8bf8821f0b9c36681d4818b0294a8b828900de0c5c06a8e9f1e563a14841908105ce028410980c517c6300c23e80cf86125642062ce9f03921dec33f40a1821e2eea024c01f01fe012406280a1019e2e946158c8918e24b1405380c109361c92067c01f014202a41cf92c5003e02a4366813908d6168417d80cf042605d2067c46b079e2aba054c0a91bbd028609c844d05f6168448586db024e0cfc18b80a0818b012406280cf1856320c0d68c88819f0124067839f035635f42f48dd6835720dc66d81ab1965033e02480c51826360467092c508fa084c1738aaf01821d148f8857b03a50316024801f01fe08ec74f80d9014a08cc10c4049803e03fc17d8313018a01242d086db1216514c19993c70bde1b6c89d83df2601012606280cf174a320c644830d009106ae23e94b52949033e06280cf1b022f8c29f8d62819f031423e80cf018a0432067caaf0e8a47a4a5181ab0c21031600f80ff254a033c06280d998b62e9406c8c82818b0294062821997c655246ba40c588fa13bc0624175814a0b9ca7680ed02261d149e781ba821f336c659871f198104366098ddb1b421c7c6c040d98e3e319a062cd930742300c6e286eb1ae9019666d8bbb158e17140fd85390a89012662d858f18cd007e00f804900ca0be42cf404980ca007c0ba80c516e60d0c59880a701b201245c340d981820c24437872516f6126c2258b8a818b05d4032801f168603643228515021e10342c8859b16620b845c58b7324c61d143fe80c516f63e6419b810d0a92254435f84310536210c5a88067152d03660ba8b7302ea007c0328b4301b22e2c0ebc305036d03665c380d908962cc431d8b7a82eb019400f817501fe01260eb8048818b124c06241af91524a820bac17500ca03fc1a182eb035e35bc665847d00f241d478641af82ea06bc3a291f11e1a019400f80ff035e1d14175834305f208645dd93cb052e210c563806707be329210cd1f1043106a63768f8501aa3a7c21c869521f105d603280ff003e0d0c0ba844b04d505d603280ff0686035474f843902ea338434a93bd21f105d600f806501fe0d0c74f83c502ea06bc0d4830705d61d14ad891f10e4e36ba0e8c86d0ea61a6a0bacc0f18262eec2258c0310de2fe20a7c2bd08b1038e040807d107d02a6670856d1b71019605480651662030458f886116e502a600f80ff2b1a019405480e3029e05d41c18c8883634c5c9d14175803e019407f80a901c6053cac683831b720304430414f81660bd4a7282892a36030406a814f05d606c20a7c0a520fe0454571955515d5038e054801f01fe0194ac6814f0706038c644414f816656340a7823d0182035417581af03621c741098175014a062c1838e85057102a600f80ff2b1a01946598c2b05ea074466580a901662aa403c8745046a5204563951b022a40ea11ad1f11776086694f8cc083a356346598aa90e921fe43cb874523e2337461582e5130a332cad893c9027e0fec05f80bd0562111c19c80f900fe33020d8cc710f3631ea0bacc0f0ada2fe2071cdb91bbe338405480c10b021d0406f4065803e03fca8b82f52b1a0c4ca29833303a2) (q (ReplayFast.packedGroup 6 0x18dc5e78307193907b60f68c3e8007000c1e1808300fe1fb438a84050c260fa2133c60b1c3d097e17882b284871264379423d85ba5222035c66100d505461838150847711e49034239891e0a1211ac48f074108a60198ba4800b089c00240e581ca2292112cb2116462c6458e890f09a22c92056c2e708da02b40ed42198432412c0d384b2843344941c2916a841f468485b83f52391076e24781db095107ce2c685ba835716146c4416980664fac5e44089891e11cc2548341101647c49d1880d0e8e11cc17581692afa01d404491f10d9a0c4408381aa83db30dc4878c4283d34fac68240b7816e03949ab41b5836a4e920efcb7d10722e020eec93716c9071e2a88e228357243c9d180031e5d065e1ae95a8826f0c7417b81372abe1bda09bc2f7032206fc3f781ec811b128c1138005011a03fc17b8191062a215caaf8906811b01cc1ec84a301fe089c0028351011904ae23882ef035502360398227000a128c09b84a301fe089c00284a3017a023421c80d510a243ec1e985650afa47148da8197257a0df4817408d844e00140468229025502361138005017a128c1e9843d038e15948e28227000a02f4046819782ee40ba095c473091e12a4406885d032e04aa0edd3d9101907560ea891f1f2107568b8892d201107467bf89252a4645c20d6c1eb03ce147c1614175848640520b4c2eb08e603b2093cf1f024e17d42fb91be824f471c2fc91c0811b12b4406874708e6023205ec2f10a31023604680a711ee2b9a046c0ed05d62a6c54494cd153d006e0c882f71ccd00160028033001311cc1cc400580664c3c004801b061a022c23982f1011a01cc002829910b20b1405e88490ea64a7c6cc81d122b100162f883a7000902f675b80bb1baa5664355838919ad0236239878d061a123c25481b310160214338401b8066002400d8169091e02346e6838b1b6102360b484730222365c5038050803700cc004807308e6006c05e8473061a06cc0468473022211cc24784a9101a21740648d96803711cc00d80bd82222d9a00dc473061a006c0d9808d810a365200dc12703ee128c428400980664c3c05e817500350016186848f000a11c40d984a92b320214406885d08a633146648979011a47ec299915b0c1e172c2e88008800b11cc186848f036612a4acc8085000a202a00dc01b2b1a11cc18681b3010a123c254880d101656640d6800508a632f20d6c48f095220343a3880b2b3220ac002ccc7000a36b20bac01b05121dac49783d1061a128c239843d02e902f605e8032832f123cacc838b1dfa2cb42c28ccc8257123c23984a9101a1d1cacc8ccf09ca2cda05ec197025602f20d5c46f01d904ae238830d091e06cc2548085101a114c0d540bd817a06a4042812b08ce006a05ec1a9010a02f2095cda5025636b205ec48f08e612a4405880d23d21d1c23981d5294a06b427280bc83ab36442728b7083530c342784197832e06a40428471061a3adc05d833d03575664661897900a106a60cb830d08e206ca0cbc01b0942004418684730366021475b959901760cf4663408d85da02320bac1c702ea06ca095c473068102360c586cb061a123c2548eb7299a1aac6fd812b1016197c32c85cb0b161e9c3f8808d0e1d05460c581f303b505366c7853f1b8502fe7cc867b07fa05342eb893501a6152c35e40bd9b1a14fc6df407d8b0a0bb42e3405188e60c342478eb7036612a4028807d101a217440280ee8117563403940338066022c22180bd174e56345d5848f035102f601980bd174600cc061848f174211b431283e71082558440582b50ffa4dbc2ec83c1173d02f6019808b017a0a240a840bd8066110c045848f1752065cac68bab08e202f45d188410552140c5d040bd80662ea40458443032e56345d5834f101a1d1c40591f108e256645cb86cb091e23f420192a5175a0c446fd86ab27463cbc32c80bf017a2e7c03f83c326de0e2c7d683e901461c520cbc0331752110c1d388fd174e065c5d180c303562eac238834f0a3a55844068747173e3eb425d808300fe07720d5c033041e2e5c96d8bad0886022c17a848308ce56eca538afd0aee13f42ca84af0b72514c2a182011541065e019848f035600cc5d384430116120c2688151975a11cc4878b9e811700cc3908b98806700cc987815100e6049c0458471091e0a6417884a906ce2032045c48f0532307c045880b0c4a2ffa0a8c03310764c3a045d1f1063e2f04189853080d74a9413e4033a61e022c039958d0066306c2478196806701ccac682f102a211cc24795990952202c40691f123d21d1c42e80330626086c14588491dc6307a019cbc31782240c79793a32946213425d8fad23f63bf403580bf017a15a432c865f006618ac41f415180e656343c681d481174c3c0458c1508e625b40398473091e0bc42519599095207a45df880d0836306a045c15101160d0c0eac4732b3208945e0408b80e6119c247808b0626086c14584730952202c4068ee30e8e2c442728c008117123c2399599095207540458bb682a301cc25181e902a1077604e80a30e0e4e620a8c48f05e2077cacc84a9101a077410c8151044b3d1c5db4219891e077c254880d0e8e56645ff8bc124c20aa44208eb7124e30220eec48f03be12a440687472b320bc40ee821b051621245ff84e5161d07a6178848308ce) (ReplayFast.packedGroup 6 0x13f61f08b4486d3030419586852b6501ce0398b76849b0f0408a83f883bb4ab4a34409d89fa093203ac3890742161c2c2838b0cee0e5a001c47f0936201476c820910b601d404e80a7000506ae0ee83690b0e06aa1b4c3691b0914861f4862d078108be10980a5045d147618780850451146604284a68a2f0e641d082030711036e06d90c28a2b132401293ed063d144e18f81fb06710d061a085830695143e01381bd0f9a0112281c2bd1e9d14061a0929f06d913c619e929f069d0fee2278e2f091d05a624a80c30fb500961fd8c3f18e6498c3a387b5004a0fec61f8c7324c61d148f8918118fa4a946168169254100960128c8c87f703f41fd4005800a3d0a050c0050141067e002819e803f001400f44e9800a1502273c0050c050186002806089c7001474f44e1800a540a26ec0051d1d136e00292c489af001447144d5800a2c22268c005182113260028dd8897f00146ee44b3800a35fa257c0051ac512b60028d7c895300146d744a7800a2eea252c0051855128e0028cb289270014652448f800a3262246c00519b9122e0028cde891300146704483800a350a23ac0051add11ce0028cca88e30014687446f800a2fe2236c0051b6911760028db688b300146dc4455800a2dea229c0051b2511460028d4c889f001468a444d800a371a223c0051b8911160028dc8888700146e54431800a348a216c00519e9108e0028d1e883700146904419800a2572206c005163d102e0028c5a881300146384405800a31ea1fec00518790fee0028c8287f3001464243f7800a321a1f9c00519110fc60028b3087d300145c443e7800a2da21e8c00516bd0f3e0028b42878b00145c243c3800a2dca1e0c005170d0efe00288a28763001457543af800a2aea1d5c00515610e860028a96873f00145634399800a2b3a1cbc00515e90e460028af6871b0014571438b800a2b621c4c00515e10e160028ad2870700145794373800a367a1b6c0051b350d9e0028d8a86bb0014660434f800a34221a6c00515b90d2e0028be286830014606433f800a2fba19ec00517950ce60028c0e866b00146bd432d800a36ca193c00519b50c7e0028dd6861f001463342f9800a3672172c0051aa90b360028d24858700146ed42b9800a360215ac0051bc109f60028dde84e70014609423b800a2e2a115c0051aad08960028d3a83db00144ea41e9800a34c20edc0051aa506ce0028c4c835300145eb419d800a2d420b4c49918d1053624d830301824e7c95082ab26f505060c894fb244504ae0028d23097203b60958141000a03b467d8d131a060d243788d22828300141eb8d22825703b49e087cd043206f45a3411189320ad2083c6891ddd03b600283dd1a45032627a935e815b1b5436b80d281572ebc5e3881f1791028e170935b24c50206040808c813f12041cb408d863a4f82040c877296101ee27d841880db0aec9bf403788fe0b8c365915f2266241401b87b30f6a189c31a85790b061df408387471f5a027c055822b0f4e01b403d872d0e0e1c2440c808103fa17040a0408b800a4b345c54089800a367ca868c66805700142db802a80e7567c2c2858316b500ce002803280a316142c18b3c806718c459840099b420016046800500121234019838b05de11cc0e194c501da12ec051809d00064922004c033077e0024247819c806700140398033261e136cac683bf036500ce028848d00660efc00280890716078c639848d07160bbc23983bf000a070c095846f0146027425d800310b609ca044c051091a11cc03983bf000a022464582a916420baca62926118e502260288473077e243c6358073090600cc028808b08e617241df80890449022e239890f00e60efc00282a918d501460198473077e00246468051011620341968c6c81170efc002800910ba032477e86991649014600483bf000a01cc64882a9164a0bac23981db014e31e2019c473077e002439081ec800747a48f886cd06223cbc9d194a3109a041c0014005800a0efc0194005891e022c028838b0a7e00140598c6329b202943a285af2149022e02881110a7e00140048169011605340568c6a82d31c842478d0502d21892088c0050a7e11cc1df834118d101460028051010a06a2028c009071900460fe881480134c3c004807300220bcc09b846700a20efc239850f24561d4c406832d063e309206bc051032204dc18b806f11d2002c9a04051862e01442f180d6802301cc0f4801109420444046847304762c7417587e903b508ee13e800900e607a41208111090656ec30f833f011a1e1c406880f0fee1c6411d8c750c3e1aa4351853915720a44613427d84fa01cc0f48011094204440468b2118fa030c1758422822304440f4427381922c6a0f4c3bf03d209cc270808d095a203442e8805163509ce046827d09c231ca0f4c3bf011a06ce2398b2305d6076c0538c7680a30644179923f2abe1662004c27d00a206cc0198073000a004423384a1001231f40f48b1c83670144088c07305720042028c005077e00cc23982c304fa06cc088894f00a106ce186827303650b0e239811118d50ae6243888883d3227c6324169901a05a43a381e9186d0ade15e957a856b13a48fa80d88567029449d4169901620348f88747253e05a2154c5ab0bc10a1e93782858aca401a13ec3d900e509ce0428c6884d7))))) (q (q (q (ReplayFast.packedGroup 6 0xdb4299849912ad00b6012810d01c20bc429980eb064e00b414c830905de032c3a98f0d0e4e0b0c144844681c303ac0608326805b00b4223831f01d60c9c44382c309420c5c08a94b701c10456177853281c314cc766832c819714cc23f885d0dbe1d1c25d80eb064e0c24365884904221dd40d08941078900b618f853301d60c9c201866701aa0c243938495242254f406590e50ea61d54155844110ba1cf43ff87190dbe0384207802d0d4d0436075832708460bfc08640eb822a03fc00f80ea822b14cc012811501524fbc3a291f10a0104562998025084615d4196410d836e0cb2075c0a90516086c17884c910921d4c28040ad830e519c0c040a981fa008e05683430046047409986830ff602a4202840d01860f6409840a9826602b43418681286a0afc2e4837505261fec011810d01d60d0c23f8683047204d41c8823b0886045405441358d06195c188847f014a4fbcac887450762115422991f123d204d408a8f2f0df20f1c88a4133868604cc1fc80eb068602b432b802307e62134436885d283a1022099c02301d604cc0568657109a21b43a393ef01d50476011811d01d60d0c09f83f3014a1a64104413f827e21b40568657109904fe08e82f3245603aa08ec023021a03ac0568657027e0e841c4839105de11fc2c2811d0dbd04fe09f8293015a46248ac918d02ee405209fc0eb08fe0bbc0118343003e1454131840d07e60c3c2e885ce80470434075801f015a195c1a1867d0d1a008c1a982590b5e11fc0aa813f22b1055601284ef088d008e12c80ad04de10cc086834304de007c01185ae827f080420683c1243e18bc29c86a0821b0a4418a8333057e1752075c01f021a0e5c1a183f7015a195ca1582b50d1a111406180ea821b007c1a183f7015a058c052810d027e10cc1f4940121a64fd409a8919052613a209fc00102aa09bc138813507d20bcc0c88274826b058c0cd948f21a64fd42dd903f034e426a086c343003e0fdc05280ad021a09bc09a83e9022a423209ac2f3108d043600f810d08660fa2086c343003e0fdc08a84850686007c1fb8293027e12fa056c0fd003e07941a1810d05220a4c09a826507d20644aaf82f3036202b49704265897e0e5c09f83f6826b03f4086829303ca0a441a18135003e0fdc00f84bf072e0fa409fc13f08b904d61988315026907662dc846482cb120400f402383a2434c00cc0231eca059400c40ad863248bc0f38157015a0762131c0a527da149c1e040a9815256420f2c6d9021a0a4c1a180b30b6e03f427481e50812029486341e585260d0c36c84e90b6e02cc05390c683630644179955f021a1b4c1324133a7da09f2086c10d06320ccc15f941a8263102c1f981b1155104361a1831906a603f419982f5057a0a0c05d81e50b920a040a5810d04c604c42ef8345026644642d5434587d2103411d926b0622255a099c911291e434c1ef93610b760d14172819d0b1a07a2098c0fd09da04c40998547254a48ba276c5b309ba445a086c0bb06a60e5c1d083af27de02943a2874f23e2219c9d1839104b24a941c492e90b0a487c1c1810d2155098e18c8333057a0a040a5834306a60f6419982bd05060a0417a80fd04c6500486983d30d7e16d2131c0bb0b4a4a94131911907d2115423f84ee84c710342e8911710960434446826309da0fe22d2c5b90bae44642d245d79f2a08ea2e8c3f70b0a00922e5c5cb0ba22a7456d45d18b0a160c54745cb83ae2a642c68af88b930c64a2545c7a7da0f022ddd155231605dc80941e583ca4d8a2dac4e9087a01848e145af872e0e841d7877f071116ae1fb840d0382102a2d2cf9507e51396272845c865710c4264820506e6126419588c30f66122c8f891e9230251a422292a50569168e05280248b430d5c98285b48b3f0a5c125459b994e33dc6a282ff0145152e2a4854b015916562749474861708ac0ce830b0b29166605384088b2b1e9c1798ed08047008c89b4591959a04f45e445678b4a159a2c7c74710560f0a224c5f1000a17ac224452f85ee06f429781b88b1717e48e2446588ca3bf203bc5ed00ed11de2e294a51f2a47b423b886c810b021455585c515c1021604285c3156d160619e833f09a2129c171863c8afb0c0c17083230f661ed48f8874724c62fec2bdd29f1b1915e65598adf0ba62bea008c01103ad15ae758935e8ad31c7c677401197a234b40088d348a9b1dcc6a7411199ee33b45e2811119dd0cd6169869283af0cd40eb80fd1a01075e6b8854d03ae36122a6cd710a9a4a944848cb48a9b1dcc6bb4545893e0b1c0c88195115e4f822a1c255285e14a4078454181360822299c01f099103ae075843f075114c608783688a2f145c1028201079d109e21383cf03fa1352267c44f07fa133c23845278b0a0822224d175084e135411d860d079d109e0fb820306790e4e14d86c4871f07ec0fb83a083a704b44734169803e0fa20a3cb7d028e2d148c087530e8e498c5ba4147878a051c01282f1053205a417e833282d30f140a3802528f62e3c5be816916e9051e1738147085e2df41c98b74828f2dd49f5874523e2051c5be95550e9a2ccc3308b90828f051ca6d8b8e828f127417393eb0e8a074c05d80c116661a0c21383e50b524cd40a386c10d7a0a541c788bf274d074e8f893a317221984a5e8b331616084c950844903a5) (ReplayFast.packedGroup 6 0x1de3a380230be20d0c086882b090500de0ed92a08047008c13683090182007c172802d03da00dc1158187110e126c0d480fb12ae0c5403b4037804609b4184801f05ca11fc18b803729761144ac8807790b206ca01bc317003e0b9407d93ed03660bc4199802304da030400f82e501f64fb40d98077006e0a5c08383850aca074203bd0f1052e01842b290fe806f035421d90fa8047007c172847f005a07b401181a9061a061c11592a508a25644393845b03650046ac681e8800f01dc0038037012200445e883b71a590046008813f02f203a41b7808f05fa06da074c01108ce001c01b830301d22c045cd8bd50406223a074c01108ce001c137800703fa0c0c09f8369014612440c5826c812301dc0538d2f011f00442338037169e2f541ff8d3880ef0b84003803700ee1184580830303fa0ca43da874704fe029c5a7407780220bec0bc813f0e1a0b1ca2d861f0902493c2cb85a70aee0414136849f000e01dc3da87b90f2a20f40dc8113047a023c0fe86010b7212e437e915101ba0eec9ac408f802205e417d945b000e17c401b8b9b28f6048c12280fb0aca3c9c5534077802204fc0bc8105112e09b2008c00700ee004445388670f7a1d7a008c08f000e17c401b801080ef001c01b807717b5023e1eb817880ef0edc69f4007800e00dc03b808f17ba352c18080a2811f05e41f0854d254a09b4060887b1a89001e01b807702f20f841eb8bd91ab6075c69e81f503f2127c5a98ad5000e120417d924f0b4e165c1ca83bb0a99001e0bc82e1006e0f845ec83011ab2001c07d809103e2048c46f826c800f05e41f080771ab600dc5ec817907c212e40034037806e0554101813f063a05e445a8303006e0b7c0cd81b71d76062c1368641011e1264074836f188d062e9528d4082ab05e409f88b50606062a09fc077060606dc6a540919ab214ac627403780ee05e4190803716ae064418180390122357ca2882fb0552356c69b813f044a314caaf921515ae15941028155054a454a112c30300ee02446af82a90e5234da09fc07702f251ec3948c5281230c0c03b813f0ee2314a01bc31d02f200dc386836f162a186c3da874727d62d3a01bc0370f6a457a01bc747006e2d5409b8c5127d6352201bc74702f222d401b8b53026e4fbc627403781220c0c01b409190ba024409b88a702f20f5c62241f1851a187203bc1f1044a09641308077169509861708261273e09b2130c26105c20c1476d920a84c307c4170849b0afe096403b8bd084b30b840f89221044a0b840f88b4d09364e7c2bf826d17a60aa476d86b31a7d08960f8830512be06dc69c41f182f20f84182818b836e35120bcc01f05ca0b8c0c5848303e205e4115801f05ca227418184bd01f507c613682ff04b1076e24c822483173aec2284179860a09620abc01f05c903ee0ed80fb01fa33e207dc0fb1a8d04c609880fd19e104c60c5813101fa33dc6768569178904c6a3d813101fa30d2098c47909024fac3a2874923e21fe4130945d07aa0bec04f837101fa05e430f8cfd026253049d1826d19e602ec3408157085e101c0f8426181fa062c130428189021b4413290070962095426684cb048109961ab930504c909d685a8fd106fe42c2120d26f002a005c1ed4231814a16620c5c3e1003d0406981801e800f19841368301000e0b841eb810103ea07f40fc8d5915aa2d4c365810f0422084c012829b02460bdc76988e68203001c1eb86610602028c190859b1a920b6c69740e99a7e34f440e8b4c800f03a40c583d702021984136830728f6090411881fd0c82001c23e8b4a84832c544188c4484631204330826d04624c0c37382bb25ea4f84a5d86070cae353c0a381f50fc108c630f81312a2a11f4697418b82021984136830728f6514417d945d0a8a187c0dc8113031607f401295151a89062e051823118910406080818b167651442338cf70ad233b20c5c66104da0404a3d8c3504260c1c240818b29e6236c30f93030dce0af415d92f525224f84303867919ee159c4698cec81d304040748bc5116a05e4120826199ee2cec67782a719d903a6a3d81010cc209b417082ff07ae0f8413a8179063a201ca5e8081011a0afc65191890c86195c0f386c702760a7c13081630f421e943d187470eb21edc19180e90e4e312a074c0a501d209fc1018b4a84eb0bfca3d8b9b17a22f6423e859d02622244580426f988e227c58a40918ebe207446683030f661ed48f88b4d09320242136c26d19260c0c0db8ca084db03f424942658c864c0a131cc93110e33e212eccf919e23d1c67d4259836e120a083c4a104da0c5c14b8e5d020e4f520f2c5c7081906c694f835c834f0d04268409985e202620d0c5f10ff604320c3c47f00fa11da0aac5390a7634cc03b8d5c827f0bdc2c4413585c60bb41e7403380661292099c19106be01b40f340e985c20bfc052821304ba1e843d187470f2a1edc074864b045e024c1914131a9de236a086c02d01fe007c245810d003e04761fb8373014a1264ad5410d803e122c060810d072e0dcc24c92a10eaa1cf4aac83df05c90456445845c821b007c2458297017a1dac26882b51e1a1d4c3a3810d097e198c9738372821b007c2ab810d1c3e0fa2086c01f09c903ae1f9888707f1038615a848b110e12fa065c3090f4e0624a13402d81d60c9c0608309005a)) (q (ReplayFast.packedGroup 6 0x334c01b8d16804f02fc033842f004e02cca5d82c9297a1414250867b096e0f8499d8eb100ca1af428f80d30ae202b420f88ba817f019ca5d82bb0a0a1204927945b0c86006c1eb94c2815b019c217867b08521414a5e8eb10cc20f7497e8197000d02ae24c841481470e342ba83ae813f1e0c06c409786560e5a042c2ef0d9623944024027804e019e14480fe804f19ec2178027074602fc1ee85050a3e52ec15d82c500ce4b0c2b086c1049252f433088c9261a02060b0818080cf19ec217802707460f74282851f017e52f414d934c804f0f5c33d842f017e52ec16282bb0a0a019c04080270d8902061ee851f0ac2191c12940678cf610bc14d839307ba4a24003818b275656a2013c5050cf602fc04f86bd0c8e091ca5e829b00ce0f5c1ee800706ae09d480380a726c2017c84f802702aa0202033c28f0512019c2178085003e0bbc2184067851203fc147828928f652f403380ab01d9019ea3d828f05360a2407680970512027ca3d80ed05de52f414784a1053609e41ee800700ce210c64a8d110b2207ec29d9134813f52f4282829b07ba147c9a6409785122afc56687e309322b2a042c42f091e222c2384037805a00dc04281c3011a195c04f8025026e025a04fc0c1013d021601b82e1010a498c57282e1006e02149318bfb03f215f2042c0c106121d143a391f10f6a4a8407984991fb60c945f84081804e2b9201bc037005a030404680810cae0214012809f875210fc35d40858536071a01bc57d05c20304184890917f6021400d8dbd0d9600dc087802504220a6c17b81230496026cac984991b19025e184809716162fec55981ff0145025e170802d01820c24a5e808d028e195c04b81ff0216028c6d8409795be2bb4572849903910216060808503ea21ec5ba408585c20c24a0380a30f6647c42bd407180e209f49f683f280e3126c038848d27da1292038c41501d501160c882f3062a0b62013c1f9040a2fea00dc01f0962059417d86e702ca007c1ee82fb07ae16840ce801b004e001ca2886d1249e15dc2cb85a700c601140c580b304924c34a3d80ad050d011604b83a5002a49ea00dc01f0972009c00f83dd000e0f5c0b282fb0b42493c2cb85a70036027c19b86c50a4656a200dc16505f6007c92785a70b2e557c37383dd07ae168424e8027000e5144368801b002a4c341d2846925520fac45988ef06d60a1200dc01f07ae059424e86d105f6493c2cb85a72abe0f742d08027000e51440cd804508d20fac09f812d003602b40dc8565058e401c0f7930702ae44e2022c045116e4c1c3b293610cb649b42aa8ff3230e15e4042906e808b001c996850d200d009e0b282fb0dce009c0b282fb0b4e493a013c01f0962059400f83dd05f60f5c2d08027033a001c36883352abe11a49278597074a06e40068015003a091445c817f200e49bc93694c7055a0a54068402782ca0bec927804508be007c22b8165033a01c41eb861910be165c231817907ba001ca2886d128f6099435b80b30502401c13a80e5083e0dac84f850f004e04940a44045803e05940ce861910be169c2cb86d107ae115c30c846307ba001c3e68651048e091402281a9027e0dacad441a9800e0904ad4419d8972007a0c5c8b121cd0626061804a82f303f400f41498b460acc102814882af46148a8906d0a5a461a0aac1fd155904fe22f83ed00e2009a098c80926bd035e0988168815f0d8c0034033875e10541cf4017827e05541448017046a00cc28880ae806717c400b8289046a0c3c0b18033081a227c11480a9015f12943f1840880670c5c00f87fb1e56035c0e240178512058c0ab80a9104a138c06a817902be005c00580af11d2058cabf8235031210540194189814a41fa0bcc28902ae02a42718163046a11fc20a8957056253b4219803282af0a240b1831702ae138c06a8f2b02f2129c11a841482f307ec867813d06ba12640b8c30d12ad055e3278511096a20020aac13f07f211fc0aa80a9254a0ce43e3844c82ab04fc17c849907f21054246413f862e21641a18139891a0be424c87e308d904c61b9889f09a104461f980a5061203044549592821305c41d04107a7da1342082c46b08fe11f409c84b281f74fb418740ef887a1652074c3f10382128a048c00705a249d40ea408f899e04aa041c067000d01fe803800680ef0d24003403784260c0c16e85308023126c2e294a50dfe07dc438878110a5001e0038011085a00dc67e807f0cc209b4678807719f61f8c24c8cee80ff001c008825d00ef01dc0038011085a33c40418c3500fe04c407d4083800e004403b842d006e33f41b7947b063a0c6c07d826d10de33cc22580c1022101fe0038011006e33f42b6810904da4a946794077800e00441eb842c806f00dc07d8007002201dc34e826280ef001c008803704ba0044003842d07c20f5c6778cf719da1c7c1538bc50ab22cea01bc011000e10b401b8cfb07ae04c201bc011000e10b401b83e119ed00de23f82ef0022001c4ce8cef28d247bc2e1886d010601fc7ca82c10b0a03ba011c0a52a79004607e80110ea6008c1a1803704d9008e01181b3014a055c36593ef27da08243a2874901f615dc3cb807703820f640f4407785ce06743fd82f304da084c1178113061606ec76f8189281e06a2008c0230e8e01dc0d980a527de5604172847d0021) (ReplayFast.packedGroup 6 0x13dc27a84fb005e00a49d580492b12100c0a984c124da00f427c8043009a4c3484840438eba47dc02191d70caa4c34107404d8062100c26f8767023e18a4319804d23ae1954829404d8a36072201ecfeb1fbe40cc814803d0caa475c28d860f0086096c3b4876d0f8649c44018355023e18cc337402983de40bc27d91270076054c01a817d2296072c27b91cf006213d42a7855109be058c06381a50eba1d843b191f70f1249cc0148053040e473412b83211d620a84024804f01d60d540e383d70a4100ee83b85510aa600bc02d803b02a605f497f84fb09be12e421d906120ca417c20b81a5009a41f202dc4f520f100ee01a802f02a605f427d84f50a9e154c2a884c30982058c7df8fbd1f8e031c3ae91f724da011c2158121016e3f1201ac54f02a600bc0b180350aa612e427a84f7260613ec27c84c107ae49b447a930d2342446c0d28073014e42c201ac4fb09f213d426f91ab223a41cc0d2801f11ea414426e83a7006900be2a984f509f213ec0a9803b00b6058c115919d203a447401783cd0eba47dc2ad907280b705f48a0403b80b612e401d405b80b600ee2a9803b03e705548da403b8076407c0f7c4b900b7154c2a8843c807705f42a985510076016c9d98ff880771d7401d84fb0aa6154426f816303de00f49bc41efa7663fa202dc16302a6016c8fb8aa50856070c090c54f1d6240e201dc15302fa13ec27a84f70a9e154c0b181ef0076048412290231ff640cc1e692d50eba47dc552842b03863ac481b41ef9f9e3f347e58fd300b600f41e6875d23ee2a9421581c31d623f52090c1ef07ea054c27d84f51fce408411681a5024107be1fa803b02a605f427d854f09be058c02483550f821f2c8fb8717028a3f8c02d8aa50856070c7588fec824301240904153a2de153c26185510aa6054c05b8eb10caa56243c584b903bf00148ba40b782fa02dc21e415389f2154c0fa40db83de458a05bc1eb02a61954046404f83da2302024c04f0092154c03b80b709ea13dc07581f2816f09041d38553007213d47d384f90986130411e822a809f013c2a983a709ea153c26184c103be08bc7d383e324da4eac00a800b074a092401c849d1f4e10442d480b7206a036c8814249893a107425b8732845f154c117804900ee07ce2c1858703e508be27a84f70201077e27a84f7020201240ef85870b06154c03b81f391ea2dda0efc4f909ea154c115404f89ea13dc08084f50aa609040279589097207ca027c22f0092153c2c1812b11ea0e9c0ef8735009d07ce0f990288483153c2a983a707c508be1d3854f0aa603f41f140498a9e09042a7802d0aa601dc27a84f70aa214d4117828d004a4c0c1248dbb009236f2124cd271a5211ec31783ac845f153c016855300ee13d427b8d11199a4c0c6de82e3045d091e078808d1d61091689081551fdd090607e802c847b491412a8015074a10448e541c7838e2cf20efc5f103bd087610e8d690b0e2dba11cc4991dfa1d44950422f8c7a36320efc58703bd055e8df91af02ae40a2115d035237605548d54225a052468400391be843b16142c18b58842f075c6d2858d16d507ce0aa91ae80a304ac0288b450b0a07cc0eb421586e614fc15a420385ee17320ffcf4708dd07f606081fd014e11ca0fec0c1003e046c27181fd094a4fb41ae848d015a009c24441fd841216141f885771f5a1d148f8938b036306c4253411b8182122a034ce1f09d6215c09181630be2066c113801f09161344060806900de094415a40698aba43247ec802f023601a209fc21d0ae5022600f8231011213a405985b7218d022600f8231027e02241fb84a510561d148f881dd1e1a101401384e6811308c400f813f005a536c24582e70f36498422287450e9e009c8f48867056a4f6c044413f805a1174239840908fe0824109813f0aee161408981bd078503ee17c80fb06e507e62db8231016642ea0fad16122ce055480441f1a05e07c40ab91c483e312e48da41efa00a05548ae41ed85764ca20f4c2f328a5036610982e901b10546177815083c309a442341dd9c5e1292083c339020e08a20edc52326a5075600d85ac8393010c12d881a838f457c3da874724c62d6a04fc09f01e5008e1868022838b0bcc16741c1926206ee1c18391110e0e7a0b3c29910b20bcc16381670ff61bec03680fd03420bf4162833b0382122424d81bb013606e4ac993d309c609ec36041c18532216417982c702ce1fec03680fd03420b1417e833b01821bec0dd809b03724f4c360827b0472564a0b3c2f310b203f40d08299058a0cec3fd835100da059c2bb81c1049e1afc04d827b09c63eb43a291f102f34e8c0bc41c188fe187c17786e110b621948f8871d105606bc23941678d6a1abc2a4824f2752059c04a8e9c8377093c0c5863f01aa09ec7ce816682a3020c42140e382a2085410b80e2836752941c841a990ce1ef442d91f1038649f4278419d88de38cc1b341978ede135c23b823a82f3110caa3827282c301e42c683b480d30ddc034400786fe001a0abc37d000d05561bd800682930de400341478a6e001a09fc2e729d1049627e83ce821f0bc42cf410b804e150a079c1f703c1032630280c880f7149403d40eda0ce09aa075c1652ae90396a3d801e81b30c1c08740bf803616c2056c1dd27dd019e27c804080cb151c9724037804e))) (q (q (ReplayFast.packedGroup 6 0xbc430b41218032048417983328107020c20541218212006401a807503020474a598333029e4a942a3411d8152004c016801f0686041c07d85eb0a11042600c803500ea060419982f305e252cc03992fd02e9032e25982a706e501d6009801f072e0e0c9f683af05e2097c0dd80cb09d613dc27a938500ea1502065c0131e9500d64988019802600b400f832f006a058c00c84fb25763d2c08480cb0686041c0fd804e8213004c0b184fb0abe13340d640cb823e058c009802d03f644dc8ba85c5033d00d61978013021a042414b828b03763d2c27a84fb01963b6481a912d22e623d401a4109821a14d4009802d003e03ec08e8105086604242c281d903d50476009810d005a227c94f81090ea61d1c73f8fad02fe02941d7410d803e0e5c00f8291052e04742454109803e0e841f4829703c9041600f83ab053a0a5c08340f9802600b400f816903ee1342065c01f072e004c0168585037a0e82063c013003e069a01cc39f072200e41d7406b803e01aa047c01f011d030694f80088147028c1f340abaa5a509413b8ee681473b0c1f8409189c616fa043c01f0b6613748c7408389664fb425640738302061401f94b280b70284027c5eb03bd011681786f1000e471201cc49b0829008e065874480270f841ec801307be17c40118045021a00e402782b9095e125c3f18474809f0f7c00983e1008a17c4086804f07c217c4022810d07be004c1ec80390046016c11d83c3092e1f8a02dc39d07c217c4022810d08f6520c43187df02c1013e1b3805b07cd011658183e10046007c1ec80a9008a0ad41b984b3031a1342022c3d907c2008c58180a9008a0ae4257853f0695011600983d907c2008c58180a9008a0f7ca41885b23d2013c02dc07700f20eca022c23b07a20f9c0c684d480730d741f88473094601dc23d858d073a0e02009c3e1004601140de803900b6021c1ec83df07c201cc04186090a4a13ec26c856302b605740059403051e004a041c3d907be016c983809080e7007c1cb839901464e2c055404580720f7c02d813b010e0f841ec86070c16008c060804524b249d418c807301060e641c8814d073d01ce0758073203903061ec83e107be021c02d93070c16008c04880ab87160d341d5839d021101169dd81e0807300e402d808707b20f7c1f08045015648fc30392e0815706843fd944f295a164c07c84db018d01162f88045021a0a8c19d8070808b041400f80a9020e03040558aaf104e0d3201cc3e107be016c04383d90686082c0b39307007201140ac800b06b610f4a04807e808b557c91f821f0089047e2538339110e09ca07cc3ab094e08a4975827280b70f841ef83d90266047c02d80f902420f7c04183d907c204f4251835d073a146412181cd1f81048608f83df01063ff207cc0ab09560306205830f0a3a0e74186849901f2090c3ab85d30e360fcc1e592a5015e1012055c08301fe0414480405b87c204cc00f80c1020e016c09983e104520cfc00f84d10156129a060c3e102660cfc08f83df01062c0c498828b094e12640608fb12541047e1ec83e1010e0e2c1a6839d02660eac01181098722174c12140eb81224c1c0e840138436557c30585250a9601b473c82230025021e0438b02816f10ec873408787c2007c1ef8087052e0a74077408787c20bcc19d80b7010e51bc3fd81a105fa0c54063c8a904623eb4ac98745018247c41ae84890a323cba05bc2670389021e1f0833b0be207a4038810c80e70e3403b838a80d70ff447d8430809f067422c4023810e0f7c011804f00d610dc27180d521f5008e04380b7009e031c1ef8435010e008c03984e301aa0a5c7ee82ef0106014a063c0c7010d036e8d381f3205d031e1b280fe816f1e3407f4073809e008c11a8073026a138c4198471089e106c437848e810f03fc02780230db2029c0e78086814f13a421c81f8810f013c059823109c60354844407381fe021c039804f09c6008c18b8859046220d2043c073009e03542718023087203fc76f8317106a0bbcad8823108de11cc3b580531e560aba039c05b00461b64027843901fe1e342ca405b8ff603fa011c04f108a007c22285f1021a10c43c680a907ee073c0118106809f17c402792a50219013e07f804f094252e4952876b05de014c1ef815108de0d9c041929f0eaa11cc0608e6c80a70e7c445838c809f1b6401383df01dd0136150802a80934edc2e1886880872a34547403d8a3e15942b0940b2312091a01dc517005900d60d18108806346848df8149235d00be2fa91cc805300a427c84f50aa600ec983802f2026460c0aa917c805f00a427c917f006213d427d85530a9e0f8c0de83a7003e00ec98384f909ee154426f816303de00bc06d803d006a3fa201ec1a50a42490c06340318972154c01d930709f200c201dc0290a9e154c2a884c1104500d60aa911e80631f640f986f0805f46948d98155205900a601784f5005205f40f79146805f058c2a984f709ea13ec0a9802f006a00a4ac493ab0092100c26f803d00624724880912b0caa475c27981a320ad00c601a816309be154c27b84f509f600bc01493ab00925624201815300761304936803d0062010c1aa87c10f9647dc38b80870a36475c32a9125028a047c85b82270169010e2a8855309ea00bc01493ab00864ecc87a4043806a0fd40b184df0aa6) (ReplayFast.packedGroup 6 0x1d4c0d781b08033000c17b94348003000416388590686004c01681fd000a0f4c0304005802e43fa000c0032abe0bdc0dc800108020064002401d802e004c01685f721d1001600480130bd6001401a40118012000c17b8017002600b40068015003a039c0c982cb242a0004008840102b2034401985eb000a03840fe804f21c2435c0b690fc806b004c01a802c8067004400a801d00060bdc00682cb01ce064c00cc317047e0cca008c00303260bdc0df8577242a039c0048013003e025c050805b224616040d48efc801303fc42b8297000604dc00980ff06a200b405481fd062a064400b935d1fc2439487f81770375000e00480ff0152007c001816909160bac08a400380063d1c1b380ff00060024054801300ca3bf442d91f101460064431883d0412026c9f68011005a07f400b801f09324a8407a839f094a0a5c1e981470bf616e41e3941b03d606641de930726fa46da008c011002600b400f80cb02d10046009802d001203fc05481fd00ca3bf4074885b10ca0c248f8871d01ee028c5548499095d000e00480ff0152000c032801f097e0be411c848c800700240e18845003e01ec01d801102560f3c001806900660b32008c07b0076019400480bd002101ee00480ff015201ac009802d03fa019400f88a909c203dc3a9875910ba21cc77e837328d20ad2019c027006501ae0138090807701940048013005a00ec054806b1dfa216c8f880a304020d34761839e80d7004c016801f02d208041cb4069908a002406f829501560b32032c01f00122114032812b02d20dcc05482eb0932122c95087530e8e498422e4065802600b42c2926b001221141e780a907e21f8c1e1401180122114009806b01520222004c00900220ce400f805d83fe134200cc0170026528401640118012017400b8013005a007c00c8011294212fa008c05d002600b4402885b0efa00643b781170232040c2c282eb002e0c3404285fd041216f42e0809b01c6528408980110012093404c848c80330174008800901ae004c01685850412026c402885b0efa03cc00f834d003203ea01cc013005a0ce429c8104802301744228013005a007c0958427067a16148b980b10cd60d3a004c05d108a004c0168009067a00e4013844f0186027c1a7400980ba004c016801f001213442c2801104e6000e1768013005a16140014011803e134418b885911f608a2004c05d002600b40fb8009062e009c42c80911002019483590a5014a1472004c05d05d6004c016889f002211fc03e80088023004c016801f01c20ad403a83130526030c00886830889017626a83e7003e0fa494f858f0ea50066009802d061a02143b782110226043a00bc013002e0174044401781fe017400c801702f605f42928013005a0bc409f807b10ae497c02382d700d101ee00c801702f605f4ab9807b0136004c016805d03fa006400b817b02fa0bc409f861f1d9602f407c90e480f7006400b817b02fa05ca02ec4ab01fe017400f8019002e05f40154073845202b419f4071a94a030202ec017003205f48ac805d0176005c3fd8019029605ec07c807b25ee01c4243807309aa05c42064073802600b42c28073225901ee07c8019002e05ec009801f0bd600141a28073225d017600b9435003205f48c482b6802f006429280ff00f6005c054829302ba39e41a180b502e9005e03d80ff0032502418a8859003214940af808700ba01ec34e80ff002600b400f80b50b5e3dcc10081fd07d2005c1a24087803214940af800b281201ec07f835111d101ee00c85250026157c47a801300321494984808b003e01ec8b983d309b901ee00c852501fe004c03d808b2612021c9ea802d003e0e3c06c825f07a613740fe910281b3007c15180a9020d021e009925b07a6021a045c56500521572039c013005a16140d18ed880e324543274039802611240164019803203fa019c013005a201442d91f107f6004c40e802c8033004c016801f003201c401c80a903fa022c01982b5004e024406a885921b63f84039816b072d00ce00c8071007202a4009802d03fa022c01980d90911008e17786cb0426008c9f740d990b20442019c0a90d3a004c0168027002e035442c823500e600ca045c6ed002600b400f8311257e4e8c09487530eb221744398373100a022a01cc01901b200e203ac013005a007c03a40d98a220a4c009800527e500e600c8071003e00e4013809109c60354763885921b63f840b58073075e0eac1cf80d9072d01ce14e806f00e605d201cc01900e200e2084d29f27460022027c013005a0efc08483aa807303840098859000a17ac027914f207205ac08d82f306660a7401c411b802617ac002801f0b5e0a748c84071802600b41978315062e0c4c49880e100e2046c13984a709aa3c343a888048237004c01681970226040c0c08109830e0e42070c013005a007c08d8075856a09442684071802624c401680710226060473f8075075501c64988071075609cc253946327a208a203ac86d036501c600985eb01b900d60fe91068033006401a8315062e0c4c07081c10302044c03a946300e1038600f80e080eb004c0168197023d00d60848019006a01d40908221017606040098123023a23fc054802d046a04cc04d80d72b260824186858509a9035e009802d003e035a099c1090032048416a801f0436)) (q (ReplayFast.packedGroup 6 0x14018916e800f13048c4808a800b4a240934003804600b40098eb1000a00ac00a9293009e0c743698003260e4d940f382d3084100160169361000700240018013005a001c0128004800f000c0098eb100764624002400380661b4c015802d06b20034005929304e24d84001802308d1000e016802b06b2003c262801307de000c209804e800700b40159289000500060158013005a0084003801b00020d1c93a81bd0012007c011928906ae0d6437184c1245e0034005926d0da64a4c138815708d203341f283868003002401680db0036001c01085b90056004c016836126ca01549b08035002a008c94980010bd64cec7588045004a089428580272abe01b421087008003004c010802b005a4d8402f930706c2006c00385b90022070c0f680592446009c1128001004a058c986818b213e05fc35b829b0b46430482180932121009e0eb8217073a12641e487e70e8e498c066401b804200ac009802d002e4c6c932831d0076006c99f85b31dee05941dc82bf0012568c002401b805a00ac0098021002e4c6c932831d003603249af84ff004e00240024027a60e4afa003c0210056004c00380271dee13fc00d935e804f00b4008802b000e49d400481bd04320492003c009005a001c06d80110026342c01581d7073a00842dc8243179a12640168361260e14a402283c903da49943f392230e8e2aa4092400780260044685802b03ae0e7401085b90486002424c802d004a00140038361260e4d84801820d0792011c3c287eb23ee1d6c950803d028644fa012c51f01150086010802b002600b40139275004a03ac98381eb03060374559402780420062012c02d0012000a00cc02d00120062010c01100260084292800903d6418c5e68303036e2fea010c013005a022c0128033004200e435780270022004c06a8913006d0096009802d004a158427c800901b61d949d5930d117500960148061002600b404580110056002402080250096062c0ed804d266a0254986803f0101012e015802d27560d5c06d4025805a004c0158011001201040b181d70d620a6c0be80250166168c02580bb0465012e015801303ae00b4214909f20821d940239097217201e470940418052075cac48041052a1adc14d817d02fe03b406a802500c6019c02b85070095018e031906323622fc40578c0480c70624263404181b601041ad8547031501860308029005a14f4015800903d605f40a580db00820d6c97e818a80c300b429e80130ac213e402ec00901b5015e8d880572345016e26980bf27ed001e003916880af055481540318b1600c201ecd1100ee075a000c03d0001014e1248000809f091c000404d884a0002022c10b000100ee0468000807303c40004035893a0002019c49f000100b61ee800080570f5c0004023896e000200fc4b10001007600b8e00800f4574003900480330114000401783aa05ba008c0fd0001002625c8000800b0e6c03f400383e2000607f800901520c5400280010006007c00883f7056a122c95f8213027654da008c0ff001202a418a80050002000c0f183f300461222004c0050002004c016801f001209cc03984d08013002400f80050429002600280010006066c009802d00120014009802d27de1d148f891e900e1002620c847707e500160088009004e000c00287fb0002007c09583f70e6a1112008c0110012009c00b87350aea12a200bc003000a00243fd80270002023a008c009004e000c00287fb00020ff438984048013000400f80a7000a03fc05487050002005c009802d003e03bc05985b709d208c485f90a30bf243041e9856a800b000400f8009009a0004004801f00560024002800305e60004009802d0546058c08680110aee160c00c94e7018a06fa00cc001003e020a008c001003e0a8c0b1810d1dfa082442d80a523e21294950849901f5001606a84e3000a43940088163002600b42fb85f90032043477e885b10ca47c438e800127de07742024019802203542718013003e02dc87690eb07a604c2008c0d509c6000c1798001002e004c016801f054643a486e803b016e17dc1e990ed028216b447640098002000c00b801f004e138c06a80ff00de01ac87f8fe102ee0e5c1cf83b1075e11fc067400181fe0d0c00e800901c200440008009002600b43a9875910ba21cc334834b294a0ae2008c009003a0384009802d03fa00440008003003e00640318209013600cc297832f046e440a019c01d0065006600080090212031a008c01d0012000c05d8075003225043a9817900660004008800305ee004c00f821b1156080c0e94019803a002400c80bb00ea013c00b8f3703a1007600e834301aa128400483170026000c17b9529031e1c0200ec01910760c5c0048017002600b400e828b1e5607f487290ff21b600e40e5905e803b000caaf8019062e0004009802d003e00d4097812d00a6015c9af821b03fa439400e90ec80a7000c01a812f062e0bdc0df8195036a00ee00b8013005a07f487290e90bf243aa01ac00100060bdc009801f037a140c04e88e68033000c00b87c88003000c17b8001242a0b1c07f82970665000607f834300020024009802d003e006401d803503f60174289403b802600b400f8539027212fa01ac01722e1006600f839705de014a000c0010532006406a80270067002400180e11282) (q (ReplayFast.packedGroup 3 0xac00183570031000e0008013000648bc0028007005a003400591d0801b00040098003245e0014003802d001a17dc0059172801b00040098003245e0014003802d23aa002e3e68018800f001c2f985f922e9001e8e985f522e10016001853509ea13dc47a80290202001c0088004800f004427a802d005223d427d84f9000200ac89691ab20b245cc0d18043040a390c59e4005800200ac00980510b9606ac10e82050091000e26184c1002600cc001804f0e060aec0028165017100160098003009e3c6c0198703058e0aec3f7800b005a001c000802b0b660024002400b89861304015802d285e49b48238052800b) (ReplayFast.packedGroup 2 0x2d0002000c0158357000a4c349b0805c800b00b4002800300560d5c004800c80030014016802b00060d5c0098001002e0074045800701a615bc004800b0166003606d93ab1175002e07292150b65001e015801300b50006000800922de00bc8e54005805a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32585 : (runProg 6 (evenMask 217) (s32585,get4 s32585 0) p32585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h88 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32585 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R (R Z6819 u68 68) u88 88),(R u1 Z6 1)⟩,⟨Z1214,Z4620,Z1214,Z1214⟩,⟨(R Z2162 u44 44),(R Z5571 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z5982 u68 68) u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u15 Z317 15),Z4255,Z7175,(R u15 Z317 15)⟩,⟨Z1408,Z4731,Z1408,Z1408⟩,⟨(R u109 Z2358 109),Z5642,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3034,(R (R (R Z6168 u64 64) u71 71) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z830,Z4372,Z7389,Z830⟩,⟨(R u29 Z1555 29),Z5421,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z5721,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3260 u128 128),Z6442,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4490,(R Z7699 u28 28),(R (R Z1036 u68 68) u88 88)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5497,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2746,Z5810,Z2746,Z2746⟩,⟨Z3540,(R Z6640 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R Z6851 u68 68),(R u65 Z30 65)⟩,⟨(R u93 Z1292 93),(R Z4655 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2232,Z5587,Z2232,Z2232⟩,⟨Z2947,(R (R (R Z6028 u64 64) u68 68) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u14 Z466 14),Z4290,(R Z7232 u88 88),(R u14 Z466 14)⟩,⟨(R Z1462 u76 76),Z5327,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2420 109),(R Z5665 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6212,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z908,(R Z4396 u106 106),Z7536,Z908⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z5744,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3341,(R Z6480 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z1105,Z4516,(R Z7749 u44 44),Z1105⟩,⟨(R u109 Z1905 109),(R Z5514 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2775,(R Z5831 u103 103),Z2775,Z2775⟩,⟨Z3574,Z6674,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R (R Z6910 u44 44) u70 70),(R u65 Z70 65)⟩,⟨Z1346,Z4680,Z1346,Z1346⟩,⟨(R u45 Z2298 45),Z5606,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,(R (R Z6074 u44 44) u70 70),Z2979,Z2979⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4320,Z7284,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1487 93),Z5353,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R Z5682 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3101 u128 128),Z6280,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z955,Z4424,(R (R Z7596 u64 64) u128 128),Z955⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5458,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2650,(R Z5768 u106 106),Z2650,Z2650⟩,⟨Z3437,(R (R (R Z6532 u28 28) u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z4547,(R Z7819 u44 44),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1990,Z5530,Z1990,Z1990⟩,⟨Z2794,(R Z5851 u106 106),Z2794,Z2794⟩,⟨Z3632,(R (R (R Z6736 u68 68) u71 71) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R (R (R Z7094 u64 64) u71 71) u128 128),(R u65 Z130 65)⟩,⟨(R Z1384 u28 28),Z4706,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2323 109),Z5624,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3005,(R Z6120 u71 71),Z3005,Z3005⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4346,(R Z7339 u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5396 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2523 49),Z5701,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3183,(R (R Z6400 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z988,Z4451,(R (R (R Z7651 u64 64) u88 88) u128 128),Z988⟩,⟨Z1765,Z5477,Z1765,Z1765⟩,⟨Z2677,(R (R Z5789 u103 103) u106 106),Z2677,Z2677⟩,⟨Z3491,(R Z6574 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z1172,(R Z4592 u103 103),Z1172,Z1172⟩,⟨(R u104 (R u72 Z2076 72) 104),(R Z5552 u106 106),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨Z2828,Z5868,Z2828,Z2828⟩,⟨Z3677,(R (R (R Z6778 u64 64) u68 68) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R (R (R (R Z6828 u64 64) u68 68) u88 88) u128 128),(R u1 Z18 1)⟩,⟨(R Z1224 u8 8),(R Z4626 u103 103),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2211 u44 44),Z5575,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u104 Z2872 104),(R Z5992 u68 68),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4260,(R (R Z7187 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1412,Z5315,Z1412,Z1412⟩,⟨(R u45 Z2383 45),Z5646,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3042,Z6179,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4378,(R Z7490 u28 28),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5426,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2575,(R Z5727 u103 103),Z2575,Z2575⟩,⟨Z3318,(R (R Z6450 u28 28) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z1042,Z4495,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z1042⟩,⟨Z1846,Z5501,Z1846,Z1846⟩,⟨Z2751,Z5816,Z2751,Z2751⟩,⟨Z3547,(R (R (R Z6651 u44 44) u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R (R Z6864 u44 44) u68 68),Z35⟩,⟨Z1316,(R Z4660 u106 106),Z1316,Z1316⟩,⟨Z2239,Z5592,Z2239,Z2239⟩,⟨Z2956,(R Z6035 u70 70),Z2956,Z2956⟩⟩,⟨⟨(R u12 Z475 12),Z4297,(R (R Z7241 u28 28) u44 44),(R u12 Z475 12)⟩,⟨(R u29 Z1468 29),Z5331,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5670,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6226,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z923,Z4404,(R (R Z7556 u64 64) u128 128),Z923⟩,⟨(R (R Z1630 u16 16) u64 64),Z5445,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),Z5748,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3357,(R (R (R Z6492 u64 64) u88 88) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z1114,(R Z4523 u103 103),(R (R Z7758 u64 64) u128 128),Z1114⟩,⟨Z1931,Z5518,Z1931,Z1931⟩,⟨Z2779,(R Z5835 u103 103),Z2779,Z2779⟩,⟨Z3591,(R (R Z6688 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R (R Z6959 u70 70) u88 88),(R u1 Z89 1)⟩,⟨Z1353,Z4687,Z1353,Z1353⟩,⟨(R u45 Z2304 45),(R Z5610 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2990,(R Z6082 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z525 15),Z4327,(R Z7309 u28 28),(R u15 Z525 15)⟩,⟨(R u93 Z1491 93),Z5361,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),(R Z5686 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3105,(R (R Z6292 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z962,Z4432,(R Z7614 u44 44),Z962⟩,⟨Z1723,Z5463,Z1723,Z1723⟩,⟨Z2659,(R Z5772 u106 106),Z2659,Z2659⟩,⟨Z3454,(R Z6544 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z1153,Z4552,(R Z7824 u44 44),Z1153⟩,⟨(R Z1998 u40 40),(R Z5535 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2801,Z5855,Z2801,Z2801⟩,⟨Z3639,(R Z6748 u68 68),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3880,(R (R Z7116 u71 71) u88 88),(R Z164 u8 8)⟩,⟨Z1391,Z4710,Z1391,Z1391⟩,⟨(R u109 Z2328 109),(R Z5628 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3011,(R Z6130 u71 71),Z3011,Z3011⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4352,(R Z7347 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5402 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),Z5706,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3208 u128 128),(R Z6408 u28 28),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z993,Z4462,(R (R Z7667 u44 44) u88 88),Z993⟩,⟨Z1791,(R Z5483 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2682 49),(R Z5794 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3500,Z6584,Z3500,Z3500⟩⟩,⟨⟨(R Z1196 u88 88),Z4602,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2107,Z5557,Z2107,Z2107⟩,⟨(R Z2836 u103 103),(R Z5883 u71 71),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3684,(R (R Z6799 u44 44) u68 68),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R (R Z6833 u28 28) u68 68),(R u65 Z22 65)⟩,⟨Z1254,(R Z4636 u103 103),Z1254,Z1254⟩,⟨Z2217,Z5579,Z2217,Z2217⟩,⟨(R u49 Z2901 49),(R Z6008 u68 68),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z429 u13 13),Z4270,Z7210,(R Z429 u13 13)⟩,⟨Z1444,(R Z5319 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2393 45),Z5652,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3046,(R Z6187 u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4382,(R (R Z7505 u44 44) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5430,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2579 49),(R Z5734 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,(R Z6458 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1070 93),Z4502,(R (R (R Z7729 u28 28) u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1852,Z5505,Z1852,Z1852⟩,⟨Z2762,(R (R Z5822 u103 103) u106 106),Z2762,Z2762⟩,⟨Z3561,Z6658,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R (R (R Z6873 u64 64) u68 68) u128 128),(R u1 Z39 1)⟩,⟨(R Z1329 u28 28),(R Z4667 u106 106),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2276,Z5596,Z2276,Z2276⟩,⟨Z2961,(R Z6050 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4306,(R Z7250 u44 44),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1473 29),Z5335,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5674,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3087,(R Z6246 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z930,Z4410,(R (R Z7567 u28 28) u88 88),Z930⟩,⟨(R u80 Z1644 80),Z5449,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2617 113),Z5756,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3375,(R (R Z6506 u28 28) u44 44),Z3375,Z3375⟩⟩,⟨⟨Z1120,(R Z4528 u106 106),(R Z7778 u44 44),Z1120⟩,⟨(R Z1946 u40 40),Z5522,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2783,(R Z5839 u106 106),Z2783,Z2783⟩,⟨Z3613,(R (R Z6698 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R (R (R Z7000 u64 64) u70 70) u128 128),(R u1 Z99 1)⟩,⟨Z1357,Z4695,Z1357,Z1357⟩,⟨(R u109 Z2315 109),Z5615,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2996 u106 106),(R Z6092 u70 70),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4332,(R Z7321 u28 28),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),Z5376,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),Z5693,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6362,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z971,(R Z4438 u103 103),(R (R (R Z7636 u28 28) u44 44) u88 88),Z971⟩,⟨Z1735,Z5468,Z1735,Z1735⟩,⟨Z2669,Z5779,Z2669,Z2669⟩,⟨Z3460,Z6552,Z3460,Z3460⟩⟩,⟨⟨Z1158,(R Z4564 u106 106),(R (R Z7836 u64 64) u128 128),Z1158⟩,⟨(R u104 Z2068 104),Z5542,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2805,Z5860,Z2805,Z2805⟩,⟨Z3645,(R (R Z6757 u44 44) u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3884,(R Z7132 u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1396,Z4714,Z1396,Z1396⟩,⟨(R u45 Z2332 45),(R Z5633 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3025,(R (R Z6142 u44 44) u71 71),Z3025,Z3025⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4360,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1527 93),Z5408,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),(R Z5710 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3232 u64 64),(R Z6424 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1001,Z4470,(R (R (R Z7677 u64 64) u88 88) u128 128),Z1001⟩,⟨(R Z1814 u103 103),(R Z5487 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2719 113),(R Z5798 u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3506,Z6596,Z3506,Z3506⟩⟩,⟨⟨(R Z1200 u71 71),Z4608,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2144,(R Z5562 u103 103),Z2144,Z2144⟩,⟨Z2840,(R (R Z5958 u68 68) u71 71),Z2840,Z2840⟩,⟨Z3704,(R (R (R Z6805 u64 64) u68 68) u128 128),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R Z6843 u68 68),(R u65 Z26 65)⟩,⟨Z1278,(R Z4648 u103 103),Z1278,Z1278⟩,⟨Z2224,Z5583,Z2224,Z2224⟩,⟨(R u113 Z2927 113),(R Z6016 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4278,Z7224,Z455⟩,⟨Z1452,Z5323,Z1452,Z1452⟩,⟨(R u45 (R u15 Z2397 15) 45),Z5658,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3050,Z6194,Z3050,Z3050⟩⟩,⟨⟨Z896,Z4388,(R (R (R Z7521 u28 28) u64 64) u128 128),Z896⟩,⟨(R u93 Z1590 93),(R Z5435 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z5740,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3333,(R Z6472 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1083 93),Z4510,Z7736,(R u93 Z1083 93)⟩,⟨(R u104 Z1861 104),Z5510,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2770,(R Z5827 u103 103),Z2770,Z2770⟩,⟨Z3568,Z6666,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R (R (R Z6880 u64 64) u68 68) u128 128),(R u1 Z43 1)⟩,⟨Z1337,Z4675,Z1337,Z1337⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5601 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2967,(R (R Z6060 u28 28) u70 70),Z2967,Z2967⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4314,(R Z7274 u44 44),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5345 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5678,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3094,(R Z6268 u44 44),Z3094,Z3094⟩⟩,⟨⟨Z934,Z4417,(R (R Z7581 u28 28) u44 44),Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5453,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2646,(R (R Z5761 u103 103) u106 106),Z2646,Z2646⟩,⟨Z3432,(R Z6516 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z4538,(R (R Z7786 u64 64) u128 128),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1950 u40 40),Z5526,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2787,(R Z5846 u106 106),Z2787,Z2787⟩,⟨Z3617,(R (R Z6712 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R (R (R Z7030 u64 64) u70 70) u128 128),(R u1 Z103 1)⟩,⟨Z1376,Z4702,Z1376,Z1376⟩,⟨(R u109 Z2319 109),Z5619,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3000,(R Z6102 u71 71),Z3000,Z3000⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4339 u103 103),Z7330,(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),Z5385,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),Z5697,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3158,Z6378,Z3158,Z3158⟩⟩,⟨⟨Z983,Z4446,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),Z983⟩,⟨(R Z1760 u106 106),(R Z5473 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2673,Z5784,Z2673,Z2673⟩,⟨Z3465,Z6564,Z3465,Z3465⟩⟩,⟨⟨Z1167,Z4573,Z1167,Z1167⟩,⟨(R u104 (R u72 Z2072 72) 104),Z5547,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨Z2817,Z5864,Z2817,Z2817⟩,⟨Z3656,(R (R Z6768 u28 28) u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3927,(R (R (R Z7166 u64 64) u71 71) u128 128),(R u14 Z267 14)⟩,⟨Z1403,Z4722,Z1403,Z1403⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5637 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3030,(R Z6154 u71 71),Z3030,Z3030⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4366,(R Z7381 u44 44),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1533 93),Z5413,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),Z5714,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3237,Z6434,Z3237,Z3237⟩⟩,⟨⟨Z1017,(R Z4481 u103 103),(R Z7688 u28 28),Z1017⟩,⟨Z1821,(R Z5493 u106 106),Z1821,Z1821⟩,⟨Z2736,Z5804,Z2736,Z2736⟩,⟨Z3531,(R Z6630 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z1206,Z4615,Z1206,Z1206⟩,⟨(R Z2158 u44 44),(R Z5567 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2853,(R Z5968 u68 68),Z2853,Z2853⟩,⟨Z3710,(R (R Z6811 u44 44) u68 68),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R (R Z6820 u68 68) u88 88),(R u1 Z7 1)⟩,⟨Z1216,(R (R Z4622 u103 103) u106 106),Z1216,Z1216⟩,⟨Z2189,Z5572,Z2189,Z2189⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z5984 u68 68) u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u15 Z318 15),Z4257,(R Z7176 u88 88),(R u15 Z318 15)⟩,⟨Z1409,Z4732,Z1409,Z1409⟩,⟨(R u109 Z2363 109),Z5643,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3035,Z6170,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4373,(R (R Z7391 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5422,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2556 113),Z5723,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3261 u128 128),Z6444,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4492,(R Z7700 u28 28),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5498,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2748,Z5811,Z2748,Z2748⟩,⟨Z3542,(R Z6644 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z6853 u68 68),(R u65 Z31 65)⟩,⟨(R u93 Z1293 93),(R Z4656 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,Z5589,Z2236,Z2236⟩,⟨Z2949,(R (R Z6030 u70 70) u71 71),Z2949,Z2949⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4293,(R Z7235 u88 88),(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z1463 u76 76),Z5328,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2435,Z5666,Z2435,Z2435⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6216,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z920,Z4398,(R Z7546 u44 44),Z920⟩,⟨(R (R Z1627 u16 16) u28 28),Z5441,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2604 113),Z5745,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3351,(R Z6484 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z1107,Z4519,(R Z7750 u44 44),Z1107⟩,⟨(R u109 Z1917 109),Z5515,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2776,(R Z5832 u103 103),Z2776,Z2776⟩,⟨Z3575,Z6676,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R Z6912 u70 70),(R u65 Z71 65)⟩,⟨Z1347,Z4682,Z1347,Z1347⟩,⟨(R u45 Z2299 45),Z5607,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,(R (R Z6076 u44 44) u70 70),Z2983,Z2983⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4322,(R (R Z7286 u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1488 93),(R Z5355 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),(R Z5683 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3102,Z6286,Z3102,Z3102⟩⟩,⟨⟨Z957,Z4426,Z7599,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5459,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2651,(R Z5769 u106 106),Z2651,Z2651⟩,⟨Z3439,Z6534,Z3439,Z3439⟩⟩,⟨⟨Z1148,Z4548,(R Z7820 u44 44),Z1148⟩,⟨Z1993,Z5531,Z1993,Z1993⟩,⟨Z2795,(R Z5852 u106 106),Z2795,Z2795⟩,⟨Z3633,(R (R Z6738 u68 68) u71 71),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3877,(R (R Z7100 u44 44) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1385 u28 28),Z4707,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2324 109),(R (R Z5625 u103 103) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3006,(R (R Z6122 u71 71) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4349,(R Z7341 u88 88),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1504 29),(R Z5398 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),Z5703,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3205 u128 128),(R Z6402 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z989,Z4452,(R (R Z7653 u44 44) u88 88),Z989⟩,⟨Z1770,Z5478,Z1770,Z1770⟩,⟨Z2678,(R Z5791 u103 103),Z2678,Z2678⟩,⟨Z3495,(R Z6576 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z1173,(R Z4594 u106 106),Z1173,Z1173⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5554,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z2831,Z5869,Z2831,Z2831⟩,⟨Z3679,(R Z6793 u68 68),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R (R Z6829 u28 28) u68 68),(R u65 Z19 65)⟩,⟨(R Z1225 u8 8),(R Z4628 u103 103),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2212 u44 44),Z5576,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u104 Z2878 104),(R Z5994 u68 68),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u1 Z415 1),Z4262,(R Z7203 u88 88),(R u1 Z415 1)⟩,⟨Z1440,Z5316,Z1440,Z1440⟩,⟨(R u45 Z2384 45),Z5648,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3043,Z6182,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4379,(R Z7494 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5427,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),(R Z5728 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3319,(R (R Z6452 u28 28) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u29 Z1044 29),Z4496,(R Z7718 u28 28),(R u29 Z1044 29)⟩,⟨Z1847,Z5502,Z1847,Z1847⟩,⟨Z2752,(R (R Z5818 u103 103) u106 106),Z2752,Z2752⟩,⟨Z3550,(R (R (R Z6652 u44 44) u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R (R Z6865 u44 44) u68 68),(R u1 Z36 1)⟩,⟨Z1317,(R Z4662 u106 106),Z1317,Z1317⟩,⟨Z2240,Z5593,Z2240,Z2240⟩,⟨Z2957,(R Z6036 u70 70),Z2957,Z2957⟩⟩,⟨⟨(R u14 Z476 14),Z4298,(R Z7243 u28 28),(R u14 Z476 14)⟩,⟨(R u29 Z1469 29),(R Z5332 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5671,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3080,(R (R Z6232 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z924,Z4406,Z7558,Z924⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5446 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),Z5752,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3359,(R Z6494 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z1117,(R Z4524 u103 103),(R (R Z7762 u64 64) u128 128),Z1117⟩,⟨Z1934,Z5519,Z1934,Z1934⟩,⟨Z2780,(R Z5836 u103 103),Z2780,Z2780⟩,⟨Z3593,Z6692,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3855,(R (R (R Z6975 u44 44) u70 70) u88 88),(R u1 Z90 1)⟩,⟨Z1354,Z4690,Z1354,Z1354⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5611,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2993 u106 106),(R Z6086 u70 70),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4328,(R Z7313 u44 44),(R u15 Z531 15)⟩,⟨(R u93 Z1492 93),(R Z5365 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R Z5688 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6350,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z967,Z4434,(R (R (R Z7617 u44 44) u64 64) u128 128),Z967⟩,⟨Z1729,Z5464,Z1729,Z1729⟩,⟨Z2665,(R Z5773 u106 106),Z2665,Z2665⟩,⟨Z3455,Z6546,Z3455,Z3455⟩⟩,⟨⟨Z1154,Z4556,(R (R (R Z7826 u44 44) u64 64) u128 128),Z1154⟩,⟨(R Z1999 u40 40),Z5537,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2802,Z5856,Z2802,Z2802⟩,⟨Z3641,(R Z6750 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R (R (R (R Z7117 u64 64) u71 71) u88 88) u128 128),(R u1 Z195 1)⟩,⟨Z1393,Z4711,Z1393,Z1393⟩,⟨Z2329,(R Z5630 u103 103),Z2329,Z2329⟩,⟨Z3016,(R Z6132 u71 71),Z3016,Z3016⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4354,(R Z7348 u28 28),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5403,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2528 49),Z5707,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3209,Z6410,Z3209,Z3209⟩⟩,⟨⟨Z995,Z4463,(R (R Z7668 u44 44) u88 88),Z995⟩,⟨Z1811,(R Z5484 u103 103),Z1811,Z1811⟩,⟨Z2705,(R Z5795 u103 103),Z2705,Z2705⟩,⟨Z3501,Z6586,Z3501,Z3501⟩⟩,⟨⟨(R (R Z1197 u71 71) u88 88),Z4603,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u109 Z2121 109),Z5558,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2837 u103 103),(R (R Z5951 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3688,(R Z6801 u68 68),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R (R Z6834 u28 28) u68 68),(R u65 Z23 65)⟩,⟨(R u29 Z1255 29),(R Z4642 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,Z5580,Z2218,Z2218⟩,⟨(R u49 Z2907 49),(R Z6010 u68 68),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4271,Z7212,(R u65 Z434 65)⟩,⟨Z1446,(R Z5320 u106 106),Z1446,Z1446⟩,⟨(R u45 Z2394 45),Z5653,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3047,(R Z6188 u88 88),Z3047,Z3047⟩⟩,⟨⟨Z883,Z4383,(R (R (R Z7511 u64 64) u88 88) u128 128),Z883⟩,⟨(R u93 Z1580 93),Z5431,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2586 49),(R Z5736 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3326,(R Z6460 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1076 93),Z4506,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u93 Z1076 93)⟩,⟨(R u104 Z1855 104),Z5507,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2764,(R Z5823 u103 103),Z2764,Z2764⟩,⟨Z3563,Z6660,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R Z6875 u68 68),(R u1 Z40 1)⟩,⟨(R Z1330 u28 28),(R Z4668 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2285,Z5597,Z2285,Z2285⟩,⟨Z2962,(R (R Z6054 u70 70) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4307,(R (R Z7256 u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1474 29),Z5336,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u104 Z2472 104),Z5675,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3088,Z6254,Z3088,Z3088⟩⟩,⟨⟨Z931,Z4414,(R (R Z7571 u44 44) u88 88),Z931⟩,⟨(R (R Z1654 u88 88) u128 128),Z5450,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2626,Z5758,Z2626,Z2626⟩,⟨Z3382,(R Z6510 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z1121,Z4531,(R Z7779 u44 44),Z1121⟩,⟨(R Z1947 u40 40),Z5523,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2784,(R Z5843 u106 106),Z2784,Z2784⟩,⟨Z3614,(R (R Z6700 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R (R Z7017 u44 44) u70 70),(R u1 Z100 1)⟩,⟨Z1358,Z4696,Z1358,Z1358⟩,⟨(R u109 Z2316 109),Z5616,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2997 u106 106),(R Z6096 u70 70),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4334,Z7323,(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),Z5377,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),Z5694,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6366,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z972,(R Z4440 u103 103),(R (R Z7637 u28 28) u88 88),Z972⟩,⟨Z1736,Z5469,Z1736,Z1736⟩,⟨Z2670,Z5780,Z2670,Z2670⟩,⟨Z3462,Z6554,Z3462,Z3462⟩⟩,⟨⟨Z1160,Z4568,(R (R Z7839 u64 64) u128 128),Z1160⟩,⟨(R u104 (R u72 Z2069 72) 104),(R Z5543 u103 103),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨Z2807,Z5861,Z2807,Z2807⟩,⟨Z3649,(R Z6759 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3885,(R (R (R Z7136 u64 64) u71 71) u128 128),(R u14 Z256 14)⟩,⟨Z1400,Z4716,Z1400,Z1400⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5634 u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3026,(R Z6146 u71 71),Z3026,Z3026⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4362,Z7358,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1528 93),Z5409,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z5711,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3233 u64 64),Z6426,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1002,Z4471,(R (R (R Z7681 u64 64) u88 88) u128 128),Z1002⟩,⟨Z1815,(R Z5489 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2720 113),(R Z5801 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3517,(R (R Z6598 u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z1202,Z4610,Z1202,Z1202⟩,⟨Z2146,(R Z5563 u103 103),Z2146,Z2146⟩,⟨Z2841,(R (R Z5960 u68 68) u71 71),Z2841,Z2841⟩,⟨Z3706,(R (R Z6807 u28 28) u68 68),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R Z6844 u68 68),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),(R Z4651 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2225,Z5584,Z2225,Z2225⟩,⟨(R u113 Z2933 113),(R Z6020 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,(R Z4282 u103 103),(R (R Z7227 u28 28) u88 88),Z459⟩,⟨Z1454,Z5324,Z1454,Z1454⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5661,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3051,Z6198,Z3051,Z3051⟩⟩,⟨⟨Z904,(R Z4389 u103 103),(R Z7524 u44 44),Z904⟩,⟨(R u93 Z1592 93),(R Z5436 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),Z5741,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3335,(R Z6474 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z1095,Z4512,Z7737,Z1095⟩,⟨(R Z1868 u68 68),Z5511,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2771,(R Z5828 u103 103),Z2771,Z2771⟩,⟨Z3569,Z6668,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R Z6903 u70 70),(R u1 Z44 1)⟩,⟨Z1342,Z4676,Z1342,Z1342⟩,⟨(R Z2293 u76 76),Z5602,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2970,(R Z6062 u70 70),Z2970,Z2970⟩⟩,⟨⟨Z512,Z4316,(R Z7275 u44 44),Z512⟩,⟨(R u93 Z1484 93),Z5347,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z5679,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3098,Z6270,Z3098,Z3098⟩⟩,⟨⟨Z936,Z4418,(R Z7582 u28 28),Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5454,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z5763 u103 103),Z2647,Z2647⟩,⟨Z3433,(R Z6518 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z1143 u88 88),Z4539,(R (R Z7790 u64 64) u128 128),(R Z1143 u88 88)⟩,⟨(R u104 Z1962 104),Z5527,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2790,(R Z5847 u106 106),Z2790,Z2790⟩,⟨Z3618,(R (R (R Z6719 u68 68) u70 70) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R (R (R Z7033 u64 64) u70 70) u128 128),(R u1 Z104 1)⟩,⟨Z1380,Z4703,Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z5620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3002,(R Z6106 u71 71),Z3002,Z3002⟩⟩,⟨⟨(R u12 Z567 12),(R Z4340 u103 103),(R (R Z7331 u64 64) u128 128),(R u12 Z567 12)⟩,⟨Z1500,Z5388,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z5698,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3180 u64 64),Z6382,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z984,Z4447,(R Z7643 u88 88),Z984⟩,⟨Z1761,(R Z5474 u106 106),Z1761,Z1761⟩,⟨Z2674,Z5785,Z2674,Z2674⟩,⟨Z3467,(R (R Z6566 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z1169,Z4576,Z1169,Z1169⟩,⟨(R u104 Z2073 104),Z5549,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2818,Z5865,Z2818,Z2818⟩,⟨Z3671,(R Z6770 u68 68),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3958,(R (R (R Z7169 u64 64) u71 71) u128 128),(R Z270 u8 8)⟩,⟨Z1404,Z4724,Z1404,Z1404⟩,⟨(R u45 Z2337 45),Z5638,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3031,(R Z6156 u71 71),Z3031,Z3031⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4368,(R (R (R Z7382 u44 44) u64 64) u128 128),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1535 93),Z5414,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),Z5715,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3255,Z6436,Z3255,Z3255⟩⟩,⟨⟨Z1019,(R Z4484 u103 103),(R Z7691 u28 28),Z1019⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨Z2737,Z5807,Z2737,Z2737⟩,⟨Z3533,(R Z6632 u44 44),Z3533,Z3533⟩⟩,⟨⟨Z1208,Z4616,Z1208,Z1208⟩,⟨(R Z2159 u44 44),(R Z5568 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z5974 u68 68),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,⟨Z3715,(R Z6815 u68 68),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R (R (R Z6822 u44 44) u68 68) u88 88),(R u1 Z11 1)⟩,⟨Z1219,(R (R Z4624 u103 103) u106 106),Z1219,Z1219⟩,⟨Z2205,Z5573,Z2205,Z2205⟩,⟨Z2867,(R (R Z5988 u28 28) u68 68),Z2867,Z2867⟩⟩,⟨⟨(R u15 Z320 15),Z4258,(R Z7177 u28 28),(R u15 Z320 15)⟩,⟨Z1410,Z5313,Z1410,Z1410⟩,⟨(R (R Z2381 u78 78) u106 106),Z5644,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3037,Z6171,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4374,Z7392,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5423 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),(R (R Z5725 u103 103) u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3263,(R (R Z6446 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4493,(R (R Z7712 u28 28) u44 44),(R (R Z1040 u68 68) u88 88)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5499,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2749,Z5813,Z2749,Z2749⟩,⟨Z3545,(R Z6646 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R (R (R Z6855 u64 64) u68 68) u128 128),(R u65 Z32 65)⟩,⟨Z1304,(R Z4658 u106 106),Z1304,Z1304⟩,⟨Z2237,(R Z5590 u103 103),Z2237,Z2237⟩,⟨Z2952,(R (R Z6032 u70 70) u71 71),Z2952,Z2952⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4294,(R (R (R Z7237 u64 64) u88 88) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1464 u76 76),Z5329,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z5667,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨(R (R Z3076 u28 28) u44 44),Z6218,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z921,Z4402,(R Z7547 u44 44),Z921⟩,⟨(R (R Z1628 u28 28) u64 64),Z5442,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2605 113),Z5746,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3352,(R Z6488 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z1108,Z4520,(R Z7751 u44 44),Z1108⟩,⟨(R Z1920 u103 103),Z5516,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R Z5833 u103 103),Z2777,Z2777⟩,⟨Z3578,Z6680,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3847,(R (R Z6947 u70 70) u88 88),(R (R Z87 u68 68) u70 70)⟩,⟨Z1348,Z4683,Z1348,Z1348⟩,⟨(R u45 Z2300 45),Z5608,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,(R Z6078 u70 70),Z2985,Z2985⟩⟩,⟨⟨(R u12 Z522 12),Z4324,(R (R Z7289 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),(R Z5356 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),(R Z5684 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3103 u128 128),(R (R Z6290 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z959,Z4427,(R Z7612 u44 44),Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R Z5770 u106 106),Z2652,Z2652⟩,⟨Z3451,Z6536,Z3451,Z3451⟩⟩,⟨⟨Z1149,Z4550,(R (R (R Z7822 u44 44) u64 64) u128 128),Z1149⟩,⟨Z1995,Z5532,Z1995,Z1995⟩,⟨Z2796,Z5853,Z2796,Z2796⟩,⟨Z3635,(R (R (R Z6741 u44 44) u68 68) u71 71),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3878,(R (R (R Z7106 u64 64) u71 71) u128 128),(R u12 Z155 12)⟩,⟨Z1388,Z4708,Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R Z5626 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3008,(R (R Z6124 u71 71) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4350,(R (R (R Z7342 u64 64) u88 88) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5399 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z5704,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3206 u128 128),(R Z6404 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z990,Z4458,(R Z7654 u88 88),Z990⟩,⟨Z1788,Z5480,Z1788,Z1788⟩,⟨Z2679,(R Z5792 u103 103),Z2679,Z2679⟩,⟨Z3496,Z6578,Z3496,Z3496⟩⟩,⟨⟨Z1187,(R Z4595 u106 106),Z1187,Z1187⟩,⟨Z2083,Z5555,Z2083,Z2083⟩,⟨(R Z2834 u103 103),Z5871,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3680,(R (R Z6795 u28 28) u68 68),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R (R Z6830 u28 28) u68 68),(R u65 Z20 65)⟩,⟨(R Z1226 u8 8),(R Z4631 u103 103),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2213 u44 44),Z5577,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6004 u44 44) u68 68),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),Z4265,(R Z7204 u28 28),(R u1 Z420 1)⟩,⟨Z1441,Z5317,Z1441,Z1441⟩,⟨(R u45 Z2385 45),Z5649,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,Z6184,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4380,(R (R Z7500 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5428,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2577 49),(R Z5732 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3320,(R Z6454 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u29 Z1057 29),Z4498,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u29 Z1057 29)⟩,⟨(R u104 Z1849 104),Z5503,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2754,(R (R Z5819 u103 103) u106 106),Z2754,Z2754⟩,⟨Z3559,Z6654,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R (R Z6866 u44 44) u68 68),(R u1 Z37 1)⟩,⟨Z1327,(R Z4663 u106 106),Z1327,Z1327⟩,⟨Z2241,Z5594,Z2241,Z2241⟩,⟨Z2958,(R Z6038 u70 70),Z2958,Z2958⟩⟩,⟨⟨(R u14 Z478 14),Z4300,(R Z7244 u28 28),(R u14 Z478 14)⟩,⟨(R u29 Z1470 29),(R Z5333 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z5672 u103 103),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3082,Z6238,Z3082,Z3082⟩⟩,⟨⟨Z926,Z4407,(R (R Z7560 u64 64) u128 128),Z926⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5447 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2615 113),(R Z5753 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3372,(R Z6496 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z1118,(R Z4526 u106 106),(R Z7776 u44 44),Z1118⟩,⟨Z1943,Z5520,Z1943,Z1943⟩,⟨Z2781,(R Z5837 u103 103),Z2781,Z2781⟩,⟨Z3595,Z6694,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3857,(R (R Z6977 u70 70) u88 88),(R u1 Z91 1)⟩,⟨Z1355,Z4693,Z1355,Z1355⟩,⟨(R u109 Z2313 109),Z5612,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,(R Z6088 u70 70),Z2994,Z2994⟩⟩,⟨⟨Z554,Z4329,Z7318,Z554⟩,⟨(R u93 Z1493 93),(R Z5366 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R Z5689 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6354 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z968,Z4436,(R (R Z7622 u64 64) u128 128),Z968⟩,⟨Z1730,(R Z5465 u103 103),Z1730,Z1730⟩,⟨Z2666,Z5774,Z2666,Z2666⟩,⟨Z3456,Z6548,Z3456,Z3456⟩⟩,⟨⟨Z1155,(R Z4562 u106 106),(R (R (R Z7829 u44 44) u64 64) u128 128),Z1155⟩,⟨(R Z2001 u40 40),Z5538,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2803,Z5858,Z2803,Z2803⟩,⟨Z3642,(R Z6751 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R (R (R Z7121 u28 28) u44 44) u71 71),(R u1 Z200 1)⟩,⟨Z1394,Z4712,Z1394,Z1394⟩,⟨(R u45 Z2330 45),(R Z5631 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3018,(R Z6134 u71 71),Z3018,Z3018⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4356,(R Z7349 u28 28),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z5404,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2529 49),Z5708,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3211,Z6412,Z3211,Z3211⟩⟩,⟨⟨Z996,Z4466,(R (R Z7669 u44 44) u88 88),Z996⟩,⟨(R Z1812 u103 103),(R Z5485 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),(R Z5796 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3503,Z6588,Z3503,Z3503⟩⟩,⟨⟨(R (R Z1198 u71 71) u88 88),Z4604,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u109 Z2122 109),(R Z5560 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2838 u103 103),(R (R Z5954 u68 68) u70 70),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3697,(R Z6802 u68 68),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R (R (R (R Z6838 u28 28) u64 64) u68 68) u128 128),(R u65 Z24 65)⟩,⟨(R u29 Z1266 29),(R Z4643 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2220,Z5581,Z2220,Z2220⟩,⟨(R u49 Z2913 49),(R Z6012 u68 68),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4274,(R Z7215 u88 88),(R u65 Z441 65)⟩,⟨Z1448,Z5321,Z1448,Z1448⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5656 u106 106),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3048,(R Z6190 u28 28),Z3048,Z3048⟩⟩,⟨⟨Z894,Z4384,(R Z7513 u28 28),Z894⟩,⟨(R u93 Z1581 93),Z5433,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z5738,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3327,(R (R Z6468 u44 44) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1077 93),Z4507,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u93 Z1077 93)⟩,⟨(R u104 Z1856 104),Z5508,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2768,(R Z5824 u103 103),Z2768,Z2768⟩,⟨Z3564,Z6662,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R (R (R Z6877 u64 64) u68 68) u128 128),(R u1 Z41 1)⟩,⟨(R Z1333 u28 28),(R Z4670 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2289 u106 106),Z5598,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2964,(R (R Z6056 u70 70) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4308,(R Z7272 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1476 29),Z5338,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2474 80),Z5676,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3092,Z6256,Z3092,Z3092⟩⟩,⟨⟨Z932,Z4415,(R Z7572 u88 88),Z932⟩,⟨Z1659,Z5451,Z1659,Z1659⟩,⟨Z2628,Z5759,Z2628,Z2628⟩,⟨Z3385,(R Z6512 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z1128,Z4534,(R (R (R Z7781 u44 44) u64 64) u128 128),Z1128⟩,⟨(R Z1948 u40 40),(R Z5524 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2785,(R Z5844 u106 106),Z2785,Z2785⟩,⟨Z3615,(R (R Z6708 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R (R (R (R Z7021 u44 44) u64 64) u70 70) u128 128),(R u1 Z101 1)⟩,⟨Z1359,Z4699,Z1359,Z1359⟩,⟨(R u109 Z2317 109),(R Z5617 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2998 u106 106),(R (R (R Z6098 u64 64) u70 70) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4336,(R Z7325 u44 44),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),Z5378,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z5695,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6368,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z979,(R Z4442 u106 106),(R (R Z7638 u28 28) u88 88),Z979⟩,⟨Z1737,Z5471,Z1737,Z1737⟩,⟨Z2671,Z5781,Z2671,Z2671⟩,⟨Z3463,Z6556,Z3463,Z3463⟩⟩,⟨⟨Z1161,Z4569,(R (R Z7845 u64 64) u128 128),Z1161⟩,⟨(R u104 Z2070 104),(R Z5544 u106 106),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2810,Z5862,Z2810,Z2810⟩,⟨Z3651,(R Z6760 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3886,(R (R Z7154 u44 44) u71 71),(R u14 Z264 14)⟩,⟨Z1401,Z4718,Z1401,Z1401⟩,⟨(R u45 Z2334 45),(R Z5635 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3028,(R Z6150 u71 71),Z3028,Z3028⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4363,(R Z7378 u44 44),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1530 93),Z5410,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),Z5712,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3234 u64 64),Z6428,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1005,Z4476,(R (R (R Z7684 u64 64) u88 88) u128 128),Z1005⟩,⟨(R Z1817 u103 103),(R Z5490 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,Z5802,Z2731,Z2731⟩,⟨Z3521,(R (R Z6599 u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨Z1203,Z4612,Z1203,Z1203⟩,⟨Z2156,(R Z5564 u103 103),Z2156,Z2156⟩,⟨Z2844,(R Z5962 u68 68),Z2844,Z2844⟩,⟨Z3707,(R Z6808 u68 68),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R (R (R Z6847 u64 64) u68 68) u128 128),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),(R Z4652 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,Z5585,Z2229,Z2229⟩,⟨Z2942,(R Z6024 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4284 u103 103),(R Z7229 u88 88),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1457,Z5325,Z1457,Z1457⟩,⟨(R u109 Z2409 109),Z5662,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3052,(R Z6206 u44 44),Z3052,Z3052⟩⟩,⟨⟨Z906,(R Z4392 u103 103),(R (R Z7530 u64 64) u128 128),Z906⟩,⟨(R u93 Z1594 93),Z5437,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),Z5742,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3337,(R Z6476 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z1096,Z4513,(R (R Z7740 u64 64) u128 128),Z1096⟩,⟨(R u45 Z1873 45),Z5512,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2773,(R Z5829 u103 103),Z2773,Z2773⟩,⟨Z3570,(R (R Z6670 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R (R Z6905 u70 70) u88 88),(R u1 Z45 1)⟩,⟨Z1343,Z4677,Z1343,Z1343⟩,⟨(R (R Z2294 u76 76) u106 106),Z5603,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2973,(R Z6066 u70 70),Z2973,Z2973⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4317,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1485 93),Z5350,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2498 49),(R (R Z5680 u103 103) u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3099 u128 128),Z6272,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z941,Z4420,(R (R (R Z7587 u28 28) u64 64) u128 128),Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5455,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2648,(R Z5764 u103 103),Z2648,Z2648⟩,⟨Z3434,(R Z6520 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z4542,(R (R Z7793 u64 64) u128 128),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1967,Z5528,Z1967,Z1967⟩,⟨Z2791,(R Z5848 u106 106),Z2791,Z2791⟩,⟨Z3619,(R (R Z6734 u68 68) u71 71),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R (R Z7057 u28 28) u71 71),(R u65 Z128 65)⟩,⟨(R Z1381 u28 28),Z4704,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2321 109),Z5621,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3003,(R Z6114 u71 71),Z3003,Z3003⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4342 u106 106),(R (R Z7332 u28 28) u88 88),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R Z5392 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),Z5699,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3181 u64 64),Z6386,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z985,Z4449,(R (R Z7645 u44 44) u88 88),Z985⟩,⟨(R Z1762 u106 106),Z5475,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2675,Z5787,Z2675,Z2675⟩,⟨Z3488,(R (R Z6567 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z1170,Z4584,Z1170,Z1170⟩,⟨(R u104 (R u72 Z2074 72) 104),Z5550,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z2820,Z5866,Z2820,Z2820⟩,⟨Z3672,(R (R Z6772 u44 44) u68 68),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),Z3963,(R (R (R Z7172 u64 64) u71 71) u128 128),(R u15 Z314 15)⟩,⟨Z1406,Z4726,Z1406,Z1406⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5639,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3032,(R Z6160 u71 71),Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4369,Z7384,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z5716,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3258 u128 128),Z6438,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1024,(R Z4486 u106 106),(R Z7692 u28 28),Z1024⟩,⟨Z1828,Z5495,Z1828,Z1828⟩,⟨Z2742,Z5808,Z2742,Z2742⟩,⟨Z3536,(R Z6636 u44 44),Z3536,Z3536⟩⟩,⟨⟨Z1210,Z4618,Z1210,Z1210⟩,⟨(R Z2160 u44 44),(R Z5569 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2862 u64 64),(R Z5978 u68 68),(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3716,(R (R (R Z6817 u64 64) u68 68) u128 128),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R (R Z6823 u68 68) u88 88),(R u1 Z14 1)⟩,⟨(R Z1222 u8 8),(R Z4625 u103 103),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2209,Z5574,Z2209,Z2209⟩,⟨(R u104 Z2869 104),(R Z5990 u68 68),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z323 u8 8),Z4259,(R Z7181 u44 44),(R Z323 u8 8)⟩,⟨Z1411,Z5314,Z1411,Z1411⟩,⟨Z2382,Z5645,Z2382,Z2382⟩,⟨Z3038,Z6178,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4376,(R (R Z7394 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5425,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),(R Z5726 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3317,(R (R Z6448 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4494,(R (R Z7714 u28 28) u44 44),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u104 Z1845 104),Z5500,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2750,Z5815,Z2750,Z2750⟩,⟨Z3546,(R (R (R Z6650 u44 44) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R (R Z6863 u44 44) u68 68),(R u65 Z34 65)⟩,⟨Z1307,(R Z4659 u106 106),Z1307,Z1307⟩,⟨Z2238,(R Z5591 u106 106),Z2238,Z2238⟩,⟨Z2953,(R Z6034 u70 70),Z2953,Z2953⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4296,(R Z7238 u28 28),(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z1465 u76 76),Z5330,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5668,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6222,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z922,Z4403,(R (R (R Z7551 u44 44) u64 64) u128 128),Z922⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5444,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2612 113),Z5747,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3353,(R (R (R Z6490 u64 64) u88 88) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z1111,(R Z4522 u103 103),(R (R (R Z7753 u44 44) u64 64) u128 128),Z1111⟩,⟨Z1924,Z5517,Z1924,Z1924⟩,⟨Z2778,(R Z5834 u103 103),Z2778,Z2778⟩,⟨Z3589,(R (R Z6686 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3848,(R (R Z6952 u44 44) u70 70),Z88⟩,⟨Z1349,Z4686,Z1349,Z1349⟩,⟨(R u45 Z2302 45),(R Z5609 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2987,(R Z6080 u70 70),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z524 15),Z4326,(R (R Z7291 u64 64) u128 128),(R u15 Z524 15)⟩,⟨(R u93 Z1490 93),Z5358,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),(R Z5685 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3104 u128 128),(R (R Z6291 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z960,Z4430,(R Z7613 u44 44),Z960⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨Z2653,(R Z5771 u106 106),Z2653,Z2653⟩,⟨Z3452,(R Z6542 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z1151,Z4551,(R Z7823 u44 44),Z1151⟩,⟨Z1996,(R Z5534 u103 103),Z1996,Z1996⟩,⟨Z2797,Z5854,Z2797,Z2797⟩,⟨Z3637,(R (R Z6743 u68 68) u71 71),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3879,(R (R (R Z7111 u44 44) u71 71) u88 88),(R u12 Z161 12)⟩,⟨Z1390,Z4709,Z1390,Z1390⟩,⟨(R u109 Z2326 109),(R Z5627 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3009,(R (R Z6126 u28 28) u71 71),Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4351,(R (R Z7346 u28 28) u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5400 u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2526 49),Z5705,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3207 u128 128),(R Z6406 u28 28),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z992,Z4461,(R (R (R Z7659 u64 64) u88 88) u128 128),Z992⟩,⟨Z1789,(R Z5482 u103 103),Z1789,Z1789⟩,⟨Z2680,(R Z5793 u103 103),Z2680,Z2680⟩,⟨Z3498,Z6582,Z3498,Z3498⟩⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R Z4596 u106 106),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R u45 Z2084 45),Z5556,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,(R Z5879 u70 70),Z2835,Z2835⟩,⟨Z3682,(R Z6797 u68 68),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R (R (R Z6832 u28 28) u44 44) u68 68),(R u65 Z21 65)⟩,⟨(R Z1227 u8 8),(R Z4632 u103 103),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2214 u44 44),Z5578,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u49 Z2895 49),(R Z6006 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4266,(R Z7208 u44 44),(R u1 Z421 1)⟩,⟨Z1443,Z5318,Z1443,Z1443⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5650,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3045,(R Z6186 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4381,(R (R Z7501 u28 28) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5429,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),(R Z5733 u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3321,(R Z6456 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z1065,Z4500,(R (R (R Z7726 u28 28) u64 64) u128 128),Z1065⟩,⟨(R u104 Z1850 104),Z5504,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2757,(R (R Z5821 u103 103) u106 106),Z2757,Z2757⟩,⟨Z3560,Z6656,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R (R (R (R Z6868 u44 44) u64 64) u68 68) u128 128),(R u1 Z38 1)⟩,⟨(R Z1328 u28 28),(R Z4666 u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2274,Z5595,Z2274,Z2274⟩,⟨Z2959,(R Z6046 u70 70),Z2959,Z2959⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4302,(R (R (R Z7247 u28 28) u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1472 29),Z5334,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z5673 u106 106),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3086,Z6244,Z3086,Z3086⟩⟩,⟨⟨Z927,Z4408,(R (R Z7563 u64 64) u128 128),Z927⟩,⟨(R u80 Z1638 80),Z5448,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2616 113),(R Z5754 u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3373,(R Z6498 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z1119,(R Z4527 u106 106),(R Z7777 u44 44),Z1119⟩,⟨(R Z1945 u40 40),Z5521,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2782,(R Z5838 u106 106),Z2782,Z2782⟩,⟨Z3596,Z6696,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R (R Z6987 u28 28) u70 70),(R u1 Z92 1)⟩,⟨Z1356,Z4694,Z1356,Z1356⟩,⟨(R u109 Z2314 109),Z5613,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2995 u106 106),(R Z6090 u70 70),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z558,Z4330,(R Z7320 u88 88),Z558⟩,⟨(R u93 Z1494 93),Z5368,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),(R Z5691 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6358 u28 28),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z969,(R Z4437 u103 103),(R (R Z7629 u64 64) u128 128),Z969⟩,⟨Z1733,(R Z5466 u106 106),Z1733,Z1733⟩,⟨Z2667,Z5775,Z2667,Z2667⟩,⟨Z3458,Z6550,Z3458,Z3458⟩⟩,⟨⟨Z1156,(R Z4563 u106 106),(R (R (R Z7831 u44 44) u64 64) u128 128),Z1156⟩,⟨Z2003,Z5541,Z2003,Z2003⟩,⟨Z2804,Z5859,Z2804,Z2804⟩,⟨Z3644,(R Z6755 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3883,(R (R (R (R Z7127 u28 28) u64 64) u71 71) u128 128),(R u1 Z201 1)⟩,⟨Z1395,Z4713,Z1395,Z1395⟩,⟨(R u45 Z2331 45),(R Z5632 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,(R Z6136 u71 71),Z3023,Z3023⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4358,(R Z7351 u28 28),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5407,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2530 49),(R Z5709 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3228,Z6414,Z3228,Z3228⟩⟩,⟨⟨Z999,Z4468,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),Z999⟩,⟨(R Z1813 u103 103),(R Z5486 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2714 113),(R Z5797 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3505,Z6592,Z3505,Z3505⟩⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z4607,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R Z2133 u106 106),(R Z5561 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2839 u103 103),(R (R Z5956 u68 68) u70 70),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3701,(R Z6803 u68 68),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R (R Z6841 u44 44) u68 68),(R u65 Z25 65)⟩,⟨(R u29 Z1267 29),(R Z4644 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2223,Z5582,Z2223,Z2223⟩,⟨(R u113 Z2921 113),(R Z6014 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4276,(R Z7220 u44 44),(R u65 Z447 65)⟩,⟨Z1450,Z5322,Z1450,Z1450⟩,⟨(R u45 Z2396 45),Z5657,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3049,(R Z6192 u28 28),Z3049,Z3049⟩⟩,⟨⟨Z895,Z4386,(R Z7517 u28 28),Z895⟩,⟨(R u93 Z1583 93),Z5434,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),Z5739,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3328,(R Z6470 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1082 93),Z4508,(R Z7734 u44 44),(R u93 Z1082 93)⟩,⟨Z1858,Z5509,Z1858,Z1858⟩,⟨Z2769,(R Z5826 u103 103),Z2769,Z2769⟩,⟨Z3566,Z6664,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z6878 u68 68),(R u1 Z42 1)⟩,⟨Z1335,(R Z4671 u106 106),Z1335,Z1335⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5600 u103 103),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2965,(R (R Z6058 u28 28) u70 70),Z2965,Z2965⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4310,(R Z7273 u44 44),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1477 29),Z5339,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5677,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3093,Z6258,Z3093,Z3093⟩⟩,⟨⟨Z933,Z4416,(R (R (R Z7577 u64 64) u88 88) u128 128),Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5452,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z5760,Z2645,Z2645⟩,⟨Z3403,(R Z6514 u28 28),Z3403,Z3403⟩⟩,⟨⟨Z1139,Z4535,Z7782,Z1139⟩,⟨Z1949,(R Z5525 u106 106),Z1949,Z1949⟩,⟨Z2786,(R Z5845 u106 106),Z2786,Z2786⟩,⟨Z3616,(R (R Z6710 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R Z7028 u70 70),(R u1 Z102 1)⟩,⟨Z1360,Z4700,Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R Z5618 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,(R (R (R Z6100 u64 64) u70 70) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z562 u76 76),(R Z4338 u103 103),Z7328,(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),Z5381,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),Z5696,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6374 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,(R Z4444 u106 106),(R (R Z7641 u28 28) u88 88),Z980⟩,⟨(R Z1759 u106 106),Z5472,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2672,Z5782,Z2672,Z2672⟩,⟨Z3464,Z6560,Z3464,Z3464⟩⟩,⟨⟨Z1164,Z4572,(R (R Z7848 u64 64) u128 128),Z1164⟩,⟨(R u104 (R u72 Z2071 72) 104),Z5546,(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨Z2815,Z5863,Z2815,Z2815⟩,⟨Z3653,(R Z6766 u68 68),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3914,(R (R (R (R Z7157 u44 44) u64 64) u71 71) u128 128),(R u14 Z265 14)⟩,⟨Z1402,Z4720,Z1402,Z1402⟩,⟨(R u45 Z2335 45),(R Z5636 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3029,(R Z6152 u71 71),Z3029,Z3029⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4364,(R Z7380 u44 44),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1531 93),Z5411,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z5713,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3235 u64 64),Z6430,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1008,Z4478,(R (R (R Z7687 u64 64) u88 88) u128 128),Z1008⟩,⟨Z1818,(R Z5492 u106 106),Z1818,Z1818⟩,⟨Z2734,Z5803,Z2734,Z2734⟩,⟨Z3528,(R (R Z6600 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨Z1205,Z4614,Z1205,Z1205⟩,⟨(R Z2157 u44 44),(R Z5565 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2847,(R Z5964 u68 68),Z2847,Z2847⟩,⟨Z3708,(R Z6809 u68 68),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3771,(R (R Z6849 u44 44) u68 68),(R u65 Z29 65)⟩,⟨(R u93 Z1287 93),(R Z4654 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2230,Z5586,Z2230,Z2230⟩,⟨Z2946,(R (R (R Z6026 u64 64) u68 68) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z465 14),(R Z4286 u106 106),(R (R Z7231 u44 44) u88 88),(R u14 Z465 14)⟩,⟨(R Z1460 u76 76),Z5326,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2411 109),(R Z5664 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3054,Z6210,Z3054,Z3054⟩⟩,⟨⟨Z907,(R Z4394 u106 106),(R Z7532 u44 44),Z907⟩,⟨(R Z1604 u79 79),Z5438,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2602 113),Z5743,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,(R Z6478 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z1101,Z4515,(R Z7748 u44 44),Z1101⟩,⟨(R u45 Z1879 45),(R Z5513 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2774,(R Z5830 u103 103),Z2774,Z2774⟩,⟨Z3572,(R (R Z6672 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R (R Z6906 u28 28) u70 70),(R u65 Z69 65)⟩,⟨Z1344,Z4678,Z1344,Z1344⟩,⟨(R u45 Z2297 45),Z5604,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,(R Z6068 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4318,Z7280,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1486 93),Z5352,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R Z5681 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3100 u128 128),Z6278,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z954,Z4422,(R Z7590 u44 44),Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2649,(R Z5766 u103 103),Z2649,Z2649⟩,⟨Z3436,(R (R (R Z6530 u28 28) u64 64) u128 128),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z4546,(R Z7818 u44 44),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z1975 u70 70),Z5529,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2793,(R Z5849 u106 106),Z2793,Z2793⟩,⟨Z3620,(R (R Z6735 u68 68) u71 71),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R (R (R Z7067 u64 64) u71 71) u128 128),(R u65 Z129 65)⟩,⟨(R Z1383 u28 28),Z4705,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2322 109),Z5623,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3004,(R Z6118 u71 71),Z3004,Z3004⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4344 u106 106),(R (R Z7336 u44 44) u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1502 29),(R Z5393 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z5700,Z2522,Z2522⟩,⟨(R Z3182 u64 64),(R (R Z6398 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z986,Z4450,(R Z7646 u88 88),Z986⟩,⟨(R Z1763 u106 106),Z5476,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2676,Z5788,Z2676,Z2676⟩,⟨Z3489,(R (R Z6568 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1171,(R Z4591 u103 103),Z1171,Z1171⟩,⟨(R u104 (R u72 Z2075 72) 104),(R Z5551 u103 103),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2822,Z5867,Z2822,Z2822⟩,⟨Z3675,(R Z6774 u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4254,Z7174,(R u15 Z315 15)⟩,⟨Z1407,Z4730,Z1407,Z1407⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5640,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3033,(R (R (R Z6166 u64 64) u71 71) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4370,(R (R Z7387 u64 64) u128 128),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u29 Z1554 29),Z5419,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),Z5720,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3259 u128 128),Z6440,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1030,(R Z4488 u106 106),(R (R (R Z7696 u28 28) u64 64) u128 128),Z1030⟩,⟨Z1834,Z5496,Z1834,Z1834⟩,⟨Z2743,Z5809,Z2743,Z2743⟩,⟨Z3538,(R Z6638 u44 44),Z3538,Z3538⟩⟩,⟨⟨Z1212,Z4619,Z1212,Z1212⟩,⟨Z2161,(R Z5570 u106 106),Z2161,Z2161⟩,⟨(R Z2863 u40 40),(R Z5980 u68 68),(R Z2863 u40 40),(R Z2863 u40 40)⟩,⟨Z3719,(R (R (R Z6818 u28 28) u68 68) u88 88),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32585 ok32585)
