import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33703 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 9445669823322025230406) (lf 155653)) (node (lf 10551960982613777399830) (lf 954848888547033116) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 1153006726154289164) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8707538819708075819020) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 94568939110444) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741897609229) (lf 7084360466799689891884) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249731208) (lf 13959913552) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986896947) (lf 134150351650836) (lf 7986896947) (lf 7986896947))) (node (node (lf 26939175837705) (lf 1597566) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 100067638165556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 108862053597240) (lf 7852433429) (lf 7852433429)) (node (lf 3285391) (lf 15570108472) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 900799095412162576) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 123159664394326) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 7674521149379438624776) (lf 794717) (lf 794717)) (node (lf 3227973) (lf 1044926379994841126) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 79169333870608) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 864776898818342940) (lf 1466531) (lf 1466531)) (node (lf 954873085387358340) (lf 891797947900542990) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 1062926485121597452) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 8456265774) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 864785694911365164) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 90170355810340) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547829) (lf 129752439291926) (lf 16443547829) (lf 16443547829))) (node (node (lf 114910844559497) (lf 6641530507245635469328) (lf 114910844559497) (lf 114910844559497)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839052823) (lf 1130517868833275972) (lf 5839052823) (lf 5839052823)) (node (lf 3277077) (lf 129755660517446) (lf 3277077) (lf 3277077))) (node (node (lf 118208171532435) (lf 7895918115857467949080) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 1130494775062216712) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 6125057697579801018376) (lf 778327) (lf 778327)) (node (lf 3539279) (lf 9445804913718660546598) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221666949) (lf 83567984533528) (lf 13221666949) (lf 13221666949)) (node (lf 126456052375714) (lf 954849988058660894) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120453701) (lf 891797948303196180) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 107761669537806) (lf 7047258185) (lf 7047258185))) (node (node (lf 95117487743109) (lf 12886237248) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810447) (lf 819754091852234798) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223437) (lf 882796796832153638) (lf 6510223437) (lf 6510223437)) (node (lf 135805995245751) (lf 11006312484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15944596496403) (lf 6641602564839673528336) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633159703) (lf 900825483691229248) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272585) (lf 1130534361642156102) (lf 6510272585) (lf 6510272585)) (node (lf 3244331) (lf 134156391448686) (lf 3244331) (lf 3244331))) (node (node (lf 3825410071) (lf 98966247473176) (lf 3825410071) (lf 3825410071)) (node (lf 12684992669) (lf 1098963530357309448) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 1044909887320424456) (lf 140752589668572) (lf 140752589668572)) (node (lf 3539291) (lf 9445804919216218685488) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 85770363232284) (lf 11208351879) (lf 11208351879)) (node (lf 7046832165) (lf 954849988058906654) (lf 7046832165) (lf 7046832165)) (node (lf 5436416009) (lf 11006148635) (lf 5436416009) (lf 5436416009)) (node (lf 130307833233580) (lf 891790796243009550) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3154370575) (lf 13087260748) (lf 3154370575) (lf 3154370575)) (node (lf 35737416605713) (lf 954873077803057198) (lf 35737416605713) (lf 35737416605713)) (node (lf 123159329702032) (lf 882802294390292528) (lf 123159329702032) (lf 123159329702032)) (node (lf 1711438234393477180) (lf 130853024677926) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 86321931657349) (lf 7379508356586416799760) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655861) (lf 7896161336625625464904) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1130537662727225452) (lf 1810635) (lf 1810635)) (node (lf 3424567) (lf 8560172045895129923620) (lf 3424567) (lf 3424567))) (node (node (lf 1269907) (lf 7896161310237346398232) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1130500272888872972) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 9445624753240890982408) (lf 1925351) (lf 1925351)) (node (lf 3309929) (lf 1099008059235991608) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 8781713137456840015942) (lf 1106053)) (node (lf 855771350710796430) (lf 7822230220953321111580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 10403037198) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 107761535320076) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 900814488306475052) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416805) (lf 98967589650476) (lf 59926672416805) (lf 59926672416805)) (node (lf 614411) (lf 15838961772) (lf 614411) (lf 614411)) (node (lf 16577880275) (lf 7305658332095684329492) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035244958226898321416) (lf 684626311284719632) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864371) (lf 7822284277342989189172) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 127553751547960) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 16509747256) (lf 3514795) (lf 3514795))) (node (node (lf 47832447049751) (lf 954842291477512208) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 1130480481410842632) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 91268592222216) (lf 6241820701) (lf 6241820701)) (node (lf 3211591) (lf 8707745999584586399782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 79169938022416) (lf 4630585349) (lf 4630585349)) (node (lf 6778429477) (lf 85770363306012) (lf 6778429477) (lf 6778429477)) (node (lf 1630279) (lf 1044920335231418382) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 8707908114877520871436) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932939) (lf 12080930868) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812916909) (lf 109962706092076) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436432399) (lf 891802896575283236) (lf 5436432399) (lf 5436432399)) (node (lf 2023543) (lf 6125057705276382412822) (lf 2023543) (lf 2023543))) (node (node (lf 936845489248256140) (lf 7822122127965194256400) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 846776247694688404) (lf 7822284278442500816950) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426780905495) (lf 1130533261996294212) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440925) (lf 127557308317776) (lf 3440925) (lf 3440925))) (node (node (lf 118209782145159) (lf 94568200896536) (lf 118209782145159) (lf 118209782145159)) (node (lf 532541) (lf 137997836550152) (lf 532541) (lf 532541)) (node (lf 778271) (lf 9002749773083725561864) (lf 778271) (lf 778271)) (node (lf 3424597) (lf 1153018270220484656) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764803079) (lf 83571339976728) (lf 4764803079) (lf 4764803079)) (node (lf 3288653861) (lf 86869874688030) (lf 3288653861) (lf 3288653861)) (node (lf 5436416071) (lf 1130531059751780372) (lf 5436416071) (lf 5436416071)) (node (lf 128108541542600) (lf 129751902421006) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 702640716170477700) (lf 109956263641155) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957880799342247591950) (lf 100060658843694) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510223377) (lf 1130517866820010022) (lf 6510223377) (lf 6510223377)) (node (lf 17249001705) (lf 129753378816036) (lf 17249001705) (lf 17249001705))) (node (node (lf 46731190542357) (lf 7822194185559232315408) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730988573316399126) (lf 1008911876090331200) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510256153) (lf 1130531063778312272) (lf 6510256153) (lf 6510256153)) (node (lf 3457325) (lf 140753863966836) (lf 3457325) (lf 3457325))) (node (node (lf 3825410057) (lf 7822239225953552613400) (lf 3825410057) (lf 3825410057)) (node (lf 4362592287) (lf 1153006725885853704) (lf 4362592287) (lf 4362592287)) (node (lf 942181) (lf 1152996279987929096) (lf 942181) (lf 942181)) (node (lf 3473761) (lf 1098986069003108408) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13356032135) (lf 86865915265054) (lf 13356032135) (lf 13356032135)) (node (lf 3825606665) (lf 954849990877544478) (lf 3825606665) (lf 3825606665)) (node (lf 110514274869385) (lf 16845684774) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735147) (lf 8707800029585975410702) (lf 8523735147) (lf 8523735147))) (node (node (lf 711647915559436422) (lf 14228414548) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879678096) (lf 622638) (lf 11879678096) (lf 11879678096)) (node (lf 14430150867) (lf 936845489918836784) (lf 14430150867) (lf 14430150867)) (node (lf 14093884494345342271550) (lf 11811618864) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117108257235077) (lf 7084369458605781860368) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655833) (lf 123158724870216) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 8707493781512778776584) (lf 1827019) (lf 1827019)) (node (lf 3473723) (lf 8560181053094384680996) (lf 3473723) (lf 3473723))) (node (node (lf 10478164998020038606868) (lf 123155503644696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601592) (lf 1130511268005314572) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 8781713103371979554824) (lf 1990891) (lf 1990891)) (node (lf 3342701) (lf 8560181070686570725444) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 9445804936808404729936) (lf 1597573)) (node (lf 8191210140077751713934) (lf 819740899189112860) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803497552822404) (lf 11544059948) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421238059478307651620) (lf 7822239236948668891180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 16846323828) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679253) (lf 891794094777892884) (lf 7852679253) (lf 7852679253))) (node (node (lf 97316511015053) (lf 7379382255796850196496) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638464533) (lf 864790092957876276) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 138004682096696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260681) (lf 127556503011396) (lf 3260681) (lf 3260681))) (node (node (lf 118207768879251) (lf 954842294296150032) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056383) (lf 1130484879457419272) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 108860778528776) (lf 15101305045) (lf 15101305045)) (node (lf 3391821) (lf 9002902911963730853926) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 10939924496) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 117658213859356) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 1130534357884059662) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 81373390077966) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932933) (lf 100060658950198) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707655931444491223180) (lf 94566456328236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449698375) (lf 1130533259848810532) (lf 7449698375) (lf 7449698375)) (node (lf 69826975162423) (lf 8560036930209727168534) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1543675923) (lf 6715326490739862650896) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 963870381587398710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 1130538759554515012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3359007) (lf 140751448047696) (lf 3359007) (lf 3359007))) (node (node (lf 7896026202252887867526) (lf 83567984361496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 1130512367248523272) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 7674593206973476683784) (lf 14967038111) (lf 14967038111)) (node (lf 3211609) (lf 7674737344151785357360) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617434119) (lf 85767007789084) (lf 2617434119) (lf 2617434119)) (node (lf 3825606695) (lf 7822230222052832739358) (lf 3825606695) (lf 3825606695)) (node (lf 57729259986953) (lf 1130538756333289492) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 738668407972724750) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907479523460) (lf 116553870311491) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719405) (lf 12214255662) (lf 3288719405) (lf 3288719405)) (node (lf 53331750363153) (lf 1062940781927301158) (lf 53331750363153) (lf 53331750363153)) (node (lf 16510779624) (lf 140748495257636) (lf 16510779624) (lf 16510779624))) (node (node (lf 83418980732527781374738436) (lf 819734300642885648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 116561118134336) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549285556453179416) (lf 1130538760359821392) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3506479) (lf 8560036937906308562980) (lf 3506479) (lf 3506479))) (node (node (lf 10268885140) (lf 864774696439644184) (lf 10268885140) (lf 10268885140)) (node (lf 8523341879) (lf 698139315498287116) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 8707745983091911983112) (lf 843843) (lf 843843)) (node (lf 3195235) (lf 1062958370958917688) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1140924421) (lf 86866519416862) (lf 1140924421) (lf 1140924421)) (node (lf 10920724719606016802824) (lf 10604232734) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 128107132035269) (lf 2056248) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 82473304375316) (lf 8523735087) (lf 8523735087))) (node (node (lf 86871016292486) (lf 14362001475) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466419) (lf 116556688949294) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1062946279485440048) (lf 14430134419) (lf 14430134419)) (node (lf 70927023611969) (lf 127555160834096) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 117110136348821) (lf 100065222246416) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543129) (lf 14362001484) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 6493893499862860808200) (lf 2056403) (lf 2056403)) (node (lf 3375425) (lf 9003074047650059616292) (lf 3375425) (lf 3375425))) (node (node (lf 846763051944411276) (lf 86871887822876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744817) (lf 1044920335097200652) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 7674485122781442850828) (lf 1990819) (lf 1990819)) (node (lf 3195253) (lf 8781587035567761784900) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 819740902544556060) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 85221681070094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 376867) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238059478307602444) (lf 7822284272944942678060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162573) (lf 747687708499165220) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724904574675183108148) (lf 96767089967126) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114910844559503) (lf 83572547584016) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025198314593337380) (lf 12080218164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 140747891277880) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3408145) (lf 135253084520516) (lf 3408145) (lf 3408145))) (node (node (lf 100615582834823) (lf 6346382606463792283672) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 16845438984) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 130851011411976) (lf 6510338135) (lf 6510338135)) (node (lf 3359055) (lf 8781713119864653971494) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000375941) (lf 702645109250031640) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 6641602572536254922782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1130493676355878932) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 90169483231246) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 105558217089088) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879407054862) (lf 792724804284579878) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880247) (lf 8560181045397803286550) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 7822131135164449013776) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 954863185017077814) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1044943975603830854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490079) (lf 140753058660456) (lf 3490079) (lf 3490079))) (node (node (lf 31337759301653) (lf 83571339804696) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 1062934733338279944) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 9445480638052814864392) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359067) (lf 8560226095687728234544) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 963877533110681628) (lf 10134560903) (lf 10134560903)) (node (lf 7046897703) (lf 864777994974527518) (lf 7046897703) (lf 7046897703)) (node (lf 7047028805) (lf 1130511268676403222) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 8781397854696597929998) (lf 7315497005) (lf 7315497005))) (node (node (lf 25840603766799) (lf 1335372) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 963875879145439278) (lf 3288719377) (lf 3288719377)) (node (lf 123159329702032) (lf 1130537658029604902) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056427) (lf 108862791794726) (lf 2056427) (lf 2056427))) (node (node (lf 117108257235091) (lf 9664053264) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107986125593821334) (lf 123158187999296) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778315) (lf 1130537662458789992) (lf 778315) (lf 778315)) (node (lf 3391797) (lf 1044925280483213348) (lf 3391797) (lf 3391797))) (node (node (lf 237595) (lf 900803496814116888) (lf 237595) (lf 237595)) (node (lf 12953575607) (lf 1130493675819008012) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 7674737322161552801800) (lf 1925349) (lf 1925349)) (node (lf 3178857) (lf 1062963868517138488) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4899151881) (lf 10603749406) (lf 4899151881) (lf 4899151881)) (node (lf 11611234443) (lf 94563100639276) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747652) (lf 13288128539) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1958118) (lf 107762072190996) (lf 1958118) (lf 1958118))) (node (node (lf 44531361898509) (lf 15033172035) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170899) (lf 15033172014) (lf 12148170899) (lf 12148170899)) (node (lf 5704933397) (lf 1130537658700693552) (lf 5704933397) (lf 5704933397)) (node (lf 3162371) (lf 140749300564016) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957885309074) (lf 7822284257551779889168) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516147) (lf 117661971955796) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 81372987424776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522881) (lf 792724797640802342) (lf 3522881) (lf 3522881))) (node (node (lf 8117414155484147122316) (lf 7895981168451274506268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922748) (lf 1071941932861472780) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 81373255860236) (lf 7047258181) (lf 7047258181)) (node (lf 3277175) (lf 8560226107782356140102) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 8707908146763358076998) (lf 548869)) (node (lf 10551960982613777399822) (lf 963856087935991836) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 1153059502712422412) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 94562496659500) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 7379508371979579588652) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 16846028880) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 135249863294996) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 5756068777307456864272) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 819754096684089396) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 138001997414456) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293443) (lf 15838576696) (lf 3293443) (lf 3293443))) (node (node (lf 30238650343447) (lf 7822320286348798918672) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 14362329174) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 9002686722688942260232) (lf 6510321693) (lf 6510321693)) (node (lf 3260741) (lf 1062940778772758566) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 810727102260609040) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 109961632350236) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1130512367651176462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 1098955282677432332) (lf 7986864231) (lf 7986864231))) (node (node (lf 7453250302387237781643) (lf 900818886352986164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 900814488574951468) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 137999715598372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443416757) (lf 130851950936086) (lf 16443416757) (lf 16443416757))) (node (node (lf 792713258540826760) (lf 6715317483540607893520) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702322573461) (lf 12080627764) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667543) (lf 1044942876092203076) (lf 7986667543) (lf 7986667543)) (node (lf 3326231) (lf 130855172161606) (lf 3326231) (lf 3326231))) (node (node (lf 100615985488007) (lf 86871619387416) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 792718755695558664) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 738665109437841416) (lf 8523604055) (lf 8523604055)) (node (lf 3244369) (lf 9445831935316424818726) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 10939990040) (lf 13221798021) (lf 13221798021)) (node (lf 126455045701766) (lf 963857187447619614) (lf 126455045701766) (lf 126455045701766)) (node (lf 4899528773) (lf 1130512368053829652) (lf 4899528773) (lf 4899528773)) (node (lf 1621353597059760200) (lf 108861181181966) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293082253) (lf 12885450816) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 98961147199534) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 1130511269750145062) (lf 5436448785) (lf 5436448785)) (node (lf 1112522164304265398) (lf 108862657576996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29139004465171) (lf 6715389541134645952528) (lf 29139004465171) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 109964048269376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272537) (lf 1130537660177088582) (lf 6510272537) (lf 6510272537)) (node (lf 3309867) (lf 135255903092846) (lf 3309867) (lf 3309867))) (node (node (lf 31337759285257) (lf 810731504266543128) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1130537656016338952) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1062924286098341896) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3318163) (lf 891820483057057848) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 774706001822973982) (lf 13355835527) (lf 13355835527)) (node (lf 3825508361) (lf 10603823134) (lf 3825508361) (lf 3825508361)) (node (lf 7047028745) (lf 11007123492) (lf 7047028745) (lf 7047028745)) (node (lf 15906717868) (lf 1071934784022183950) (lf 15906717868) (lf 15906717868))) (node (node (lf 87420906365067) (lf 963886874261880899) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477585) (lf 1008916274136809518) (lf 4362477585) (lf 4362477585)) (node (lf 1728595) (lf 1130511270421233712) (lf 1728595) (lf 1728595)) (node (lf 1711431637323710524) (lf 134151559610406) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 99516339658901) (lf 7822230214356251344912) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 116561655005256) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1130538762775740532) (lf 2056413) (lf 2056413)) (node (lf 3359035) (lf 8707745998485074772004) (lf 3359035) (lf 3359035))) (node (node (lf 1269899) (lf 116558433779736) (lf 1269899) (lf 1269899)) (node (lf 70922862534705) (lf 85221546852364) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887)) (node (lf 3195245) (lf 1153051255569743928) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 9445831952908610863174) (lf 1138821)) (node (lf 999886538786652302) (lf 7896017197248293535772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 16845488142) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 108861046964236) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 94568939356204) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416781) (lf 810742499382820908) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 15972810779) (lf 15772246155) (lf 15772246155)) (node (lf 16577880243) (lf 8560036929110215540756) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750796) (lf 6641512492847125954576) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 7896071253637961613364) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 138004279394360) (lf 134705007206597) (lf 134705007206597)) (node (lf 3547567) (lf 17180917816) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546404981246148614) (lf 9664299024) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 698136016694919176) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 96766150443016) (lf 761933) (lf 761933)) (node (lf 3260743) (lf 8781532975879558823974) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 107212048007184) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 7896161312436369653788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839069255) (lf 1130531059349127182) (lf 5839069255) (lf 5839069255)) (node (lf 16040927463) (lf 8781713105571002810380) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 12080144436) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 954857684640301100) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747527) (lf 1130512369127571492) (lf 7449747527) (lf 7449747527)) (node (lf 69826975260759) (lf 738672806019235862) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 936845489248256136) (lf 85771570872336) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1098981675319574692) (lf 105565330604086) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038389123694614) (lf 1071964473856475204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3473693) (lf 129756331606096) (lf 3473693) (lf 3473693))) (node (node (lf 6715326495144419672198) (lf 774702707247513624) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 882790748243132424) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 9445471630853560107016) (lf 8523603999) (lf 8523603999)) (node (lf 3408215) (lf 7305793455477668479024) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1543626759) (lf 711654507528044572) (lf 1543626759) (lf 1543626759)) (node (lf 3825524773) (lf 7084360459103108497438) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874311) (lf 1130533258775068692) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939))) (node (node (lf 774698310208405636) (lf 13422362691) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 954863182198259758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395977) (lf 1044926383417786406) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248985321) (lf 130852890460196) (lf 17248985321) (lf 17248985321))) (node (node (lf 46732801155093) (lf 94567664025616) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 12885524544) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704851481) (lf 1062963871671484496) (lf 5704851481) (lf 5704851481)) (node (lf 3506477) (lf 140753998184566) (lf 3506477) (lf 3506477))) (node (node (lf 84122774184073) (lf 7896026202248525037592) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 1153059502443986952) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 7305793433487435923464) (lf 827459) (lf 827459)) (node (lf 3490145) (lf 1153029265336860728) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7305658333200028598407) (lf 810734798842003486) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897713) (lf 117658348077086) (lf 7046897713) (lf 7046897713)) (node (lf 128107132035271) (lf 11812429872) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438324271) (lf 8707908115977032499214) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 79174434898054) (lf 14227767363) (lf 79174434898054) (lf 79174434898054)) (node (lf 105564995944592) (lf 8456339502) (lf 105564995944592) (lf 105564995944592)) (node (lf 16309199059) (lf 1130517867491098672) (lf 16309199059) (lf 16309199059)) (node (lf 2105473) (lf 107763951239216) (lf 2105473) (lf 2105473))) (node (node (lf 117110136316053) (lf 7379517363785671557136) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 13422805064) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 78074452492296) (lf 2056415) (lf 2056415)) (node (lf 3506491) (lf 9002902910864219226148) (lf 3506491) (lf 3506491))) (node (node (lf 10478164998020038606860) (lf 10201579544) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705601584) (lf 891797947766325260) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925315) (lf 9003074032256896827400) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 8781541999571487998020) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 8781713156148537688168) (lf 1138823)) (node (lf 303139) (lf 7822239228152575868956) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1130494775464869902) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 130851279847436) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803498022609030) (lf 11543273516) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90673421184014633310388236) (lf 7896026213243641315372) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551710733) (lf 16510050422) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679221) (lf 1044916484390191124) (lf 7852679221) (lf 7852679221))) (node (node (lf 114908697059469) (lf 684626313297985552) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864357) (lf 7822320306140008218676) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 134150821412920) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195149) (lf 129755526299716) (lf 3195149) (lf 3195149))) (node (node (lf 87421443301511) (lf 117657408552976) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 698140414741495816) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 114358336749576) (lf 15101304989) (lf 15101304989)) (node (lf 3457357) (lf 9445624769733565399078) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 9664225296) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049378) (lf 963856090620674076) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 1130538755930636302) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 666610813934665742) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 12215148598) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 7896161321232462676012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449665551) (lf 1071946881670430756) (lf 7449665551) (lf 7449665551)) (node (lf 69826975031351) (lf 936831191234314262) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5570207763) (lf 7084261372214724771856) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675319459988) (lf 12214435894) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568553951382) (lf 1153059506470518852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3408159) (lf 129757942218856) (lf 3408159) (lf 3408159))) (node (node (lf 7896026205551489900678) (lf 954846689523777560) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499757) (lf 936833943771676680) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (node (lf 3277145) (lf 8560181059691454447664) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764917767) (lf 107212853313564) (lf 4764917767) (lf 4764917767)) (node (lf 3288653833) (lf 98966650126366) (lf 3288653833) (lf 3288653833)) (node (lf 5436416069) (lf 10403102742) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234301610) (lf 8707601871202370748430) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 116561319460940) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 100064014286894) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632368042000) (lf 1130533259983028262) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17181884648) (lf 96768163708966) (lf 17181884648) (lf 17181884648))) (node (node (lf 83418980840614172431630340) (lf 864770297587679248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855784546461073558) (lf 954868682575216704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549291054145536024) (lf 1062977065811017832) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3522863) (lf 8707610890496253411364) (lf 3522863) (lf 3522863))) (node (node (lf 84122707067016) (lf 105563317338136) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228243487) (lf 1130484879725854732) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 8781532959386884407304) (lf 942147) (lf 942147)) (node (lf 3228003) (lf 1071965570347876408) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1677860873) (lf 954849988058832926) (lf 1677860873) (lf 1677860873)) (node (lf 10920940896786848202788) (lf 810742494416715820) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 114912455598217) (lf 13153894427) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040935654) (lf 675621311724306452) (lf 16040935654) (lf 16040935654))) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1008923970718318638) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130533260654116912) (lf 1744981) (lf 1744981)) (node (lf 8657838145) (lf 129754184122416) (lf 8657838145) (lf 8657838145))) (node (node (lf 117110136283269) (lf 819734305474789392) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 117656200593484) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 639585917635510280) (lf 1728667) (lf 1728667)) (node (lf 3408193) (lf 9445795905419894161444) (lf 3408193) (lf 3408193))) (node (node (lf 990878240020267148) (lf 6715389547731715719196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197728433) (lf 1130531059214909452) (lf 141300197728433) (lf 141300197728433)) (node (lf 8929278100447367282850) (lf 8707502790911056789516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277173) (lf 9003074065242245660740) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 864776895462899740) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 137998239203342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 7674593209172499939340) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 1335342) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 7896071249239915102252) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 1130494776941264932) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662549) (lf 10066788374) (lf 16443662549) (lf 16443662549))) (node (node (lf 97316510998665) (lf 684626316653428752) (lf 97316510998665) (lf 97316510998665)) (node (lf 93091568025198314593337364) (lf 7896161325630509187124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 891820488761327684) (lf 1761367) (lf 1761367)) (node (lf 3457297) (lf 140750642741316) (lf 3457297) (lf 3457297))) (node (node (lf 118207768879239) (lf 702645107840745496) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 738675560167014408) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 134149546344456) (lf 794719) (lf 794719)) (node (lf 3408207) (lf 9003074048749571244070) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074117765) (lf 711652308504789016) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1130494775867523092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 91268994875406) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 954868679756480547) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060967) (lf 963864886713696300) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879004368910) (lf 1130500274633703462) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577781975) (lf 9076734915458884042774) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 86871082516496) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272597) (lf 1130531063107223622) (lf 6510272597) (lf 6510272597)) (node (lf 3522847) (lf 130857722298476) (lf 3522847) (lf 3522847))) (node (node (lf 1677910037) (lf 6715425574329711493144) (lf 1677910037) (lf 1677910037)) (node (lf 12953559197) (lf 1130533257969762312) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 792708304966385672) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391835) (lf 8707908134668730171440) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (node (lf 7046750217) (lf 105563719991326) (lf 7046750217) (lf 7046750217)) (node (lf 4899512329) (lf 1130512368188047382) (lf 4899512329) (lf 4899512329)) (node (lf 13429720636300764741676) (lf 792711603501269006) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080514063) (lf 622659) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622097) (lf 1008911876090232878) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027391120) (lf 1130538757541249062) (lf 14027391120) (lf 14027391120)) (node (lf 8658002029) (lf 114360350015526) (lf 8658002029) (lf 8658002029))) (node (node (lf 99516339626131) (lf 79173293293584) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 12885934144) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765570287955020955674) (lf 1130538761970434152) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3424565) (lf 1062939679261130788) (lf 3424565) (lf 3424565))) (node (node (lf 253979) (lf 954846689524023320) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 747682759690207244) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 8560181037701221892104) (lf 1990885) (lf 1990885)) (node (lf 3211625) (lf 1098992666072973368) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79791760533807327459983364) (lf 13087522846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 954857684640055340) (lf 15772000427) (lf 15772000427)) (node (lf 936859236700815496) (lf 13288824902) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986913395) (lf 108861583835156) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175854089) (lf 15033983072) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308936883) (lf 123153758814254) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158293) (lf 1130538758212337712) (lf 64327135158293) (lf 64327135158293)) (node (lf 3195139) (lf 13153894456) (lf 3195139) (lf 3195139))) (node (node (lf 7822230218758660702340) (lf 8265006115321614434320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 963886876946251860) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 6124985639985762959368) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 8560081975002093977638) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 1130534357749841932) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 8707529812508821061644) (lf 7047258149) (lf 7047258149)) (node (lf 3309943) (lf 8781587036667273412678) (lf 3309943) (lf 3309943)))))) (node (node (node (node (node (lf 548883) (lf 3391869) (lf 8781695123058330501190) (lf 548883)) (node (lf 86441664369572064459407374) (lf 10469359644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 698139315632504846) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 96766418878476) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499205) (lf 107213926809644) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964941) (lf 810742496027377708) (lf 59926403964941) (lf 59926403964941)) (node (lf 630859) (lf 15570526312) (lf 630859) (lf 630859)) (node (lf 16443662547) (lf 140747421515796) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398541) (lf 5829855753602429288464) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579237) (lf 7379562419573154644020) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 114359611818040) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3449251) (lf 15972810808) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 109960827043856) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 15033417824) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 9445408580458776805384) (lf 6241820749) (lf 6241820749)) (node (lf 3293509) (lf 1071947978161717286) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 900799095143686160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557138469) (lf 963856087936237596) (lf 3557138469) (lf 3557138469)) (node (lf 8412670170696942895236) (lf 936833944174329870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1152998479011184652) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 98961147322420) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 7822320301741961707564) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 882795697320525860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 134705544077493) (lf 135249997512726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 936828446616682632) (lf 7084252365015470014480) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 7379562420672666271798) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 1130531062973005892) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375389) (lf 135253218738246) (lf 3375389) (lf 3375389))) (node (node (lf 118208171532423) (lf 711652312464211992) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 1130500272620437512) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 8560027915313891016712) (lf 6376054815) (lf 6376054815)) (node (lf 3162451) (lf 1044931877552980016) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1006706695) (lf 10201096216) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 1008893184392413214) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 936833944576983060) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 114358739402766) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 12080021550) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223433) (lf 891803996086911014) (lf 6510223433) (lf 6510223433)) (node (lf 17249001717) (lf 114360215797796) (lf 17249001717) (lf 17249001717))) (node (node (lf 46731190509587) (lf 7084324422609508073488) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 954868679756578880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839069209) (lf 1130538759688732742) (lf 5839069209) (lf 5839069209)) (node (lf 3375405) (lf 140753461313646) (lf 3375405) (lf 3375405))) (node (node (lf 1677893641) (lf 7084369463003828371480) (lf 1677893641) (lf 1677893641)) (node (lf 4362592311) (lf 1107970729612066824) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668560) (lf 1071931485487300616) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375457) (lf 936856480001851448) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 878296495940796446) (lf 11208417415) (lf 11208417415)) (node (lf 7046897701) (lf 86869874933790) (lf 7046897701) (lf 7046897701)) (node (lf 114912455614661) (lf 16845668388) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906668716) (lf 8781541969884674048014) (lf 15906668716) (lf 15906668716))) (node (node (lf 87420906365063) (lf 963886881576763476) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 13422362670) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 891809493645049904) (lf 5839167571) (lf 5839167571)) (node (lf 14093889002893308837950) (lf 135251071254566) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 117108525703317) (lf 98965710602256) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543159) (lf 954873080621727816) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 1153059509691744372) (lf 1810587) (lf 1810587)) (node (lf 3391803) (lf 9002893903664964468772) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 954846692342661144) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568176) (lf 137998104985612) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 9445669789237164769288) (lf 1892547) (lf 1892547)) (node (lf 3244397) (lf 1153055653616320568) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 8781695128555888640080) (lf 1204357)) (node (lf 999903581552459926) (lf 98966515908636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 738675560569667598) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 114358605185036) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 94563100811308) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 7379517379178834346028) (lf 59926403915789) (lf 59926403915789)) (node (lf 128656485138570) (lf 15973179502) (lf 128656485138570) (lf 128656485138570)) (node (lf 9224480056519836713138) (lf 9445525680646158417940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605750792) (lf 6715299469142098378768) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 8265006135112823734324) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 138004547862584) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 108864805060676) (lf 3178761) (lf 3178761))) (node (node (lf 87421443301523) (lf 79173293539344) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564843) (lf 1130481580922486792) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 9127264264) (lf 6241755165) (lf 6241755165)) (node (lf 3293511) (lf 8560181054193896308774) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 954842291477438480) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 116558702215196) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1130533258372415502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 9445804899425009385484) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 98964502765620) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 963864884029259820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436399631) (lf 1044925283906158628) (lf 5436399631) (lf 5436399631)) (node (lf 69826975260727) (lf 8560027923010472411158) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 936845489248239752) (lf 702640715162943504) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1098981675319574676) (lf 864791192469504054) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 1130534361507938372) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490077) (lf 130855843250256) (lf 3490077) (lf 3490077))) (node (node (lf 7895918115861830975622) (lf 810731499300438040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 1130511267736879112) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 6494001586253917896712) (lf 15101321431) (lf 15101321431)) (node (lf 3424599) (lf 7674728336952530599984) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617368583) (lf 900805692213452828) (lf 2617368583) (lf 2617368583)) (node (lf 2617548809) (lf 7379508364282998194206) (lf 2617548809) (lf 2617548809)) (node (lf 7047028807) (lf 1130534358286712852) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 135249460641806) (lf 7315742763) (lf 7315742763))) (node (node (lf 774704907479523466) (lf 13423370312) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91277957943850287122137102) (lf 963870381587218478) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388905489) (lf 1130531060959739942) (lf 44535388905489) (lf 44535388905489)) (node (lf 140753999134952) (lf 134151425392676) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 29139004465157) (lf 774698309201002512) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418967) (lf 105561572606016) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510157849) (lf 1071971070926241872) (lf 6510157849) (lf 6510157849)) (node (lf 3522861) (lf 747687701855387684) (lf 3522861) (lf 3522861))) (node (node (lf 84122707067016) (lf 100065759117336) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309039) (lf 698136016963354636) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 7674728314962298044424) (lf 827427) (lf 827427)) (node (lf 3514795) (lf 936857579513495608) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 864777994370547742) (lf 1122313) (lf 1122313)) (node (lf 7046832137) (lf 123155906297886) (lf 7046832137) (lf 7046832137)) (node (lf 114912455614601) (lf 16845766704) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735143) (lf 8781713106670514438158) (lf 8523735143) (lf 8523735143))) (node (node (lf 86871083442314) (lf 14228676692) (lf 86871083442314) (lf 86871083442314)) (node (lf 12886352016) (lf 963886874261880878) (lf 12886352016) (lf 12886352016)) (node (lf 14295916691) (lf 1044931880975925296) (lf 14295916691) (lf 14295916691)) (node (lf 8658083937) (lf 108863462883376) (lf 8658083937) (lf 8658083937))) (node (node (lf 99516339626117) (lf 819734302119346192) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 14227767372) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 6051171642093026263048) (lf 1826971) (lf 1826971)) (node (lf 3522875) (lf 9445624768634053771300) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663780156267462668) (lf 711654506118758428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705568816) (lf 1130512367516958732) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925283) (lf 9445804897225986129928) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 9002902928456405270596) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 9445804952201567518828) (lf 1204359)) (node (lf 319523) (lf 7896026204447548293148) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 792718756098211854) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 135249326424076) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803498022609028) (lf 13087637548) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90673421238059478307651596) (lf 100067101294636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 16846340214) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852564533) (lf 9003074038853966594068) (lf 7852564533) (lf 7852564533))) (node (node (lf 97316511015049) (lf 7822104113566684741648) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864341) (lf 109963242962996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 138005084799032) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244301) (lf 130855037943876) (lf 3244301) (lf 3244301))) (node (node (lf 100615985504407) (lf 123154966773776) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466523) (lf 1130485978969063432) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 127552476479496) (lf 14832803997) (lf 14832803997)) (node (lf 3490125) (lf 8707800042780114944038) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 13087408144) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 123155772080156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 9932333076) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 82472901722126) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 100064014393398) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407054918) (lf 1130534359360454692) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13798700558169410289718) (lf 1044917583901818902) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10134659219) (lf 7379409277394614468624) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 936857584546742342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3440927) (lf 130857453863016) (lf 3440927) (lf 3440927))) (node (node (lf 7896026205551422750854) (lf 963853888912736280) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499741) (lf 1044920334828765192) (lf 499741) (lf 499741)) (node (lf 8657838161) (lf 8707610875103090622472) (lf 8657838161) (lf 8657838161)) (node (lf 3293529) (lf 9002902917461288992816) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4765048839) (lf 954848888547205148) (lf 4765048839) (lf 4765048839)) (node (lf 7046832167) (lf 100066161770526) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874309) (lf 1130500273559961622) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 9445471634152094990350) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204107) (lf 117653516156995) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189365777) (lf 105558217064494) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085524113) (lf 1071947981182058534) (lf 123709085524113) (lf 123709085524113)) (node (lf 17181868264) (lf 11140530214) (lf 17181868264) (lf 17181868264))) (node (node (lf 86321931657363) (lf 900799095143514128) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161190) (lf 117660629778496) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054011318296) (lf 1130533264412213352) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3277107) (lf 9445480653445977653284) (lf 3277107) (lf 3277107))) (node (node (lf 10268885128) (lf 7822320290746845429784) (lf 10268885128) (lf 10268885128)) (node (lf 8523341871) (lf 10403020812) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 9002893888271801679880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260771) (lf 1098987168514752568) (lf 3260771) (lf 3260771)))) (node (node (node (lf 40133852274697) (lf 963857187447791646) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154485291) (lf 819749693805674540) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 13154607172) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040935654) (lf 96766955749396) (lf 16040935654) (lf 16040935654))) (node (node (lf 9346855575561) (lf 117656200593475) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 14362001454) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933445) (lf 1071953478740197424) (lf 5704933445) (lf 5704933445)) (node (lf 17248821441) (lf 130853695766576) (lf 17248821441) (lf 17248821441))) (node (node (lf 6641530511650192507012) (lf 7379562399781945344016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499755) (lf 15033172044) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 8781289765007005958152) (lf 2056395) (lf 2056395)) (node (lf 3473729) (lf 9445804912619148918820) (lf 3473729) (lf 3473729))) (node (node (lf 990895282651873428) (lf 7084324429206577840156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304816) (lf 1062934733606715404) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315726437) (lf 9445372553860781031436) (lf 7315726437) (lf 7315726437)) (node (lf 3162487) (lf 9445795923012080205892) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 7896071240443822080028) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 882790748645785614) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 792710503989641228) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 548910) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 8265006130714777223212) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 792723704772952100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662517) (lf 108861718052886) (lf 16443662517) (lf 16443662517))) (node (node (lf 114908697043081) (lf 5829873768000938803216) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025196665124454420) (lf 116560312827956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839151175) (lf 1130512371275055172) (lf 5839151175) (lf 5839151175)) (node (lf 3490065) (lf 114362497499206) (lf 3490065) (lf 3490065))) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056347) (lf 1130493675550572552) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 135249057988616) (lf 8523620447) (lf 8523620447)) (node (lf 3457359) (lf 9445795906519405789222) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 83565971005464) (lf 13221601413) (lf 13221601413)) (node (lf 3691372583) (lf 819741997224280094) (lf 3691372583) (lf 3691372583)) (node (lf 1035945575395639430) (lf 1130500273425743892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 96766553096206) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 954868679756505152) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060943) (lf 123156845821996) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 91269867438118) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 91270471270436) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 711647914417700880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 123157516910646) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167561) (lf 1130533262130511942) (lf 5839167561) (lf 5839167561)) (node (lf 3309861) (lf 135255768875116) (lf 3309861) (lf 3309861))) (node (node (lf 31337759301641) (lf 7084360455804573614104) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 1071941932593037320) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 8560081958509419560968) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473755) (lf 9003056039848619868208) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (node (lf 3825606693) (lf 109961766567966) (lf 3825606693) (lf 3825606693)) (node (lf 57729259970569) (lf 1130531059885998102) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906717924) (lf 8560081961807954444302) (lf 15906717924) (lf 15906717924))) (node (node (lf 3154255887) (lf 1597516) (lf 3154255887) (lf 3154255887)) (node (lf 4362477613) (lf 12885426222) (lf 4362477613) (lf 4362477613)) (node (lf 15034097808) (lf 96767425577008) (lf 15034097808) (lf 15034097808)) (node (lf 7852630109) (lf 127554489745446) (lf 7852630109) (lf 7852630109))) (node (node (lf 117108525670547) (lf 6715425569931664982032) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 954873077803089992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1071986464089030764) (lf 1827037) (lf 1827037)) (node (lf 3506485) (lf 1153011673150717988) (lf 3506485) (lf 3506485))) (node (node (lf 1286299) (lf 10201169944) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 1130494775330652172) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 8707754990291166740488) (lf 1876163) (lf 1876163)) (node (lf 3228009) (lf 1153035862406725688) (lf 3228009) (lf 3228009)))) (node (node (node (lf 84122371432583) (lf 89620801896478) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 11543101484) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 16845946950) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679251) (lf 114359142055956) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361898505) (lf 1335422) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282388627) (lf 1032238) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 107762541953080) (lf 7852433477) (lf 7852433477)) (node (lf 3219847) (lf 13288128568) (lf 3219847) (lf 3219847))) (node (node (lf 7822230220957683957892) (lf 105562780467216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417835) (lf 123159530176596) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 82472499068936) (lf 6510321749) (lf 6510321749)) (node (lf 3178821) (lf 882796790993584166) (lf 3178821) (lf 3178821))) (node (node (lf 10551816850382935736334) (lf 810733698323693596) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140750441922736) (lf 1130537656284774412) (lf 140750441922736) (lf 140750441922736)) (node (lf 7852630117) (lf 82472767504396) (lf 7852630117) (lf 7852630117)) (node (lf 3449251) (lf 9002947965552190685254) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 9003056051943247773766) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 85770363060252) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 1130485979371716622) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 9395699724) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 864785690951942188) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 7822230229749414133804) (lf 26941055082509) (lf 26941055082509)) (node (lf 876619) (lf 16846225512) (lf 876619) (lf 876619)) (node (lf 16443662515) (lf 7231871355800711905300) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398537) (lf 6346364587667236257808) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579221) (lf 864790089602433076) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 138002668585016) (lf 134704470319301) (lf 134704470319301)) (node (lf 3482023) (lf 16375513144) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 900799098767605776) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 698134917183275016) (lf 1548443) (lf 1548443)) (node (lf 761941) (lf 90169080578056) (lf 761941) (lf 761941)) (node (lf 3162439) (lf 1153012772662345766) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 79169937760272) (lf 1089541) (lf 1089541)) (node (lf 3557072901) (lf 10469605404) (lf 3557072901) (lf 3557072901)) (node (lf 1026937276495052932) (lf 1130517865209397262) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 8781587004781436207116) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559947) (lf 12080021539) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915728511117) (lf 7896107278036934131756) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114897932) (lf 1130511269615927332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1103514964915290292) (lf 140747555733526) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7674638247921714299016) (lf 702640711807500304) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322458773) (lf 864791189114060854) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 1062957274601717828) (lf 65426781003799) (lf 65426781003799)) (node (lf 3391773) (lf 140750776959046) (lf 3391773) (lf 3391773))) (node (node (lf 118209782210711) (lf 774702701878804504) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 85221278416904) (lf 4362575901) (lf 4362575901)) (node (lf 1040479) (lf 8707601867903835865096) (lf 1040479) (lf 1040479)) (node (lf 3293523) (lf 1071953475719856176) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1543577607) (lf 13087473688) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981061849222) (lf 10603577374) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 1044920335634071572) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 127552879132686) (lf 15638241481) (lf 15638241481))) (node (node (lf 6346382602072256233604) (lf 105561572532288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169894) (lf 864791188308672558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416017) (lf 1130512369261789222) (lf 5436416017) (lf 5436416017)) (node (lf 16577896681) (lf 127554355527716) (lf 16577896681) (lf 16577896681))) (node (node (lf 29139004497941) (lf 774698305845559312) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 963875879145537600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256201) (lf 1044949473161969744) (lf 6510256201) (lf 6510256201)) (node (lf 3391789) (lf 135256305746036) (lf 3391789) (lf 3391789))) (node (node (lf 3825410069) (lf 819738700165857304) (lf 3825410069) (lf 3825410069)) (node (lf 4362592303) (lf 1130538755527983112) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652176) (lf 1098953083654176776) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408225) (lf 1062957271447273528) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355901063) (lf 86864505888798) (lf 13355901063) (lf 13355901063)) (node (lf 7046733833) (lf 116558836432926) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147973) (lf 11141341222) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 9002902898769591320590) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 14227767331) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12886352044) (lf 116553870311470) (lf 12886352044) (lf 12886352044)) (node (lf 102158438002440724053245970) (lf 1130512369932877872) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 14093889002892771967038) (lf 140748629475366) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 99516071190661) (lf 810727106220032016) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 117661166649416) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 76974940848136) (lf 1827027) (lf 1827027)) (node (lf 3440955) (lf 9445615761434799013924) (lf 3440955) (lf 3440955))) (node (node (lf 10478164980977407000588) (lf 117657945423896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 96718788228421268288241712) (lf 882790748511567884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 8707908112678497615880) (lf 1892515) (lf 1892515)) (node (lf 3309933) (lf 7674737355146901635140) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 8781713142954398154832) (lf 1335429)) (node (lf 999903581552459918) (lf 7084369465202851627036) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 1130493675953225742) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 127552744914956) (lf 15906676933) (lf 15906676933))) (node (node (lf 900799099506311300) (lf 107213927055404) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90671650296583557193433100) (lf 819749695282135084) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710789) (lf 16846274670) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 882786895388934164) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 7084234350616960499728) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 105565196386356) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 130852286480440) (lf 134704470204565) (lf 134704470204565)) (node (lf 3211529) (lf 114362363281476) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834835) (lf 116557896908816) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564827) (lf 698139315229851656) (lf 1564827) (lf 1564827)) (node (lf 761885) (lf 107761266884616) (lf 761885) (lf 761885)) (node (lf 3375437) (lf 8781541983078813581350) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 963849490866397200) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 954848891365916700) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1071941932995690510) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 5534689832924518449166) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 900819985864613942) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 11543347244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747471) (lf 1062939682415673380) (lf 7449747471) (lf 7449747471)) (node (lf 69826975162455) (lf 747680005273993238) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1204243) (lf 6641539514444890226704) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 109963377180726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951430) (lf 1130537660042870852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522845) (lf 135253889826896) (lf 3522845) (lf 3522845))) (node (node (lf 7896026205551489900690) (lf 819738698689396760) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499765) (lf 891797947497889800) (lf 499765) (lf 499765)) (node (lf 15101321375) (lf 747672308692598792) (lf 15101321375) (lf 15101321375)) (node (lf 3178841) (lf 8560172052492199690288) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4764852231) (lf 900827138327379996) (lf 4764852231) (lf 4764852231)) (node (lf 7046750245) (lf 810734799445983262) (lf 7046750245) (lf 7046750245)) (node (lf 4899528713) (lf 1130537656821645332) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 140747018862606) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 109959619084355) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 1008906378532012078) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 1062940778772611099) (lf 53331750395921) (lf 53331750395921)) (node (lf 17181884660) (lf 135250937036836) (lf 17181884660) (lf 17181884660))) (node (node (lf 46732801187861) (lf 810727101253926928) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 7896161332227578953792) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054145634376) (lf 1130534362313244752) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3457327) (lf 7305658340891777351716) (lf 3457327) (lf 3457327))) (node (node (lf 84122707067016) (lf 819738703521300504) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309023) (lf 1130481581190922252) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 8560172030501967134728) (lf 942183) (lf 942183)) (node (lf 3539297) (lf 1044943972181000248) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1140924423) (lf 900806791725080606) (lf 1140924423) (lf 1140924423)) (node (lf 7046897673) (lf 1008893186406088734) (lf 7046897673) (lf 7046897673)) (node (lf 128106595147913) (lf 1269816) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291503) (lf 9445795893325266255886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86871083442310) (lf 116556688949315) (lf 86871083442310) (lf 86871083442310)) (node (lf 105564995944592) (lf 14227767342) (lf 105564995944592) (lf 105564995944592)) (node (lf 16309215443) (lf 1130531061630828592) (lf 16309215443) (lf 16309215443)) (node (lf 8658083905) (lf 114361021104176) (lf 8658083905) (lf 8658083905))) (node (node (lf 117108525670533) (lf 7822239221555506102288) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639449) (lf 116556688949324) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 6124958618387998687240) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 8781713118765142343716) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 7084261378811794538524) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664571351088) (lf 936833944040112140) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990851) (lf 78074720927756) (lf 1990851) (lf 1990851)) (node (lf 3178869) (lf 8560226106682844512324) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 100066027552796) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 1130500273023090702) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 94566456254508) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 819749698637578284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 17181925504) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852433461) (lf 90170020102166) (lf 7852433461) (lf 7852433461))) (node (node (lf 114908697059465) (lf 7895891089861657165840) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 954862082686812212) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 138005219033144) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326221) (lf 134153572876356) (lf 3326221) (lf 3326221))) (node (node (lf 118208171548823) (lf 9664708624) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056371) (lf 10402988040) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 129751499767816) (lf 1826911) (lf 1826911)) (node (lf 3539277) (lf 8781695105466144456742) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221568645) (lf 79173293465616) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682161262724) (lf 10470015004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 10403086356) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 675618013189423118) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 900825483422752832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 954857687458938924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322848423588385046542) (lf 1130537657895387172) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577880279) (lf 7674737329858134196246) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 711647911062257680) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 116560447045686) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 1130517868967493702) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3473695) (lf 135255500439656) (lf 3473695) (lf 3473695))) (node (node (lf 1253401) (lf 10200924184) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 1130531058946473992) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450695248) (lf 9002758780282980319240) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3342681) (lf 9445624775231123537968) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9597689991) (lf 963856087936163868) (lf 9597689991) (lf 9597689991)) (node (lf 3825524745) (lf 819742002056183838) (lf 3825524745) (lf 3825524745)) (node (lf 44535120437257) (lf 137998776074262) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 747675607227482126) (lf 7315693645) (lf 7315693645))) (node (node (lf 17043571204103) (lf 622627) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362477615) (lf 954868679756480558) (lf 4362477615) (lf 4362477615)) (node (lf 15034097864) (lf 1130534359494672422) (lf 15034097864) (lf 15034097864)) (node (lf 2056435) (lf 107763280150566) (lf 2056435) (lf 2056435))) (node (node (lf 99516071190675) (lf 79169937850384) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 963875881829974080) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 1130534363923857512) (lf 761931) (lf 761931)) (node (lf 3375413) (lf 891802890870915108) (lf 3375413) (lf 3375413))) (node (node (lf 10268868744) (lf 109961363914776) (lf 10268868744) (lf 10268868744)) (node (lf 8523341855) (lf 738675560435449868) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 9445615746041636225032) (lf 1892581) (lf 1892581)) (node (lf 3309923) (lf 1153030364848504888) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4899086345) (lf 10940039198) (lf 4899086345) (lf 4899086345)) (node (lf 90068884478223274941366282) (lf 864785690750468140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 16845930564) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958122) (lf 9932570644) (lf 1958122) (lf 1958122))) (node (node (lf 26939175854093) (lf 15033720928) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282405043) (lf 117656200593454) (lf 12282405043) (lf 12282405043)) (node (lf 7852433491) (lf 1130534360165761072) (lf 7852433491) (lf 7852433491)) (node (lf 17248813248) (lf 135251742343216) (lf 17248813248) (lf 17248813248))) (node (node (lf 7822122132367603810436) (lf 864770298393133072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499739) (lf 1032268) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 5534689829625983565832) (lf 1663131) (lf 1663131)) (node (lf 3506497) (lf 9445831934216913190948) (lf 3506497) (lf 3506497))) (node (node (lf 990895282651873420) (lf 774704902915325980) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151792) (lf 1130533258238197772) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 5534689831825006821388) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 9445831951809099235396) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 711647910458277904) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 105563585773596) (lf 1400995) (lf 1400995)) (node (lf 1026937276696404162) (lf 1130511268139532302) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274567) (lf 8560081960708442816524) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 1597486) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 105564659515436) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 1130500274499485732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547861) (lf 114359276273686) (lf 16443547861) (lf 16443547861))) (node (node (lf 114910844559501) (lf 702640709794234384) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593222676) (lf 117659824472116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667591) (lf 936856485035114564) (lf 7986667591) (lf 7986667591)) (node (lf 3195157) (lf 127556637229126) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 7822131139562495524888) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 747682759421771784) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 140746616209416) (lf 6510338079) (lf 6510338079)) (node (lf 3490127) (lf 9076870032243798425638) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11074183301) (lf 900803493190197272) (lf 11074183301) (lf 11074183301)) (node (lf 100066766635142) (lf 900806791724908574) (lf 100066766635142) (lf 100066766635142)) (node (lf 1646665) (lf 137998641856532) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9529917454) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 963875879145463872) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810471) (lf 11543756844) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448841) (lf 137999849816102) (lf 5436448841) (lf 5436448841)) (node (lf 16577650871) (lf 96768029491236) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 774698303832293392) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 12214845494) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167513) (lf 1071965573368102982) (lf 5839167513) (lf 5839167513)) (node (lf 3457321) (lf 140753327095916) (lf 3457321) (lf 3457321))) (node (node (lf 1677910025) (lf 7822230218754297856024) (lf 1677910025) (lf 1677910025)) (node (lf 12685058205) (lf 1130534357481406472) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 936823494652919816) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490139) (lf 8781713125362212110384) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134610055) (lf 13087506460) (lf 10134610055) (lf 10134610055)) (node (lf 3288637449) (lf 900806795349000222) (lf 3288637449) (lf 3288637449)) (node (lf 7047094345) (lf 1130534358420930582) (lf 7047094345) (lf 7047094345)) (node (lf 130307833233580) (lf 8707655914397899292686) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 2080497675) (lf 8456339523) (lf 2080497675) (lf 2080497675)) (node (lf 3288702993) (lf 105561572507694) (lf 3288702993) (lf 3288702993)) (node (lf 123159329702032) (lf 138000520904752) (lf 123159329702032) (lf 123159329702032)) (node (lf 1711438234930348092) (lf 129753513033766) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 117110136283283) (lf 7084360451406527102992) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 13422395464) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1130534364192292972) (lf 1810643) (lf 1810643)) (node (lf 3359031) (lf 7305793448880598712356) (lf 3359031) (lf 3359031))) (node (node (lf 1302683) (lf 83571340050456) (lf 1302683) (lf 1302683)) (node (lf 105565935550622) (lf 792718755963994124) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876131) (lf 9002902895471056437256) (lf 1876131) (lf 1876131)) (node (lf 3260777) (lf 1071984262045827128) (lf 3260777) (lf 3260777)))) (node (node (node (lf 110510650499207) (lf 86869874860062) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131661) (lf 94566456082476) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249747592) (lf 13959299099) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986896979) (lf 127553281785876) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398543) (lf 1032259) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308953267) (lf 7084369478396991160372) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 138001863180344) (lf 5704818709) (lf 5704818709)) (node (lf 3260675) (lf 13959299128) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957885309060) (lf 864770301748576272) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11584834534455200006170) (lf 14228111444) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321741) (lf 675614714654539784) (lf 6510321741) (lf 6510321741)) (node (lf 3195205) (lf 891803990382542886) (lf 3195205) (lf 3195205))) (node (node (lf 10551960965571011592206) (lf 819740897712652316) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441906352) (lf 1130538755796418572) (lf 140750441906352) (lf 140750441906352)) (node (lf 7315693637) (lf 675616913677795340) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 9076734941847163109446) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p33703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457e31586488fc720043f1515d851617fc24d91488ec7204c3b1837ea2b7181483545c98802071c2e45159880217228abc03301194206205862f08de10e23fdc21d21011ede35f83588eff072c04845198066022a28bc5170abe14622e4c4ff005e15443d887b510021f0c3bf87fb0836172435a47238e461dbc3db51558d7e14d2212c4090849454e2ca81f2a2a315bc2b4852ea29f0cf435a514d881200f4211514b8efe13fc40087b10aa94526325865aa28f17942f38024a28b06740ea514380920a9a8a0c4670c911f4640087d10ba91fd63ff87f4a27f006c067513d8c9e19d289dc7270e6544e60f7817ca26f00a429b42a78806189428f842c853b0a9c14e839ea26b190c3e187e0a2671e1c3ec45378802180427e841a8a6b14d42b38536a13701a484d513189d214ca33cc4ff08350d6e204867886b30d641c5835aa25f00c40879102a25b003400481aaa25700240d64435881610d2199c06308710cbe1998383065d44a60ed859d07ae1b948168200a24f1644892c5ad0b7d42060349080a247065c2d88532a24305942ca8514a23f00c40458013019506ce0e481c51ced06be0d98015035d447688e911f1d8e098c780511f84ce09bc760511d9b2a36341328d86a237086c01d8230938b0dbc1b0836b1389446688c8e77038239c288cc1c703763a6a88bc13502e919962c885be8cc719942ec8662a22b162c05790cf0cb20a54889c80b0e931fb43a4511183e604d4824474d8ef61d3211cc6170471443e2848578818f026c063420f870e0e042d7820e848f0f74123510d826a06b281fd03f0595442e2618b74a21304d40bd510782e20cb2882c09b01d5440e04d80ca84570bcc1bf822b100543e60ae90f8a2031bd42e245c78812164421345c58b8e15742e250ff903a1db61bf877b0ed943f61a390fb902e1d863fe8760a1f316541f650f786a21b420fbc1dd03ed43d62d785bea1e7026c06444eb89d61a32878c7890fe320043f850ef813603a2876c21f04f20092875c0170be50156201805508591fce3f587f2a1d301040bb50e7843a18dc2f950e5802a006c0744c4f9a2a0c4462747a990121cf63fe87a88d1317cc36b86890af108ae40987628427084c39e822aa1c70f1c1f34419880210623c3c7ff0f0d438687090e31dba092476350e384c2095475e50e19d7e3bc41278ed2a1bf052473c50dd80b20232342c6d70d09436e20085f908aa1062342c6850af1436686c810501ee391286ccdef01fe383286bc13502ed0346242857f093d0336066800b01a14356267810aa0870f7482150d383b60f3c0c18200a1a3076c1e980e1040542ce1e390b2a19f0ecc32c86e0a19b0ea42c08599219716dc1f584a78f961f343bb420d83be0832250c4a10aae129a864c5650aba083a1ffcb5907fb1bbc5c2417f83b214040f4417982f200340bf409587fe0e041fe4093812a002404946fd8082108237dc0070dfa1bea863c09d019510f6033843ca18b16dc37390c390221f1221ec40b0a5a18e421e50c18c12107a85fc60b0c91142e283850b0af142f610e8631048542ee35186d0a173102c235862f087542de17b8354a16b01040bd50b387520faa3d9c01b03591c0638087b30aa11eb60ee87aca163102410d8043004942be23390a4a15b183c213471f90021c7a617cc31185e15e2855c6170086108a854c7c30f09429e23590a58c5e427a4eac4ff13a9028e0f180a2a14702b405789faa1431fac3d947ad8af20e240fc47318f5a1cc221bc40b086d427e2058438a137102c84d470b8e7616dc38587cea12b4254398509d896e40f638387368f3b40f43ce509b8c7a10e2122c63b0489426610e8246a047164c8115097878207d284ac8130f89424e0b7815d004942460ac8169004907d62ca81f4a11f18e4846c40b0879422e205863d087942261dd83faa10f0ee41fc50858f021c563fb8714a0f3077483c479990261e62390c7eb0e411f963fb87e4a10720043bf50818c7a091283fc7e50fee1e0283ec7270f8d1c1e383879c8e8f201c3a3507b900a1f1a3d6c81310051c1638287aca0f30eec0fb473d8f0a1f0c39e50778aa241d63bf88010f6141ce3ad87fd0e5141c60cb81d4a0df1dfc40087daa0db077c0f180e8a0d7193c32f50698eb61ff440450678bae176433950658e5a2032831c0731b1541864088802a0bf0ee41fa505d843e08841cf505b801603a282cd04d07d1415e383871b021541563b98727900e1c9a38ed04d07cd1c26384871c8eb3201c3ac5053881a103c2bc5051827e1a3c28a504f83b2163c0f4504d900a1dca825c3bf02c60fb2824c1f703e60efc0bd50478b1e1b7a822c16b03ad410e0ef8195041919e630984248cef19dc2f0867881db03b400980eea08320741f387798e161de23a9c70b0ea540fe81c86e6a07b1fb440c503b8332075281cc8190e9f1fb43a75037826a009281ac1df041d40ce2748514900b201c40250318ee240be4098730a05b206c39cc7cd0e7120464098810a05702941595029876e0fd2813c3eb204b20444098770a0470f040fb5021878e0e9c0ec82d307d602ac3bb81eb0e5b1c24396501f83b202ac0f5901d82161c6639388070e310fbe2cd85b683eb07740b281f487db07740fa437387de0dcc1f6501b83b2160c1d381e8a033076c2cf83c90401405e1b383c507d9) (ReplayFast.packedGroup 6 0x2aa42d484bd247a06040ce820515721cdc215924b8e0e12da735c11f023202cc6f74e5387b227ec5028a2701c239ac1fc83b7141a198c11286591ca649263058232a48f164c83c4e6b93f6289c33186591cd5491692392412489491e1dd92458cc603845748a7d140a02cc714c6591c5139461ec83f9076e0eec72880e10cc62ba453e8a050166395e32c8e2104de35a26f9c0b30cb237ca728ce5104de099412c8d6d248635ba728cd7304ce096c7288e57248708cc11885d700120ada920c59303ed48fe0338436a47b025409081d4a4770f641fc50d5815e036416a820321aa48e638d8736a46f072c8865235838e13fc017907706a1242648480e1120948ce3059231806a08d2888c46f222145063049140a06f017c81b522f82720092916c137060148ae2d8820c8e870b2c3a78742a45301843ea5227807608d2912c3f1073d486630b9218a44716c481a46878d0e0c0289cc0392271488601f8615064e08da90fc4c113d1487601e8420a437185c0218426a433010c212506fa0de106290bc46522994856304847122990d6e020835aa427128c908c7930f4948063049200a41f01a4857520d80ce4292903c62f240d482e2388648a4130bdc1ab520788d60cca902c62f0c91480e03290bca403119c21151ff8c7a0ada8fec615046d47ee2ae8532a3f3175c84f51f7832204f28fac05b217947ce3058234a3e3144c8f7c5670b7d47b63518516a3d7185c11b51e987720fd48f3c38d0565479601b8473011d478e30b8234a3c30a8c11a51df837647763dd85210e031c043c547238262025c01584030e461eea8edc0350461476602d808aa3af0174237808ea103017484051d5806e11d404751d38c6e42628c6c135231a44328b5c3dd06ad1eee029916a8d6b19ec29b86b50f761e0a755c5211d5547461ec83f6a39f1d243a151cd85ee0ca28e5c63b056d47262878426a38f178432e51c587b60fea8e1c6a30a214706315913ca10b17fc04b802d051602dc84284189d53148475451bf8aaa41d420b4807900e38e28d4c2a70a3e46a28dec38503ed46ee2fa8642900f201c71c805d1d8a12bc84686351d9546e63ed8642a36f1dac392514ba29619e28dac5910a25204e0168812a36700dc8d8c609084546be1dd83eca35b0f6c10451ab84d63afa8d4c78b2142154a74bce971d85469e17c813ca34b016c04751a392e206244c951a18ad216fa8cfc05b0fa946763d18780a31f16bc1054807900e3b1274bc5211d2d0d6e287835aa22b017421b511180ba1f3286dc6310c9143366548cab0af141263028648a03f117c7634813892e436a341c6d50d061b4a403c4ad1d85200630784228fff18ac83386488ffb02e401247f987ba1fde2d790348fdb1bd404a47eb8b260efc0fb47d78b2607ca3eac637056d1c8639080068fa718f421d47cd8c5e10ea0bfc58302fd03be02f80ee8f97077488847c38de643323e0c1dd20911efe1d8901e8f7b0ecc88a477b80c2463a068c4c101a107a60ec81e883fb076c0fe420383b6080a0f5c1d903d507b60ec81ec83cf07640f344158802105220bc401082d08160ed82048403076c10041ff83b607fa216c403085919e622c86788e771dec39d472f8ef61cba3b4c7cd0ed11e7e3e687ca8f2b1f343cf476f8f9a1e5238bc76f0e2d1d963e187648e071f0c38147b58f861ed23c6c7c30f191e4e3f687928e7f1fb439f471b8fda1c6a3adc7fd0eb51d9e40387668e83201c3a04791900e1e423b5c8130ed51d7e409875e85eb1fac17a47bb8fd61fe237fc7f70dfd1e8e3fb87a28e27200438944e78ffe139a37cc7ff0df117563eb85d48f731f542ea47a78fa617522adc7c10ab51e963de855a8ed71ee42ad47698f7e156a3b3c7bb0ab5139e3d284e68ecb1e9c273437f8ed60dfa3aac76706fd1d0e3b4837e8e831d941bf42f58eaa0bd213bc74304ed1bfe3a08276800f1bfc00346f98df2001a381c703000d454e0ee9152a337164c87a5143889e450a199c40b0665091e10e82468473086c11c44eb8dae13aa868c5a921a11bf620486fca1930f6c86450ad881242b2860c4092181466631890bea0470774811413d83c204f2346c6d70d19090610e8240891b103424641f183ba07c20f9c1dd03e507e60ee81f8846f086c11b4233843608ca11ac21b046908fe10e823e8843102421044278812109a329c6d90ca510ee205843a860308841804231843608c2105c1df041508460ef82108413077c1045047876a411a211c4090845107e204841ea2c718e48b1519780c242f2855c409215546561c9838d06a9090e01285e50485464e274852e81df08740778195047d46460c68024a31f0454047518d81c600928c5c5f90f0a19e28c4c05b056f087412142b185620e1415b51878d7e1b428c2c13f03a1460e29b90750aa9460602e908ca2ff18e484f4679805e19e28bec05d22f718d484f51798c9e19728bbc60f229945d631b8672a26b157c2974785a26a1e128b9c5f70c8543162ce90c4a2e3022c8b7c00b01d51c8e37d878883171c8c0c54679880217e433c516da0aa0f928b5c40322d5443e034908a8a1b04e42bc441b8a1a443a1a8c40108350916032821d06a209128b5c521085945a604e8578a2cf018c84646518ca215e28b2c62f087e427a8b1c40b00ce14b421d51618c5e10e6205805d0871)) (q (ReplayFast.packedGroup 6 0x4ade18581eca0d341a418c52b58b224982959c37d06314ac61dd83f8a55f0f4437252ad8cb2162c37150cf8b16433a955c6971c514aa624284a28b8716b42e152a787961b92952c36b21c54a8e1d786970dbd4a861b0831aa53f0f0406181f102aa058485c856100fa00948769281022a028a94ec4850ed54a6e0c09184a533030405d8024a52f0bdc19652958e3a1b7a949d04d0dc14a46242849ca51f05ac28a528d8b26408c1f68039017a05540124e29875e38a436f528b8ec21cd2944c61308454a1e2c983eca5070f04941528589da04f2941c59321714a0606181f105660ab40b0927aa4b316a492c527f856649f6156927b8c2208da93cc3b50b1e1954370527782c60cb293ac4e90a6149ce347832c868b08f41a25271818607c2937c2810b8949b60b5832c9cc3176c73052658dea497e26d85c4a4b30384102503da07a12e292bc3d907e948f62d79042a1ff444c14847578d660bcc3ab50c987ae1b947efd02d04051e8607085a90ce212e43cd87a10e0e1d9c39d8819040a149c3744f8b8f3a12d27c2c5a7090a385a732c6710dcd396617280948f2f1e5c25a4e2b828e07a2714d0690635385e373879d097137ce27485109b8b0e341574d75814a07b2140c28105ca1fb2140c6f5050135a6208813f0a251e5e3ce86e8861305c41f6428185020edc184859109aa17042b383f907161a8c19590ab0a211e563388a04861313541848281076e37cc2c98d751c52025408c8121023e0fe433187950cee0e2c2ae855f0f2e075c71581670dfa47cc19586a10d8e192431786310a5e385c6b48dc48f2f39643cb865915522ad42a589a89cb32bbc572854b136d38ae26a8281097a0c241db8df30b2635d471480950232047c36a86a1083e1a3c36986630f2a19dc2bd923d048a385c32c83b30dc6202c3c984850f2e1274577841315c9385e33b8a95155229f455a8e17082608f47c54e2987b6432408c83fa9aeb0edc57484d516be0c24599809507f2046409083db14c619dc5bb823d01c219c46ba8e590ff6113c7324df389aa498492c926109aa0a041db8663012a0fe408c811f07b6491c33b87951ad22ad46e2caef0cb21e5a6b4cd690cb22aa429e8ab89ad31e5c57a853d15c91e5e3388e6d1c560384714479594e22afc57e8a3701c237ca3afc76f10351d763b4881a8eaf43fc3744281861213546e2828116662c645bb82f307560f4437a83610f2e1e543ab875d0eb61d7c39688091ad249545b685870dc617042c98a2703b2495c3b1828503d935a61e885af0b5a298c5b886b303120d1a3cbc68f0d2e2db42c892550ace16b428885150082108c2ed85d70c121b0c366479587563f7c18d8a27027e1d362c991ae861b1acc3724281890a371425e858b0cb20ecc1408b230b4e0c3450681d90166128c3c787970f261dac397880b09c607b437184fb0d1e2c742c88f84861b371414086590b16121433184bd0b260eec0fb80a50226047c25187931016433c37583fb07b635a45294281876619642c584850612135425e926524be0c3437188031012202c3ad8793094612740598411142e28dc51682f307a21bd42c883b324aa159c2d7851324da04fc3b1828106390c3634783b30cb2162c1868275140a2bbc37a80b30b2249542b38f84861b0ecc32c858b090a0c343ca80b309461e5c397874d03da0c5c14b4795942e0f34502430d890a0c342d78795145a49a637a92548f2b0ecc32c858b03b202cc251878f0f2e1d8c397830f03d90c361d986590b16121493687950166128c3c79269061a1d8a3cad26d142e28dc50289f105e6169c33880e106fe1e5425c526d83b2076c4f8526b8b2249542b38510a4d30ecc32c878f0f2e1d3414b80b31c52285c0ed926785e61d8a932c6590b1612f42c983bb03ee029408f84a30f26202c86792638dd60252930c5ad0b813e162888515082204fc7c284a0a4bf16141d586590d2e1b8c405880d0f261cb424e925d0826288a929d253093d49761d585850166496e0a781eca4b32d7c5b8853d16d9495e0a78b6d24ab16442e04fdf8762089418c4f85a4a607b26e2ca8906122a541b08dc5152a29f433b8e17047a3e147e9c6310481371626a8309152a1bd454483611b8a2aa23a9c7530f41371654a8095024229f433b8e17047a3f7c6e28f8508a21fec7e952538f261caa928c6390871493e3b7880ca49b1854119524590161e4c25150b9818607da735c2ad04f61972733c041100139862f4865c9caf0f648144e53807e08c2184c3090fd939460c086a906ad38a651d80b313e135a633b8b23158a2a2407086710cb239b2184c3d902320484172811f0fee491c18489f11476298c71486f507f20edc92486631ad138a651d924713e2298c0598e290cc6395a714ca631476198c71443098dea0c2270bca7d0ce22afa184c11f248e0b9409081191ca2394c18492451c8d0c2608f82e502420f641fc83b70cc60c249248e171ad203845744d69816619646b44e1781c229f26b4cd691c2e098c710430986120b945748e6b14f90c262d483d909aa0fe41db83a10706076c172812102320f4c9268b5f155e2c6413a924f13ba48f40c08199033a081485c90bd16e21ccc1aa842b0e821b1c73083091ccd49361ec84d507f20edc1728121023212147358aa9151249344d4924f86de01e46b9524d89aa) (q (ReplayFast.packedGroup 6 0x30041f185b516b11ad60138c6b0d6a09a45f146b5804e2e2c63586b504d2341235acc6b004e42bc35a826919f91ad624b8c6b0aca15cc365851104d22db427e8d12804f2e2c8578cd118d62e1c5d98bbd1756125c5e481e303c2102c10e8025004e1b2436587fb21162f145e083350a36188c35a4bc9974e0e1c1c78bc907ee0f8c5a54cd5855a1982668cc2f173e31ac1288ba6985f30bc6354c11a64a049a5c5cbd117163212602c2691a112e2e6578c6b10ca0e641c38605180a0ab46088cd519a22ebc5de84b3264a2e2a66acbbd03c6078485886310c5e18b45dc8b9f007e0aec5c78bc5175e2eac2b685650ae614bc28984ff0a3e2bb2608cc6b264a32bc66a86310c5e304266acc6b264a32bc432860519a20adc608c25319aa33142598c1099a311ac3244c0598d633446028cf1264a31ac0918d2792b225f468fc2d3129533c61c7838707e933a612f8269194133466578bbd264a2e2c25990a7175d32be432864f195e3344670c6050cbd33465e88c84997318ac3394caf90ca0e1c1cc82ad0c2245e2652c52f188b147c4794c41820e04045f74c0582022f525facbaf177a12ac5d94be78c6644f25efc26d18d52f6e020911697a331ac1358c6e977307840f19146910b16d45ba486590ca31aa109c411087e329410984189103041424b894690cb3224432838707320acc2b28573110a22045e8828b17b600dc019851317be02145dc888b17ce347c6a58105128d2f9e23b82611a452ee6145849b1556251c27f80f7020a30145dc8c4497bf15cc2b280370066144c5e8828b17ce126c55584ff17be45ec6204be7806e31d25efc44315452f6e4408b9697a32e1c01b803500662fd45eb826117e22f6c6a58bd117ce15942b9851309fe2aaa5edcbd117ce15942b98477214e2fac289844309fe2d8a440cbd5110a21941c3839905662f7c657888117b609b49928c2897b709b45ed8d230086097c6564bdb8202111c5ed4881910209b469c488183c6077c31a909f087e119444080f10516307424d8aae910304045ed8880995f2f7c657849904da351a657c101051601b41c38399056604b44a34bdf84be2f7a610c0f1184132960ee89f70aca15cc0a7851315552f7e5ef8c2f84d2094c65e4bdf84d2221408081e103c648a465090b1233210fc60c8cfd17b7126c84247e78fce42a420c4a7984ba2e9a445c88b008600dc5cd488b975600d46524885910a318c44588851a4e097c13082b70c622ed2445cbd510ca0e1c1cc82b3110a32345fa8037111629e4652488b806e0984124888b0936348c85e8cc0956303c46174885991a078c0f090b110ca00d41c38399056622145c3825317b60adc318826d17e12216145888514f3126c445ca790ce22ac2442cbab04a6330415b8631110309b46914865870e0e641598d53110a0e1c1cc82b311162fd40f081e3110221946ae82bb19a2090e10e824290cb22040f181df01e207840f18bdf043a0094204886497eb32bc9908bf4995f0a1c1458cae97bf2f7c15e82b919a92f7e2bb856d0aca15cc60882bb185d222e1c38399056633c44458bde910b0e1c1cc82b3110a33c45ef93231117327414681e103c6222c24c849b19d233842048025043a177c65c842308e609345d15323870e0e641598d5383c2078c9914885910a07840f18d5305120a2c5eb821b004a4c9e2f585e50ce94c960f181df01e14c8e11a821b0bba00926a9c38707320acc0f081e311222254012488f87920fa2445c1e103c6222c44780249a97352c24c849517cd352e5f7849b1a3d21960ef888f10ca038460e849b1799349e693824904be2e7a693cc9904a62e6a5dcc11720d922160f081e317ea2214012821b195e0a1c1c3839905662242442c38707320acc4428cd1177209246574bb98bba08d2442c1e103c6087401285dd110a2fd45dc8235195d2ee62048d270bba18dc143888f092e352c1308d5304be192423b8bb8910b22141448894910b1774442828b1129221611a8bd6910307840f1888511020092990c28917ad1c0628f8701054d4c7e31e8069056d4c7605981eaa637183c3068510a6331bcc2c090590dc14c5e2d886bf034e14ca98ac5950142026c2bc838903ed4c4e2c18e2aa3db05cc8f6531183420694012530f8b3a07642c18766a61b15fc95452ff84ea037497f530b87ba16c40d3820ca613120423d862f21194c1e2c192f2a60b0f740ca8208a60716c40cb820aa60316c40cb820ca5ff0b5497ec3d50ce240fa97dc3dd0346082297cc4c90b364bde2c192f325eb41f42db42998ade15a4299429385320dd414952f3876202ac0f552f18b16491495652ef82c60cba975c3a505a64baa2f4c5e90d4d4bb60b29152a58b0efc96252eb84ea0a52974c6eb0b894b9e272876aa5cb059428952e383360752970c7790ab54b7e2c9904aa5bb409437252db8c76090296cc27505aa1ef296bc16303ad4b5634b831aa5a713c409e52d18dea0fe2967c2cf0fd94b362af85328e8b16ac1eb86b30e894b2e030823e9aeb04fc6ba812ca5930f5c2d586e6a58f1d6c18c52c582c607c23a9c61104690b2e1658753097149ce09f9272a4bb0ec492e86970e5e203c95652c3876e0fe2960d0fb0dd11d160c486e9205a0812148c7630e8a0a4295ed2bd05954afe032823ea57b1ce43a852bb877648ea95cc3b72475) (ReplayFast.packedGroup 6 0x1ad602f80f08c4731d42218c7a8b9300648754417838a27521cac395121605244904395829e052c481438f9912105c1c78bf117be3014676438f871e18b489e8623172e0e5467a82691a1d0e5631185c910ca2e5c0138c2f00d21ad403084b307291ad635a8ce4872b30641348c14871f0e3c31185c910ca2e5c0138065185d0e3e1c78623172e18c4617438f8c462e5c1c7839506ae09046174865807627822e4c6230b922e8c53c8b9a8b9317246748c9c8b93098c12f8cdc882f32245da85c9082e311c61b441790ca105c2e4888b137d105e31887d50032019420b824091171d4c00490bc90cb311c5f788650aee15b42b28573111630345c58c0d08d612bc762488b97de21942e48263111611ac60c84af1a09222e2e4826310ca222a5c5c4b3219926fe65982631a1d222e5c58d008b931724311888b24062e4a445c5c90c62222c19a8240911717243188623111609043118bc5173606045d381e1070e07741c7839506ae1b1c5e0832b062626fc0be80411756272e27e8b1c937f17245f786230aca15cc288846708e247045fa488b974e07040c08387071e15941ca8573171e074c44583570d8e2f0428a832d0a020c544df488b830215b42b987fb175e14c429089ca8b93188c1c78565072a15cc5cf85c9172630a45c781bb174e31041a981d304960ce43a986271116144c27f89c89853188c6144c538682148c59d45c98c461724614cc41178b00fc3a945c98c461724620862780861d4a2e4c623171e2eac6148c5318821d4c00486c7174e2e7c0f0838f072a077c1aa8bc5036a0cec313851b0b91314e3118387072a310419682a5249130a6311843f08862f245d74bb5976a3222608c06120d92fc63118b96976b188c6238bb517e230a25dacba718222ed260ecc1d176a2e7c12c8ba6988f0a943314c41986e2e6c5cf824b174d3096637826f1909307660e8c24986f30dc1318257193130de65e824d194130a6684826719412fc61378bf0984b342412d8cbc983b09bc12b8cca982309941378b9a97e32ed41318cac97c706740e84b8b89663062558c1cb0115278630882ab0469188e60e89e100b207840ef8c11043a0914318919f1562324c84c9049191a31d43118335087e11bc5f18c7b035a48dc28f81b722b230da4f0cc1d171627845f88c119822319a5f8cc01006607841c381dd071e15941ca8573043a016c3188ab121320d5c363832b0a2205f24f0cc1d18a63044633821d00b618c4558904908de07444f04b8b9822319c02d8c6b004e2fc45c54c1198de09441258c10984311e40474c1d98de3214132826b1823318c6008c6a97e30aac5f84c01806a1d4a5f1c56d0ae62f5e237852e97a315b42b285be9793181490249e18ada15cc0c085310aca144c63d8c3713c231d23a9c2a50ea5278629084ff037627825dec62f22810f8e08e8031011d078e0f081e307c52ece2d58202970f0024078486583c6077c03080f09057163c1da86e08e43434437dd03107d1193e3b983e48c070aec56841538e42054a20bc64f071e0e5430290e70d720d5a109c60f006e11cc211402797a23214109802710ca0e641c3860508ee19242f08bb9006a3352109c8650df6084c20b91c11a8d105e1098c6b04d63412109c603082e1bec3338027043a2ac411d82131a3612b45f1421383c6078420b821d0426009463586fb24522f540828497025220aa109c60318d6084c20b80270df648a401a8261181a12b4654460398d6084c20b8027043a07840f1840b004a00d41308c628427219420b8027043a2ac437d91c1245231ac5ea839903c20e1c0f18d23092e00b45c3840b004a00d401982ad195a311c14386030426114c5514b87985212b469c48818c0a197237dcc81004e105c10e81e103c61bec01a802508162eca37dcc6b004e105c5de8bd7043a2ac44328399070e0ab437d91ff170e2f2424b8881010a2a8c22084551a712f265e48d1a8df707840f186fb00492f5e13e8bd717e300d46a94bd797ae0a1c656826b19412f5e5eb826117e12fbe318904897d7067435f8356977b42f420b4bb3990231ec2558c8c9717318c12e8c6e956307840f18409006e009237dc5dd0bd6198220bcc6b18ce094463743e3843600d4012402783c6077c5c5802707c634d46578d4d01e212cc61243e3882e2f445c5802707c621945588bb3092e1bea5d9cd1b095647046954ab197162f4401383e310ca0e640f0838703c6077c85882ad22b62ac469f84af18412ac62bb856d0aca15cc0f181df095612b45584b87970e2faa20bc86517a22e2c01383e3082e47045d784ab17791bee37d8bea970f12ac5fc46fb895a4c945e644179716105c63586fb070e0e6411182ad188230444a346fb97162f4401383e310ca15dc1cc83870ada15942b98b87055a433430284ab0df52e1e6358b8b17a2009c1f18b8703c607848588253176633125f1cd2b17c630725c3cc6b04d22e1a5f1d22919812f262558d2a976711ec8cc4b87895a4c9460c46fba0d632ca35ac2691a01105e635802704d234046358269095609f45e88b8b004e0f8c432915b1a1d051684186fb028a105a1f1cd471a72078c0ef84ad01e230a2013cbd1190a21948e0916518d62e2c0138565215e0e1c2b6838f0d6a0fdc2de83e304d2341467e8d19110b125c44243e38aca15b42de8bef17c6)))) (q (q (ReplayFast.packedGroup 6 0x9043189179267a47846b5826f1c8d30266048c0b073d4ea69d48c1da71a4f0c9df83bd07f20bdc1aa86bf06a60ef436486c527820cb466a8c1ca0b7015c82d808aa20b015c88253b5a25a01640454afb97461c640844af3879a47845368bb3276a1cda567c7391036311a522cacf15e62bec52293c78b4a0f5c186818926d936266c4826304ae3af26c4cd890496361a9e2d3c504b2095c6ca53c59dba09bc6c453c383be4efc9e0c3bd05ee4d941aa93630d7a1ae498653bf967a2be411e86771dc219c45c253bd8db6371a9ddc321073d45c602b9170a71b03cc1764f87877a01649c6808a9eab3e1c6dc82631ea94ee61328ebca76f0ef48ec938d845a4e32608cc37102930266088c08a76b1d3c9c853b380b206c29d8c0650fa94ebe00681b0a75b0f6c1fa53ab80b642629d4c23f2596019410453a7802603228e9c05b23a54e9681692c8a19b0f84866532189fa3f2a866cb850dde4c8437b80f321994e8e1718ee8a743031415653918ce24e429cfc6bf034e0d5a9cec183068d4e6e1d483cb2735452e2ca914aa7371bbc1f58771102239929ccc5ab21a54e5e2c584990dc14e56004823ea7274b6c3fd823f00ca14d29c8c0dd05994e3e1e2836707d14e360198328a7170ea436f5389832e07429c3c6a3270b05ac1974d4d877a35341945383a6620cda9c0d13b066d4dfe7818ec1051a381a9bec0ad20394dee1c682b4a64b4c941f2533d81e64cf29bcc3a7066d39962d38e64a6ef44dc40e5375833610c429a537387d64dc63b8902f22c94dbe1e49164a6db40b41004e51988e3944100536b8e4e0b849b4c77307d54bfe11092fea6c30f2c9b05367a0ca2e8a9b2c6d904f60e7a9b1c3bd045e1a8419552738b5649ca9b0c803101e30a489b5191832646429afc057011d4d7655e8d5d14694d6e998904ea0af08bc350832e8e97415c39b470982161c243a55359831a4a129abc0ed1c794d568188200a6a713a489053518b1e1b829a7c3d304054d062c783b5268207a29a6c22d02ce0cba9a5d0cf249e450272dce5b25963de29a4c22306514d1e06c83d321a94d1671f92cb1da94d0e11e8ed4a6834194823533f8e921caa99ec0ed23c238fa99dd1c925894ce611690f2a66f43bc0049102a39340d404d91c8a66b019415b507fa0fe196a999c15b02da0092998d05507d54cbe81883eaa65b40c410151418b1619648a0532ba6220832994d0b3264b1dc4991d02f21a14c8616d8af8a63b0e4c1c2832aa633055c012468d85f61a3298ac32b065a00fc11a530d91f623dc2f952ff85f20092979c60d0c0a1b4295ec6a10da144fe86883d325791dbe16a82750766162c32c80af1a8e1d2c3b7913ea5d73ca4762824f1db54ace71d8e39049e391a956c03d09014a7e1f6929f03ed4aa606d8bf4a54700ec8f9529f8072032a947c1f707da00e488150c985c24322946c23d05b23b4a86cd0d91c0a3bbc07c8e3ca4ef040c702527381b2080a91bc18903f9482e6a68330a3c70e7c82e827b0be5478606e80db14894726106903500be03aa8d9c03d084d466600d81b0a3031374798517b8902460423c517980b608fa8b5c2ef1df1459606d85a90405456e1708abca2b308b415847ef8fde1a628a5c17103f1451e16d90b2992716546495141815e44fe26192a89a8f19646a35139878a416289bc77907d1441e823813f21d71a3c28b50d58b4a080a866c2ed1df143261d490cf0f7a203c1bd877907d5430e1ee839ea1731d2497550a983020742853c27b0ca5422e39d8bb4a10b00ec8f04309877e0c22835c1890b4a0802715c16b0a2d35762c792f29aa70dc41b94d4d87260ad23e8c32105691a4634887d09a971ae435e85f29a8f02bc14a4d3f8ede1d2a69cc2f722d534d61df83ec9a570f4c86a4d23980a4a7a5c9c4631725105e22d84169a3f077498a4d1b87524c6268cc459229531ae3518c6a9a27184c20f4c198b2a30625e2c3db1789343e30d91ba9a130b6c68f4d0589d24b92680c4c1261933f62d392fe99eb16ac8644cf1877e49da676c3ad1c5533a6304920a8ecb101c3b244e7880e139a17ac21905e909de10b82768dff085c37f4c9d87623272623c5ab188d0c361e8830c97470ed45d14b8f80ba2e3a672c5872545337622d913699ab016491b4cd187664ab2665c3c121710c262ca8308998b182c11b4cc187b61fda65ec3bb03e92e6e1918b9a9717184c5c54cb38086478a657c47523651f4e03487d28473010c11c4ca987ae40bc4088ca8995b0f6c9804ca98b56311c10086a9030214ca650d2b3051d32762c6931c993316bc2e04c9387da07dc04d909298df05bc0fc4c6b85ee441a631c5ab1006203c81788110ef2080c96482bd2165311e1eb86e4986f0ed42c78727100a07a49399046985f161c0a483b503d10c362d1830c985316ac817881104020cf437243378b1a0cda60cc171182b1a8c28a4c0d87824a32602c0c325892fd6101923902192fc61df81f482a7025c015815297bf16940c28200978b0b941fd4bc1a1861b925dac4850b0a156a5d7c55d0ace2eae351928e974f06541ee83529747163c0f54337815a07aa162c33705892e7e01c81ef227e44e25cdc1370d0d2e4e2fc8785226d2e3e23683e2971701048e44a7988ea45824f0c059026a072c0d849d580b6472a4dfc6350ce5222e5ea80f51811) (ReplayFast.packedGroup 6 0x2fd28e2c3d524e532861dc923a851f0a3c5ac472b86c24d0a1bfc5b122610a3e14783b915f248ec59e8361047a0fe49a283db23c10a3e14793d506fe03cc1f0916a86ff0ff4147c28f28d10c761128abc851f078c590828f16b24aec59e82f301e60ba48e2837e851f4f540f18a3516422af41d68225051e4d7459e93cf0e520bcc1b086db258d0a3e0f18b21157a089451a80ab075a4f549ae93cf0e561ca436d87490eb60a3c650837d06de0c744f4813f03a20654a1c8a6ca8ef00fc156547587521b82a39c49516bd1a2631c8688a73b1cd43b0939ca8e309d41d58740a38b0eec8e2539d85e60d8c9ce4a6f8ce212e2371c3af0dc50dfe0f18abd15f247845908a6d075609d45378bb303b60dfaa37c6bf0d9d51b634286a6a8d70eec9db54698cc63cfca02d4051579519e1b68e76a21713748858f30a7034e048b2542d9d82413ea16904ea8cb184432e431b875a0c6ca145463803a005c073546180360054075545f86c60d1aa2ec6550561499e1e69266a8b71cac38d93caa8b300e40ba5457a05e50eaa2ac3d726e150261eb9408a8a70bfc1aa54038796500aa28c46d011943f61e893fb0d66061c87e52c187a24b041a4544f8a26145434f8422a89b006c00680c8a8971a5c2c3814b1c514fee2d193faa7070e9c9c1543da09e411c09f943ca89350a48328ce4a26f0ed489b544786da4f346765137902a2074a1791368973121426184b8a88b51145c2431b829e0c6aa22c67115f1510e01880c8a883061c9d4543f90061c941d6904f061e411a3aad2c70ea94d5e1759356a7b318bc2f951cf87ba4f62188c311060e473c147430587560c12185c30b051d50f63479032a85f0ed4a1743058e4a1cac3b1874906fa0c1414753a987a21acc87e830c974f4c140ca93a9174d50ee1eb91648d370ab430882cc89d70bfc34d84eaa873036c55e8d5d0e4a40bc5d98b84859b00d411b42c9859a0dec16454378d7e0674a1ac7b7263e14d2a19c60b056150c634786cea85f1c9c402904f062a411a96ac14f25a950b618b9046a8571a7c36a5429875a16240a781e8a84f163c0a792aaa84b0f141f45423806605d2835c3cf20d5508631686c2a79f02ac9e78d5ca3d7010c8f5528b831216941a3928b040141ce02b80ea863741cc18d541fa08e163c406872d19d9507600680150115506e00e800f019137166e28f00a833103c2048510a82f03f46c553afa8224ebc0654295874a0a52a0ac00902ed504e196803f0655504600980090195503e2d583d7040130a61eb8c28a81b00c48d24bb387ae2ecaa05c3bf244d44be89781d6a7ff4ffc01a8328a44f058c91392c48943128492790cea8130fa48189398a80f2f0c36d8bbaa80b19645ba4fa98dee3ea2a01d3770dcd500694583429fbf4b241eb85ab1fbd4ffe19493ef0469444e8898296a7fb184432f53fb8d661ba20d1c1a3033e00929ebc3d10b56311c19f8200a7ab0b7c55e4adb801203aa3dec3a507d5078e0f18af927aa2b6c37593d704ea1ef45ba539f87ba4e7a9fcc6a30b2a4fea913d3ef244e0ca2728c5ab07ae40bc4088e50a7df0ca430a832ca7bf198c779515b80ce06c2165c3d501ba19c42d384c3090a0b2a861c2f721852b6e0f193f915b603cc9ef4adba2b64fbc56d53fb82e240ca9fcc09501e6078c174437f8e720dfa149c0af0cb20a4a9fbc07327e54fd613a8cd0a7e748e408453f1806605da9f7c2db05aa2a729f6c3cb07d54fae0668e10a67f4cfc14a53e987961bbc1f553e786ce0f929f2c05f03554f8e02b808aa7c341341f553df85d61bdc1ff8ef8a7bb413482353db87b640d2668c3b319a2444c6a353d98b62069c10853d783c62af29eac2d515790b1639987370e821d3c16253d387b640a29d4d3a906ad29be1e983d514dd36866d78da104ca36ca9e8c5710ac6144a9e7c72b0e920a4a837c49b20dd4f169e28d8d1daa096c78053cb89864f2a9e6d05507d14f2e06e810aa77f16249df53a7984a00c49d353c981a6042a70bc5a71c2d1f763f287dca78712ac77e53c18b120e9c9dfc14903d137161278ed487ef37141fb53a1877a08b49d053b787b60fe2946c013047d433605681e695e70ed419b469d84d209b41298f808d1b19c472541e3a19a078c5ac423b876a413a0f1c1e307b24a3457983db22f208ec04a44ef89de1adc34e868ca51b078c1ec8b3d15e64a3457c4af383c60f6459e81e307b60b3c5c28af9047a2bca9b6c3d70b564db49644afb81b62bea9c6c07306d236fa99ec20d00be40d27c3c3bd02da03140f84e5d8116309401981f09cb7200c408830c9ae33b4c71e82c31de93096018808a983b29145d4826b176d29165d28cdf04de33ba11dc23b04824b2c3188c1d0dd64e4c5224c1d85b247846b88e5b04de3972604c05903552ee666f8cbb04ae2e920f1d0cd03c60ef41fa8b5883c73e1c9c68c1d267a0ef41fc82f7077a4d8c0f183570c761ae436482b700b617249b28c25172d078e17b821d077a03cc03290bd056e03b40f193b7223a0a6c8f08c0883c7179417b83bd031e078c88e822d05460a6c0128bb9277d078e1de81cb065208b4151829b03c600949dfc39f0aea028a7c3cc1d267a03cc17b8f8706ae08249d4c63b00c20ada7c3c1df05ee0ef40ca81a31f0e42f488e829b073e2e64638826f190d4cf660e92cb2752)) (q (ReplayFast.packedGroup 6 0x144274acab50cb22db25fac98b0cb2252a0b4c64700da1b247a98bf51d2a05a25facaef131e0b645fa4f53a76e3a5604a8da787720ba2442c6090c0a182c32386c70d92221404a82cf1ea60ee496d806d276e05a49328f831b4e2fd20b4c647012618242ed86c70c5a1b2428b81690396475ca6a927509d215742884da7a5b61b2436386470c16181430488851b4e3dc474a8ff297eb2d8c577898f14ce13441e980d90b3e2fd2a6ad23b0d85369e36486c70c16527c34b8da6a5b71b2430586051ea60ee46da923b25b5534e2d69274a947164428893fb8ace16f27cdcf9b1f3b2614265898a9f3713442678b5e9f132d8c4c784d10b022dfc59b859d07a21bb4a514f83851e26527a9c6c90d8e191c30586050c12221487d4da78c8e2c542a38b20910b0254172949f110a3d4c7c494d31f06275c7b1845b1b4d3e26a6989c09f07534c11289a8910b527c17294d1023617147c188851f123e6c1b789dd1352275c11284cb1d893e6e58a854d13813e269fd8b20910b3f1c4428fe29f0753442e2949f00fa472c7ce8ec91f123e0c442cfd9110a38827c1cf9b04960c4c7ca85b516413d4e0ea82451b6b3d4c6d38dc3049636d27a9cf8304c6095c7a94f839eb609347c154d39b2e07247814f939eda3e4c1258fd69b7336e422d91a59ece098c7e54db99bae36ac6e484430496378498f8db887ef0b941fb4e9589fa13fc7cd8e95006646927cdcfe104963e6a7c4cfc704963e227cecfe31ee6092c7ce54d182420252a67c7d3299b1afc3fd518389fa460aa0ac01528290fde1dc83f69b0b36140e4845b1f9536166eb8dc9088607046f091631b09527ea4f92c29be716446f94f6d9eda110c7b3431187b60c4298dc5912065194698d865d0db21942a65c23b299344ec10054c799da44ec5ef544185e65102936c2f724d953169858922a987160c49554c1875a07a2a06c3d7040908ce11882330012175c84c50cd8b1a4332972c59525c948de1e79236a6b3046ca06415982b24d62732c3d51cc931ae1df8c6aa627164464c4bc587722f12940c3ad2625051620081448eaf0f443ab47a187ae1e82391c3c12501013e0278722a31b017c8c654bf87a22b1aa5ac3a72969318e1e38c62a45f1a8ca0c91ed238648bc28b415f8d4610740af8514a97b0f2c1e383c515a552ee1d881eaa97306748aa54b78d861b42067c0130012033aa5ad3cd03d547de0ab91f6a967184c21354b18b3a167c49e5065a0ca433aa57c3c917bd52b6032910ca05730dc5d183932055525e15e8bb2a69f03649a751e387be0e7a6d2c7c70b6d368e6d285b69ad718f42f940ff8b3e1c94393902f0f8e080c07f85b69223525c48841079b46478c6b581071c8936ce6d98420a957167486554a9874e432aa53c5d7087552962b785610a295236a46881aa9472f042db54a185b60b8453f549f87160e04195549d815e4bc2a3fc01b001a032a706c49b1c194ce609c8176a2970ef41579339056530761e590c4948b3074522409f813e0e7a861c3bf229536b60ef90c2922351fc4884c1d983a09a41368d0a8d3b1a746d6549b874e07aaa4cc57f0afa2b9a9f4c3a927d1525e2a6854712295256487854912f147de27891f6a92742ac20f86fd0c260cbaa40c6070c160caaa0bd48112ed37062a48af09b7b0f2c9f04dbb929a256c169897e9b67010c6de4daf920a152449c4101820236ea34ec69d1b6609541358dae9b671a746d982511b814c661df92ff065a0cac10d9332a4ef091429751f785f247da905c3c907d5478e6d180fb01fe364a6e2cdc51d8146ce6598513064e14420afc15f00493e961de91e29f0300e498c4f7b8c1e107a7acc60f23653d4601993190121040e0818f511c1a03d46c94f5181f203f46b34f4d80ba37be01a808e9b4b425410041039c8a37bc0818d6a9b4738f4a0b8eee9b4336947a68da3049e099c6d04f4d9b4a09bc12c8da09b47368c12d8f4c9b4b36947a8824b04c636827a8cf81049a37026d2cf591ea2095c6d24dbd877a00f4020920a820336f470681011b2536f608281071acd36ee77792771b1536b66dd8f791ef609bc6d64dbb9f4a36f412c8dba9f4b096c12b8fa4a923092c75f548192ae0b4c4a3547da90251f2a47c2bd05723b82a46c79f0b6d51f6a3e8a7705be254aa40c2e329014f861d493e12715522e40290cea913167c1e494878b6e4254101548586ca28f2a41c55f0279520616b82dd127d51fe2a48982a333004c8cc52f18cb20ecc978547d85b20b444a2547b8b2a332aa3cd429227641aaa34c015001205f2a31cc9d20aa1ef2a1cc2d128715176159803f24f550e613a82c6a7f70dbc4f45351876a1c9c4028ba326a20294a2e45e98bd219729f2c2f328e14f5688d8e5303e14e761e7939c9a0b165468253cf8b2a07da073d46301ce17ca9aec05f03594d1687293e4a68703140b081f095b7002c56d532b80160024074468b806a022a073c5c9003e039a180c68b06014a2e1e7928aa1f70ba404a4a6f8b4e0374537434587a21acc9fd90fb0689496e1d6858924b54b1e11f917900ca0732820d041061941361d4835f19ca41348715039a0720b22885c6a324d931be0cd805703a90c462d8932a860b0764182831103d90a3e5c281e316420a3c079910a87fb16541e080c518dd0a3e1fe828ea4e70f449fd51e181b2) (q (ReplayFast.packedGroup 6 0x15426d4c2a32545361623b864880ab18a402a4d838d923c2a3f3c49b005a1f9c8ae48859d823b541268d8c87ef4cc480d42278796168c96e93e882d305a430586470d8e1aa4113832f027e22141fb8b4306e20d944eb8b2f25de1afc5118b6716d61bbc1e585a30dca36ac40a43f7910a089c36486c70c1618240b483f71b0636a41b88d851b6215046db89e324d627a26dbc6c90c0a1824305816907ee089c6c188851b520d946c29387166e0bdc5bf93630dde3a547fa4db196f24e1c4f34d858a7a36145c14da99b6214f45aa4d838d921b1c305860902d2191c3028227110a0fdc6c1931d065e177c2ee86bf1b5236c42a3854b16b2274c2d681cb0b8217142af85610a6201749038b8f01463d426d4c365167e36163778f1a9b07360c7b182631ba10fde442860b0d8e089c19786c90c8e181430483f708a6110c22d84fd1b72377c6f58da91b0a092c35f87fb1b6d36e66dc805b00ba3e441258f6a9b7300cc04790a51ed63ff412e81211f6936ae393823a87ef114c221845b0c1605a411388851b620d941fb8b37270e36e21fbc6c90d8e191c3058169044e22146d88371065e1afc17b832b07ee36ac3778b7f270e27aa6d5c6090c1636ac8008f931bc2097402d80331f123eda6dcc371139936c65a8938713a60da459586bf0a8a2d52442cdb10d921b1c304864702d22d0c4428b630a6e4c847f24db18d8e1b2432386090c5a36c47b88f5e9b633f2c221845b1b712216304822723da1b1c30593870d92191c4428fc91fca1bbc5b5844308b63f546d88dc6910b182411391ed0d8e182c1978171270e1b2430286470c5a389444286ef1ee22daa442c3a9065e04fc6e18a23110a509482a823a910b221459786bf16cd370e221845b1fae37246d8c05d012122164428b6b0a8a27aa442c51b0bb61aa41e585a30d864a9c17b881d26c60cac3bc83f707ce3f5c16e84431551089e36486c70c1205a41138b0f1b62388c6e188849c47145c09f86a906e20d944e08b0102ca1afc5068b1f16461bbc2d192a7102a1c9c80d926b1641370e3048647044e2c5436486051c4a3dc4229844308b63f8c7118b189b63089c0b48b0f0d92191c3028609163a370c6d884fd1c4936c658e8db11629370e3238227162a05a458788851b630d9458086bf16d314f458f48858c8e089c7b28b14844f1b2436386470c1618143048169110a2d0c1b5822716c61a5c5b4422786d6089c5b4cfe50a6f1bbc5b5422789e60dac7b38dc30dba1b6c6d88f5d044e14dc3c190a116d21aa45b5854f1bcb1674a4692a696d3145c09f8b690a8616644eb816514464bd480d4dc386d63f8c3798b69a4d62da2442c6c90d8e191c30586050c1205a444285171eda37947b38f551eee3d6c229844308b608947ec8fd11b862a7c02e8b8f00663dca7c4c121011d3d56364860b0c0a18243238f670c5a1b6c7aa86c90d8e05a41b0831316561afc6d54f679c4a0c4c7b386db1ec537966f28f7786c22cac35f8b550a8249ac5ac4de59bca2d2a7b6c6c70c120dac7af86c90c0a191c304836b0c5a3dc47b64f73811e04841584f718c0a191c304862d0db63f1c221845b1fa210e46e14f6d9f963f8c7aac44308b63d526d5c6090c0a182c7b38f6d1ee6116c8888daa9ecb18243638f5f9f92110c22d86c70c8e18b47ea84391b8d3d5636d8db99b9210e47eb48858d921b1c30586050c1205a46dc8b5116da0dac6f288851c4b3f2c36d8fc6910b1b1c30286091bca1b24229844308b6388c4428fe29c471b6c24d8dc91fba3f5c5c78e249bcb3f847e484530886116c24d8fdb1faa371c5c78e229b731a5c6dc8de508262d2c442c6ef1109379634b8fc90a7a0dac1b08b550d7e2caa6eac6f116450c7618e8b20910b2ddc2098b7e87ef0e041c191630fa60d4a1c2c5910a2105a6302860b0d9222140b483851baa49bc1fb854728093756364864702d20e142a38f709b733ddc7f28ff70a7a092c209844316e23e8ca66900a870b1b2436386470c1622141c281689b07360c36d8dd51eca098c7e4438596be196455483b9293e48ec58a8b2f0d2e0d847834169910a1824302860b0c8e1b1c3648169070a0fdc74a83f71b72501414094a29b730fdc6dc86ed1baf2afc32c8b769b7302541728db916be19645544db188a651ca6c1d1a51bad0e161c28517027e360c9c38cbd24d63e0c2c08db1162a288c1d781e90e4e1f1c7cd8de50b6e16745b54de58dda2daa6d8cd8324d63e0c0ea9163048a37946d584e11f3636c41258dbe9bcb116c2278fc304c63d7a6c2cd851b56092c9de8dc89b5736ac36d8da89b0b361436d8f551bae1f4c2218de09b0b37546db84430fa6377a6c1cde51f1249946c189e70a823fca6c1cd850db636a46e3824b038236dc1228d82a4cb275c5b385431fe749ac7c14f899f1201e403989849f13246403bc07713ad379635f84e90a2216447c184e11f3637944eb8985271a2cba6f2c54d123227ac03b86ed1bc90e165b186a924ca3e0c2a08b790d7e3e220b4c8850c12182c32385df0bba1b1c3648169070a3dc69328f82870b53441c28f710b8a2df20b4c8850c12182c32385df0bba1b1c3648169070a3dc45b1854d13c53dc628b80330122005404a811b293e05d41dd93ce870b01f404a82e5022a046c74a851721223dc4051838d070a0fe27b8c56f0ac2) (ReplayFast.packedGroup 6 0x2d845c98d1496c3013430a9221210a4f4461f8b9517c914e630f835d085203bc23e804d04de09641358a45175a2e8429c8b610c2a488484293d117222e245cac4ff09362d725b0cbad178613f45668b95048a1b42077c35d009a00d45cc8615244208d464380ef0bf22f2c61f825904d630ec61e8f63233e0a8c6258c4d17a6343c016906e81df01341ae803517321854643861f046a33fc5b082590caa330c117919f23b234b468787d90f0e1eec2598c5901de307a5e5c04d06ba321c30f918a97330d746438b99178f31a412c8c70973327541ae86d096c333fc694826b1f252b360e091dc92a31f6c68748f38fce2fca301cccd04ae342a2e7c6d922e914e65dd8f6317490f8e686826f17750d761f1835d09aa191410d86d70db2182c2f9801f0b92158c0088cc5245e14e42e7890111da4c3427e86ed1a621b2469945cf84361b5c36c860b0be6173c36486c71aca2404376930c8b9f358c698922118a213fc476435d87c60d7430586d90dae086c32285f30a7315ac21485710d5232921aec60307c60d74305804d0db21b5c10d86450be60044662853919c609a467f4539860601b447986c70b9e091429c8bb88b9f25441348cf918aa072430084fd0b9d254668a8c570c0213f40df85ce91e733ec1348d168c073d8c1f1835d0c161b6436b821b0c8a17cc0088235198a0a8c214856b0ae220d446e8073108e180c29788f30a3e34c479e849b17fd180e1cb86c90d8e33c442f80ad17ee300c36d8bfc87c7136c1f181190c060d72472c67116d5180e63691970a73094c63443e38c16457c64784b318150d76305835d0a720f8c5dd453988ee48cc26d822f87360e2411743e3975a17fc1f18539178e1b24a038bca8a732f0c5d6860b0852013436c86d70ad6158c2b8821b0d52144429784fd0a3e2d8447285298c8a17ca1f1cbad009a48845c886c717522f1c28f923486bb1b6432e404d809a180c63e844f173104be2b18571182901363018035009a33148f5812f1eb634ea117c11d02420aca097c603009a47ac01a8cc5025e1114643412f9eb63492026c603009a04bc02b8677045e34dc61184af1a8108be33b822f184e0d062558c30845f19dc25984ad1a9d04be301843f07360e240978093023a048463e822f088a31dc6598213056508be301804d00ae016c02c812f087e024c08e812118fa0e6c00c8389045e317491982b30426110c62c422f98fa1b6436b821b045e3334609860b0be618ac2598cd6845f31f41c886d90dae15ac1cb8571043608bc6158c170c1617cc316862b06ba14e46198cc9186108be63e86d90dae086c643860b0be618ac2598c8e825f0e4402680570ad60164108805b0032180c36c86d7072e086c03e812f1846331c62d83e31a76182c11785f319ce18b415c835d1a8a0d044a880db14790f8e026860300b6331c12c83e2825f113409743e38c06341a097c12f045f013403e843f07120e4426f92d105d904be02680570ad6016402d86030ae204bc643862d0c5614e41178cf70966305a117c391072e0d741178c5f0966301a117c22f1826094460d422f845e32fc66d8cd70a520cf415e8acc845f12cc1288d10825f0e44026807d00321b6436b821b0be6182c1178cef205251f2026c603087e013420485dd0bca3d6c3248d3b08863492026c43f006a023c1cd8575009a33ac1f181170145013601a843f012206dc047860307360e241cb8571043600940978d4919d60f8c08b8fb706063d4409e818f27fe0acc96382131f22331c5f68c231a3a310c10a804d08023dca7c8c4431986338c1288cfe99d710fc01a80910c06158c2b88ceb23d62eac90c4d498c0610fc09090ab19d733ac22984431a6d33ae68e84491a41180e21f8d491f223d347da8603024242ac6754603887e35247c8803500ba02447a6840b073615d410d8603171e045c05180251f6e47dc88a4fb787360e2411882370c220aca301cfb519d63ed420586d90aea0e742b585630436185c7128b570d1218d422f86029f6b3dc46434d499a923dc421f8463215634927d1cf710436185c5ab8ccd04a633ba7c9cf6319c53e466a48bad087e42aa6a4c4591a913e26205839b0aea0e2410d8f4d171e024409080a3056600948fb82309a933dc421f845b176e01748fc8f7108b62edc21f805d006a3d34205821b16ae08dc6668f7708a635227bbc215060602440db8401073615d408b811d18562fcc051804d004a3d440978c491ee713fc0a94f718436182c7b64d6b8c7a01a4240909e96af1b6436b840b1ad52b665ab867115b13db636c86d708164f627b5c03b054604448814cd384b2334a7b3c49b08313d8e36c8f629ecb1b644df4f63854a4ff27afc6ef044d33261a08529199135466a88bad089e34726a8c44308b62ec2683c44d1a0533ae22c845f1a41332615d8acc8c070e441cb83551aa233ac6648d071a9e0cec3014f5d81da028a7adc44d08b234727aac1c70aa1389636c86d70436102430b85f29c4717f427e8495082937be02d8dee9bd71bc49534de1877607c2190c3212459377e1e4859f2195374606d84c9291137263b9817f8e4e20140bf90468fe316bc1ed820c8b9f477429085cf0aa21a643f887b09b8f145c274877f0a22157493a477f80b200cc3bf4dc3a1563b126dcc1691b6f18b43244db1854632ca6d5c1bf0a42))))) (q (q (q (ReplayFast.packedGroup 6 0x389430b821b0c8a01b423f8b570c0509b613683e3a15600ea136c56b0076102410d86170ac61b642ba839d00da12f431f847f0d1247ac85d921a845f01b452240ef895633da01dc0ef097a00ec03683e31ee235ac1f18f710076180c01d825b04de32fa01dc0ef00760e6c1c4821b045e182c7b88d1d176200d49198cc50b9214e469e82b3092a10546a08b9304d9105636c86d708291726117803b1ee22ec4919827d1a3a182c077804d04363d8c8428d3d17da17fc24a87010f021f9436c86d72292350420ac62b11ba17ca117c03b045e31f2136c4af184508be117826d082a14e45dd4415882a14e436c89bf1abd105610d84151a5218447b18b570d22338a20ac04d0c3603bc2fc86430fb6420c409805d006a102c10d841510ca18447b18b57173110561c4856317ee17242578c2c84db08bc10d8d550c223d8c5ab8cef199a0944685422f845e09b46438c77082a017410d8b570c2a1fec31e91872119105664780ef092a17d420586d90dae086c31a85f30c2a10542e78cd8882b188412c804d0f0a013420a84fd17b909b6117840b01de013436c86d704362edc5df8bad0c6a17cc30a8bc304da46ec3ed90831c4509b65db8621174201a43ea422f81de01341178bb7175a186c1368ba50efa2e2447988128efb03bc7b584af171909b611782cf148908be077840b009a0e242b1821b006a017411785f504da1df424a87e70fba17243c1861512a22ff23eec2cf263e2ba415e8b948efb4c7c348c25519851726087809b21e6022c012815507d909b6117861b0bea017401a80ef0c9601343ee85d70c2a17241368d2f1a1e1f6c3ef90a10efa022c0db84af183e46247b58cc317d2085424c908d0a3615442a98691099220a23bec115095e307a136c04d01de1f7430a85c9045e186c136804d01de254424a85f5006a0e5c3f190832292204c13e8bfd04621df408d8cf1019925464a88e2291e7420c13645c98ac615c46718cf9092a17223eec22f006a03bc11a87830546338c24a8b770ce22ba23c1c035046a09f42fa80ef009a1e0c5f484991a1e1f748a44783806a08d413e861b0bea03bc026849522921f8c136c7db237508be01a80ef0c96013469285ff092a08bc6778783046a421413e826d17e51e0e30a8d5901de349424a85cf8ac615c42e4422f9a4a158c2b8822f0c2a35642e4c51109fa2db2117c21b16ae333415d8ae881df00ec0268c8301de19542e785c9045e34ec6928bb70bfe2d845c788f3172108be3058f71176211dc919915f045e25546a045c98b9e00ec3c18d3b007628fc322803b1a06086c36b86d90c1617cc0088023003e172401d82570486331a51fd0bf1a0618c412b8cc68f073dc464385cf8f06320c51f85ce9563016455845cf80762f2c6a08d0304b2173a5e5cb911eca2efa5c8c46d22fa323a51fca3f1721173e2e78cc6972300ec1378d02947f1e0c7b2826f1a211e0e641863f0f062e445228c830f062e4430d80ef147e2f2c8418bd304de2f7667f8d150cf2488461f4bd3990603bc3c1861b172228fc5e5908304de337467f4bcb8c3617d402691b8947f03bc2fa804d23722eb407785f5009a158c2b890830e022e2415190850c2a2f0c27e8511147d2e4607785f5007601342b1857116c234746738d0f0fb6420c380867917da310c1519221223646cc6a184fd147f105432c8ab492a3420c4a84955806a01342b583911bde4d7c0478cc71846016416189550422036c51f4b6186ba31b23c1cc8301de19541f18783006a01742368f4d022e08bc7c494a704691e0e16785298c7e29121f1c03b18f903be01d80ef0a7234f2077c21b08163dc40778d251aaa18447b18b5719de33341298bb7006a01742368f4d1eee08da077c0ef1ec60f8c1aec46d02423d32077c21b01de2d5c308909b08da2e42077cc6d04aa31a201dc03b01de320a136d07f0e0100ee36c852919721e0c1368495092e00ec6aa886517e500ee294835d0f0609b424b803a86bb1e0c1368495092e3d8c5fb8f6b06b909b60778429009a2d8201dc03b095a305c1358c1a807703bc2149229173200ec5e98cbb04da2f2c5d04bd3807603bc214825b04aa2e945e5c057021e30825cccbe104aa2f725cacc2b182e09546094b9380ae00d42b1810f21e6412c345452989561e0c02686d90dae086c29c8d5f092a2e4c6ab860b11ba14a45af4b938f0612ac07785391abe1254214804d0c7e2d8623c8b5e8f071b645ca8d250c162e4c0778d210f062d8432a8b951a4a182c0778d210db21b5c10d862b0be62e645f4849911b92e665ca8d250c16086c36b86d90c5617cc0088237046a48a466185c90736158c8428ce304a62eb4087868b2096452a5b0c0ef16c234825cac0ef1a4212ac2568d2d183e48a4661825919fd2e4e32e8d2896c312b460f4783895634b23bec2a30236447a380c02d1ecd14e636c9464882f12ac6af435d895a30b2077c35d08520134077847d0a7234945db80490efa48849e88c49082e071427f81d30e02342c6ad8257048a33323bec35d0a7234940778bb7009a356427e8cdd0efa1e0c3c390a1228636ac6ad8c5d048a180a29cc61f01de013429c8bad04b609b46618ce30b9e3d8c6968d291a1e1f643c391430f7634c41228c588a7314e430f835d085203bc23e8b6097232eec1368cf296c329145d48f6307c6) (ReplayFast.packedGroup 6 0xd4a445c2251d9122166c48884906b132441a4853900a3392344c6f70d9d19ce26785b68bdf060480c440f8b3a37aa204c0db1c950e7624284c30f4101c6836888b172d01be1ce89010bd6179433986eb0bde1a2446685c509aa20d423b840f0bde16cc344840b0812366478a8f2300e201cc037918323523d043638f42909f403c80484ad1cd91fbe2d6852e8bdf17bc462839d0dde24022f7c5dd0bde1bd43f785af07b617041fc8591076e21623f7c40b08121fbc23e806d0dea214c4278593012a0b3c46e887b10be02b457d48598d4e1b52429c6f50b8a1a2446684d51069213e37a85c50fde135441a86f50b8217142d684bd0bca17bc36a86d30d1e53541dc88dd112a1214a4e484791ba196444a47ef8d1223323f3c0db1c691f762d685308f0b0f6c91147838b5e1c062c985c08d131e1434487e70f06102c38087dc8f07102422187828fcf17942ee8d848fbf231437889008fbb102c2048f0c8fab1bb4480468988121a2422786918886363a344c40b1b221024205845b1e19188e2cf83cf1b451036362852e873b0e141ce859310bd0e7620683850b8a0e7434485eb0bca102c20485bf21ea11e433985ad0d92188c348877d89563d0a311c5eb0bca19cc2058f23095e390c311885e8d2312b42558e4b0c46147c42c46898816102478e85bf08f216b43648c451e5d188e204840b08f211ec01180190022007c0748089021e1f043659418881b10341cec39d119910361c2839d0c4617ac2f2885f0b262404339840d191e103e338889e881b17ac2f2867309aa102c00c840d081e007c3be85791e4e3d142d784b301d2393a311c5eb0bba0044204801f03ba31d44278bd109aa0324429865d17aa126c644439d881610241ce86910c461a22348c40b18fa11143488c868d131a243be878588161a44026477d881a103c2dc85bb0af11a261ce840b08863c9a1cec39d081610243444385870a102c20486910efa3c343c1c44d1e211df61c28443070a102c348870188b23c7a348c43f0bca1774324468988923c3230ed065193918563448af28a0719f4273c4e70fdd105610b82190e810f8e73e81c71dfd0e1630e83e311da0e1420a446585ee30da20ac61508ca187420a87c70e4e20145d1849b1055105620a858f07dd119620a858f0d22187420487c708ca140c46946918b6e1674470461d882a0e742c784090c3a140c3e383ef0c291a2605692528c3b23b420a858f0c3a166c2db87c70c671c9c402862784761404823461d882a18541cec61d073a10242dc85bb18ee31d48294621827e08ea30ec4091e1d105620a88cc8b930f2c1f444158a52172430a81e5004600441c28177081223744768847082a437a2e4c4bd0812102c23d808903ca17ac2ee8011003e197406488dd082a172230ac5eb0bca17742f7930c8b9310242e485cf89323c4a2e4c4091c1114e61da8727100a4e5c5d1452989822372281c727100a441c11d4415892e125420a44658e4e201411d8503208d0e16204840f0b220e1428984178d1e04fc9a043858812103c1c24415a6ce20aa1f1c4fd09fe4d021cec4091e350d5601892ac8683187422c918a845f08bc74e85231e4908be290851f1d4904f60978e7909fa3a02097c50109fe3c5a077c4ad1c9901360268f29089a3c72026c45f08923c7a024c0491de20994774404984c20974780403b81de320c01d91eb00921a8c11740498076486c01d8e2523d60c0c02684f307c611cc2388465027a2ea46858d151a0617dc024812f1a2e18ec12d8cbe827b00ec1f1847108e6389409e863b190e09bc12c8ba0827b00ec1f18471082903be01d80ef1c4a18cc31c813d0a72105c69e40ef845e03bc31f841500750a9e1da9059105509b62349114845f486c01d415f99ce147c67d412f8cf60a9c878869881df03bc01d812f08ea321a097c0ef1f6a00ec71291eb008601341c88397243204bc69d8d030c5a18c46a28355198e0cec597412f825e05ac04880570cee0d02077c0ef0076185c10d815f045e2ec47b88614845f057c077803b045e3e8c67382691a0508be294815f81de04f401d86170436189c69e8d0d1ee22d5c6698d5481df04f425e803b1c4a10a407790ab0c4e105c315847e81df00ec71280ef0c622912077c03b1c4a057c1178cef0c5603ba117c03b1c4a057c136867704a608ba136cbb70c560e72117c4ab19ad057e31f822f174209645d4413d8076185c10d826d02be172409e86150b9e2ec230acba5176e2d5c30a45cf82be09b42e4813d176e2e942e7861584aa2e822e7c26d027a00ec30b84090db21b5c873839c827b19dc01d8cb30caa0e6c1c4815f0566173c1a0803b23d6010c20483970ae2086c09e45cf8c2a173c6a046158076180e23490aa8b9f057c32a803b19660e6c1c482b300760f8c23491eb008610241cb8571043612bc611813d80ae043c04d90ef011642c48c88f810279172601d826d1c4a3dc43158caf0b910d06256834082bf09b401d8e252156057c23a8f710c5617265d8839d89562efa0afc03b097a486c6d890ab23d610241cd85750ac615c410d839d0b9211fc08a807f0146057a2e4c39d007647ac25e921b2156010c1c4839708fe442c8ec8c71190e09646344415a17647aa1cec03b243647ac30b84090db215d41ce856b0ac6086c34490ba84db00ec25e90ab04da)) (q (ReplayFast.packedGroup 6 0x2e9681a8719870207da342c063086d142e342850b0d4d03f67978e4d01fa3672084c1090e3207aa0a9c23b02a62e8a5d0c5ad23252e7604e848c8023004481b431180220c425abc01126312c4e0088fa49617004497f4ae180223d42543c0112665068e00881a2950700448c84a098022324a4e5c011181924060088d4a91f7004498848e58022424246ec01121251eb600892988d23004469145fb802246322f9c01121d9178600885f2804b00440124571a13e1784246456b822e4d7a133c2670d223642133c45b089e3c320afc0370841016e00885fb0f5a15ac10e815f0c7e1b6436b805b0da218ec12294cf0be6099c307861f20ce237462b8d111a1a1eec8998d0e80b7004410e86d90dae184c5ab90e700b6099e01d85711a05016e01d88dd19463444130826719be2ea402d84b31835237601d826504d609bc65a8c9f173a016c2598c0e9103472c1ab823e90f70914298477f8a52200a2fdc7ad02be21ec5708c770bf60994681861f04ce2ea4321861f0fb61f6484187870cf21eec61f877f18ad21ee84d856a8f5b057c2b587ad2136341a3d6c44d0076426c2b8c265195515ae5e3815e87371de41cbc35f2849084e928853082bf325c64386cb02be2b8460a8c7082bf321c1098caf072e321c64b815f04261b24365839b00760e2419585630ae2144458e8bfd0ad613f468a824b19b115ae67f824b19850e6e01d839707120cac1cd85750ad60e442b185710c624d649d58bef0c920ad41ab86090efe14445f087ad062634a45fb887b09fa358243dca87141202cc58b43139512196458c4213990e325c01d83890ac60e5c2b8821317522e74365832b17860c4c43d86310c92182428889cb175921ee01d8b9d1752092c5d04213807631941318c7082bf321c0af8c9704261b2c2b1857110f61824288888119f2304c5d28ce309fa116c5894881807622045d4825d173921ee43d85e70c9121ee00886d70db2457c7b685f30c6221ec5db8ce117722edc31888fb110300ec12f8269194521ee8af82130d961b646a8865d073600ec1c482af162a304c47288dd10f5084e01d8389072e084a0afcc87192e00ec1c4839702be084e365832a82bf325c643815f195e01643658c170ae2158c2888c77192213f45898443214a31f20afcc970d96305c1c8838907ea15ac2b185710d9214cc37b85bf042614440af8b05161614f4584415fa2222c7c2b886cb0ac6144401d839b0712057c44082af15062404170811d12c92a0e541853d150d220636c8880842748545db821312022a2260fc367281130760198059026a06c4893817a982f0c0c3658be10066158c2b886c9182e072c09a817b195e144260bc6cb07220e5c1ab8bed0076305c60a8c64982f15c42b58533072e0e441ab8c57197e314c68b4c1586263242609c03b19be327c1898cf897c300ec5f08ca3196e0c5461c4be1989e0c4c18b8c3e920300ec4808c9f17c20a346794bed8c624eaa5ecd4710ee5016e02d877b022a45ba5dfd48b0ee52eee2c794b4920300ec5dd890119612eee144828717ed2ede01d839b07120ab48bb8bb695c300ec632490185162f6247dc03b17422e745df8bbb05760a2453e48dd91ba15c42b185110076326c5fe82bb15c123962b885630a222a945fe88dd8492097c5d048c595ea19c45c1489f91ca2b9243dc03b196a0a246af485f806601640e5808c87df13241f740ff87920e9c2c181eb0e4e03fc9b4484786da2e5241ad147206247123fec1690c911f7e00880bf0ff91f56006912a8ce713145af46619cca40b486845e585c60dca293c5270ed517762db94570f8914a64088e6488170e8c1b683e880232fb429480110fbe102c3e78779113e0b5c859440b80221f7c2cd85b30b0216dc37b840a8b930e9c2e44529802223120e1ceff038639f2121c2e5275901be0698242802300442f282e524c601bc294890080df1794008806f11f615ec2c18ccb10bd14a6330887b00de23ec2cf85290bb919861ed80110bca17ae172905e8bcb17ac03788fb0faa17922f5c06f106a23ea2f2c90100de23ec2ce88dd0afe17762db87c51022399444f438587b24822121d48f1ae1008e06182ac803f167433940198dda433a008c06f11f600443ea83848023217c423806f0cc2179426e85eb0bba197c33080230032004400f8121046a090c6da45e580de198426b83bb24ae211c33085e50bba00640088c13046a42648704c138bd6177432f85e50032004423b91f3213236d2605c3d717bd301e23b808e88174c9c2058f2709563d12601c3bb24ad19862f585dd0cc214a44238f2a8a5301bc29488fa97ff0f5433880dd1c2d2ff601d8ca709fa32da5dbc39b176d2fce83090ce97db01bc47d4be98de230725f2c3b723a12f761e890c497ab02940944bd3892e12547084bd1878e0faa5e5cf0f1c1a3caa5dbc03b055d2ec61d8828b03d51d2e3a5820297333c742908e9e972f0eec1fa4b95a95e40c44474b938b060e9c6ef4b918b020ea46ef4b8f885612d25c6c6f327152e2626085b68f7f160c3df44b981ba12e25b0c3d323c12bee1ee8195241129163518e2a947f09d4070913e937f08f476f495581b639224a8c5a903b6139484594ae91e70edc94b4447888e3652476c3a925291c761d7871d19c9238604481d691a741540f448cd87524e3a44ac2f707b2) (q (ReplayFast.packedGroup 6 0x328c07985df001e005c2f8859100421a9c0eb8c070da903a63758c9910b603a41da887707ae4e0446c40e981e6005c00e80e9043a086c43e80db1c7238ec1258e3e992323a437585930b82159c2e28ca301e6177c00b85f1197e32448f2847725ca2162648c21d04362212474cc911972328c65b86f511820b8c454836b06e61dcc4028ce510b6326c84b88e8997f179c2ef821d001e005c10d808f197719246d04c91a20232e465188c110b6466c17183a919220fac3b8902f10ee32448b24cb991fa328c65c86f511820e9c17183cb07d61dcc393937911b132e62e28cb78bce177c10e821b1da23b9c127824d1e7236146cf4cb18e4e2014a17942c994720c465185e70bbe087410d8cb7011219248708121196132de2f385df043a086c6d0864909aa32c688088c08043003c01085910b2605f2651cca3191221dc91e88a91166226c47e82d706be0ea4655c52921c5329e94188909947328c1d48c89194e223a651cca3194f0dac4544ca5a152503a651cc8904363b043b988050e4e1dc481783a9115223f4672904f281e23a442d8181193f05940e84c9b9122433c46c4c979062036444d4c938d664a2a62ec6b318b932461e483cb10f9323e1e586ef1829322637788fc990f16442de4c83833a1eda63ec4852425193e3a0864e98ef0eb4a234c7588d214ba638c1cb222d317e62f8c6498db07046be428785163b241438ef285170a341458ebe98cb087410d8ec11daa09247744c5f843a086ca488ed298bb0bcca2f4c5b8992246262cc5b3243e2772064c0130012032237dc6fb0401315e52290ab270d31160098009188931560b5931a98a7161c3b34c51878e0b4ca314c4387920b6c997934e98374c8c3924bf787920e9c40a881b103a1c9c39c877903d62ecc07b83ea8f2316046e8468d8b020fba208cbf718361a344e692c516024bb459b8ce5101a1e7c2088b3d0b02166c62185b68d1b2fdc60d868d1656314459b90c31602314c1e08a950f222fdc3b98805219e2cca629cc1b18a24f3c59b4c518822152459e4c2b8afe133c6ef4c1b95a21a345958c1b05b60b4c4b880c31529306e2088b3d166615fc3468b2b078e306c4b880c3152a0e9459f86f10b3a13048654c1b966610443468c2b16552f8637b8ef8978f15fc1e486f3172b196461c46dda9161f1a208cb3f082225c43468b2b18462b420fec18103f9104659f8593082227343468b2b17c21b7459d8b9514aa466c26a8bc68dbb1a34595859308222f846289283152a16b459990cf10161e4c60d86dd166d2f862e085af0b5a2f82628c4110b261a3459586eb0b8216bc2d68be1167d10462088bf78d1a2cac251c6ef167d10469418a950b262fdc59b92ed02ca0294599858b219e1964242880b0f26128c25284bd082247c2622c5af150603941054bf7a5be2c049418a950b263394405879317ee306c2d78a5497ef164c9418a9525be2c04672880b0f26311459d88030b0e2fdc5994c458b5a306a5fbc5a903b6139494e468d97ee2b4459f8cbd166e1a3462292c5189e2c02622cc4512e22b4459f8b330d1a030c54a877f219d3136a1d909507dd2fde4e68bf70b26165459e8549166d2fde3468bf7167a31144b88ccb185b2ccc54a857f167e433c406879f185931165fb8b3d0992311452a8bf7167a167c3468c3f0f8a40bc9a78ad097ef1bd43468c4514aa0eec04a8b3f15a23134172897117ee2c048e28f0b0e660dbc40289cd19ca07d459b4c4f8efe33925fbcc4514aa0eec1fc8ad1012a3134172897101b22ccc59f82cf07162fdc05282a30652058c4e693f723892fde1848b37248e2cf42678bf6989b2ccc54a868d0cc6196479f468d989a25c46228a55167e2b4406c867701da1a321cec1db073931363758b3f0dda49bc59e4c498dda2cfa622c8b31876311459e4c3b8776164c9208c3b07d9311662289cd07b60eec4598c49166e312c2d885431675312e81a933d141131266228549139931161dd81f5195a2cdc29d8b3a988713045994c3f8b0216da61ec4f1034214ca61dc7f11752330261cc3a925260faa619c3a701564daca5d4c318de2102a616c59d1711234e1d388d30b912f6e28a8bdb0a21214ea1d88530e6530ae59f83cb167a1bc42bf84cf184f19c48624c2385b64e6a294c5290ee120d637788349837161c2df84bd09aa2ccc59784850cb2305e209849c982b0e8c1b683e91827214c3b946dd87c21b744e6816526a63414362869f0dee2e843eb92172249303e81790188dbb4fe4580836d0dba2cfa3c8c40b078e2b4236ec4e907520f8437583cb0dee0fa42d687710ee632a44028a5523361b743478c0f27151b760ee85ad09d231c42bc8483097a0ea41f48773100a1e442888f07182610447818b330dba433c24f8a95014a408a609c3a907d21dcc40286550dc2303e2c58b3297c329544e68b3b030a2f82606c3cb0746163c377944697fb16bc3fb801104192fde59e85850dda16742db87c50f8e40bc3938af3142e2fdca358a5497ef47145684be18b560f5c10087330e4e2f8459b853f27822cec50b8bef8b5a1c025f0c5ab07ae080439c881b205e1dc437783a9188e0fa4354836d0d9e1a8c5804b958dea1bac59583a906e22e525e3c545165d2f0e39388050476414436f4bb9810e02040124bb7805a0d425d6c28b016d2ea604d80390021) (ReplayFast.packedGroup 6 0x114035871121423c241318ecf217e10fc2358f2509fe36ac2598ea527623d0a035c04f1e32116c03d4061a3ea3c246ce826900523a0c0278f1923ea3674797845700c23c241318ecf008e00bc8cb8da91c9a38540228097092e01ec38790830e26106405a85cd028901868cb80fc808f47d46ce8d0f005300a48fa8d9c805301ac797804f1e3201b4014845724063a9402387db1d9e42f49108f0900c23d1c0de80fd0c0201ec38790830832125424b8f3d10ca3852035c06b0c6209242358240849301ac28d87d30c62090699a822e80d701ac98f8f2480d747d46ce8f090c6210a48cb90bd266a09047268ea525f606f40ea8535136a03844d0404f80d636740278f37049247d47724249809e3cdc0358d9d04923bdc6a28bbc84930944784404f809e180c137843f04923c9430f86371d4a1eec3c687e122e518de0358d9d04de11cc79782491e4a01646a08ee5056e18dc3be424980d6367453c8469049101ae12f8f371e1201ac75292030fc7095c772406b84be3cdc3ed8ecf1e120724036818103aa095c77290bd00c201ac134c2691ded1f6e1318f088c072e2c7a3435d89663932137c63f0493013c1ad86d0809f013c6ce82491e6e097e1378f08846b03bc797404f809e3b3c1248f37042b09947844207a1363b92027cce91dee092479b804f089a117c792835d1e5d013e02786031e49013e6748ef718023cf430b90851c2a081c01b823504fa092479b804f1e5e3c2430f85f50c861f6c3f19149095a3d0c726922904b23b92027c2491e6e187c30b8ce91dee421470a80371d0611cc090856b1bde023c7268ee500b208540278ea4840f126412f409f81d6081c04f4ce984923cdc48bc26b1e11097e79784732155092648b8ef704923c9453c8d9d241e3522124c9171dee09247978471195e42ac6ce825f1d9d092612480ee922f09247268609122e367453c847522be351a5dece4d14f23c9430484751a85245e12489171c9a1824674847122be2ef46a3cf4309663c92674ce4d1e5e12b46a34917849239346748ea500ce3c9448b860908e2350e8af84b31e8533a674181c5049201b40c081cf00d63b3c674824d1dc933a6726863100d233a47928917895a3cba035c00900da39346d48e1501ea48040358535045e18c448b8ce902490926124805700c236746a58ee48493092476790bd1dca350c6ce8d4b84ae3c226a4c2531dc9350e021847526be29e479284750c12350c8af8f42849309248cb8ee48493092477b8d45049a36726a3d0af1e49351602b811523a934be01b8d2e9a8712ac2598f2f022e3932697c05d08d2023a687c1c51d051f661378d9c8f0f3c241328ecf18023cf421f919f1e860d5c2398db11966343c7978e1504fa1f6c24c87e31a5d0d5e31f843f1e320d5c79284790c3e04846a08ee5233e3d0c78482651d9e300479e8d0f0fb61f6484187870cf21eec7418ab11d490d5e1ab8ee51a83096478443578c7a462217fc6b905fe0d5a69ec169285534ee2c584850ab5128632c84a08e33082c104855d0e3134de0068009036134ce04481d48e47301439147bf89921efa423c3a3108d19ce26086729a630edc9db4d2f8bea4522696c4531c4534ae1b194409a53167c69545c38b22170a558c033156130f62d88c3c9a4b0f6485b4d238b56503250bc411142d0b3630582cc996b00ec65a430587620c12690c3b528790b161e682c4828b00bc0a24d1d875a413a68bd199275d1d5e2d187568f43076c3d04d159ef636ca686c6ef1b79342e1da92d49a0f0ecc6a34d0387aa4e42631c6ef18c533fe276851299f74e1c6598a4499f34c8c3e240238782008a67bcbb3057a4b22661c6711e8922a6661821b1d9608744548ee099e73cb478a84951e7533c626a90f480df01bc6b88e4b057638ea632c58d2969317e10e821b18ca317c12e82511d7903e61d383c90b3e2e4c1f580f926590fde1d383f68f7f0b5406e87be992f325c43b4cef879633ba19bc3ad066d33be37894aa99d74df49bc4c69899e2362633c3a70b1a07a2110c21d043e08846338ee718d24892673c3b50de60d941f44cd38d1e334a2ded2cd0b79330e2f685e70ce9105e09085c486f723f442d86ef07c20dec10d8417077a339c347832f027e08ec393877319864fa2673c3e106f61bbc20b83bd0b1e330c6de44178442086c19584170651338e1de82b48513331c1f54287850e0a24708428b8b02331a144c28b1c060a247024c15982a0de4a254ce185e6512a5c6c5811719337e16983e499bb4f741f44cdb874e4f349e04cd98b3e160c1f494b50ee21ddc052902f0f3e080c2db80d3097a049a669c13f263533362ce86e6999316049f04cc78eee1e7c1f74cc39136224416988c0997f19c407087449977167c9a74cb9902a3992653cca7112132de26a8664994f196446c4ca38bda179c2ef85f1261921f637a926e80430dec01085e70bbe08740078017043621f464480911975322626a91009153092c78248438bda177c10f821b2836197415a437b91820dec47480211912210a1bdc0211086216c47e8c0d11510a56405880f0e921de414a837b07cd3226454836d074620c46538c8911fa226c1698caa992303ac8c74c079e2a3c342598e4091d303cc43ec021043a003c00b821b01162212074cc891181008664888e9194603a447486eb0b8a)))) (q (q (ReplayFast.packedGroup 6 0x314c3cd400583b6100420384050b161dac3c7849f014a230c92387088007076c20383c90006171426a88db106616a469d873b22c9000e375843f0b66000c28d85530f5e1fd42d488ff0752076c00286750bf500161e485d30ba220543998773188e08048a7888e80071bac3c388f1087e16cc00280030f12161c2aa87b10f6a1c7c3f0815108ce2114475816510b9119e21f84010ba2172c2018e7b1cf2119c3218e7e8f1316941e481db080e10143b388150e6608040c08523254e21246999165106d1e1e1e481db080e10142c788f10b4a1dac3b38725102a1ccc11d8201027e060429181d1254e21223bec13f03ad1dee2ad83c90e7645944194717a202230a389c08903a51c4665e87098e121c3e2c7858b10a11c260ed8407080a1e9438386f98806101425b80db10651a460ed840708061014468882d0b1616a406d924b0f4919d62c588da8cbf16a40708403080a1e6c25b864f897a171231bc5b124e918ae06e80db148d18a61e58275074a193a301d02f102233da2abc5cd0aae2ffa00fc58b0dda007a2fdc405080e1d9a2f8c3a922724e2a2f6c0630f9903f614491bd014503ee07d80fc8bcf055414445e18b5e068c10645df8b3a167c53445cfa66207aa00ec6f3003917361ea84c9184d16d6057827505aa1c246834457874a33ba20bc02502ea05ec05e93ce87e700fc662438f878207da1bdc58706eb0d841aec2f32555013e0878c24801f003c0274357801e2ea2188c00f18890be60078bb88597003c5fe42c5801e312a146c00f18750a2600787de8023003c008426f801e0c42134c00f15c1097e0078a868347003c0d14251801e2a0a126c00f1411092600789008483003c47d4235801e2392110c00f11b9087e00787ac843b003c348421b801e272a10ac00f0bf5081e00785e0804b0094007c00f18bd05160f881f30702157410640e98ce228fa073c3d5207d02d62c9912480d71c5c3f4400f801e02d4073806a816b003c44d85ed0bce19d407480b50ce223f2007c00f028a0b942ef85ed0cbe224444d85e70cea03a410d8121022a046c1038215043e08742579015051a3dd210fc00f028a0b940358ca7071d0876737828d1ca901ae0a2889b0bda179c33a821d07e60fc482e88fd0ce201aa10ac00f023604540a280e9042a37d45e78bcd07e60fc482e42158bda179c00781450cea226c17288910bbe197c09081150236081c07480e1095e21dc7168bfb17f20f6c1f9905c840f087410d8ec5040e0a346f88e270586386a103d00f1f2a0b0c734414591820ea416788fd028a23dc2c08cef098223620a2c8c1001e0dec94182e681df135489240e98dd6003c2f385df043a086c07480ef1912192420b8da081fb2f4c70440ef81de328a07dcbcb17a6173a073c21d0436310205ac21d04363e847ba824d1bd9027e1d990cf0cb243fa010c6f3172100762cf8c42802f1324798400f90620b3c007837511fa226c16588d8801f20c4167809f11ee0084460837b11b2162c460800f002e007447488fd16ae1a3c6864021813e23dc05a83b7004102d604f88f711fa4b4441882cf0bda179c2ef821d0be20f641ed88a91166039c43b8c971136076c8e28e3b1c7e0afc162409f813e230405a80ef8dda23f205ac83118d2177c2f6865d0b020b3c10f821b016a0eec11088fd0b3a16dc3e387c9100a1c6c64d82b51136029408583d50586431205ac8d910b6187444883b91085027e2c08831059e1bcc14483c7113501ae65a8d110496335a030c5810de630e202accb3007e145a027c59511ba40ca022c7fb24ed00be098804b0df100a60148f3700c200bc02780291e6e0114772825b06ae3672022c02f00523cdc78487870fb100be0148f37005e097c6ce402f80523cdc01782151d9d00be02a8f25008a3b940148f37005e018648b8ef6805f37bc01a877b005d015610380458052350479b402f824208d2014c0291dca00bc767824b1e1100be0228d9d21023c94919821b00c200a4772804f1e3200bc7419221013e3d1c28d85350c0213f402a8059026a2ac43c487ad210603ea017c06b0c563d0c0228d9d21023c9401a802f016a11dc2b5835c805f01ac3158f43008a36748408f2500c2013c78c84ff00523b9431491df1d4a3c2402c813f24660b341de80351e8e0cb430082f905ee2c2c91a851b005e06d4259808f01c63932035d0bf00d601146ce90811e4a48cc10d806100523b940278f191e1200bc28d853500aa1e243c59083214203bc7419221026a2ac47a387ad0c0213f407dcbb71c2903be27f8f54805f3c2403580451b3a11dc79780291dca4204792862924660b341de8061009e3c6404f8e83005e13fc0e38acd1d4a02d47a38517065a460c17c82f703620224264898e816b3c240e38f2f00523b9405a82511ded02d60278f1909fe00bc0228d9d00c236a46008bd3237e16d43658f4a813f3c240148ee5008a36748408f250c5248cc16683bd00c2013c78c8c9524423d1c27e8acd1d4a278466a91951b5901ae0228d9d08ee3cbc8408f2500ae03ba030c0451b3a013c78c843f088645847924045808a3c22023c05f013e4d12022c7e3005300a476791f50fb63672014c02923ea36740228ef701f6465c7264045805247d46ce91971b52393407a8e148053018402391f51b3a013c78c80291d0600bc31891971c9a) (ReplayFast.packedGroup 6 0xc24410809d114630c445b409d8b620c24274859503ba057481983ed0a2607cc34f838107121074285820d013a09020aec5b109d205740b783911a3e090401284310c6d0e462d884e90b2a07741059035174a09041c89168904321ac618886c8e1f1c3c37347f584ea039a3f4c3c124e105160cb9301260605141c5838101ca0fb4a4182888fb7132441147d9832e1f4e0b181d0893f16c424f47ab89e206840ad91a68333063c0cc828882b305643c7875f84a2082238cc78f0e31034620087ab110e220c44b86f301a21d7c73247ab8802101432c84a50f26202c86780190de6231a384c401080a21b443188710de61c22370ce950dc11e3e07280e300491e3617083c926e21ef233ac65f07ba16541049035033e15a414480fd0ab5197e07292fa8bf7044492b455b8442454a2aac6f7051d127e1dd83db0589127637883e8800b23e4001c49d0ab623d424e8005000614f4467449d800a19d424f81d90b12127429e85a30bf61eac3ec8005000621bc3f881810aaa14fc457923d107d127633a85a3000a127c2c481d90bf61ccc24e87250fa61f64001865f20d650a445792b91145197e33a853d0009127e33a80050006127c29e88c8893f19d43ec80050006127c0ed865f051a14f4437465f800a000c29e884c893f1e3433a865f0fb21004202849d0f1e127c052924710b91e362c380048ceb156c478465f897a44043ec449d880e10142d1876a800b197c24e8005118d197e002867511d621840ec85910dea49a464c859710fe163c2fd865f114119d6002867511de32f400188490a8a233a33ac0050ab623d2002c7d9000a1bd433a85af051a495442a46758f1a0014001867510de21cc4258cbd0a8a20ea33ad101097a0f5c33a828110651e3637a80050ab6215c14688750b8a0f5c25e867524de20ba002c0050fb2440437a887907ae12f433a87da800b1f6466085af0ab644043f69269097a0464471882d0b4623442c680048e234b24387c4af1765156e24e855b1185185637a87008ab71004001855b0f1a1bd478d92b52182108479c803708c6367a2adc5ad0dd61c04327855b0c2a1c3c40f883707ae1c42387c6eb24dd18563758cad256a17144228003050220942a5882c8ab71bac2ad8003080210143f48cad256a1c3c30a884d10aa152c41c47e98e1e1fd42d380050fd2212a002c401080e10140ec80ad00091fd64308401080a18522adc8df0b5a1fd437585c10b2621440ec92b511a215ec203840524de20a42d385fb0ab61ccc397943b185e1f7a3fac6f50006100478d92b5083e1bf446886131d0a14047a447e987ae19d23f1c8d1197a21023efc871195a21023edd26f10651f6624e88c28fa7127437a88c28f9b2014393823b19a6411a3ddc5ad22611eb607787a58a46311a3c4c05b0af1127624e88da886b10d421b85d70012108a38bc4231be51c4638b8820893b1c443c48711093a23fc3d692ed212e029400184010dde1e944378863097e12823d2c58b00061004203840503b616ac3b487a5101a1e4c867849f097e22223d6c85d0b4e21e42c68405080e07642ad872f07961eb4077478991fe21e442283cb0b56162c37780ef03821e22388c5af093a164433285c10dd612f42018405113a23fc73286710b4e3e2a266c407080a1c4224ec49d099a23aa199d1230a621aec19944cd800623fc465854b108a0f2c29e85850806101444e88f12606034c2d384bf0ce212dc70b879b0dd617ec3c181d910b9127647f88eb080e10142c287bb10f2076c2d5876b0f1e133494185850006100420288cb112612fc32c849c899b1014203887903b616142d587670e661dac3c78771000610044658833099a2ecc24f80f727d11eee2c283cb0006101c20288cb10f221742a581db0b5621143b580ef0e4a1eb60c0918518cd19d606d86748f1b000c465478983b6101c202858b25c217423c3c3a706da45b4676471781c219d2348c08920e1174e1b38cda8007000c26a8407080a1c5c2e290f5233623fc44e86eb0af621742d38e6503b21d72001c691000612f42e988ff080a1bbc5ff889c8ef7164c1e0902306ae0fb2001c833000623fc34886ef0796236c9c182db11391c7e17b939e8007000c42e919b10f11c5e00188788d231a442e987168e2339942d3875c8e13433c32c880b0f26129237cc72715e51a4638b8003097a230c46d8401080a21e4348858d0c291a46146885c8ceb100c20285a9213a080a2e9c4d510650016908849e8007236c00184d5097a16a42c581db080e10143bd80048007000c2e24555880e100c359852a81df076c20384050ab61cec10040038b521bd4001855510ba230c1d481db080e10142c9867518a617ec2c5869111a2174c0c288d501de20a2348c1db118619d42fd858b080a101c62988d103b6230c33a85fb0b160f241d486eb0ba607049b885d08ba70f2437586fb06ce0db42e9467587921bac3998773040207042e845d3915631ac45845d18752223a2aac6eb03b6101c202858f076a1dac3b387250ee2200c399823b277e33b436f90d3027e1a3c2aa85cb030a06e444788bd263622fa2e5d40f04020f244634555827e06eca0788ad11e622d2233c5930b7d089e16d938282a31bbc29182268007000c0a88c89118505462d4815111b6130c419415183b6101c20280051172210438886f90d22)) (q (ReplayFast.packedGroup 6 0x1c2c65d489b802a00240bd47478b0637422e7c3a70b9d0c2e3a383a3078e09d418594708df30314012439b8f9e0e8c1cd401f9092007c16787ed0df122462c786ef17ee311a43ac3a9285e223a37cc01f0df2264a00bc6f7002d1be657a82db16a917361db92d088130eb40f5428b806e075a00fc28b003e10244c986f90dea3d4a204c01f08120a2c4c985cd14621bd44c992df077648ec33b80ed112223147318b3b06c22c7a2e6c5af051a0f6c5018a250dea4b4493492c3077228ac50585cd13f121561c091c8908b20440178af485170a2c4c98a3115ea2dc4056945b15e50a2e14587f390ea2d52145c01f0812264c145884515710a2e4c98b5510aa1dd438d87f30b260e3c052821b21ea064c25e93c9231d007e14583e1003d0a2e5c08b5513261bcc1458854912f0f049a14893a0c2339236ec5810dba16da3d3c72720551cc639890d08dff1bfc3d3489181b60374521488da2764c1a150c29b05420e7a2e6c69727e9007e4c98b8116aa2bd45b885cd14d632ec81787c5003e2e0a2e6c99317022bd444685cd1571223642192d88b9b0f6c2c083b907f21bac2e6488982c203146f04887a38a1cdc3838a6e91070f241d4945507d506c60d88d17026a1f5a3f9c3a910f20fac44187708f7317f434cc6990fe61ee2441d02f10f2459453547e58cb61f943d3487f9cca28ca017ce651705000e001802e82a7000c0a940078006001a3d3c0030f4d175600185d48f73000c3dc470380061c0a439c27903451026439840890f30f241e38a4290ef0f0441c48758dde2e0a439c99316e22bd45c1886f8dde2132204c9e7081221bc5aa487183823882437c993146221bc37cca6b17061be457a486f90de1bac4c98a31109216bc1ed8d3124aa21c40568b7090e305e48438663019a38446fc8147062503ee07d8bca90df264c518884915ea2e0c37c886f14d51be68e287330df22dc2437c5af0dea34c492a81791d0a051c0a48b1a90db161c34b86e290d70f3c0c188698292532a42dd01d1745102642d899314d603b433b88c50811218e23c863922f5218690e86fd0fad21761df883890b721241468b5490af163c6764855a28e4fa457b485186ce500a424c84917012136537879d1cc9212e1ed8b969093264c421858115ea17362e68b82908b2bd467e8b8290871bb45c145dd8992155a22bc5810bb903fe17084c908ad03e6379828b228d00761d4801c81ef03fc07c80f7020a5222420c181235920fe965823f00ca46b241dc385295a349241cc59324820fb401c883787ba178404d87f69067493c68048318ce213047c2482f847a0d9416b8f7881d30b4c074482d8b3a1304414c48521a20384338903c90474e74869482187960e9473282d3204d1f7e2c087de903f13043f1c67117d11f7e86787dba0f62e223d6c2d326511ea6a1f94708e7b0f5c0ed902f10224f5c3b1470f876e08c617b8c370a090156118924d00a91c262c7872510062ec441546b78afe2e2231bc8110e1d172e1c08e508a0b1ccc40a8c47281e1aa40c08384899b1bd491d43498e4a1f144018ba3272e16da121c6bf070900161dc824280070d2400180050b06076447f84cd1139101e35188f28693001437688fe868f0d1c12c8348880b1aec35b8206880746dc11d44018f1e40d2113c3c7044d07be0f7816f07220d5c12680630c6d08260d1820881a316c412082108007000c47c80d110b90c5e0fa83812601034606888fe84731ea4282415d810e075a077c2f925c60092068c5810802167437680ef11e2150c29d84050806034446887e3080e0c2484b816511720574452888d079631cc61a82e10472332418b8c6081a3160447884050b96425c65e92ed014a03422e5c8f10a7623aa203c8d110e220a40acc1f525da0e0c1c080bf01720562202c5431089100e203840503b61d7420144a185f20752201c3d70f590576376859d0b02101c202876b0f8a1a32077c15d0dda16742c08407080a03bc65e81f5212e4bb49a983810742029434793010dbe200c3b581db0e1103be0ae86ed0b3a23ac077819726024c0c0a2838107861f64201806301d6026c0fb855f22461aa43728815103620143cf8ce50d1a208a24fc35f0be1100e376859d080e100c20285350d521b9440a8c7918a503be2a381b70dda16742c0849f0e7a058c8fb92c5014a172c0e881d70302066c0188025017a12841eb80ee8943100440f87df10c6133c25045cba09615742af91f70b961f6c43745cb8dda16742c08407080a076c1eb8767102a1ccc37286a90a6606042e547dba58a02940b185810e1202f417c81d68e7b1bb42ce85810e7a1f1440185b719ca1f6a24fc547104a127a39ec407080a208224fc6ed0b021004201849f03b631e4639873d08d221ba24fc6ed0b3a160420384050ed6127a412c16323ee4b14144819b00fa073a39ec401080e076c4358ce50d2e202439e877d0a0920863b581db10f1127e4018ce5115505160a2930302c205543c7437f8ce2500a0aec8450a9a152447586ed0b3a1604203840502ba076c1eb876b0ece1f1440a873306ef1c3c2db415d82ba0f441ea886926160274457415d82ba127c43c415d89d21654376859d0b02101c202815d0ee21dcc3bb88110ed620143cf86e506ee1b7c354868f0a2a05bc1bf8b8910e10dfe27485b106fe0e4468f824082bb) (q (ReplayFast.packedGroup 6 0x2296076837691432d4c588942914411f6e90c82b08667065c2d883328fb32dfc3388aee8ed313242d984df0dee3cc2311cac326f227f22bacb4d16220cdc510445d8e6640bc3b8887488a32644496944912cd111e228845d088a111a22ecf1f08ba3642228cf0d1e2211446c74395872a24a448a814712c512a6260898a894f1a9c368447ba15618246d0441787820fb21fec59f290d0e3e26483778c563912108cab108f507e616d89b681430284246417b899e2d2a023c6450da1005e00b804702f6261c0fc83fd122e153448d41f98a8e26420bdc17b008e005c2c083c104220ddc0fc859507fa245c87c83ed082e0ff448b83a9071e1afc0d4853521361eda1c7c4a7071e25ac2a6890c871f167460f838f0aea16da253c9350a9a24120fcc581122207e4218d4b90647426c64141f9894e07e419183a90b3a4d841c785b70996260c6728960871f0f2c3e287cf18521de424e437783de005c0238911032e228498142118b3a05ec02380170b0225d44af8977075e132c2db87c7100a084436f868f26a61534487432392de151c4b541f99312151c4c0417b808e4fe400b88b91221011e1e0804703ea011c00b858102f625fc4c6899103f252c419184a912cd0c8e45c804683f316c482188b912e6256c4b382d7209905ee00b817b03f216041918431079616742d9838f0d121a3c9c58803101a40bc408879f06ed0e3e49b87db071d12a63ed8ce4894f24e449888d1125d10c635486bf0b3a103c40d879f0b6e20743bc8815100a0f2c1d48b8d07d20e3c0ed8cf509521da427b896306be25ba1c7c93919ca24ba191c59d0b0225dc3ed821083f3011c00b8323071e4dd4472894f030207e449d438f82c6415c2c086a9080a103c13d8815103a20143bc91f702c60f045c6947527d21a3c32a82cf269a0acc05e819105f2074a191c017117a24ca0bdc047002e16c498090432606225c3ec88a5071a0f0c06986a91152518445580bd01dd011e00b83c1008e16541fe93f902f625fc48d896707520db404e94b1127a43e41f683c9082e1bec2188181030645544b9417b808e4fe41fe8595002e0f0419190f907da105c218817b0a6a06040d48581071e16740fc8905126e24c446684a717110e3e499897712d21304311417ba7f21aa435f817a86470274023417b8b3a16040bd83cb081e206c40e879f0ef216dc2ba88cd186225720bdc59d12ee25a41e88bc11711011e00b85810b66525448080471b5e05ec35481f9030214d44a78431071e43bc37b83228aeb130448943238796167472783230ee21ddc408879f0dce12bc2db432387960ea41f481c1121107e62d9940f0e6620145c6868f0d1105ee0ed83cb0b3a0ea467a8c472252205440d881d100a1e7c3bc8b8d0b6e0fa425481c10ece13dc48a4047808e005ca4a83cb0b6605ec0fc86f707520c8c3b9880528622e32191c3e906e20dac48541f9802e52541e5859d0b6216041e086a90dca205440e88050ef251d49f48655059e082c81a88f323cd05ee02383c102f630f44a988f311de07c20bdc047002e52541e5859d0b020f0435486e5102a2074402877928ea4fa432a82cf11be07e447981a103e20ac401f817a83f316c41e0820d0a620e3403182b328c21be2023c017292a16cc023857503f1011e98587ab002e52541e081dd0b6615d44a988f3071e07c42b186f70646011a2bac3cb0b3a1aa4372881d0ef20f2c1d483e909df0dc448c421192f233944af41f9842207e41c688b11f0e09020fcc21111e630f42d883c10aea07e42af85610a5e13bc47c4211987a16c41e082110a6a0a644a7838d08621be40fc80a304bd254e29a894f00c61be41c7432386461b3a48bc9171a0923961e0816323ee23924a7c55f23f5245e94493529203246c2a489908fa30e4c3e848ff998a47ac23e48fd9a26345247dc03b27751a861e583d5297d13be277842f11f61a84103827b05da4e8247dc22d065d23e60d282410be6028a2bac4ef0f56069447981a7078207740b6825f0be6028c2ba848b073e2e6c47c840502d21bdc36a48f9a2a21b4447c90a491e702f447948f591ea273c1af89c291f31914323820691ef15342a48b6491eb0d9c1b68b028a2347ac8fe851091df226ca3088ee91e7031412048f18ac2028a477d16f02f523ae1b2823d1ef923a61af8a16872f0e8c1cb419183360642472c1f90df302f437c48e3833614c402e81ce91bf0f042af84f1071e0fb4062817a91bb0174a2848db89ba041a00bc5b309ba005a46cc38d267a17ca46ac69714c123461af86970be1233e11e8d028323064401248cb817a0ab2464c6ed14e1231e260898c90630f4c0708830918706440aa81d09183313c4cb48b99f0e22e245fc5f3073d22f64a983d301c222a245cc16323ee4b1405e80250336074245bc6ed132d22d61ea883091671bb44f540eb995a16c41ed820d03421e141ed933d078203ac8e4800b082e37820f7c3c10b2a0e3c0f783ec916302f40518561071d22be1b18ce0915b1bcc376897e91570f0445582cf24fd22ae455897312b626448268966915716743728819103a1d3c3bc88ab129e257411e8671059122ae1d1836b07cd22a64a9897f106225da452c8972606065c29a8c3d2246018c2af802501360e3a451c53124a214ca450c1d503a200cc9af489d8ce240e4732470b8b3e) (ReplayFast.packedGroup 6 0xace10f82b2915f2d4c4578b1091570efc0b681f0914b2b7416a8a9e904f209c2ee88a4915326ac80b8a96914b29dc56a88598b361b72416d035071a23c45d2482795be2a8496c8b4c8ffb34241708a7c8f6f39d477583411de11b064ad80e112790e3e40286c081a34b2c068407180e2005c1c78cad0d291e9ea1b93928d9b00dc21346c1a4f21e9a068d1cf251a03421c7c01700e216cc34a84dd09521e149859171071d1aee18088be8d2b24ec306c959132e20b44c543318d82514a06bc60d0661035606b80d50e05181630294328d17157c2ae853081a3473c9ca80d0811b13a432e862301191a2613c80a28cbb00dc01985128c47016402e927489bf137c5b746118566184432e44df8a92277a06ec0db01ba2922202c6ed16fd03de5c5847c80e301c407b42cd8d761ff2108cdc5036706cc12c93b883673b1c1258edc825f00dca594071802e0f6c0389086820714b436640eb875e2832038c071002e03ac02b80ed15b632b404540eb80e203b498593930b661374264826280ef06cc6bc81c71b1901c6081807100ee005c37580eb0b66137426482cd195a101436586c908ea11bc29a82111cfa145c0978622880b1374166943727261bfa166d3a721b10a6e34a8a46820701c42d988da80e301dc00b83b907e2040ca1b939300e219dc2d984dd0992391477f8c811db63cb4125825905863b1479482a505360a8c16686cb08ea03ec47d8a45027a2b9a038c103286e4e4c00b83f1077207540eb819b278a221414d82a307e601c447d410380ee16cc202810309be476498f8689006e22a226fc0170dd61e1403b8405020616cc3db805915621a2c04588a5006e22a43658517099204f43114103880a01dc2d98103263e1a2426f4405802e1e1403b85b32726209ca0e867718122164152829b0d16017429a86c9080a22a626e8478880b14d430b84050ca6486c2b4927490b3005c3c28077114a14d43648858914b11bc42cc62b2565188e2c0862315dd209e9c985b30207221415184dd02051bfe76d8eef04aa3ca2341c5d7238d137e26e847e820f178c3244077802e041c341807682ff05fc399438fa726098e77f8d9304ae3b6a049d2050a6901de04985b309c23e6c6c98eff039201da083c5b309be005c0838cad071d041e2d98093020e16cc26f809302060a8c2648eff1b26098c76246e39dfe07246c94683995a03b2083c4df020d0dde73582b084df1a0c42c40eb81d61bac00b946b0b66132426e80ed0f0a0dda075c4c901d6160400b826f077222e492b83f507b61b8c4db86ff148d09be2d984c909ba3cc42d984dd0992005c0758f8707e2209c05e826f1149209e00b83b903ee37842af855d115203b438f9393104d22a6349810304be0164450c05d0a61209e00b8de102b60ee40fb855d1f0e077410688d9156223ec44246118566184415647af80b23972075c0eb01ef16cc26480f68ed3009437c80a28dff167c2db87c5205e434c6268ad28dc7132434a85810e151a562ee8a708d2709e4458468d899e2ba2344d31f0c624cd48aa46238bbe16dc3e2902f1976299a075c0eb002d179683486e28aeb1bb45a6455788c611646e645518de6154200bc5570aa2005a2abc6f3002d15463768b5a89b313a48e141eb876a13620dcd07d15e505ee07083fc802f06e40f581b90b66005c0bd918089b305fc40a4395a25a435a00bc017037207ae2d984dd09523cc20dcc5b30ded03de07684dd06ed029e1e583c514ad005e05380170b0603dc1d381b9098a291a0dcc0170b06331a053c0170b060fbc3e78779074e029c38f94bd05c60faa06fc2db15d1005e00b858107de1f3c3bc91471409029e053897d002e029ca6181b909b207ac1ca855701be1f1c3e78779285e21d42e4893c81bf166c5c483a309e610fc28d8937104e0f2463b85510f5e037c0a6c36b111d037e1e4859b0ee21dcc81787272032080c80d80df029a000a2abc017014e24aa1cac55703d613642748017014e530c98b85750f8e1f3c3bc8397072915d62cd8b891315155e0f5859b09b213a400b80a729864c5c49183970eee1e7c5c4892689b3005c05381eb125651244c7432381c252220f5c965014f005c19184d9014e07ac2c183ef0f8e1c9c19b8a59189a2d320f5c9ef0d1a1f14817943b1441029e05384e909b20c8c00b859b0bca160c1f787c50f8e204439383372502274489186a9262e2c9c9578574814f005c19184d9099209f42d985e503b2160c1d683ef0f8a1f1c3938805298250a40f588bb014e22842ab86df0d1e1a4c34a830f0c462ca435f86888c470f445ee87630cd219b437f45e5802e0c8c50f44d986462c3a262c2db17a10c8e26483230b02166c2db87cf0ef20dac2f243238646005c2c183ef0f8e1c9c3e78779228e188a191c017141906e600b85b30ed2530c0dc897512be2494262859b0b6e1f1c393942912f2530409f8805075a347436f868f0a2e13646e141b98ed23e7400b87690646530c2cf85b70f8a40bc80c87cf0ef21f1c3939489037221d4070891e8373060449083a72036223c09f81b903a2242a191c0170ed2259445494c30b3616dc3e387cf0e4e1de480d9281072e04fc191890517c624c2191c3970e4e50a419184e9262e0e56a1785c912e50c8e1ca896f032e0c8c8aa48a9a986248448e859b0b6e1f3c3bc83972989)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb841d28c2a917f133c36e46f1957e1bc454f48bd8dda2afa45cc659147522ae86789f2914b433c4fd4349876a15fc1a44859879a08f4a1c40e781c2039a2dad0cf0cb202cc4194017899e2562007c00f002e15363768afc801f15345bb885900e2153400b800f115622dc4528a710b6216d455f48a59a522afa2dac8a50b6921662a68b770a9a005c375800f10b229c41ed85b126162f1499e8663047e2afc59f8659137d216600780171166153442c866311720b3c3758abf04ea19641d988bd146e0eec91d8b3f030608f475092bf1dbd22f664e80b3267d22e655f865905a23bca42cc6eb1cb11e161c680228ecb0604a65454d8dda005a2a4c6711e59008e1dd80c3004651746f0417b87aa4f9200bc01715d216040bd801709521d945bb42c587720ae6172925682f705ec00b8b7682f7005c5748581002e19c41ea8677001e1984862867318b2298c1ed85b1041a1e140d0878f010a04ce6cc81c91e09005e26082c5026602bc2bf801682670ae40bd807102650b1615c817b00e229f215cc17b10b20ae496c8071157d0ae642c899684c7433c4a5417b801e0ae41dd826302f6291c1ed85b10f0a038c10687ab058a09040d080bf1bc242d45cb82e50232198c07d42b984c60ae44db854915dd0ae615c800f02f6098c52383db0b6208343c280e3048210748f689b70a9a166c83e86b684c705ec007826311710af63e388050575098e15e87852616046413148bb8ce229c245cc00f02f60af41ed878501a60fd41dc859b0d6e22d43e3948b157d0af62bf876514e10aee8678a3a82f715fc007859f0b6e1f143e3902f100a05ec15e82e51172503c0c082bb117522e68678a7e857b05ec2bf859f0b6e1f1c3e2902f057a26dc2cf88b8917726dc45cd0d315a10af6007872707b22e5c4db82bd0a9b2b149408a04857b0bdc7288afc85771afca1a41a79dde0af40d342b98b660ae426b86771e5a227c2a689b68573003c2bf85b302f61d9445c82b909d20f6c2d88785041a4c2c26b8677008a0aec131c11504c50ae64d2854d14bd03ae1da80ea834f034c77782b9034d0aee7778f2d05763b6a45cc8f713b2151c4f2487b90f614ba458c92b193a252a455c4cf118d229606993da90b315fc3b2483d940a19c451b46c18b361ada131d2cb04c5037606e86c08ed317cc3b4449d87961272413c6f31991207e1b68c148ffb229407987fc895313242544325864a23ea3e8c3bd0fa117861ee85e089bf0f4426f43ff8aa20ffa053c3c9014d1f8e038801e809f015c02747c9876a32c2285c6130a150a561d282948eef0e9c66e46fb87921bea33fc1cb1839195e1da8dc88ab30f1467344df830e3172191c3c70792291a007c00f0ce60c8c37985590646137c57482d72651137e26f855914c5137e2ac84df001e13244c544df8ab20c8c00786f30b36316433f87ab013a137c32b836d0746500c2a4867115cd19fe2cd83a916ee2ba45138c0d0ce22c64a01871f0cfb0d9c59946578a922c5a206c367081914e629c88148ba3051ca6545598982003a191c00f05ab13045a5400f8aa20b54007859f064616042db87cf0ef226dc1b885d08647003c16a85810645003e0078a63001e291c45582d48a070f1c281427b84f209ec24642d595ba003c5a5859b0afe16dc3e2902f21a2296a0d3c12b1e5a474c76d417b8afe05061e9817a826724fc4ab82d512b5005e36e90cf0cb21564922400f8aa2003c00b813315d616044d883cb0b3a16dc3e7877918622334561871f159104ce09989df0b021f8a099c59b0b0216dc3e787790f91005e0078133002e05040d3865685ab167436e41a78afe166c5c487cf0ef21b744668a7f14ea0f2c6f28c3107ba069c354920914e505061e3814105a9195e42c89a68a070b4c32c8060802f003c099857f002e51ec3d5930b297a050428186570eee1e7c2db859d1b81195e20588cd1581140e4d989ad11a226ba0a0d30b0f5615fc2cd881f171223d43e7877907520fa2099c51b115604cc2bf859b17121f3c3bc8141140e209c1e58de518620f740d386a9241227f20a0c57f0b362e243e388050e4e1f14242851b03b2406c9e08ced028104ce2bf899b107a26e40ec859b090a2fa46f28b890cd219b43e287c70ed61c9c402867f203651d49c581330cae13ec33e4141828251d49c5876b0cae140a457c3bd071d22ae1e3857f0b360ea416b90ca91530b3c1c74827919a27fa3e4c2d71aa50b561e3857f0b36207c5c487c90f9e1c6c3bc82d50816139c4a68a8b05b61c7c45444e7878e139a16ac91b05aa26aa273c2d30f7910361d39424801f160400788ab15a9003e457859b001e154441386dd1289003e2a884e70b02274c206800f02263cc2457c4e713a6005ca3d88af0a922d12457c5810aa2103698587ab0b362e2420687c51022399456e42d5815e0b549e544e789ce2b72455cb4d0aea1d961ea8c268cfb1d942ea44e793a62d2c2c0851b0a921544242859b17121f143e388110e4e20147328a2103b220ac823823b19da1dac32b867d0282139a416c67116b515c6120820c822716c4274882d1a3e0394089855a881b22bc596400f8dd616c40ee84e90b2a027402d8579105a038c0728571081a003a416c5950b620e4405f8ba48f5716c43d5882d017e02e43c78241041520b62d887ab11561c64120878f1059) (ReplayFast.packedGroup 6 0x1f0e0308dd507c216cc37b867700c23d143388b2280c31f0c03089bf138625d44dd49c3922a26da4dfc1f9001d26ee57789b98a762bd24dac7c5136720444d8cafd061a2b424d7ccfb135b0ef442449ab87ba0bdc5d349a7933a2454379800f078e279c4ee859905ae02c24d2c2d313f5266647086729313285c1868a308f870f842a887c307c216cc4cc89890dee1ae44cd8f0a93430ef41c78cb893370d9459f49999312264648a89ea81630e9c2c180b118721264865487f90fe2fcc51247c38de61f0c55f898987c216cc37b807a83f31cfc0b381f88f870b4c1f085b30dee0b9c77c41f98e7e065c04181ce818f00c406340f985ae0d94138406183f2018456286f312b203e435c81cd140a2b441e282e327062ba235cc3bd03be0f7417b8afb26c64d9412440f992b229f437990c915d1018603087e301f21f0c4b244eb8d7213aa3e1c3c705b61f0c2678b1881f301840fc80f907c20ef403887e30b661bdc424853b131d2126351910b24da1b5436782fb284103e603080f90fc507360b192c51a6a031405e855d04a2082c83981cc81f30f1c16d84c90f85018607c83c707c251f45fa80608f67177459141f98f6616cc48a89c1123226dc38f81f9078e212462d87c28f671ecc48c80f9136d1ece37985810f6625c450b8ad1204223ec54a47b387c2150c3f1947d05d61bcc1b385b31f51096e2c783ab0166096c8678803101a1d8c39692b6863b0f4c92c425b8cb202cc88990ce800f0f2400340a985e608f483581892801027e04f80a905ca2af204fc25b16420b3c1128b75013e09d457c425b87fe0b9433194050cee511412d831d1edd096e92491db2486404c6f4825b1f31155e860826687f71ecc2ab83fa8f67114c22f84611b9d1ad665780fa80bf017c3d986b4930f39c40df8d789307378c2268dd892df0104211495d887201324abc067035924e60058b86920704d4874488781824562414c2d715f11e7669b91168eeb3dec443427b84f615e23b4c58d18ed1d7603281d48e7f4c0c8fb878e8e7b19c43354719902a1ccc67b45cf875609d42e743078e660c1ca38470d8b5620a2381c4bd02491a062748bda84130f74104432d96160864196466f861e51c2335d2730c831e744ab433386664c0a2eac48512b9173e338875685eb0f745d342c381861e3c38c81930ed102a65c286f707fe02a2139c4e50eba49ca138c3cb208108a612881d4826340bc4b7940e816316342e740a995f201ee33b8cc2800f0e9c49c400385ae0e9c2d583cb07d624f43b887730eea240c633902f10221cfc05480b1281e080c9648c470262012c001866f0cd60b041618703000e1c343a0873d0d02175417a822906d609cc138864100f506669768165033207424c0c07d004925e617b940a92ef394c8ed81d692eb315c044904492df06040ea41fd81a607f40e7421982ae059c0124217842e08643b146158b5a185225dc525097525ae04d80f092cf13ec0f649638dd649824b0c27505a64bf20d2c659034a433a4afc27505a6039e2d580e68567396c86741a5a172202a0d0c7f7041e463c1c681a503420aca4aec5a125cd039e33880e692af168424284bf171d15c62d8857092ab16bc934495386ca0dac4dd49458b2214524a0c3b51785220e37782e3110524fe39d8d3a927b0f2c39287270c064da249cd42906d645b2496c58b125921161e3835f05e62f64422492f8dde1982314c2d306be0bcc3144929a6ee4a9a483cc1b1939240e2c6949a910f486c15a43fb9fde116c6f140af93d2277449483fb0cc626a432c8903123202bc49789a3110e164c1dd928f12a9240e4d4865905023cac64484bf13ad221e0668e11110e02bc0568998910f240c059890687f7277443e891907f60a344d189eb110e26da1fdc87d127a1bac48c83b9133a02b449c89a307b6330406983fb059e193c42d493990fa24644ce8af30e4a40bc49c493d923226dc42689ea927343444db4935815a034c42d492f851a4faa06bc3770726035a0a9c13102a524b616983c7172924a64f5892f125227744e989e9125a246442689b6925b0f2c2c592831352196461c82d3136d24a64f5892f125a27744f489d307962674497892913460f743fb89b70a73034c2428e650ce214e470b4933879644dc96483a910ea0fac3999496925324bc494493183021eea497c9eb0dde274a496c9dd13d6274c4f489cd136e24b44f386b305ae3d7a496c99d136e274c0ec858b0b4e121473288150e4e20143e6876718ce4e2c27d89e2925319844db49238d1a255a490c58128e9247ea3f9411035924760a38149162d2456144800f0a862dc2489ce6515d124467328ad4921f192c3dc48738dd634c2422c3a5078e337a33ac62b12b10a26422800f0a86210a126c6ed146d068e32f867501c609342ad8221070602fc14481a325090c961de81df07ba0bdc94b941306564d949b18325049221ca485c6a30da91e7e406879f0d811f7e2cf87de828313040a046b78b3e33e435b490985b62bf2482c3a507462a2a439c8731a7124061d494310dbd23ee2a187e291f339944ac48f787b623d61728b9691df0eec15c48458a86003c5c1800f0b3a1adc42287c491cb231446fcea303823c1246dc30d1cca27fa3dec6af0d311c263b887090f7923663768b7691a30e941d189408737166c1cd86b6918f)) (q (ReplayFast.packedGroup 6 0x2de461b81eb02fe1c646238201067a3ba2144c269000a02c42b18a6b07a6076c1db86530512210c55c82750c3a28c40b192c5014a0a5a144c28913cd194e2b18b70852f433c1d98659052d158e0588653001e09a42b186ad0dd61ae43788825049a241c45e46f1916e34a445e46b99cb201c2356c2690ac61adc32945ef97ea2014415892a8ac7001446480b10ca6003c1db8269000a1ab42b186b905ca40a41c5910b13e229c4533859d0bdd1ae64f8861d14751ab6329800f000a15d49628825266e198c2d984c109ba3cac722862b17e9194e46c865304d219845bb46998cc228da333c4c90e15195e1688a3e8ca700145314603810626022f8cc111cc90bc61ab81d4852f200c40587630e920bc49a482968bdf07642428e6509ef20544028c5309ee411a2eec7fb10f515d660287e282ff0ed40bf40b18aa202c20a9c6f314b502c6134800502a6007c5aa8a6b078e167c5b885010a062ae46028a3101620d243018b828a0324544f3449da15240620a9c269000a127400781530aea14043f183c705ae16041d485dc8a030014134849d0aea14040a94559945a151c5114501875216042cf800f078e15642ee89a505a6140455745dd83a6377c2608a268aeb054c00788250ab1074e1d383f717260fac09f86730ee2022481785ef03a5054e0078a63078e15d44f88c5114760ef42bf84c10b361b040a994a88aeb20942b1c07112764b6451d45598b3e0f1c0388d0901c2080c81787712165127652d859f001e2d2c24e8825143e14069918348893b01c44be8d29153d0e4e5fa93de871f198451042fb94b60b4c51d4269958a005e4e1800505f6005c1db85810a9a2bf42ce8a4707ae0e4c60282e5140a0e3c39987c7281e2ecc2db818101a612f40e881d50252103c03e80bb04d10e4e5238afd0a9a005c1db87e3072608c42a693c715a10e4e3f193c7076e14ec1c986b914020bdc8854393997a158c5654017948e005c67d8aee802f167c00b839315fa0f5c2a38ae5081f2384044813f0eca07521c9c54d14fa25642cf84c925ed005e00b854d140a058c57e89990725005e2a68a0515fa058c00b83938b3e16042db87c5205e329217dc9c30aea140456e82fb07260ef42d986f7081e50dc56842fb95fa15d456e82fb0b661bdc1d49361171a1a3c36786d506ca360a207c84915dd0e4e1c98ad10a7650dc57a43938ab2177217dc005138615d42808add06460ea41de858110ce29242ce8657148205ac351910b294a415c936839305f628f4a428d1b0be21274a0186550c9617f43b886670ca62044103840f0c321ab434c4657875215d42ee8c0513da195c29d849d148650dca424559980a281432b85588bbb14ec3f14501938633ec37889c315ba2bbc28089b9104a281453e861d15d114062d986f7079251f417588270bba14040b18e8c8e8f160462646f1800a291a00bc01712451ae650393c713fd158e825856302c607741db83d905ee300c15091cc8d1b012c101415391521f1a025c04b02a607a22eecadd140a1d1c4ac45758de62b72030d47d05d62f8200cc881112900160308005003215d456281f915ba0f6c81482e519f626ea2bac061000a00645628add07b632b4961801f0dd615d435c89590b02166434689b50b6d00664e1800580322c8c37885dd00320d1c0028e65102a20143d9ca89219e2c621f7c81510324c3c38383ee8de300640308b0e8bbb00641a387b312c90d1e3768b22858f44148d641b9a1c2476c34e401980c200640dc8347058e0f6c81482e5195a33ec5c1837d8a762dfa163c3d50b3a0f6c81489ab05ca0b3c1db83f90dd632b467d85dd0dca0b1c40c874f0a762cdc55a867110b10b1e2ce83d50dca20643a788c5167608f416382c906fa034c42092c08bbb0f6c81482e519f626ac2ee86b30a762cda2eec3d50b3a0f6c81489ab05ca0edc1fc86eb195a231437388190e9e2cec42c8ab8868f16cc37b81f9135e2d540e6c53b16a106e60308019037207341a389970bba1ae441f8347167e08f42d984c909ba3b6a2eec3470f7e2afa1a3c5750d7220fc2ee83db258632b400f9029059e19dc1ea86eb12e219c473286b3047a205c40c889d1f3e1d843a780d30d920b1c8d68f9706fa06041a345dd87b64b0c37585dc839b01845ad8551139506e60dc81cd146e07341ed92c30dd640a41678cad003e15d435c898910321d3c3788baf206a034c43988b5124d21ce4268d03047a2842378c92b131220643a7853b1a0608f4509457587b60ba481441cda096058c96281cd0aba44bc9ed41b98372287c0e688ad0aea1dbc37841b983722884492887300e21ae450e8a0f061a20643838a6f143521ce67e89f48373058c69a855d077e073499d838b244d006603081b911f6273c4398019122a267200cc9cf132224541ed88f50031273e48a89d291f706e447d86eb1a6206e42a888fa939717744be48fb922a27ac4ce800f12320c2400f884d0a76276a28ec53f131d06e60dc86eb1a62154225ac485261e0fbe28e84b4837301840dc891513a60f6c1db83f505ca27ac00cce65102a20144d4801913b906e60dc88b7037222cc3df88fb117906e648a8919122a160c2ee83ef0372277a4dfc915116525d629d89e28fcb17f43f247c389a24bda030c0610f862b123f4c4c105ae52a2161c7e91996225c0aa85610585) (q (ReplayFast.packedGroup 6 0x16d62db87c50f8e40bc39386f12031102639287270812369217dc72510063482073c27505a2039a0a0c2fb0b6a287c56e8b4b0b0605022dac06114b60bee17d866f0b0616d453e8141155d1ab63308a7c8b6b0bec33787ad0b6a2ba234fcb6b0cc22b92337ca050f5a27ea17dc061002e0bec5298a3b13e20c8c52383a303b2160c1f583f70ee619bc9f04699a05e2044329c7a5281d117622e90d08c6f1c94393902f0f8e18dc2db463986be1ab2314c699140914363608a6285f70bec5234409a05e2044388425b8e4e2f54204416382fa0784286406184b6058c0308cad003d173e179835f275116560b285952242144c34f914c82c7096c0b185b30b9e32f437b862909ba18e43298aae8c7318e4329c4cf1e6118e65a582e122d518a62e7816325da029412d8bf5131620cc13145cf84b612a42d984dd0b32005c2c086630b9e16dc77f8f2b0f8e50bc18945cf84b624ac513934b13f515d6014863922cd018612d85b300c1140e75d85211ffd096e281825b02c6158c0ac81cd16622a4c2da8a148a07140c12d81cd166616d454a450384b6058c0ac81cd143215d4401881111b5096e0b185630a0600140ac85cf04b62ae41e8859d16e2433c4018811118a1b9a12dc1d915762dcc12d8af68b9f27e443f8a028a0700142e7830d102a201440c870707a20bcc0b181590c52194c867850314f9194e00283af02c60564402862903b21d045748275155d18a64528a268b9f058c0ac8a3716ee16d455f45638d220f9a281c671098212d62cc84b4868b0d841a243e789d20cca138c3a304e1059e826841082c7058c0b3850307ce29ec9a58ae68a072adc5b792d915e10f9e4268cfd1555059e0b183e7131d058e1f381670a76007c0b1930326020e04947855f261632b435080050b3a448c35488930dc90fbe338895882cf0f9c1f78167195a2d344bf8aa125b22b7a0b3c3e702cd0fbe1f38017120a14ec00f930126160f0c00283ef2942304c1f543ef87c2256c6dd904d12e50f9e1f38ab507ce2bbc00283ab16fe1dfc2c086e087cf058c00281450a760f9c6278b8287cf051457a42fd802e2a220b3c53b003d058e1f7816302ce4be455a416782c6059c4c74297878e0f2c503416782ce07361ee829682cf0fbc0ec800502c6059c6568b7f039a2cd455982fd15d907360b183ef16fe2db426083e682cf076400281cd0a062d4c0b38ad68a0700142b185cf06be140a2e7d3010716065c981858311a604fc96981eb039d158e0ec8af1156e211459c41cd800a07642b18b5315ae073454c456383b2158c5bd8b35156618a4576456396fe139c281ca9110422b2a273c30d204a0e5a1f7ca2d02c70014a24816283d7020c3c7416382c632b40f5853b1405058e29d8163143a280c519882113f1096e13a83cd04b50f9e2cc848515de399433883ee84e30d7c138438f802e259217ec17b1971058e9858162852f4c140ca81d5174e020c17e878e83d728b451b8e65102a2014672800482cf059c65c41cd969e173c5944167953205ec5944163943e0014a5e8a3702ba20743bc8163134a28120b1c3a311d20f9a0aece651409054632c8a268097059c0ae4017802e0c0c058800503d633ec00ec51b0d85005e18181eb0096058c1df801707a6076c058801d04ea150429d815117e24b1496b80a5052e02245ae4151803a0544181804b0162146c1c78303016214ec00b8599039a0e94621898e803b0544025830303d602c42a0853b003a2fc496b80891549007618180b10a76012c28d8017003a0e3e6358748803b1bcc00e894882a30c0c0f5804b02c602c428d8005197a25e42a0853b0fa6194c4708b6280971c2c1818017016216642b1804b071e05442818a28871f0c0c1c7801680970c0c058853b002e07ac0db83b50c3a012c18180170cc22d32025c4e720aa012a2b1c70b060602c42b185410a760edc18181eb05ee442c00b80b10e1228b418181eb076e0bdc885801707a602c42cc870f081e2d92384c98f0e1228b22b1c303016214ec2a0870b03d6005c67d83d30b320c0c0f585630e122d8c207898e8b97172c232470b860602c40f58cfb0e151c264469346842f200c406902f0e5a085a025c5810792167c384804b181d085e100804ba05e076c101821700951d262cf84a9187e007c3e2902f20d6104238cc7c7100a0aee15d8a628e1714ec55a46f3953214ec54d46f1a536406a361ca670a7629aa35cc53b146109de6268a3681ab035413b46ad83121bea329d2c528fe50440da4575915628422b1ca2f278e284a2a1c7fb275618ec29a4501a1ca4d7219ec30303d50ae61d8858303d10a2649f831c83d7140445981ea8463176c2eb86c283d7001413480b1067a14042a181eb05120edc4d189eb04622672144c1eb11de268c4f589a913ba522c28241eb8b3207ac4d1899d05120ae41a441eb861214ec0f545439346150c1ec82f70ac61c9429d89e3080e31ac09f823b1339150e4d185990a8640bc2c087c518b616da2b1d02f1ca24d1c48d41eb83d6267a2a1d06b19762432280c543016105461e382d309ce05449aa433d816209a448a89d3134e0c244ba42b9a05e41ac4e64289938e4f1c4ef41eb93924f1c4f2417fa05e0c72058c269000a02c42b18a6b07a6167c1db82890fc60b942808575057240a404a838b0dd6442c5188b3b1706) (ReplayFast.packedGroup 6 0x2b6473286b3158d03062cd801d0b06005c2db84bd025604b407180c104510d1605284bd02590cee2608a62862b0b5486282fd8ce22b72178c197039d069e0d383fc858724445a640ff87460b5c952402398ae23f200ec017003a008c00b801d07720b949d6831480f70b94844838d0e45008e1728c05172e0e34011401d802e01ec10e80c3180a0f040f89097027e00745a88b0f0a760bf200ec07b002e425c602801d05860bc435b80ff15dd0bc65748b6d0e623392161c2690d6e2c6200ec07b002e332c2bd9097180a0b0c10e8a53003a299c5358697093e0bc218ac9f1144e1adc502430b8c5227c203dca050b661bdc03d8a3685fb2d541bd82f1a28a285a15ec2f306890a8690e87748467161c1ae402385ca008a030c01300c100ee01d82a0836b3164057414d87921b820a0c581015d02c618180b0826306dc48a40fd874e3362073c2d30615018600d80fc8043133c97a8af2802f018400b8021036a32f40738a3b0b3e05340a087c70e4e17bc57989fa81cf14342cf81b501ce02240108cbd002e053455f8131069227ea0a6c017155d039e00b8061004206d465e8a3b0b3e039c2d9867309ae16dc3e28abf1dfe1a646148ab9086230b2073c5830afe27da00bc2f101ce167c00b814d09524bda0a6c0e7002e18744c5401785e2039c00b808904660f5c30e8b76802f053497c8017130a0bc40a680170b3e18743e1898a829b00840da8cbd1446008400b82f1036a32f449584d1029a28da00bc017036a0bc407382fd162a089402a8ec106c22dac59787c9057a2054399865316cd0bf607382f10762160c2cf81b5002e015417e82251d823b441b0854106760f5c11983750d963b3418a863703d10dd680f8ec71d8a09ac0908ebe86772cfc15e8b8285fb187458c40e7804206d465e82f1146e039c50242f1804206d465e806113e21874531427785f240ec01240d5a05e076c1eb8bb301aa1d8a0dac1b504ee2abc55f883114f909de33781b5836a018413b85df117e2db20dac277036a263a13bc2f10b3e09dc2be81b505fa22fc6268b7685fb00841dd8017071e198c5fa93d511150bc60da8061127629c467e8a4684ef0bf497c82f105fa15f413b42fd802e06d417889650b3e15f4228892b081250a2178c01700c2294ca2489f085770bc40eb422b8d2e196411285e4836b01840da8b7f14ce2db44188aee836b06d417e88e1027e02242c081e500c2005c29d822b05760cec1cd914506e90e6e5b8883115e90cee00b826910622c6215dc01700c200840da81e505fa022429d822b0b3a23840b08155027e198c2c08a530d86298c52382bb075603bc8a2865904ea0f5440180b9142e204483c82f306ba1b942af855d0ec60cec2ee8cce845729c45c18b2315fa076c8a283ab19ca09d41e9822b142d0bf60da8061002e0bf458e8b7f14ce2d8c5b68aef07660f5c0ed8541219e09d45bc880f0eda0bcca1b841085fb151c15cc69f14b908ce2cf81d703aa04fc0c094c9057106d61cd81b505fa005c15e8b37044a0d84760823323b649249e2439b8afa06d417e82bd0736238409f944906eb0dd450b439ba892156218cc59f299250a20dac6f305fa0eac0308017063251242c081b516f215045b143198d7228b20dac0890b3e06d447081d5027e06040c7817d007207a43928727205e1f1c0ff85b701a61c0a17ec061002e294c2cf8a0d16462c741eb8547081e2c5215ed145190652e4044909a836b2384044946903aa04d40da40ff8f3e3392010c0ff00422a7a07fc0ff004201843ef8a5a829b167c22b40ff9696008601082bd01fe0ea40a683c90b3e05043e7877928fa0faa0a6c791128d05062bf85b7099e252a07fc14100420bf424e863901fe022418c9145029a0e6c548414d8afe1a5c24f841081ff18e424e857f05fa050415e802101fe05345528697093e10c4546414d8afe0ea42cf84cb0b6e1f3c3bc814c8c73005c0108a88893b0bf40a08021002e2a142c0849d01120c645558697093e4514547449d8042050407f8aa30a8e2aaa17ec14100420bf431c849d157118e60b288e0893b0af417e808903aa060480c87330a76201474a892085fb050401082bd093a0bf42bf859f0c722a9c26585b70a8e1f3c559877903320e5c54946398282008415e82fd0752167c31c86c10332150454646c18a8214ec552449d802e0ea415e859f004205045428aad0c7214ec547819915550c660b28d05193e454c20e80b903210af63378021857a0c643878020863300840a082bd0792167c8678bc7093a1b7440182cf097a40bc80c82030302034c0ea812900fa179a15ec0210d82018415e40ff82ca13a42ca915280430504010831926a61a3c378801700c203fc1e485810e164f82378c02102820de418cc141002e018401080ff0e122db41e4869705ba209a07fc58101fe0c641bcc1651a0a454c01e80b9122e06443894319949e298437888090eb61a5c1d282dd044a0dac18c83790e3903fe49b80ff14c91c3e4638d27178d0086010850d02821c3c0b2849c80432dc4286871113160b8401047118a1a167c0a0870f074a005c0cc8b330c722c62286c0610e321432387c6f30fbe2dc429d8b6c8e170b84a0b4709802e2c62379c0610d8512768678803205e1272378d0cf171a2354527402189520082370c3d707a62b7a337c0611475)))) (q (q (ReplayFast.packedGroup 6 0xbaca3e81650fae02941d782390792076c73a83eb0ee21dcc34c80e71299054e00285a5075e054a0a0c3af003a0a240a0823905360af63778afc85370ebc00e828907920b8c9b94239879216941f080d905b608e4052902326ad05060ca801d051216941d7814085130074148828912b10a463778996851323044c7423981b2310c16d874b03131bac32741318b0e1a5c2488493047221b200ec01d148e0074098829103b6169414483bb197a2bf457784e50dea48ec31584110e8a062435992370e661cd46298705096214aa144cadd003b0a4400e8289077629c437a923b11760af452a428994b60076098829103b603641e9801d07761bd491d828908220bcc91b873328e232fc55f4289877648ec3a68155027e491c65e83d301b2169405e925f05f207540c082050e6610441448cbf16fd0a261798759075e1a5c950401d82620364144947d05d60a6c9768a9f0cc600745a5429ba8fa2a7c5a882750d2e33445a54289a12e2d6c5a88b4b0b0e0e72098c93b12b2076c14883af12fa0eec37a923b0512265c1f7813104ea1d5c4b84289877648ec3a68155248e32f42d280bd131e497c27282f903aa060414d828905a10a6e144898c85230014536800515f200141488cbd16b10a4613480a9000a0f4c06c85a5051e1bac6728803205e20441028523188e2e12134c005132906560028af882a726540a0c005051e1bac6214131997e250a054c00516f901560028b84804300145ac401d8cb24cdc72f4017832a410c2ae9079058e0752007c381041900160988005001e00844db400f80aa005c00e87e2800b054c02a8141001e0a4426485990152001402a85b309ba09a477f87c50f8e2044a17815c852300844ac415380420a440a989b6852301540a08021293201542cc84a90b6e1f142d984dd18fe2bbc2ea8ae8804301540a08677001e16cc26e84a90a91003e098829100aa0504007801f0b32160414d8a3700422dda14dc0550282265a148c29102a627aa148c0550282003c1be801e815301540a080a882a701540a940a980aa02a414d869481530154306874715fa02a4306426980aa12a461f4153a12e005a038c98f05c22ad2007c055001e01c400b40a98b02199c02ac05504d202a400281528513076c144426985aa1bac02a8d311191015616a826900aa0cf43758071135a0a443f14269917a015445b80a904d234a446c42d581520d1a126c6eb257102a605485508297052c51640a980aa1bac12683bb012a51ac91d88c91892153416a88bd01521f8a16ac27d05d10936375824d00aa22dc2a682d5276e0ee43df88bc85ab23242cf8055116e15349a787330e4e0cdc46c42d1997e25b20ffd0a3144e02ac557410b821648e40ff426f80b206b212dd11b1ca607ca11bc3c103ba0a8c01d823703e2176c19040b187b648aa02ac25b00aa02c41a3425b8606096c2a886eb001e236404a82e512ee198c3d388850422048408d86b484b7210c02ac055137d08ae5298657151101ee168825a80ab1bb403d85510dd609bc91d838305ea4ae41a388c9049a15341ec82c50b322afc112805503020d4c98f92431d2d015611283d3063208ac20280551d8109be2a8826f0dd60254172834719f60a4629d840484df09bc2a688c901523122137c83f0a9a1cac624425b844a09d41e682f306c20a4436d875481530d84054422b87a607641008307299502a61e980a883d7445421b81e780c6048a03dc9bf0dd615441dd92b1197a48ec03d88d907161604202940b0dda10445918abf05e60d841d5822a83a7165497641b583b2205440887a8834f14a407f4141803a04c40da859b028226dc2db87c5102239944f540c18ee6172200ec01701820b941dc83f5078600742c1859b03a6069c04488e103aa04fc0c082010e6640bc39387c503ce0d142db41a783a6030400b82e50772166c1fa83c30b660b1400e858309ae19cc2db83fd034e1f1c069825b04d1074e00b80c105ca0ee433b93ad0b3600742c180e503d6238419d813f0b6e074c3e341eb8b660cec26b8f2c83a7201439383b5105607b432a80a523d1039645d8a46818303040728b5a81830394060801d0b060f5c18a418d86d62c8a083c8af0e6503f613781070d4d039606083c9003a0634072867301120f2400e80fd03a60dac16b8268831b167c00e85830b69039616781d28183030452d80c101ca0734044800520e22b745ad8b55165619c415e40e58b66135c16a867715ba1bdc4169010818303040f580e5031a0734002801d074e0b3ca5e83f707d6053c3b8881104532bbc7328b7e831b0b3c114859b031908a60e694bc831b158c044801d0b06005ca5483f7097a04fc0e78193031a4c2410f841d0f1e0492072c01d059e160c2d984d70ce608a407283c70b3652a2114c56305e107ae2cd801d0b06291c1e387e914c50396572854715dd030600e80c10606001407240c1803a0304072ca5b0b06291c45d8a7106762fa2060c0e5011241c406081cd16962d6c16a801d15ba058c1148671102a206438384b516a9030604480c1003a1f1c393901b027e2382072c01d03ca005c02d80e50b66135c33982f081cb0ccc98180e509e207aa178c6771e5a227c2a088c482c71a8456f83cd165903961999301260616c42b182f10abe15bc2788381071a03940b1821f28ed08a62cd8ccd0dca) (ReplayFast.packedGroup 6 0x2c8c2c785ab06750c5e4b286eb069232b418b8b0f068e28321a4c0051642007c00b8a0d06920d4e37a8b0e869325943758346844f089c58c43479632089c562433d800a2c842c8833d14a633c487a83e705020d161388b0e867b001459086f5000a2c842c885a909e628340db86eb161e09c41e483a70b5a13a4591858f0677085c65487251a410cde19b8005164203bc4b24337800a2c842c98b23161e1bac6658a8912be2b12190c0051642161c2df8b190f660c4c25e84d5090a202c58a8793182d0c663e68b1c862b0c5418c824f1d6a14847e743199efe148475743159d563d5a183c6ef16a10c0629b8b4285ff026c087944285f30f2c3778bba81df164c82580ee821316340568108840f1b5c36c820685eb360c48042f186e20da44b442e1874e45b49e042df8702479a16dc05d08750b561c682790ebd0b460028d8d1d3607540df80ae8583164c69a41318b1e07640984271800a00bc04f86f707fe20a477c40ff800a28d2017c0ff15ea2e0c3778b1f05aa00ba0e6cacf281d06361d38a530b1e085c41540ff84e206341688b771646121407f86eb0b8a4c4c26a8b7f0a7a2daa07fc5a10cee073459f82f306be2bf42d78311074e0764a138b7f0b22199467884bd16d610dc215823f01fe08f43b88f8f0f32499c16084b685a3073416886ef074e0b6c0e68ae901f22cca16dc58f0b4607342d781d9034e2b444d8835f05e6173c40a8819090a509c0c087670e0e2bbc8c785250cca034c25e84b685ab20743bc80fe85a3168c2d781d916322c04562858f0ce212143358273162a32dc58e418d84e20b44538818d15fa0f241d382d726490b4613886ef05a20b6c53182d515d10b6e16882db148e0f2c89b8e6485b716342d183cb074e076489b8c4706d617241538c650df61dc4249852685ab24cc34c877085a3294c14ecb19158a1bbc45381d9036e03cc0014271853a28c40e68a37141a285c50286ef05ae09c214eca31053a27c2163c6ef146d0a765138a05146e1bbc51b827f8b1616940ed8263890a399440a881910361d9c383873904c502ce2c780b3219e1964242880b101a1e4c39684a51ad207b2131c5a3063a19c407084ba8263053c2728ce5100620343b5872d0262496a0facaaf15522a5439e8a7c83c7078c2c98017003e449425e804d01de25942d685c10dd6234414484db03ea0894053898b12e224ec4c7848504c60d7c17981db0d2e203c38e876d04fe4bc2112d14508da52e20f1c005132a03be00b801f01de16b42c985c10dd601340388b4b26962a7a077c00500e2013454e8b49044a03bc0f14289802e0a2400f4071802e007c1498593009a01c4144d30305124c02038c04d002e007c14985ad0b261704375912509b607d4038829c83eb013400b801f03ba4d4c0fa92ed1a0a10741c490c70a150a7651d90c914c501c61d483c90f1a4dc41f58071157e214c5444293800a155211bc2ff0d4d08960028a9d044a2c32077c005153a0b7c4bd404d802e007c10d8615000a3e0c00b801f043650dc461888907820774375804d07e208dc077805b052641e42af855d053a066c45081d4853b17cc35d839f056a14bc3438bc90da10a4e46181dd017a0a74180829281df005c00f821b1186222465682c701dd0136002821b002e007c3d388c311120f045cb838d05aa138416880bd0df20644637867705260754364805d009a01bc57142d59186222407782d5017a49ec8f442d591120f044618b9701de0e3446542d1a4fa47a2163c0ed0d250b0e7748ed304b23bc215ecb2d16220dec5a9429383220094077853503aa10cc21c421b802e007c44b80a90b26449410d8013002a03bc26d40a9800a02a2147cb290a7a2c920f1d1411a7e0a4a0c9c005051d039e0028abc802f064c96f8017158a064c96f801701ce0a341dd92d107b2078c5298277997e2c02073c1930b264b7c00b81e304ee326407386eb12ca33f4544427783c6064c96f8017057a0b0c13b82c7149621bc52742c7906a32fc57f42c3857a078c0c992df002e0b0c377883519fa28e2161d2df15021dbc5834277857a078c0c992df002e086c8118897212e02f400a82770586294429e8a4c858720d4584853d16090af60c992df002e25920f1c19325be005c5914193800a005c0b381e304d1059e0028b2082a700140f1401d8b4a310a00bc01d002e48f4146859302a6059c64c80e70dd651f40c9816515ae2bc41388aca82cf054c00b8593003a48f464c86eb19ca26cc4014153802e164c00e828d247a054c15e816719321baca3e819302ca2dfc1388b3682cf0af40a9801d002e164c146923d19321baca3e8166857b007400b828d057a064c0b28b50857b005c2c9801d19321bac0a9828d19ca200c4088a9f0cee51f4175866305864b6432c897f07de3efa14dd18f041a0a261c0928e8327164c2d787d710aa0fb20a9c01d01ce005a054c5551329005e002801d03ca09a42aa828f197a1bac00b8a1700aa0c3440a880519ca02a2073d19b0436408c05e84db002a064c250401d81ce00740a98a470472425c49d8a3b25b2298a0a9c0e7003a08e40a98a4684731bbc5384153803a039c07f8773100a33945334141800a29b2073c0e7028200741f083af212e51f415e83c907d61dc4817869901ba4352073c3af003a054c11c8291028200740a9909707c2)) (q (ReplayFast.packedGroup 6 0xc641e98a7c8633039c11582fb003a2ae40c281b713f61bd42d281fb29960ec409f8ab5080e1a8c0d7832f0daa48cc0fb422b957216940738319153e1bd41dd833724762afc4d48a950a7e1acc55a8823061208aa18ccab90676005c4d48abf06320f245ef902f0ee21bbc4668847082231ac115433b81ce2ae455f833b0b8a0cdc26a89a90a8a2aa219dc6eb0d590cde0738ab9002e164c2e285c109aa159c0e98aa90a7a2ad20fac1f5157d0bee4fd81470626039c51d8337157e0f5c2d582fb15720614a6542fb957e4ad437582fa866f27ec07383131476051c18181b702f22ad4a14853f0a961c943948ab9155240bc3ad8337152a0bcc1b18d0a866f1afc55f940f030245544c38321929e11b4892431381ce27ec1898aaf0b1a0c8418c8ab51572152c9858aa9157e322426a86a1153e17143758c76864316bc0a3925512aa1bac54f8abf06da234a189c9fb062616bc4fd92690632007c9858ab5152a1a5c179836306350c6629f8ab486272afc6068a9e85771bd4698429d821e0aea146d3ab0eba426212fc6c917ad089e00b8615003d085e9308992841337ec0e38e2081eb365c70880f51c9107de0fb81c9038e35da0fbcd7f038a39ca0f8c8b914c505460a889fa83df06140c38a54831b07bc146818d0f56027c42541ef83de0636146818d04d107be1dd81f103de08240fb855d27b6046492b41f183e2085c8d641f183e202e405f88f7051a094410b93db0aba46bc09a915b044e047c42542278cee00141c48663109d085e0f88111109507c61ed83bb03e207dc2ae93db041a038c00881611a6d08261ed828d0776197c0f781f103ee157482193db041a038c10a825f0066027c09641ef877602fc05c85fb041106360c680f309ba19dc0028f2c831b130c19e41678cee00147a241099e3e12b472340eb8d06412204ec475006e109203ac4ad1e4501c622c90770cf100760b3801d14a616bc03a8b1f00e2164404e896521ea2b1492a84d516321bac5918671162a1904732409d958a059c038801d14a616bc9348b0f07524954375829d164501c603a8b1f163a01c429f89c080eb059c03a839d09e601c44e0809d141a03ac0bc8149031a2c3c0b3801d14a63304069807500e2270473b926f0392259458c8095059e04220c6c09d141a0074529930b160201c44e083c506ce336c3778b22813b0cdc03ac0711382059c00e8a530b5e06345068593051a449410b8b1d013a07bc0898b15011a0baca3e896500ea362a10bc167003a294c0c68a0d051a2c3c03889c126162c042c986eb09e6085c4668773100a1ecc1e0902307da23cc05e889b1921085e0b38593003a294c2d78ccb0641063659186eb003a294c0b3930b16020f441a980711382059c1b3840d19b60c643b94071803a294c0b3818d12ca085c07580710dd6089c5878b23158a0a7629484c4844f0cec038c071163a00745298227161e32b458f84e502ce0f6c0c68965042e28340ec85870b8a12f458c80ad1646168c96883b9062631f2113c167003a294c0c68965042e28345918ac50dde089a10bc28d01dd01c600e8a5302ce01c4989418d82ce007452985af031a2c740389254831b059c00e8a530b5e085c506818d0e01085e2c38217161e0ea40b3801d14a648f45808ac5079a07640f2827126062c8c06985a70dde19c458c8e65090a205470b8727100a1d9c9cb8967208d085e43e8166803b08ac5068277161e0f241d3838f0dd60a7458f839f163a0ec44e0821712ca007456243b18b4a0614434439f871e09dc591822b053a2c7c2d286eb161e0f2450688a709e601c44e0818517be4db43998739100a206c4159047254e192c33d85fd0f790e7695a8b1c871f0e3c4b28277161e08ac506839d0e661c9c9bc8b18873b0e3c4b2827726de2c3a1cdc6ef05f50e3e0b3838f13820e6c58f85c509aa151458a439b9382059c95a8b1d02ce171426a854b16290e3e13b8b0f045628340ed816704e24ad458e8b190b520e6c63384f91a761cec1c7439b8e4a40bc1c7d0d1158909de0b3827710fa2592002c0052889027e002809e815f00140574389800a50121bec0051a310dee00291be86eb00142a9435d800a134a1a4c0050a9d0d1e0028b80868b00144f4433d800a2dd218bc005167909de59183d7045628348b287330e4e2bcc58c422b800a0c5c590859324c22c8c58f822b04ee1bbc587427796462c7c18b83bb04ed08ae18b8b23278e2c0411592bb161d0c5e19d8b0f04572c8c18b80051642164c6658b2303f62b14338822a866f00145f78b2084ef48ec13b8ac485f70f5c2d587cd102a1ccc62382010d5224c214ec005164216b450686eb161e2c8c14e8b1d0b2213a465482fa853b28341d3829d138230bc49e8ac4853b0a7418bc965106a2b1214ec29d1419085e0c6833b068906360028b21031a294c37a8336831b0014590859300e22c74678814516d22c52038c071067a056465e833714a501c627981b70dd6229c4b2831714a601c400f85a5002e283419d8b0f07920e9c0c68b230b1e224410b8bf70d5e1aac823890f25910cee00286f5164101c6002831714a62c842c884f3036e1bac45385ad09d201c45878cbd16462834075858f0b560f5c4a08ca90e661c94346820080e300142748b210b5a0c5c52989650b2213cc0db86eb07c20f240388a0d074e) (q (ReplayFast.packedGroup 6 0x3a457440c1867a067435f94b9129e4514892846d0861026619e809910fa03041138a2681830cf404c887d02e21fb41679101097a1bd406080d512aa4ad45318b7106762ba206ac33d0dea00741d78b6d029e50a434b8e770e521cbc18d875b101e2ccc18f886d2476088c32a83b9173e4dfc55740999696030400e83af16ee0f2c37783e90ee21dcc4028ce516da02645139097155e078c1bc819916e209dc599409996962ddc37780c1003a0f2c1d783e90ee620146728b6d0ee240bc46b833d03b207942c782f911a61ddc15382330f9a00ac0a1830f16662dc41388741247a168c0b88099050a1934531934f01a903060608243867a4b7c51387ed0dea440443e8b77059e34c425e817114c62ba42d583372389030619e92df144e2d2c5bb86ef0b920ba40608b6d04862ccc91e81f514c50ba62c783cb0dde17243bb87730d1e201410b40c18dd618cc0608b76852349845b8426985ae2ba2121cb4b144e0d94119c26904860b3c19e83a718ae1a8c62a858f16e209dc392823305c605c2134c33d0b220f141d383e50ee209dc5b884e91756090e00e82f3048609a45314277902240bc19e906b14c64c4c375830d16ed09a619e8b7719260e6c5b84243878a0cf498986eb16ee44dc1cb830d0ee61f345b8423796aa14f45a8423389aa23840448d74842f0bd436a41eda5be02ba0a5c14b003905fe1e5892882e305fc4be829102e21dc440888f9132d05c64cb817f12fa0ea413483cb27d20fa4167817112e20d9c1cb8919003a4b7c4958959134251f20b8c17f12fa0ea41e583e902e224ec134923d09dd05fe0b8893b04d20f6c0bf85cd003905fe0b8893b031a24ac1ed826925a225541dc898f129649744c5417183da2464134817f0dea085c4958171256a263c4c582e904ee25c20b8c26903da24640bf86f5042e24ac0b88993046616444c5898f04ee51e44b842339326169413481ed123205fc37a8217125644042e089970ace0f5c11982370302532c09f81d70a2601648f2423782fe09a437a81ed1232085c49581d1027e08ec392902f066908ce134817f0dea07b448c85a5042e24ac0b881db131e50a4272872f176a262a10bc593002e085a0f6c17103da264c119897d0522211a119c99703da264c0b883d7046624ac2c794c6846707b44c98171077608cc375923b12e20bcc1b183ef21f908ce1348d2b12e207de1dd84cc83db05c413485ad03da25f40fb897106c608dc49585930e9a04fc121823324d2263a121c96304d108de0fb897103060f3c0b88147299616ac4cb41f783da25f413485ad02e20c0c1ec89970b560f5c0fb86eb0d7e1c0436986cf1256181c0a394cb030244c411b41f784d207b44be86f504d216b40b886bf0e021b3c495868f283d07b613485ad02e20f24148840b103e1dc44c784e91952265a0b8c01d02e205fe4be89970dde19844ac417182e209a437a83b7247625c44cb895902fe32fc4c9417f84d21bd40fb92c3071a0e2c3f683b703f649842b0817f03ae4fbc1948035210a3d740c8417f84d207dc0cd92df1256163c1da8959030207ec09f8219048607b40bf8724848709a437a92610ac24b0c1c680a51eb907de48c818103f60e3c1c48993035e20ec203851c82e3265c1eb85ab04d21bd41ce891904860e244c981f712561d340b8851c83ef532c09f8149131e1a8c19785170d9e1b540fb861708ea36da121c183030a25c41218992873b265c1eb85ab04d21bd41db92c324764b7c1c5897112560744885813f131e532c8d182e913150e3e354899707ae16ac0c0940f0e72206c1f786e88713265ca0787330e4e0f5c2d582690dea16b4380892b299630bc09f898f07071a8c98d4335a1a2256213bd23b07b24ae41c183b917d609dc92e81a285d316b4656926f0e0224ec49589970b5625643f681db0b5a17042af926f0b8a0cd4279823d0bba0ba4773872b077209dc968838b26c60e2476f86db1dc60e3c76b812f1716075a1c7c58509fe13d4247840287130a9434188851b0a084218dc2f306c20c6a1b5c58f18ed0d4e7f5844f1ba50c4e98183330232157c87a415982b2158c62b802e82c30c442d785930bce05843c78ba485f73dec3ed422b8b5e32da0fac2f70ee2172c3b941a381ce2ae41158a3b0b5e07d491e83dd157e26a41898a9f0796068c377885d13f640d453e8539155d068e073923d13520c4c54f801d06da0bec29f8ab503460baca3e8ee885f7039c91e89a905f60072189c0e70dea06346988313003907d654a822b14762ae407381f513f606343c18a9f0dd62afc1d484e7061a007440e92df0ef24e3c4d441f581ce08ac51d81f5153e330437a887d0b8a034c4a584bd155e02b4967885a83eb07d43938773074e2a541b28663284a3c0c18cc6ef1bad07d61158a3b15722abc11d813f07c2079454a80e70b5e2bcc4588a7d03ea2ad40a489a9258e0b9c41741f581ce199426a81f484572ae407381db0b4a08ac4fd8319153e0f241a989a9030a52bc17d8733003a1c9c9e08ab50b1e532c2c886a3027e14542718767090a2aba1a9c22b13f60c6454f83a706a62afc1b58cfb156a1bbc53e8c63127a189a1b5ca9f01ce0074017836b2746252a1a9c2e7063308ac4fd8ab901ce21f44a58319135244043f684bd059e29f419dc5a5268e0cde5b0873300da1c9c31081d68633) (ReplayFast.packedGroup 6 0x7e404c88fd000606245118a0508261e9c8a288eb142d06260fc809902fb0c8c1d383eb0ee61c9c3be8c66800706dc5338aef11ce28b40ed800316fd001e16782e501d2037c06a928304e20c4c003931f0312075c0ea813502fa00fc6d04189859e0b9407480df01aa4a0c1388313034e001e00e80070aae007400384470dfa075a081c0d52506037c07482e5059e1bac0c48271003a16b418992610abe07a40ce819b008a040c2978db9000e111c90c8da0800f2d8c52e80071445040e37590a5213e178c2eb86a7020507a60e785330a6251a48bf418981d2037c17288fd060206240d3826681ab0b941ff80d483c708f495f8ed481ab0b9401081950752027c16780d5135607e418b834701f201520f0c3a926b506461f587710ee640bc3938190834f48340ea41918792526c0f480a5027e07f40924189a78a447498f9219088d05ae56e8a5b02d62d520abca5b0b5202642428a1f0b1a2d5456e8b5b02ae06243d0416b96b632fc59541578132287c56e8a5b16b62d540ec858d04c5050e3c7918e81bf03a40a1816b013e07540c08165027e0b940ab84bd09aa037c04c801d032200bc19192b50dd6078453881a7148d07860f085ab26da19c4a658a0483c328dc22e8afc83232d6c56e8a5b0ce2169c24280e1207a0c720abc14302d6027c2c8816505ca449c87a85c504e21bac04c8a5b16aa2d6c13f8adc828703a40eb40dfa47a0f9c06f815915ba2d0c5aa8b5b0e7a2caa09cc39904f503a6074811502360484044808300fa08dc3448603027208d409dc59109da513a09cc08900fa04e4600868301d60adc108413981d2045408d8121046e1a24301813b02ae022410e808305ca108409c943704e203ec5a08b450a7a2d1a09cc089023603a408a8121046e1a24301813b026a04e40ab821d0286078401741438236045409080e9046e1a24301813b026a463c17280890272055c09f8143057a06440f0c5ad114506460fa8b4305fa2d54335828e8277046c08a812101d208dc344860303c2020c17281e303a208cc0c7813b07be00ec6a6811501d2048404482e5043a046c0e88083046e1a240c88271044508de2b091a084670b5487a88f104a1088e11b8b4283eb29645a68ad5168e32fc59341e5929e44920f1c1d105520a7c044814300b6045408d808305ca07942b085650d12180c12881e283cb0aa414f80890286016c07481150236048417290f50b7e15a42b686890c06078e0c7813b23c5050e074812125d103a617283ff013e020c17282cf01aa26ac39f8317004206541a38055075203e206ac14100424ca40ca40ab84f202ec051848b0c21026619e80ab16962ddc06a83b701322dc406f8a630dea48ec5998cbf15d1037e06a80ab16960aec19e409981aa02ac5a5833d01320aec531409996ee037c59983d1067a16b406a80ab1696026405785ab03061bd43808a2710d603a4a6540df81aa2ddc0558b4b013202bc19e930b14c60f5c2d586f503ee1afc51383850d9e060435194cb02922db206ac33d013202bc06a80ab169606043f88a63030a2dc42d681831666037c35f86d30f76253c29982990d9e181c2b9946c81bf02ac5a586f5067903560558b4b067a1bd45bb80d514c616ac1eb801d01562d2c04c80af067a037c2e88a270776503c39a876105222ddc0558b4b013202bc26f923b1665037e5bb85ab07ae0264057833d0b261644513891d2995035600e833d01562d2c0c68a270b5e0264057926916da1a5c29f831b16e24c2c59940ab8286007406f8a2701560c245b640ab813202bc06a80aa82872ba406a8b71013202bc1b683a316ee168c377837e81ab2ddc06a80df144e026405783cb0dde0c2400e8ae90a52102a06acb6d013202bc0a186eb103e2ddc00e80d5166623343b888111225035606081710e3e03520a1c33d01be289c06081710f06078a06fc099015e037c00e8c0d16ed037e060817102861c9481780df26de298a06fc1430e4e1dcc06f8099015e1c7c5998b770dde10320a1c0df013202bc19e823b278203a609f838316d9037e060817116ee037c04c80af181a0074060817107961bbc2c78c33155e0ef45b883a707d63d7c3b986b308ca2cca060c099015e0cf45bb85a701d2298c57480c1144e1e0c94186eb155e39941d282d312c220740698779041e438c41c867c81832ddc19e80e914c62ba433880c109aa2d7c2d38099015e0e9c2a5854516da2dc42c8930b12c6214459940e981d22dda060cb77067a03042c890f514c603a6377866115d1030604c80af067a2db406085ad015503065bb8099015e0cf42338a2727821c9440885c515d21bac73240ab8a7e2dc204cc1e5169602ac04c8b32815702ac00e81e502860cf496f80c101d1079605582430039050e0b8833d1696050c1118b3282872d2c04cc365013103560a18a6281570c0c06a833d16960c0c0f28b33247a0f6453187ed10fa4b440fb82cf02e20ee45bb8a27155e198c06683d70b1e02640558e11060a25dc1418e0283cb0d8404c40d5803a07d40f28a2701320d7c06a8b3283eb0cf40b881f5044748f40f1c1e314c507d6599835f013107961f0801d03ca09c404c835f01822cca0f1cb77028720d457440e9944e2d2c1d3833d16ee48f453183d704e21bbc0fa826907d503560608b71067a48f45318b7703ee005c5a59283155e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a418b817103261bac186881501fe07641498167059e03820b3c0a9062e4eb49e983b902cd05ee0b881930dd602a418b93c702810386021817103261bac002834701520c5c02a830d10321d3c467404380aa00141a380a9062e02dc02186eb0312065404f8d3101c1010e0ca80b7000a0d1c02a80a9062e010c07385eb07b6038665f8140808702a418b8055000a0d1c1598098800b065400280d3260603840a0400582f60b3c0c48005008506263758188808706440a08cad008506467ef805482f70154002817b195a05040c8817103261bac7ef419180aa16ac0ed80a9062e0f440c886eb012a000c11e80e7287209d41d987510e9e1d0c39c88191a460cfc374419180aa16ac054831725921fd440c881b01ce1d3c39c80030592348c33b83391f4d05ee002805500420a4c37b83ff02e219dc2d389611f82000c0734167803a05ec073414b831a0082054c0a9028206440a540a9832a02a407f80550322059c00e8677000a3994782942f102902a60cd818d0151066e05b8167013e01541ee8191003a2e5c1628195000a03fc2d380e707aa06d4373419182ce1bac0c98171013e062604a83fe82cf054c0b8818907fe054c0b881890dee059a0a5c14b00a9062602a824d032a0edc17b8189028206342f880fe8313395c00180e70a0a2014867809882fb06fc74d414b8cc2065209bc137015d04e692a8178826f05e403b41038206022414e812a8093012476391ab1d8104ce24b8813233a0d72098c7171be6010498d4125803a051c0a541218b261dec94f411f838e3bf208dd1350b8104561d286ef177e0fa2038c4ff00e1035e1de8003110e08b406b82ac8207022426a812c81d33acc0df8dbe81ab0354230845f0892376a06ac98308c6113c7fc400385ca000c05bc005008719dc37b83ff1e89000e05b85af008603a494182e5059e04641b880f90006495441e82e10fb1000e04c804305ca04640748371016e03e400180d481f30f1c1e58afc81ab0b9408c82cf0dd60dcc3b988050e4e1dc4408928301aa231407c858b271628dc3478c6719b604fc28b822881f30b9408c9283059e162c9c5868f0ce228144d88787064a007206ac805023203542c5938b0d1e37cc1148cdb0f29035651b87cd19b62dfa05bc04301d24a0c17282cf023203941b880f90dd60dcc3b8902f295e23142d680b709aa32dc0888ca901aa28da05bc0e900860b9408c8371113e01e40818d8d023602dc34180eb12b9040e0908d8c81f303a4021800301321714090811f09aa227c03c8d671b1e126c22c8d9701d6365206ac323074e0f943b88773205e1c9c9e08a6721a22bba05bc003012f03ec04c4075892a0262021c677000603a478a807500863cb4090813280873c14646827d0086366412b8ee1257e01941a5834f217a00ec88e404381e6046c08a804280eb000c33b8f1501d209f47518f0501e606f46cc81210236045479680439c26392c0168497012e02dc38a878110263cd4840807480074a0c00180d50206010c3328b8b243643a40bc813701f1046617e8b5a8087046433b85ad0206035402180e92506049409980e5118a06146be81c91d3504960208003035e240c10a91170a1e04941de82f705460caa08cc6770b5a040c02180e9022a335413688df01ca23140c28e3509663a72088c55f23dd040e0818caf023204448f581030da22754108411981aa04440818037022a03a430985c7224a09b408c836f0039046677f8e3f095a3bf2088c10301aa415c08886a30d99044601b85c70b7e159c28a86cc820701dc07440d589aa42ac08f812101d24a0c00180d5000e2e2c02086fd1cce142421185910bb2182436a86eb0b72016c09c82b5070e0ef42bc81750036123206ac4d52156047c09080e92506000c08188010842108c2c8861301aa17042b3851517b61f4407cc3bd065503562108591100242ac37585b900b601dc28491170272338a021c00303be16bc021811f023213543fb820b041e42ac1c680d507ba0a8440085911a6e13a43284043808616bc07486650222183c07c80bb01c603543fb41118d9a109c081c04100ed03e607480f90206178207cc0e901f2040e020803700ed03e630986090c1e010c3688231048215c48c7811101a9010e30b80430b8e43d2074c003015d037e4a989c5137903561c0937a80970b440e081c91af9001e4c381c5037635f2001c0d5000613542e286eb046e4a0c06f80e905ca001c18880990d22012c00e827116a2287c5aa85a10261012e470804b03aa04d410c878f043e1a22003c0d5000613542e286eb2506037c07482e5059e001c5028a4715ba2bbc1d383230b120642003c0e901aa07540c0800309aa171437582e5000e296c5ad83d30b52038410286712749001e06a800309aa171437582cf265242cc2948a70800703a406f80d501320b940018b511686104c9418a1f15ba001c3d39145165608f407c801d11fa3b5a07cc14f01f23a1c6bd90c108c63a2a07cc6fd1dad001e06f82e50446000e06a928301be03a4167810300062bbc51683c703ae04fc0f04003800603540be8311086e48f40c483a701d2037c04c800711fa040c0cd8ae5165e2dac07c8b66833719dc209853d118a0d4a0bec18901d2040c04c82cf02f9062600180d5250628c429e8a228007001c08180d52506037c07482cf01e6) (ReplayFast.packedGroup 6 0x364215cc2b91b290a4690e815f0259073e08781ce851f0a3c2dd82930521090e0ce82318d7e253a114c6a328dd087611482311e22087478f4231848608c478642299e3a3c3c1148f2884ff411c4158d5d0fc909f613f824d04f90af628185230a3e3ada081c3b52701037e06f89c502050ae61268d8e856b364410f8d8e802f005c00f42b3836a4b3c00242ad850e068a145c28500820a2a077c0ef0009062e0c5827684eb1e8c13a42a989aa0012148c2911e21074e02a81d2854f4454342812a854316b42c885c109d24c6c28986130d8a065463a82a082fb05f46c642a188460d6c32e8194853f22147e9911c853b0c8429a4299871a1a6c16f4285850a3c7c10f8f108527093410c8f0e852305dc794428f9e36093479c42858466093478642839c86087c7204213806e10842c8944e822316b4088821303c909fe7d7821f1f6509f61198faa847308e452d427b848a4a4213cc43f0c8509de21f837484eb10fc1ae4273887e0d42134c43f0831099e21f834884c710fc216402388b6008a126c4590045091625f802284871154011424188c2008a11ec545004508d622780228467113401142318896008a116c449004508a62228022843f110c011421d8882008a10dc4630045086622f80228077322401d413388aa04ca10bd21d05f505860aa8160840f0f8413840c7821e031a077c0f301dd058ea5e8162813b182404e41a18b4609ca001c003034108161038b1283fb164c3eb80330f8107a63ea911682ef114c01140f196a20074a248a1e81d324e40788176815702ac07441e385ce000c17641cd8a96008a0d5c5c5000903de6eb81cd03e103d609a81ab0d7e443201dc1350dea00ec07a81cb040a508c48593f081eb03d407b86f5087a1b4a07ac6f50da900ee21f8ab103d200ec88084710dea1fb47a986c7048a06dc55881e3293e43ec1528da901da05c407a81fd1ace366c6c7802d09fa126c1bd41fd8c5638fc12b8e3a83c7091455883f3110900ee32386c70dea08140fe86bf069a092401d81e30fa900ee1ec813502ea0edc5f2832b262a0a9401d82158cee15dc85341fd840a1bd40fe82bb035e0e542c885c308e21362102c18d0c2a07dc0d741fd82f21e742c8868083eb35cc6b6824b1add07a632293350dea1b3c9108ab11109046e2d6811a83c734c44aa813683c3131c01141d3a156524c9c285070d4a108c32e904480d3001431e80690b5a42320e7c35700ed06d617181b4837738cc0dd8e36836b0b6456e41a780b24ecc3fc81ac833710dc91f81d5282906560eb8077015d04560e781148327003400a809081570724055419181ca061446240f180360054078418987f61204011418794b606145aa40ab83823602012c03500ba44540c383bd011e02448fb80ab0049061e21c8035222a420492890232156061c2eb85e3094d061e2c884e90f7631c4289417f838e07247428cd51b3d05ee215802282cf169c03d407980f2008a0acc2312579035623f80d5004505262238022828f104c011c0d70045048635f82f70da63494a4090da82275134a2c40d7800a440414084da81831bd4002402380462d0a05ace3d02423a62017c87d0009008e5b5802318462b92011c171029202d401180c1090a12f444f80d7005e275a06bc3cb2606034c29b8e16816b00145b3814714ba035c05781590a6e02d45b140d7828e2974017c00515ca030429b892d1cca2aa406b881525061c9c11d8a2280470f8418081130046001408881670b222eac0e9802e82cf044c0118b6716c60ae405ac4e50b46001491e8b2f113e19dc060830d090a322c6298814804700142d680b5224e044451180c10666008c52e411393ae044c0a4ca5d028f24bc5724113879600142d7866516c6323c00e853f16ce4c2c3d58b2f0ba6288a03dc3670dde0f2c1d4836b00f503e6089912681af16bc09f81491446051c07c8367165e0f7432f820d206a067c07180251552087c06b801c82934a0c55440f98a6e04fc1d48aa901f24a0c00183e914461dcc0a493510eee2d8c85590ea804718745548b6316d65124654801d0e4a200c0118ba31056029432a80fa82a7157c9fd41418b5a16f208ac007015d040e1b48afe82034a0c10d40ff816a0012073d125000903860808170816f0f2c08a40b182220012054c5bf0009027e2d6800480330bdc1ec801880f71ddc66d940302fe0a9c33d864b0d621ee202ac4d5020500862718bb4800b008404f80e701520c5c002834500f605041e781db05e60654a3887332732015204fc055000a027c37580a9062e0d1403d814103060f3c0ed802106c60bcc9b6940f0e661cd43b083af06861d0415f8194813f02a418b8005068a01ec0a08183079e02dc0108303032605c404f85a90ba203fc3c2908880f7008405b818d01fe0eb40ec80a9062e02c4375819302e22f14073807b032902c602a80b7031a03fc0ca8e65102a1c9c010800510ae0d12010c021000a0d14054831706d202c474d81950152078c18b40b1800a0d1405483170302060c0c3814101620d1a010c01d00420ea40a980e1068d054e0a9817100420ea40548317000a0d141b380550dee0ffc60f88cd02821dcc3d5880501fe411c2c7868f042d03860548317000a0d14010836700aa0ffc35985a302fd010e07382d3032900160ca8055000a0d1c021801702f6)) (q (ReplayFast.packedGroup 6 0x1fdc0024281a4c2001212bd2550009094e91e800484a30a040024249a5060012122d18f000909063f6800484771f5c0024229a3360012113d1270009088e2e38004842b43d4002420fa2020012102c591000908062d7800483f7170400241f78b7200120f6c5930009077e122809882f705dc7e140258112020c01281df02f63bf20efc02501120b4c0ef811d03ee382c0fd82851e1a03ac18081ec83f73bb465781f984d63c7a0fbc083011215ac16982b50466087c0fb8caf2156097476341f7850a0a0c3ff84b31e29077e00282d30cca0a440d0c1a11e3a087c78741a1845a05dc786409781d6025a012d081000a022404182d3004a171433285bf0dd60a441474025800a0b4c2b5909b004a4382071c0e302f708cc10f8efb23623c020a7c14f1e3a086478f414f845a08cc7944145829e16a40a2414f83f60f840bd8c670e4a053c8178811281e302c3f98191259105ee0fd813f027700140db9119032a09bc3ea813a829f1c9481794af1705051600283a7079216441508963027e319c3928727205e1dcc10081c1111d03e600285910a2102ce3f7800480070014059822b000603e4059c00516b616bc5a88119016602bc8218b2b028a33c42bd85930132287c348848503b206845aa4145844600142d780b3015e410c5958b51028a07e41998a1f003a157c2c482f30d2e053c1b089631c5102ce0028b5116b62b742d3817b16aa02cc26a91250b8a02642c986eb090a287c73281d909ed02ce0bd8b55036e02ca0bdc51b05a103e60028b55045603e411e80ae81f300141158b5b0b462b741ea85af208619945958099097a1acc08c817b090a1e5a059c003015e07345a84003800a2b745ad83d50b5e077c2c89127256a13a407c8963097a051c50f81190132194424183b51c2e02cc0698003153d079e01e93088073001401c8357026a069c89391250b26435a0f0c7fb1b410726117801e831b1be40c641bd9d36148477e41b1800a0f04943414988fa05220c6d023000905ce18a826504963ac20b6c63502c3427c169805d03cd052e02c812282173b4c77482571b15040616b82f4807b0b4c01b803c81c7445477e400b80160024018855a81b302b46fe40a5820202bc07180f307760634052867701ca237c3d78d98814b00149238101015e029416780e301e6063437a861522021c0400f84bd0b2e061406c86750215036606c93f3268d04be6be81c102f9040600280f3044d038e00280f301c6089c05740e38c2a07dc0db818d035e037e03681c902f9034630786cc818b0b1c50f40c383c205c205fcec5043205dc7b040bd80c2180a05cc241045a05dc6e540b58dfa108c164841a80cb13ac1ec89550dea0edc35182f717ca101c114817310761b5419586bd1a7a1d4c8f98065042a092201ec03d025901e61e3836d0e4101ae03c8d871b2a09846c5404da5be0132032d363040900ae2c48e65102a20149c594750bfa20743bc87270b4e0e9c0ec882104762e8c1f5802b09f61d9c2438489090a196c0358bac80af0cbc097819480874c7c43d400f831a010c00281010b5e164c14481610fae0fb405f80b904a2003a021c005008602bc160815b02da015c16987ab0f1e050c05b81a705ca04aa02bc0430582056c42e83bf248202bc0c680570186031437c80bd00ca463c06992cb01be3ba46c581bd0169019602b818d00ca034406fc1b505e23b541298d8c81a3015c02740c58186015c057818d28fa013e77481c91b15010e057818d008603cc0da8005009e030c0e48ee881870634176404f81e6015c0c681b51b16037c43b82ee80870344021804f0009010e02180d1031a030c06282ca818700142c980d1106e030ca08829b220606c4107839122120fb2061c2fd0009010e0b880d10186038c03680bf008620dc88d829e81c7034407180c3009e010e021814a809f030c88d80bf0b2620dc027829e81c702bc0c6800500ae038c43b80df9b1a0dc406f40e3800a015c3318bf51b2d03460c680d1000a408ca3e80e3000a408c068818d05970bbc1c940e3800a408c0688057015e06340da82ef20c5034600292830fae164c2d78ba501c649041c082cb0066198c12d830526160344442430585a60a1c94181a2809f013c08e820f231e19fc1f6429b8b2616bc14d43038f06001202bc05700b22ac461287d680af16bc8c7820d00ae0e0472e43018936026217ed28302e106b6064944d03590ad611a8233043e362c7788caf1dd50a564388e00804b10e42eb811d05a60094918427b85a604b20f6cf13043e3c820d2c2b5004608d478641998332373411a8fe68333008c10f8dd8828f1bac2dd8788816f164c6658ab910fa2d5405b87eb013202943f981a515e902de00e859319962ae45c1814710fa2d541b680b70131051e2c98ccb03da279c55c801d028e06649768cbd167602640528b550fe60d7c32c90cf05ba0a520a3c9e716f2161c0f6801d0d2e164c6658ab907560b4c3f687f30dbe202c3c980550b0e026432c814704f50bee95a800485f3420477e42f587521bbc65542e989320262173c067221a01da08fc11f1cf50b9626a823c85c30b84119821b1bb901162d687fb008a1f72170cde7046a400a16cc6c90a5d05560aa87d685ab476c919815924610b4e01781e285a32d4429f8b548593176424642c5953e196404c42bf8466) (q (ReplayFast.packedGroup 6 0xaa43248609004a048c90381a4804b0aa4324860705a6025c302860b0c1246248408117055203ac04b82d300ca064c0128dc7055900960fe93f100de009207fcadd148e2bd44a88aee81c325bc0ca409781c2025c08e82a9034a48340ea804b015d038e123828281c3025c08e82a90045033e0a381fa812f0aa416980cf023a025c08e82a9242a0b4c0678d95046a3c7a067d14d0bb22e742eb91772156487484f8435013e0bec274814703ba0e1c1cc82af019d0336154807c817f105c33140bd99aa278401980bb87ba067c20040b98faa437204ec7d50229008e15c821b00463c4204bc21b057d02361c0829880e31b240594051813e0814046404581720662020c2d3222217b409540358c5605c2012c13d15dd000604e803500020114028824d0082009477f80751e05009631f8479085e027c054851b036e00940388e7d0396096476d82312755009604f804101fe009428d81b704ee1ec4841881304d6099403a8e111d9202f47794051808a00d40008041013a146c0db80511df63c4c2fa82770f6a1f8413c82590c363b5c8cf8f1480a3011401a8001013a0a4a022c09d008a3c44840809f006a00040d580b105b1011604f8035000206ac058805104be027c0128045271203b40b8862b1c8d0116022809f0082009428d81b72442083c0f18171036a3ef47dc80971f75011604f80a904860104058804525d6026424a8f3280a300d4000809d013e0094028908101863ca2028c1ab0162027c29786c9050900d604e809f00b2017404082f50abe07ec05d8284800302740db8001010e00cc01a80511d223a3c840824d1d25014628d805100e23bea028c2f91e0100d60008087086200d402887fb21020842047c0c10da5014601a8ec3010e10c40288bed04963b62028c0870515000604f8025011e11b423b80011e3e027478681b70a3602740e58051033a027c012808f0bf201c413b87b50fc2096474493ab0c3209e2028cfc31f9e01c47484001813a027c012808f08ee11b40db81d1019a488402880bf00023bf205fc09f004a02fc047405180a23fa4300900680a317e42fb8fec8003146c76c82591fd23ae48038051067213f413b818b0f6200048418272819b027c012808f08da11dc06680e11f9e092c05f8f8c81c311b405f8265049e3dfa066c46d08ee3da47ab82591e9e02fe1128542813b027c012809d044e188c8f2409da436027c0128d2f1d86027404f80251a5e3bf204ec09d013e009469782651e3d024e16680a3012502f615180cc812f025c69640bb8d9214d204bd07504ed022604c84c302e1020e1d3920a8083039c1138083008202c40448189039608c404b80e70106089c02080890312072c11886832756300405d82b3058502ee04f80bd031102260d5866301061b240f281cb01120a94155812d01c102260d586c903ca067404181cb0162011444240838356020c3658089017502f6012817081772f8c0588097808a0842044c0830356089c36281d701a2027c0128c0100521edc15981708107020c0eb81d1044e034404f80250162238c0d5832f011200d4368852d1841022604f80888107075c04f81ab0162020c044c6c9210214ba041c22701ce06ac0eb80d10dd60a3c0eb81d1044e034423c852d0da24bcc2f44041808242b203ec065029206540ea896f06b6175c23d90f70519019603e8089004a159c2ae809f086e019404b82490536096c04180bb05a2059410940bb85a609f405f825d02a9020e044807d004a027c21b8065010646c40d0409785a602f405d809700fa0224012809f086e157416980e3040d025e657809682ab0554116817a82ab3f1410f8fcc812f02f404b82d30177090408c4097804a027c04b8065035601f4044843701060b4c05d8155045a05dc7d541559f62087c7d640bb8d9602ea05ec065004a027c05e80890ffe01f421b80832362077c7fd821f1fe102ee103815501760ef4196415585ba068a05ec06500fa0224012809f086e19dc0aa4097812e019403e8089004a027c21b855d0ace19dc05e8155041e2eac103811882ab055410c82331ff50556802822d201902f604b82d300ca04a40d58025013e08042ae856704821b24365919717560bc410381cb06b205aa04bc2d300ca01f40448025013e10dc14880970509019601285690aba019408e8083011215ac0aa80bc80cb019401281f729a201f4044809f086e08042ae82d302ae09c4071c1d30509019601281f729a2020c044856b013e08042b487ff01461924318862d00ca05ac16980e300de00a44cd8af50d662b42051c60702d21b3a032c11d010602242b5919506b2028c0c78602800b0194002415582aa0012026c04d0009051e0a38004808b011400240b7816e001217ec7eb00090a3e147800485430a8400242f7a9a6001214ec29d00090bd63ee80048427084c00242f3a36a00120e9c1d3000900ee01d800483fb07f400241a7834e0012088c11100090bc64a280048237046c002415382a60012098c131000904e609c800482830504002405580aa00120f2c1e500090bb6643800485cb255400242bb8576001216bc4670009050e0a18004846f08dc002422b845600120abc15700090b06160800485a3218400242cb8e020012164cc8900090b1e5d08004856b1fc4002429f9982001214dd2df00090a2692080048507) (ReplayFast.packedGroup 6 0x2760488009013a02840668efe8143004c042805300120284115822921ad0286009808500fe014c004910d013e0b5c07a80b2813b027405040cd8012071c73e40ad80123bfa050c0091b25027602980af013a002474f806d00120b4c095812d06ae070a04ec1bf0123014c057408d80120b4c7778eeb092e3812043cf291e22125c707408180aa02ba018c10502650036006803103f901f60dd81c7038238ba02dc20100b50196057807302e1015e18a805704ca09647548f4e80af015c0b9824b0a423e3202bcf690a423ab201bcd2f08d200dc0298090809b0edc0904041837e3a62019d21b00ad00060ea8001010e0194020803323ae1b2414e81c8806701f4354806500aa00cc0f680170536013435f825b05de150c87040338082074409f806500661bac0b8809901024334392872710221dcc04682e30105023602a8a5b188e2d6a041c3a701064fb4538408180aa287c51b888313e101f60328001053a07443689221003e08bc236910f01124baa000c07d0852000488a407d80ca136c020807d0d92028410e407d80ca044404e801e806701941228201041a0e0401981ed009a4a3a019c24505fe094c02086eb00aa00cc0f19179011205c404c81b500fa0a74364808d015a12145028bff146d01f612282ff03a20804106825300f900ce0e8803326be091203ec07d0101023670f8e1d04b23862040d17900aa078c0408159011a0e0416f83771cc21a0c91094b6811b0b548704081a2f201540f1808d037101f600f804122221b2411740619e4e148475340418046018402a81d10356078c00f804113aa01f423b8db880fb1b5491090e080c3000414084290d15010602086d280ab083c120805500ca369c060805500c211dc2398081247608fc066807d0da9033602a93b700ca03b401a81b71c8e38c41be8e4080c3015403284da80ab07540eb8053041e00ec26d405385a60154009405180c205f402881b7223200cc06680530a3606f446e806a80a73a6c067847708da3c0477e80530c3e0382066d11900c205f402881b7019e00cc23b84731df613f478391d900fb4884108406182fa0144004807f0162018404f8531210210bc1698ee91e020adc12a8ed480c305f4030800900d60142030c67711c900be028817d040a0344004822700d63a6c88c81ab00fe0854279802f00c203340718efd221e01f2071c02900a61894070c2630f16428413340cd9dfe1bac8478efd09563c145f38f030132061c518849910f23192035ce9b037a148c840826d0199018674d8009044e08dc102806b044206f4291857500c103460be8051019e11b40de82f7003d033e0448efe819b218c014405182fa08f400981b7019a014400f40cd82fa057c012817d002606dc0aa805d22ae4462065c1251bf1030e1838b7e816700f405940bd96fe28dc66d8b5a8177381c7808eff02663bea05bc2d301a242b47ac8939024d02d61e293e68143004c01b815f0846175c11382db003e004c05882130186217c5cc409d81860af204bc417019608ea03ec35900f307bc59d818314d5011602287f280d702dc00f405b87ba02ec1064045815e061411c4027803a0494a3380f0804b002426d40138026009c88a80250012053a020d111045d00960098caf004900f62749338804f004c012815f0012089a009c025001200f413d8027002646c406a4027840a4872012c00905a600940d580b1004e0114095827b0082027c364853306ae0652013c00903424204012c009043a06ac00986eb051d008e00481aa8027002416980a9013e0a9a004c02300120aa4009803720ce108a009c0250012004c15482d30046033405790ab00d5008e01180e1004b002415487fe8047004c00440158d0644f2009c097055205b2004c25100260094011807d013a033405782a900121bac00a82fb047a2d5200ac2a905a6085c0af8f7b058a0b82009c025004601f404e80cd015e0aa400486eb04a20b4c00982fb042e057c7bd831905c1004e11e87f28013027400482d305520094011807d019a02bc855803700d5002604b82d3004a0274011807d0012009c15490ab0846108440085d9040a0ac414380131476080453e801501421e3c27680ce802b038c037401385a60aa404e90ab012e2004158828704a22a7c2108025004601f406680af00260a2417e83a1003a01e453e401384a22a7c04c82a9028a27ea004c0cd015e0aa404b80090842004c27485090276002400a82d302861e3c0a540138552002421082050026108c30982d30a2a42ac02d80bd03ee02d4642823318f502f679c8ef904c23b4204ec02300fa0094070407d812e0aa40b04023804618ec154909b0bae009403e80bd01c2107c4b78423058e00dc04e40e185520a1205ec2a90046426c012863b0bae02f420f8284817b0aa484d807d058e038410282010552045c10580bd034e00342118cfe80470b4c0758023022e01ba011c0250bae0aa401180e181c20522011c09705a6175c15481eb004a0aa4011841f12de0a82075c02505a603ac032869c81d7026405780eb15ea094456e83710bae0aa40e68aef02622bf434786a307961bbc2c588ed003a0b743b48a7d04922812075c2a90479009601286310c5a18bc15482d301d6045c03280af00de073411e8aef058e2bd2075c0250bae0aa407082a90c5e0692012c2d3012e)))) (q (q (ReplayFast.packedGroup 6 0x80401181af007606b491d92b901320ee485180ca8047005400d81f7012a029416784bd0102015410085972232037c0bc83b707f214fc1e192a914cd006e1078015800605c4100801514b629c400bcc23148d0056001801b029a027c00a8017003e080401a90d5205e1ce43b8881b004605747ef811901060b3c00e947c80470024011801b800605c4001820101ba027c00a80170cee03b400d883d1c95006e01380030402037433b80ed0035009e0018201029a165c06e82030e661c9c9bc8098803b40bc3b8873310ea041c00e402387ae000c00a809f002e03141da93810131006e08c8e4a802b008c00d801500d202bc04f82010aba159c013911504da11b4431851319aa0d64001809f040200a2013c015015e027c10082e70095008e00a80af013e18bc840908d00ce012a00dc0150036009c011801b00560054057809f00ee066ca0a908d211e011a015c015015e027c10082c102b6255c0258027813e009a00dc0030046005403480af013e080400d82c102b6255c0259115210209b4236886306b200a604480791d3d006e0018023002a02bc04f801f040200a43ea90d7003500a60258069013e4454840846d223201ac19381b2804702bc01581792232008c00a809f00ce00a2015c0af005601dc001801500ba0034045402b8046005404f889b005342342f185d70d4d008e00a809f004600a444d908d211e011c21b4029802a02bc04f855d082e07cc0148007004f4454840826d08da218c3684023815e027c10081792232006e0098076802b000c00a809f003e008c0fb80610036009c05740238006005404f8023003d006e0018015013e007c00d8003004702245cc401b80060054057809f003e15742b380df005e31b400d91c308e608f200dc003015e005488c802b013e007c0fb80612846006ca2180228057000c0fb809f003e005405780df223201841008567183205bc0228d7d047a11dc8ec80f900ad008e001809f040203140b88099008a036200ac015004600ac00181f7040202bc04f801f0aba159c01681e90d46470c36a8471047900b6001809f0402159c179807708e602e2015c0230402005404f87d5015e00b43519117005500b6001809f0402159c1788cd501121b8a011c201002a027c3ea80af21ae008c015c0030402027c280811f07c600ac0e384ad1c7d00ae2568e308047000c04f81f7015e007c01180278a7e030a00ac015004e080404f87d50aba1f2c0148417295a00440f1810a8053000c04f8201123d009e001809f004e02bc11e801e804f005405780770ace306404f82010faa52b447f88848047027c100817f1e150056001809f040215743ea8cd504de006c04b4013800650741374011836a00260b880038022004c015802300121b240148053015e01fc85e846f002a009c00182d3005a335402f811f00de147c57a402d80a60044009802b00460024057846f0d92005401388df045e2312004c013005600b40048469013a4f0c009802b005a0024234809d006212ac0fc4031813a0b4c2558eec80130b4c01580f3001200cc018810f1dd63bc40998e048013009c00482d3013a443c37f40318022009c01980310d06459a018c02b0066043c01684ab1c163c7c0188f0c80670b4c008800902522194024402d8022005479a8011002a3c14169826b1de900ae015801100120b4c0958d93005a018c6c884ab1b32470406a402d80060024169812b12d604b2013c009013e0b5c113800300a60b4c016812b004e03a408a402d8026002405881ab005a11bc038402d80221a0c8c48009044e000c05b82d301e602648708865011a021c13580ba805700ac03680268057014c06f80ae8023024401580df00220244097802b8022009e0568090802300b40098009013200ac008847508de19dc6798c07095e016a008c02b002600b401b8469021200b40158013006e11a40088e43095619dc7254011802200b40158013006e11a4004802701ce12b412a8ed904c2201c8f5921b13aa42ea013c01300fe00dc04c8053015e002416482d3005a04a40428003040a088c2eb9067004e0adc03780fe804f08140f6801308d2014c057800903561bac05882f5007200cc01340378056026401b8f33092a3c4201bc009002611e4015809900fe004401b825523fe3b7a01bc49504aa47fc76b402b80260b4c004802d025201fc0088053013a3cac01b846f1e1e3ca412a8edb221e1fec07382310d7e00e40148341005500b604c80090026043c07d8469013a00b425586771e761264709402d9e42126470540118012004c16980f31dde3bcc0088ef1008211d42378eeb092a17fc03a8e3d021e3814016826904ea1e0203ac2d31dda00242568eee80830b4c004812b025a362c0488041038a0d5c73a401185a6004c02980090c7e01d4095812d1b16026c1aa80af008207140088e7480eb0b4c77980091dde004c03f807b1dda00dc03a8eea80f70b4c77980091dde12b471e810f05d2381202dc4951c9100ae73c80751cf9000e050800903561bac02d8053015e004c16480b302c608ac079800300f600ac50b8367020101ee59f8367017900ae01585a7166e239c03d40b3940a2bf444c8ad102ce000a02dc0130012197c02d930b010a079a056c00905a604ac0e7812c81430024114403d807a0bd204ec009013a3a7c04881c10159) (ReplayFast.packedGroup 5 0x4c00380af0306104200dc7e70011004e00180090022001c057800f01da19dc009915511be03940c887e68027005400481ed0152009400380af002211b40254011802a000c00481ed015200940078005030200442368059002604d466a818d0036198c0104013802a000c004800f0022001c0f680a9004a11b40c08005036208ec00980230036008617587fd1de5006e00a8dd701ee07c42d386a903b6503c04c82c70a5e1cec0108e948023002400380af000a00440f1804e802f001400d8b5b0012005c00d801d056600a404c401b803600b40028027013100b600280990012213456e401b8012006c6118a04803b000c044401b800a287a00bc30b003a006c0048005002e296a00dc00903b20f5ca1d80db076a1ccc7ef8cf5082a1c9c402866d0cd20024823867b0035007651b800500122d6c53883c922ca1e348178abf0ee200741678082805724240044029802a002401483c3052e24d481a402980124e0c51b402780120f2c00893828003065c00040238006247a00dcaf304fd004e0f680be801b0894218400b80160032003c05501dd001600a80c104ae0054001800701821b5400282cb00aa004ca0a8b8b244214640f081488027020403b8003000a015400993b522e20a7a009c00300aa020415a80128033000c01a4013a0b600d403e400781ae0204003807708ee083a003c0150006035c06080810596015401d94150a320224003846b0155001e00a800301ae00ec15a80070182020402a82cb282a14640048645000a426401e803f265601cc00182b5006a07d2003c0150006030406b803b0102015416594150a320ad4002801f03de35f406b803b01be0202002c0c1000a1afc04780a30d9e001c02686490c5e0b1c07e4007802a001406086bf011e001c0d480a30d9e0f6400c82ed02a6004c35380430661006606080050d7e023c235811a802742f469240078a6a05042358092800b004c00a80030036001404080c1059601540648019184a044c00340138182328400a80030036001404080c10596008c09f801f0cc6004c14a81711bae05440f88c0b0e661c9c86680988047005400d8005010203041658003003e198c009820903e206146fb81c71bfd004e001801280370054001808107b203041658055053e0b9415d83f9026e04e41dc80c70196004e0ff8170800b0204002807700aa004a002c01500aa1f5406082cb03d2001486b40158006027c00f800302e20054040823d0006006c0fb8015010201542ae8567012a029401180272232037c0178c6d08e619748e1941d02e9009e00a808100aa00ec01640238006005400d81f7012a029404f808100aa)) (q (ReplayFast.packedGroup 3 0x9404c801d0002006c004872701a600643b991cf004e128a003c00500161bac5ad85a7003a026456e811900461c343cd82390e4e0c0c00b80c4800302bc002801f0016000411c8007018a1bac0d5800d01320ed400780a700410006000801e804f0e9c05a40258dde00aa001c00300c900266758008800f001c00440238972002200fc003003d00869c0800880374de4004401795e6002200ad1650011004e0868008802300540fd400f8012026452d8b5b07ae040a005c009002e004c0088007015e003c002800b14b610441b380508017002400b8007015e004406f80211afa006c0048003000e002c9f140218012) (q (ReplayFast.packedGroup 1 0x31406181d90006005c04c40038baa1c92000c01d000e00040db800500161bac0128009018a0c0c11c80190646005439b871b0006004a004c00b003e) (ReplayFast.packedGroup 0 0xb0dd600440028001001607b42bd82050132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33703 : (runProg 6 (evenMask 217) (s33703,get4 s33703 0) p33703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h62 h80 h87 h92 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33703 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,Z7775,(R u1 Z5 1)⟩,⟨(R Z747 u16 16),(R Z5108 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6098,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6927,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z176,(R Z4314 u87 87),Z176,Z176⟩,⟨Z1101,Z5432,Z1101,Z1101⟩,⟨(R Z1870 u108 108),(R (R Z6318 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2908 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z365,(R (R (R Z4720 u56 56) u120 120) u127 127),Z365,Z365⟩,⟨Z1304,(R (R Z5594 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u44 Z2152 44),(R Z6498 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3324,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z512,(R Z4859 u102 102),Z512,Z512⟩,⟨(R u93 Z1484 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6771,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3635,(R Z7582 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3995 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5147 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u102 102),Z6134,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6987 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4419 u87 87) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1132,(R Z5463 u127 127),Z1132,Z1132⟩,⟨Z1947,(R Z6358 u92 92),Z1947,Z1947⟩,⟨(R u124 Z2987 124),(R (R Z7302 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z398,Z4755,Z398,Z398⟩,⟨Z1341,(R (R Z5643 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2198 44),Z6540,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3417,(R (R Z7456 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z551,Z4931,Z551,Z551⟩,⟨Z1500,Z5980,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6793,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3688,Z7629,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4087 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5228 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1819,Z6198,Z1819,Z1819⟩,⟨(R u20 Z2644 20),(R (R Z7072 u16 16) u80 80),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z285,(R (R Z4538 u56 56) u120 120),Z285,Z285⟩,⟨Z1164,(R Z5509 u87 87),Z1164,Z1164⟩,⟨(R u39 Z2032 39),Z6410,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3041,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3041,Z3041⟩⟩,⟨⟨Z460,Z4800,Z460,Z460⟩,⟨Z1380,(R Z5708 u102 102),Z1380,Z1380⟩,⟨(R u44 Z2247 44),Z6588,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3521,(R (R Z7483 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4987 u56 56) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1534 93),Z6018,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6833 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3741,Z7684,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4187 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1002 20),(R Z5278 u102 102),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u44 Z1836 44),(R (R Z6293 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7119 u92 92),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4620 u102 102) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1215,(R Z5544 u87 87),Z1215,Z1215⟩,⟨(R (R Z2082 u102 102) u120 120),Z6454,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7419 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z496,Z4828,Z496,Z496⟩,⟨(R u20 Z1415 20),Z5768,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2315 109),Z6680,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3575,Z7525,Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5036,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z6056,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6855,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3799,(R Z7724 u92 92),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,Z7787,(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z5120,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z4331,Z185,Z185⟩,⟨Z1108,(R (R Z5439 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6330 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2933 113),Z7218,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4737 u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1311,Z5601,Z1311,Z1311⟩,⟨Z2171,(R Z6510 u92 92),Z2171,Z2171⟩,⟨Z3337,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z531,(R Z4869 u102 102),Z531,Z531⟩,⟨(R u93 Z1488 93),Z5956,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3644,Z7592,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4015 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z898 20),(R (R Z5164 u102 102) u127 127),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1765,Z6146,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z7022,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z256,(R (R Z4454 u56 56) u120 120),Z256,Z256⟩,⟨Z1136,(R (R Z5469 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u39 Z1981 39),Z6366,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2999,Z7307,Z2999,Z2999⟩⟩,⟨⟨(R Z403 u80 80),Z4761,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1354 u92 92),Z5656,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2209,Z6552,Z2209,Z2209⟩,⟨Z3454,(R (R Z7462 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z558,(R (R Z4962 u56 56) u120 120),Z558,Z558⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5988 u92 92),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6803,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3710,(R Z7642 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4119 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z990 20),(R (R Z5234 u87 87) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u44 Z1823 44),Z6212,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7077 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4555 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1171,(R (R Z5523 u87 87) u102 102),Z1171,Z1171⟩,⟨(R u39 Z2039 39),Z6420,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3083 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z472,Z4806,Z472,Z472⟩,⟨Z1386,(R Z5720 u102 102),Z1386,Z1386⟩,⟨(R u44 Z2255 44),Z6608,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3531,(R (R Z7487 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u44 Z585 44),Z4995,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1556 29),Z6026,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2492 49),(R Z6838 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3761,(R Z7694 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4199 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1006 20),(R Z5297 u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1848,(R (R Z6300 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u39 Z2801 39),Z7147,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4658 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R (R Z5555 u56 56) u87 87) u102 102) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R u109 Z2110 109),Z6462,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3237 u61 61),(R (R (R Z7423 u16 16) u80 80) u92 92),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z500,Z4838,Z500,Z500⟩,⟨(R u20 Z1421 20),(R (R Z5779 u56 56) u120 120),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2319 109),Z6726,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3594,Z7533,Z3594,Z3594⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5047 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1629 u16 16),Z6064,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2515 113),Z6874,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3817,Z7735,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7814,(R u65 Z23 65)⟩,⟨Z776,(R Z5129 u102 102),Z776,Z776⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4354 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1117,Z5447,Z1117,Z1117⟩,⟨Z1931,(R (R Z6340 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u62 Z2952 62),(R Z7239 u92 92),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z382,Z4741,Z382,Z382⟩,⟨Z1321,(R Z5607 u127 127),Z1321,Z1321⟩,⟨(R Z2183 u108 108),(R Z6520 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3355,(R (R Z7447 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z542,(R Z4888 u127 127),Z542,Z542⟩,⟨(R u93 Z1492 93),Z5964,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3672,Z7602,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4034 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u84 84),(R (R Z5179 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,Z6156,Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z265,(R Z4479 u102 102),Z265,Z265⟩,⟨Z1144,(R (R Z5480 u102 102) u127 127),Z1144,Z1144⟩,⟨(R u39 Z1989 39),Z6384,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z3017,Z7326,Z3017,Z3017⟩⟩,⟨⟨(R u1 Z408 1),Z4772,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R Z5674 u102 102),Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z6564,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3460,(R (R Z7467 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z562,(R (R Z4970 u87 87) u102 102),Z562,Z562⟩,⟨(R u29 Z1508 29),Z5996,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z6810,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3726,Z7652,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4155 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z994 20),Z5240,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1828,Z6228,Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z7084 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4595 u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u20 Z1202 20),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2048,Z6430,Z2048,Z2048⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7410 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z481,(R Z4814 u87 87),Z481,Z481⟩,⟨Z1406,(R (R Z5734 u56 56) u120 120),Z1406,Z1406⟩,⟨(R (R u44 Z2266 44) u60 60),Z6624,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3542,Z7495,Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5003 u102 102),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1566 29),Z6034,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z6843,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3767,(R Z7700 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4219 u102 102),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z1010 20),(R (R (R Z5309 u56 56) u120 120) u127 127),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1856,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1856,Z1856⟩,⟨(R u39 Z2807 39),(R (R Z7173 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z4679 u56 56) u120 120),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1254,(R (R Z5571 u87 87) u127 127),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6474,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3274,(R (R Z7428 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z504,(R (R Z4845 u56 56) u120 120),Z504,Z504⟩,⟨(R u20 Z1430 20),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2323 109),Z6736,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3614,Z7558,Z3614,Z3614⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5069 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1641,Z6078,Z1641,Z1641⟩,⟨(R u113 Z2519 113),Z6893,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3843,Z7744,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5137 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R Z6126 u92 92),Z1735,Z1735⟩,⟨Z2575,Z6959,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4405 u56 56) u87 87) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1121,Z5457,Z1121,Z1121⟩,⟨Z1940,Z6350,Z1940,Z1940⟩,⟨(R Z2970 u60 60),(R (R Z7295 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z389,(R (R Z4747 u56 56) u120 120),Z389,Z389⟩,⟨Z1329,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1329,Z1329⟩,⟨(R Z2188 u108 108),(R Z6530 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3393,(R (R Z7451 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z546,Z4906,Z546,Z546⟩,⟨(R u93 Z1496 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3680,Z7623,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4051,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,Z5209,Z934,Z934⟩,⟨(R Z1814 u103 103),Z6180,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z275,(R Z4519 u102 102),Z275,Z275⟩,⟨Z1154,(R (R Z5495 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u39 Z2001 39),Z6402,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z3029 124),Z7364,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4777,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R Z5692 u127 127),Z1368,Z1368⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,⟨Z3465,(R (R Z7478 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z568,(R (R Z4978 u87 87) u127 127),Z568,Z568⟩,⟨(R u93 Z1528 93),Z6010,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,Z6817,Z2469,Z2469⟩,⟨Z3733,Z7661,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4168,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z998 20),(R Z5259 u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u44 Z1832 44),Z6256,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 Z2754 62),Z7103,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z308,(R (R (R Z4606 u56 56) u102 102) u120 120),Z308,Z308⟩,⟨(R u20 Z1207 20),(R Z5536 u87 87),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6440,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z489,(R (R (R Z4822 u56 56) u87 87) u120 120),Z489,Z489⟩,⟨(R Z1410 u92 92),(R (R Z5743 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2303 45),Z6664,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3564,(R Z7516 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5020 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),Z6048,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6848,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3793,(R Z7707 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4239 u56 56) u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1076 93),(R (R Z5422 u87 87) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u108 108),(R (R Z6313 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R Z7192 u16 16) u80 80),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z357,(R (R Z4695 u56 56) u120 120),Z357,Z357⟩,⟨(R u93 Z1286 93),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2140 44),Z6484,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3317,(R (R Z7433 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z508,Z4852,Z508,Z508⟩,⟨(R u29 Z1473 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3619,(R Z7567 u92 92),Z3619,Z3619⟩⟩,⟨⟨Z722,Z5096,Z722,Z722⟩,⟨(R (R Z1655 u80 80) u92 92),Z6086,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3855,Z7770,Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,Z7782,(R u1 Z7 1)⟩,⟨(R Z748 u16 16),(R Z5109 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z178,(R Z4315 u87 87),Z178,Z178⟩,⟨Z1102,Z5433,Z1102,Z1102⟩,⟨Z1871,(R (R Z6320 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2921 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,Z4733,Z366,Z366⟩,⟨Z1307,(R Z5597 u127 127),Z1307,Z1307⟩,⟨Z2156,(R Z6500 u92 92),Z2156,Z2156⟩,⟨Z3325,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z518,Z4861,Z518,Z518⟩,⟨(R u93 Z1485 93),(R (R (R Z5859 u56 56) u120 120) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6776,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3637,(R Z7583 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R (R Z5153 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1761 u102 102),Z6136,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2586 49),(R Z6989 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z244,Z4431,Z244,Z244⟩,⟨Z1133,(R Z5464 u102 102),Z1133,Z1133⟩,⟨Z1948,(R Z6360 u92 92),Z1948,Z1948⟩,⟨(R u124 Z2988 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4756,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1343,(R (R (R Z5649 u56 56) u120 120) u127 127),Z1343,Z1343⟩,⟨(R u44 Z2199 44),Z6546,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3430,(R (R Z7457 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z555,(R (R Z4933 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1501 29),Z5982,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),(R Z6795 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3691,Z7631,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4106 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5229 u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u44 Z1820 44),Z6200,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7073 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z287,(R (R Z4539 u56 56) u120 120),Z287,Z287⟩,⟨Z1167,(R (R Z5512 u87 87) u102 102),Z1167,Z1167⟩,⟨(R u39 Z2034 39),Z6412,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z3051 u127 127),(R (R Z7402 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z465,Z4801,Z465,Z465⟩,⟨Z1381,(R (R Z5713 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u44 Z2249 44),Z6592,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3524,(R (R Z7484 u16 16) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z579,(R Z4990 u127 127),Z579,Z579⟩,⟨Z1553,Z6020,Z1553,Z1553⟩,⟨(R Z2485 u80 80),(R Z6834 u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3756,(R Z7688 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4195,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1003 20),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1838 44),(R (R Z6294 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7124 u92 92),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z328,Z4651,Z328,Z328⟩,⟨(R u20 Z1218 20),(R Z5546 u87 87),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2083,Z6456,Z2083,Z2083⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7420 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z497,Z4831,Z497,Z497⟩,⟨Z1416,(R (R Z5770 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u109 Z2316 109),Z6704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3589,Z7526,Z3589,Z3589⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5038 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1624,(R Z6058 u92 92),Z1624,Z1624⟩,⟨(R u113 Z2512 113),Z6857,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3811,(R Z7726 u92 92),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,Z7795,(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z5121,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6112 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4334 u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1111,(R Z5442 u127 127),Z1111,Z1111⟩,⟨(R u109 Z1917 109),(R (R Z6333 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2934 113),Z7221,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4738,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1315,Z5602,Z1315,Z1315⟩,⟨Z2179,(R Z6512 u92 92),Z2179,Z2179⟩,⟨Z3339,(R (R (R Z7443 u16 16) u80 80) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z536,(R (R (R Z4872 u56 56) u102 102) u120 120),Z536,Z536⟩,⟨(R u93 Z1489 93),Z5958,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6781 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3647,Z7593,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4016 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z5172,Z908,Z908⟩,⟨(R u39 Z1770 39),Z6148,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2602 113),Z7027,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,(R (R Z4455 u56 56) u120 120),Z261,Z261⟩,⟨Z1140,(R Z5474 u102 102),Z1140,Z1140⟩,⟨(R u39 Z1983 39),Z6368,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3011,(R Z7309 u92 92),Z3011,Z3011⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4764 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1355 u92 92),(R (R Z5659 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2215,Z6554,Z2215,Z2215⟩,⟨Z3455,(R (R Z7463 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z559,(R Z4965 u127 127),Z559,Z559⟩,⟨(R u29 Z1505 29),Z5990,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z6805,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3718,Z7643,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4123,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z991 20),Z5236,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1824,Z6216,Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4575 u56 56) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1172,(R Z5525 u87 87),Z1172,Z1172⟩,⟨Z2041,Z6426,Z2041,Z2041⟩,⟨(R u124 Z3089 124),(R (R Z7407 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z475,(R (R Z4809 u56 56) u120 120),Z475,Z475⟩,⟨Z1400,(R (R (R Z5721 u56 56) u102 102) u120 120),Z1400,Z1400⟩,⟨(R u44 Z2257 44),Z6610,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3533,(R (R Z7488 u16 16) u80 80),Z3533,Z3533⟩⟩,⟨⟨Z593,Z4996,Z593,Z593⟩,⟨(R u29 Z1557 29),Z6028,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),Z6839,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3762,(R Z7696 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z139,Z4203,Z139,Z139⟩,⟨(R u20 Z1007 20),(R (R Z5299 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1850,(R (R Z6302 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2802,Z7158,Z2802,Z2802⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z4659 u56 56) u120 120),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z5558 u87 87) u102 102) u127 127),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u109 Z2115 109),Z6464,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3264,(R (R Z7424 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z501,Z4839,Z501,Z501⟩,⟨(R u20 Z1424 20),(R (R (R Z5785 u56 56) u120 120) u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2320 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3595,Z7536,Z3595,Z3595⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5053 u56 56) u120 120) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1630 u16 16),Z6066,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2516 113),Z6875,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3823,Z7737,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,Z7833,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5131,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4355 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1118,Z5448,Z1118,Z1118⟩,⟨Z1934,(R (R Z6342 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u62 Z2953 62),(R Z7242 u92 92),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z383,(R Z4742 u102 102),Z383,Z383⟩,⟨Z1322,Z5610,Z1322,Z1322⟩,⟨(R Z2184 u108 108),(R Z6522 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3373,(R (R Z7448 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z543,(R (R Z4890 u56 56) u120 120),Z543,Z543⟩,⟨(R u93 Z1493 93),Z5966,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3675,Z7604,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4035 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u84 84),(R Z5182 u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1811,Z6164,Z1811,Z1811⟩,⟨(R u113 Z2612 113),(R Z7042 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,(R (R Z4498 u56 56) u120 120),Z267,Z267⟩,⟨Z1145,Z5488,Z1145,Z1145⟩,⟨(R u39 Z1996 39),Z6386,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3018,(R Z7345 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4773,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1359 u92 92),(R (R (R Z5676 u56 56) u102 102) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2238 u108 108),Z6568,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3462,(R (R Z7474 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z563,(R Z4972 u87 87),Z563,Z563⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5998,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2435,Z6812,Z2435,Z2435⟩,⟨Z3729,Z7654,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4156 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z995 20),(R (R Z5243 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u44 Z1829 44),(R (R Z6234 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2731,Z7090,Z2731,Z2731⟩⟩,⟨⟨Z300,(R Z4596 u102 102),Z300,Z300⟩,⟨Z1203,(R (R Z5531 u87 87) u127 127),Z1203,Z1203⟩,⟨(R Z2056 u56 56),Z6432,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7411 u16 16) u80 80),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z483,(R Z4815 u87 87),Z483,Z483⟩,⟨(R Z1407 u92 92),(R Z5737 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6654,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3543,Z7496,Z3543,Z3543⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5008 u56 56) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1567 29),Z6036,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),Z6844,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3769,(R Z7701 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4227,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1011 20),(R Z5418 u87 87),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1857,(R (R Z6309 u16 16) u80 80),Z1857,Z1857⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7177 u92 92),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z353,(R (R Z4680 u56 56) u120 120),Z353,Z353⟩,⟨(R u29 Z1255 29),(R Z5572 u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z6476,Z2136,Z2136⟩,⟨(R u62 Z3280 62),(R (R Z7429 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z505,(R Z4848 u127 127),Z505,Z505⟩,⟨(R u29 Z1468 29),(R (R Z5806 u102 102) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z6737 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3615,Z7560,Z3615,Z3615⟩⟩,⟨⟨(R Z719 u80 80),Z5090,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1647,Z6080,Z1647,Z1647⟩,⟨(R u113 Z2521 113),Z6896,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3847,Z7760,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5139 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R Z6128 u92 92),Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z6963,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,Z5458,Z1122,Z1122⟩,⟨Z1943,Z6352,Z1943,Z1943⟩,⟨(R u124 Z2975 124),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z391,(R Z4750 u127 127),Z391,Z391⟩,⟨Z1330,Z5632,Z1330,Z1330⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨Z3395,(R (R Z7452 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z547,(R Z4907 u87 87),Z547,Z547⟩,⟨(R u93 Z1497 93),Z5974,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6790 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3682,Z7624,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R (R Z5218 u56 56) u120 120),Z936,Z936⟩,⟨Z1815,Z6184,Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,Z4525,Z276,Z276⟩,⟨Z1155,(R Z5498 u127 127),Z1155,Z1155⟩,⟨(R u39 Z2003 39),Z6404,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z3033 124),Z7375,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4780 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z5694 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u44 Z2243 44),Z6580,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3467,(R (R Z7479 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u44 Z569 44),Z4979,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1529 93),Z6012,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,(R Z6818 u92 92),Z2475,Z2475⟩,⟨Z3735,Z7673,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4174 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z999 20),(R (R Z5264 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u44 Z1833 44),Z6260,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2757 u56 56),(R Z7107 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u39 Z309 39),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1209,(R Z5537 u87 87),Z1209,Z1209⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6444,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u62 Z3169 62),(R (R Z7415 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z491,(R (R Z4825 u87 87) u127 127),Z491,Z491⟩,⟨(R Z1411 u92 92),(R (R (R Z5749 u56 56) u120 120) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6668,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3566,(R Z7517 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5022 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),Z6050,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6850,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3794,(R Z7709 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4240 u56 56) u120 120),Z163,Z163⟩,⟨(R u93 Z1077 93),(R Z5424 u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u108 108),(R (R Z6314 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z359,(R (R Z4696 u56 56) u120 120),Z359,Z359⟩,⟨(R u93 Z1287 93),(R (R Z5580 u87 87) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2146,Z6488,Z2146,Z2146⟩,⟨Z3319,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z509,Z4854,Z509,Z509⟩,⟨(R u29 Z1474 29),(R Z5842 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,Z6751,Z2329,Z2329⟩,⟨Z3620,Z7572,Z3620,Z3620⟩⟩,⟨⟨Z724,(R (R Z5098 u56 56) u120 120),Z724,Z724⟩,⟨(R Z1656 u80 80),Z6088,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z6912,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3856,Z7772,Z3856,Z3856⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3874,Z7783,(R u1 Z16 1)⟩,⟨Z750,(R (R (R Z5111 u56 56) u87 87) u120 120),Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6102,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z180,(R Z4316 u87 87),Z180,Z180⟩,⟨Z1105,(R Z5434 u102 102),Z1105,Z1105⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2927 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z369,Z4734,Z369,Z369⟩,⟨Z1309,Z5598,Z1309,Z1309⟩,⟨Z2161,(R Z6502 u92 92),Z2161,Z2161⟩,⟨Z3333,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z519,(R (R Z4864 u56 56) u120 120),Z519,Z519⟩,⟨(R u93 Z1486 93),(R (R (R Z5865 u56 56) u120 120) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6778,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3639,(R Z7584 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4011,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z894 20),(R Z5159 u102 102),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1762,Z6138,Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R Z6991 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R Z4435 u102 102),Z247,Z247⟩,⟨Z1134,Z5466,Z1134,Z1134⟩,⟨Z1949,Z6362,Z1949,Z1949⟩,⟨Z2992,(R (R Z7305 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z401 u80 80),Z4757,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1350,Z5653,Z1350,Z1350⟩,⟨Z2204,Z6548,Z2204,Z2204⟩,⟨Z3451,(R (R Z7459 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z556,(R Z4936 u127 127),Z556,Z556⟩,⟨(R u29 Z1502 29),Z5984,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6800,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3697,(R Z7637 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4107 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u84 84),(R Z5230 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,Z6202,Z1821,Z1821⟩,⟨(R u124 Z2662 124),(R (R Z7074 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z290,(R (R Z4540 u56 56) u120 120),Z290,Z290⟩,⟨Z1169,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1169,Z1169⟩,⟨(R u39 Z2035 39),Z6414,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3079 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z466,Z4802,Z466,Z466⟩,⟨Z1382,(R Z5718 u102 102),Z1382,Z1382⟩,⟨(R u44 Z2251 44),Z6596,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3527,(R (R Z7485 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u44 Z580 44),Z4991,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1554 29),Z6022,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6835 u92 92),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3758,(R Z7689 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1004 20),(R (R Z5284 u102 102) u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1845,(R (R Z6296 u16 16) u80 80),Z1845,Z1845⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7141,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z331,Z4652,Z331,Z331⟩,⟨Z1241,(R (R (R Z5547 u56 56) u87 87) u120 120),Z1241,Z1241⟩,⟨(R u45 Z2084 45),Z6458,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3234 u61 61),(R (R Z7421 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z498,(R (R Z4834 u56 56) u120 120),Z498,Z498⟩,⟨(R u20 Z1418 20),(R Z5773 u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2317 109),Z6708,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3591,Z7528,Z3591,Z3591⟩⟩,⟨⟨Z671,(R Z5041 u127 127),Z671,Z671⟩,⟨(R Z1627 u16 16),(R Z6060 u92 92),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),Z6862,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3813,(R Z7731 u92 92),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7804,(R u65 Z21 65)⟩,⟨(R Z773 u80 80),(R (R Z5123 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,(R Z4335 u102 102),Z189,Z189⟩,⟨Z1114,Z5444,Z1114,Z1114⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6334 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2942,Z7237,Z2942,Z2942⟩⟩,⟨⟨(R Z378 u16 16),Z4739,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1316,Z5603,Z1316,Z1316⟩,⟨Z2180,(R Z6516 u92 92),Z2180,Z2180⟩,⟨Z3351,(R (R Z7444 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z539,(R (R Z4875 u102 102) u127 127),Z539,Z539⟩,⟨(R u93 Z1490 93),Z5960,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3649,Z7599,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4023,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5174 u56 56) u120 120),Z926,Z926⟩,⟨Z1789,Z6152,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z7033,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,(R Z4467 u127 127),Z262,Z262⟩,⟨Z1142,(R Z5475 u102 102),Z1142,Z1142⟩,⟨(R u39 Z1984 39),Z6378,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z3012,Z7314,Z3012,Z3012⟩⟩,⟨⟨(R Z405 u80 80),(R Z4767 u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1356 u92 92),(R Z5662 u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2235,Z6556,Z2235,Z2235⟩,⟨Z3456,(R (R Z7464 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z560,(R Z4966 u87 87),Z560,Z560⟩,⟨(R u29 Z1506 29),Z5992,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6806,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3719,Z7644,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z992 20),Z5237,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u44 Z1826 44),Z6220,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2688 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4576 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1173,(R Z5526 u87 87),Z1173,Z1173⟩,⟨Z2043,Z6428,Z2043,Z2043⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7408 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z476,(R Z4812 u127 127),Z476,Z476⟩,⟨Z1402,(R (R Z5724 u102 102) u127 127),Z1402,Z1402⟩,⟨(R u44 Z2260 44),Z6614,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3534,(R Z7490 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4998 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1564 29),Z6030,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z6840,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3763,(R Z7697 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4211,Z141,Z141⟩,⟨(R u20 Z1008 20),(R (R Z5303 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1851,(R (R Z6304 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u39 Z2804 39),Z7163,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R Z4660 u56 56) u120 120),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5566 u87 87),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u109 Z2116 109),Z6470,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z3267 62),(R (R Z7425 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z502,(R Z4840 u102 102),Z502,Z502⟩,⟨Z1425,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z6734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3596,Z7538,Z3596,Z3596⟩⟩,⟨⟨Z696,(R Z5059 u87 87),Z696,Z696⟩,⟨(R Z1631 u16 16),Z6068,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2517 113),Z6880,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3830,Z7738,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,Z7845,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5132,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z6122,Z1733,Z1733⟩,⟨(R u113 Z2557 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4356 u56 56) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1119,(R (R Z5450 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1936,(R (R Z6344 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2964 62),Z7284,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z385,Z4744,Z385,Z385⟩,⟨Z1323,(R (R Z5613 u56 56) u120 120),Z1323,Z1323⟩,⟨(R Z2185 u108 108),(R Z6524 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3375,(R (R Z7449 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z544,(R (R Z4894 u56 56) u120 120),Z544,Z544⟩,⟨(R u93 Z1494 93),Z5968,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3677,Z7607,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4036 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u84 84),(R (R Z5183 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1812 u103 103),(R (R Z6173 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z269,(R Z4511 u127 127),Z269,Z269⟩,⟨Z1146,(R (R Z5490 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u39 Z1998 39),Z6388,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z3023 u60 60),(R Z7347 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5687,Z1360,Z1360⟩,⟨(R Z2239 u108 108),Z6570,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3463,(R (R Z7475 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z564,(R Z4973 u87 87),Z564,Z564⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6006,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u44 Z2452 44),Z6813,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3730,Z7657,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z996 20),(R (R Z5254 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1830,Z6248,Z1830,Z1830⟩,⟨Z2734,Z7094,Z2734,Z2734⟩⟩,⟨⟨Z302,(R Z4599 u102 102),Z302,Z302⟩,⟨Z1204,(R (R Z5533 u87 87) u102 102),Z1204,Z1204⟩,⟨Z2074,Z6434,Z2074,Z2074⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z486,(R Z4816 u87 87),Z486,Z486⟩,⟨(R Z1408 u92 92),(R (R Z5739 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6656,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3559,Z7500,Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5014,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1568 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z6845,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3771,(R Z7702 u92 92),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z159,Z4231,Z159,Z159⟩,⟨(R u29 Z1044 29),(R Z5419 u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z6310 u16 16) u80 80),Z1860,Z1860⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z7190 u16 16) u80 80),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z354,(R Z4691 u127 127),Z354,Z354⟩,⟨Z1278,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1278,Z1278⟩,⟨(R u44 Z2138 44),Z6478,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3309 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z506,Z4849,Z506,Z506⟩,⟨(R u29 Z1470 29),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6744,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3617,Z7563,Z3617,Z3617⟩⟩,⟨⟨(R Z720 u80 80),Z5091,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6082,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),Z6900,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3850,Z7762,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5142,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z6130,Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R Z6971 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4407 u56 56) u87 87) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1124,Z5459,Z1124,Z1124⟩,⟨Z1945,Z6354,Z1945,Z1945⟩,⟨(R u124 Z2976 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z392,Z4751,Z392,Z392⟩,⟨Z1332,(R (R Z5634 u56 56) u120 120),Z1332,Z1332⟩,⟨(R u44 Z2191 44),Z6536,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3397,(R (R Z7453 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z548,(R (R Z4917 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1498 93),Z5976,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3684,Z7626,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4065 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z941 20),(R Z5223 u87 87),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1817 u103 103),Z6188,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,Z4527,Z281,Z281⟩,⟨Z1158,(R (R Z5499 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2030,(R Z6406 u92 92),Z2030,Z2030⟩,⟨(R u124 Z3034 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z455,(R Z4783 u127 127),Z455,Z455⟩,⟨Z1370,(R (R Z5698 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u44 Z2244 44),Z6584,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3495,(R (R Z7481 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z573,Z4980,Z573,Z573⟩,⟨(R u93 Z1531 93),Z6014,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u108 108),Z6823,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3738,Z7675,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4175 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1000 20),(R (R Z5273 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1834,Z6272,Z1834,Z1834⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7112,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u20 Z1212 20),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z6450 u92 92),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u62 Z3175 62),(R (R Z7417 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z492,Z4826,Z492,Z492⟩,⟨Z1412,(R Z5754 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3569,(R Z7521 u92 92),Z3569,Z3569⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5025 u56 56) u102 102) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),Z6052,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6851,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3795,(R Z7711 u92 92),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z172,(R Z4250 u127 127),Z172,Z172⟩,⟨Z1095,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1095,Z1095⟩,⟨(R Z1868 u108 108),(R (R Z6316 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2901 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z360,(R (R (R Z4718 u56 56) u120 120) u127 127),Z360,Z360⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5583 u56 56) u87 87) u120 120) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),(R Z6494 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3320,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z510,(R (R Z4855 u56 56) u120 120),Z510,Z510⟩,⟨(R u29 Z1477 29),(R (R Z5843 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3632,(R Z7578 u92 92),Z3632,Z3632⟩⟩,⟨⟨(R Z745 u16 16),(R Z5102 u87 87),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6092,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2527 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3861,Z7773,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,Z7784,(R u1 Z18 1)⟩,⟨Z767,(R (R Z5114 u87 87) u127 127),Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z4327,Z182,Z182⟩,⟨Z1107,Z5436,Z1107,Z1107⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6328 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2928 113),Z7217,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z372,Z4736,Z372,Z372⟩,⟨Z1310,(R Z5599 u102 102),Z1310,Z1310⟩,⟨Z2170,(R Z6504 u92 92),Z2170,Z2170⟩,⟨Z3335,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z522,(R Z4867 u127 127),Z522,Z522⟩,⟨(R u93 Z1487 93),Z5954,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6779 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3642,(R Z7587 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R Z4013 u102 102),Z35,Z35⟩,⟨(R u20 Z897 20),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R Z1763 u102 102),Z6140,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2590 49),Z7012,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z249,(R (R Z4453 u56 56) u120 120),Z249,Z249⟩,⟨Z1135,Z5467,Z1135,Z1135⟩,⟨Z1950,Z6364,Z1950,Z1950⟩,⟨(R Z2997 u126 126),(R (R Z7306 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z402,(R Z4759 u102 102),Z402,Z402⟩,⟨Z1353,(R Z5654 u102 102),Z1353,Z1353⟩,⟨Z2205,Z6550,Z2205,Z2205⟩,⟨Z3452,(R (R Z7460 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z557,(R Z4952 u87 87),Z557,Z557⟩,⟨(R u29 Z1503 29),(R Z5986 u92 92),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6801,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3704,(R Z7639 u92 92),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4108 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z988 u87 87),(R (R (R Z5231 u56 56) u87 87) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1822,Z6210,Z1822,Z1822⟩,⟨(R u124 Z2668 124),(R (R Z7076 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z294,(R Z4551 u127 127),Z294,Z294⟩,⟨Z1170,(R Z5521 u87 87),Z1170,Z1170⟩,⟨(R u39 Z2037 39),Z6416,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3080 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z471,(R Z4804 u102 102),Z471,Z471⟩,⟨Z1383,(R Z5719 u102 102),Z1383,Z1383⟩,⟨(R u44 Z2253 44),Z6606,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3528,(R (R Z7486 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u44 Z581 44),(R Z4993 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1555 29),Z6024,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6836 u92 92),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3759,(R Z7692 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4197 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1005 20),(R (R Z5294 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1847,(R (R Z6298 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2787,Z7142,Z2787,Z2787⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4657 u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z5552 u87 87) u102 102),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2107,Z6460,Z2107,Z2107⟩,⟨(R Z3235 u61 61),(R (R Z7422 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z499,(R Z4837 u127 127),Z499,Z499⟩,⟨Z1419,(R (R Z5775 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3593,Z7530,Z3593,Z3593⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5043 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1628,Z6062,Z1628,Z1628⟩,⟨(R u113 Z2514 113),Z6869,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3816,Z7733,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,Z7808,(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z5127,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6116,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4336 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1116,(R Z5445 u102 102),Z1116,Z1116⟩,⟨Z1930,(R (R Z6336 u16 16) u80 80),Z1930,Z1930⟩,⟨Z2946,(R Z7238 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z380,Z4740,Z380,Z380⟩,⟨Z1317,(R (R Z5604 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2182,(R Z6518 u92 92),Z2182,Z2182⟩,⟨Z3352,(R (R Z7445 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z541,(R (R Z4885 u56 56) u120 120),Z541,Z541⟩,⟨(R u93 Z1491 93),Z5962,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3671,Z7601,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4027,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R Z5177 u127 127),Z927,Z927⟩,⟨Z1799,Z6154,Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z7037,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,Z4475,Z263,Z263⟩,⟨Z1143,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1143,Z1143⟩,⟨(R u39 Z1987 39),Z6382,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z3016,(R Z7321 u92 92),Z3016,Z3016⟩⟩,⟨⟨Z406,Z4771,Z406,Z406⟩,⟨(R Z1357 u92 92),(R (R Z5668 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2236 u108 108),Z6560,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3458,(R (R Z7466 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z561,(R Z4967 u87 87),Z561,Z561⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5994,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2412 109),(R Z6807 u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3725,Z7646,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z993 20),(R Z5238 u102 102),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u44 Z1827 44),Z6224,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2708 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4587 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1201,(R Z5527 u87 87),Z1201,Z1201⟩,⟨Z2045,Z6429,Z2045,Z2045⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z478,(R Z4813 u87 87),Z478,Z478⟩,⟨Z1403,Z5732,Z1403,Z1403⟩,⟨(R (R u44 Z2263 44) u60 60),Z6616,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3540,Z7492,Z3540,Z3540⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5001 u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1565 29),Z6032,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z6842,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3764,(R Z7699 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4215,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z1009 20),(R Z5306 u127 127),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1854,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1854,Z1854⟩,⟨Z2805,Z7166,Z2805,Z2805⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z4671 u127 127),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5568 u56 56) u87 87) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),Z6472,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z3268 62),(R (R Z7426 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z503,Z4842,Z503,Z503⟩,⟨(R u20 Z1427 20),(R (R Z5801 u102 102) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2322 109),Z6735,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3613,Z7557,Z3613,Z3613⟩⟩,⟨⟨Z714,Z5062,Z714,Z714⟩,⟨(R Z1632 u16 16),Z6070,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2518 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3842,Z7742,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5134 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z6124,Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6954,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4367 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1120,(R Z5453 u127 127),Z1120,Z1120⟩,⟨Z1937,(R (R Z6348 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u62 Z2965 62),(R (R Z7293 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z386,Z4745,Z386,Z386⟩,⟨Z1327,(R Z5618 u102 102),Z1327,Z1327⟩,⟨(R Z2186 u108 108),(R Z6528 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3380,(R (R Z7450 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z545,(R (R (R Z4900 u56 56) u120 120) u127 127),Z545,Z545⟩,⟨(R u93 Z1495 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R (R Z6788 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3679,Z7619,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4047 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5189 u56 56) u120 120) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z6174 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),(R Z7057 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z4515,Z270,Z270⟩,⟨Z1147,(R Z5493 u127 127),Z1147,Z1147⟩,⟨(R u39 Z1999 39),Z6392,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z3028 124),Z7362,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4775 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5689 u56 56) u120 120),Z1362,Z1362⟩,⟨(R Z2240 u108 108),Z6572,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3464,(R (R Z7477 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z565,(R (R (R Z4975 u56 56) u87 87) u120 120),Z565,Z565⟩,⟨(R u93 Z1527 93),Z6008,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2459 u16 16),Z6815,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3732,Z7659,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z997 20),(R Z5257 u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1831,(R Z6252 u92 92),Z1831,Z1831⟩,⟨(R u62 Z2751 62),(R Z7096 u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z305,(R (R (R Z4605 u56 56) u102 102) u120 120),Z305,Z305⟩,⟨(R u20 Z1206 20),(R Z5535 u87 87),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6436,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7413 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z488,(R (R Z4817 u87 87) u102 102),Z488,Z488⟩,⟨(R Z1409 u92 92),(R Z5742 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),Z6660,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3563,(R Z7513 u92 92),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z5017 u56 56) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1569 29),Z6046,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z6847,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3773,(R Z7704 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4238 u56 56) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1065,(R Z5420 u87 87),Z1065,Z1065⟩,⟨Z1863,(R (R Z6312 u16 16) u80 80),Z1863,Z1863⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R Z7191 u16 16) u80 80) u92 92),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z356,(R (R Z4694 u56 56) u120 120),Z356,Z356⟩,⟨(R u93 Z1281 93),(R (R Z5576 u87 87) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2139 44),Z6480,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7432 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z507,(R Z4850 u102 102),Z507,Z507⟩,⟨(R u29 Z1471 29),(R (R (R (R Z5813 u56 56) u102 102) u120 120) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z6748,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3618,Z7565,Z3618,Z3618⟩⟩,⟨⟨(R Z721 u80 80),(R Z5093 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1654 u92 92),Z6084,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2524 49),Z6901,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3854,Z7767,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3983,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5144 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u102 102),Z6132,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2578 49),Z6976,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,(R (R Z5460 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1946,Z6356,Z1946,Z1946⟩,⟨(R u124 Z2986 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z395,(R Z4754 u87 87),Z395,Z395⟩,⟨Z1333,(R (R Z5639 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u44 Z2197 44),Z6538,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3413,(R (R Z7455 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z550,Z4930,Z550,Z550⟩,⟨(R u93 Z1499 93),Z5978,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R (R Z6792 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3686,Z7628,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5225 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1818,(R Z6192 u92 92),Z1818,Z1818⟩,⟨Z2628,(R (R (R Z7071 u16 16) u80 80) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z284,Z4531,Z284,Z284⟩,⟨Z1161,(R (R (R Z5505 u56 56) u120 120) u127 127),Z1161,Z1161⟩,⟨(R u39 Z2031 39),(R Z6408 u92 92),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3035 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z459,(R Z4799 u87 87),Z459,Z459⟩,⟨Z1376,(R (R (R Z5704 u56 56) u120 120) u127 127),Z1376,Z1376⟩,⟨(R u44 Z2246 44),Z6586,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3512,(R (R Z7482 u16 16) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u44 Z574 44),Z4984,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1532 93),Z6016,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6831 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3739,Z7678,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4176 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1001 20),(R Z5276 u127 127),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u44 Z1835 44),Z6280,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7113,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4619 u102 102) u127 127),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u20 Z1213 20),(R (R Z5541 u87 87) u127 127),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6452 u92 92),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7418 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z495,Z4827,Z495,Z495⟩,⟨Z1414,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3572,Z7522,Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5028 u102 102) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6054,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u113 Z2510 113),Z6853,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3797,(R Z7719 u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z174,(R Z4251 u127 127),Z174,Z174⟩,⟨Z1098,(R (R Z5430 u87 87) u127 127),Z1098,Z1098⟩,⟨(R Z1869 u108 108),(R (R Z6317 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2907 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z363,(R (R (R Z4719 u56 56) u120 120) u127 127),Z363,Z363⟩,⟨(R u93 Z1293 93),Z5587,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),(R Z6496 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3323,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z511,(R Z4858 u127 127),Z511,Z511⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5849 u56 56) u120 120) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2331 45),(R Z6768 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3633,(R Z7579 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R Z746 u16 16),(R Z5103 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6096,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2528 49),(R Z6921 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3866,Z7774,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33703 ok33703)
