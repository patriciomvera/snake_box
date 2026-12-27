import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s38707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 10671595665) (lf 954870334661230632) (lf 10671595665) (lf 10671595665)) (node (lf 8523358271) (lf 6420223628153316507676) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 135250333057092) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 85771570872336) (lf 7046766601) (lf 7046766601)) (node (lf 57729259970569) (lf 7895990182247599030312) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 9002902895471056437256) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 3342691) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362444817) (lf 7822338300747308433424) (lf 4362444817) (lf 4362444817)) (node (lf 5839167571) (lf 7822338327135587500096) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 1044949472826425366) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 11543085091) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986675685277846) (lf 109962840309806) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 48934106603593) (lf 1062934733740933134) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372063017957968232630) (lf 1098997064119550020) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1204359) (lf 3260681) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 1144021519279570988) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 7822320292945868685340) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 135253890130038) (lf 1925349) (lf 1925349))) (node (node (lf 900812294115631236) (lf 3178821) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11745468587) (lf 6715317483540607893520) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211819656) (lf 9371729710346070769708) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9150634525732254580904) (lf 936838891842076684) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 87420906365063) (lf 3162487) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308920467) (lf 10469621788) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045637) (lf 85221278965768) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316468) (lf 1071971071530221604) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719529) (lf 139650057355316) (lf 106115288719529) (lf 106115288719529)) (node (lf 136354006221012) (lf 114359612391446) (lf 136354006221012) (lf 136354006221012)) (node (lf 13872496543863466033208) (lf 1071975472529522776) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 900827140072210486) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 6715389548831227346974) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 936825697433911304) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217674763) (lf 3391821) (lf 42334217674763) (lf 42334217674763)) (node (lf 130304812884133) (lf 7527028265980833103888) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 7379517380278345973806) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 972855590743490574) (lf 15906726093) (lf 15906726093))) (node (node (lf 1224988445433233416) (lf 3408255) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 99517816152213) (lf 117658348077086) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 114359612276744) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 129756331606054) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963870385950048390) (lf 16643981379) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 136352327729216) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 1071946881670430756) (lf 1827027) (lf 1827027)) (node (lf 136905641238713) (lf 9076870070726705397868) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 1543626759) (lf 1543626759)) (node (lf 22542605918217) (lf 1144026468625399884) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007083520135) (lf 1144001175227056158) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449944167) (lf 114358336405512) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 3342681) (lf 112710479093899) (lf 112710479093899)) (node (lf 130854635823274) (lf 9371729694952907980816) (lf 130854635823274) (lf 130854635823274)) (node (lf 43435743043599) (lf 1144009971320078382) (lf 43435743043599) (lf 43435743043599)) (node (lf 61030076637231) (lf 738671707312914452) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12013707411) (lf 900827137522073616) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 139649252048936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 891797947766325260) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538391) (lf 1107999869891428408) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10537312397) (lf 774708756708950046) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 16643981390) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 114361558589496) (lf 14832803997) (lf 14832803997)) (lf 14093884496544902529118)))) (node (node (node (node (lf 90119) (lf 3293443) (lf 90119) (lf 90119)) (node (lf 105563720745104) (lf 878300894926897196) (lf 105563720745104) (lf 105563720745104)) (node (lf 4228243487) (lf 7895981168451274506268) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 1044943975603830854) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92918464454791) (lf 3309881) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 95667175669776) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532535098123517960) (lf 7379562412976084877352) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8121032745) (lf 1071971069651173384) (lf 8121032745) (lf 8121032745))) (node (node (lf 43432789811215) (lf 3260777) (lf 43432789811215) (lf 43432789811215)) (node (lf 532521) (lf 1143993478645661712) (lf 532521) (lf 532521)) (node (lf 16309199059) (lf 9150539935839179931724) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 114360215453732) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 11678277678) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 117659421818926) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882121) (lf 85222083575828) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 1044949476047650886) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3178765) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 900815593925050414) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559225) (lf 954848888547295260) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 1062977065811017832) (lf 1925351) (lf 1925351))) (node (node (lf 80396297311661228071944203) (lf 3293509) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15772016811) (lf 6420178585559972954128) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874766045320) (lf 7379562415175108132908) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449976939) (lf 972854491232108556) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 3309943) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864371) (lf 136349911810076) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 130852286586990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 9076861023945032040484) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10256777044239291965446) (lf 13691805772) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184565) (lf 12214452278) (lf 136902151184565) (lf 136902151184565)) (node (lf 778333) (lf 1071941933532561430) (lf 778333) (lf 778333)) (node (lf 136905775554793) (lf 1071984268622545000) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 1116992771199623222) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 7822203200455068467230) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 8781289765007005958152) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3457359) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 7084324422609508073488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601153036) (lf 9150404811357684154414) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906676909) (lf 972855590743736334) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956873) (lf 13086867491) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447573) (lf 94569274638376) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003799) (lf 1044920334828765192) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 1071975465952673830) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 237595) (lf 17046683715) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 13422559304) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 10402431014) (lf 1728667) (lf 1728667)) (lf 16711884985))) (node (node (node (lf 4764917767) (lf 3211559) (lf 4764917767) (lf 4764917767)) (node (lf 7046766631) (lf 136347495546947) (lf 7046766631) (lf 7046766631)) (node (lf 1035937878814244998) (lf 9150548917749667250206) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 828737102790721544) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787525) (lf 3473755) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176664260750) (lf 810727102998806544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879339946054) (lf 9371909855430677545006) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140203773452463) (lf 972858889278619668) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 963877532305375248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 105564659515436) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 1062934733606715404) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440087) (lf 972886377069330500) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8117414155484147122316) (lf 918823944785068062) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 136353669906516) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 108862053597252) (lf 1826911) (lf 1826911)) (lf 17114783983)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 12886196368) (lf 918828892922937388) (lf 12886196368) (lf 12886196368)) (node (lf 12953575599) (lf 7895990175650529263644) (lf 12953575599) (lf 12953575599)) (node (lf 193520556802136) (lf 1107994370387132486) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 110510650499205) (lf 3506491) (lf 110510650499205) (lf 110510650499205)) (node (lf 127554691563656) (lf 109960827043856) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107668906183) (lf 1144006672785195048) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 9076770936559321677832) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789794823) (lf 3285391) (lf 43432789794823) (lf 43432789794823)) (node (lf 1466419) (lf 92369446043676) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 9372062994310682837068) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 7969822192339821985828) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023605) (lf 100067638165556) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769417) (lf 972862741596012564) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440295481) (lf 1107999870830952518) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 107214061289518) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 9371909845535072895004) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1071986464089030764) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3227975) (lf 11476787339) (lf 11476787339)) (node (lf 4094009381) (lf 711647911196475408) (lf 4094009381) (lf 4094009381)) (node (lf 7181295691) (lf 1144008871808450604) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 1098992667683880972) (lf 15906726059) (lf 15906726059))) (node (node (lf 783713206245908618) (lf 3449251) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 990910679573217428) (lf 698139315229851656) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712114389) (lf 108856349327398) (lf 16712114389) (lf 16712114389))) (node (node (lf 118209782145171) (lf 14228676692) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116994424628740264) (lf 136351656640566) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 761883) (lf 828752501791981604) (lf 761883) (lf 761883)) (node (lf 16712130745) (lf 1108015264664830060) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 963877535526600768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 7896026205547059920926) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 7305586267904576503816) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 6715398548333900709904) (lf 1433647) (lf 1433647)) (node (lf 130306960662733) (lf 7822284274044454305838) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 1044949472289554446) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 13087408144) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996881045) (lf 105564391079976) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 1107970729612066824) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260759) (lf 972878680487919672) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269907) (lf 878296495806578716) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 116561923440716) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 118755510911014) (lf 6510321749) (lf 6510321749)) (lf 1007731))) (node (node (node (lf 13355786375) (lf 3326247) (lf 13355786375) (lf 13355786375)) (node (lf 3825541157) (lf 963886881576763476) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964805) (lf 7379472340983537303592) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 8560117987306438590472) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461225) (lf 7822239221555506102288) (lf 4362461225) (lf 4362461225)) (node (lf 114912724066449) (lf 9150404814656219037748) (lf 114912724066449) (lf 114912724066449)) (node (lf 139654017663150) (lf 1098992668220751892) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801122323) (lf 10940022812) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424633159703) (lf 116559775957036) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 698139315632504846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 1107994367903711300) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551960982613777399822) (lf 954870333990141982) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548469) (lf 139652339056726) (lf 1548469) (lf 1548469)) (node (lf 6510338079) (lf 118757658394692) (lf 6510338079) (lf 6510338079)) (lf 2089209)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 954870334929666092) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 9371765730346996776988) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 127557308735592) (lf 843843) (lf 843843))) (node (node (lf 900799099506311300) (lf 3408193) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 117657408552976) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 7379481350381815316524) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835670185) (lf 8781289767206029213708) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81605370723237347941498886) (lf 3506547) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 1144031961552699470) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159701) (lf 7969885242734605287460) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 47830836371475) (lf 13087719478) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511308765289750364200) (lf 116560312827956) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 136903762043081) (lf 738675561106538518) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528305946681) (lf 9076770970644182138950) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 1116999921649516590) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 7379454321087469649950) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1108015258960576620) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3375433) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403915789) (lf 6346436645261274316816) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 9371909854331165917228) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 936831195394785294) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 109961766567966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716052) (lf 74775045390344) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905641074869) (lf 972886377069330470) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782145159) (lf 786499) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 12885540928) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 114360216150052) (lf 1827037) (lf 1827037)) (node (lf 16712114409) (lf 8781695132953935151192) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 9371864810638310735902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 7969732104954111623176) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 3178841) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 783705505234534416) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062963875027697804) (lf 9371846805035894243374) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927759) (lf 1107999867072856078) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 878296495001272336) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 116559507521576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 738675560435449868) (lf 119311441748119) (lf 119311441748119)) (node (lf 113039213253971786519593014) (lf 1044949475108126776) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10478164980977407000588) (lf 107212853329948) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 139651667968076) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 134150821412902) (lf 6241820701) (lf 6241820701)) (lf 2007229))) (node (node (node (lf 891795199122014343) (lf 3309873) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 57728185999397) (lf 117660831187030) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964745) (lf 7379481348182792060968) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1044909887320522760) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532527) (lf 7527172381168909221904) (lf 532527) (lf 532527)) (node (lf 14027423888) (lf 9372062981116543303732) (lf 14027423888) (lf 14027423888)) (node (lf 909421) (lf 891795194289373206) (lf 909421) (lf 909421))) (node (node (lf 10182981059645083369476) (lf 10603749406) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322647) (lf 139649520484396) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 85221681168398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 130855843250244) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12819095695) (lf 774711505823563816) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 6346391615862070296604) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 129752774836292) (lf 8523604047) (lf 8523604047)) (lf 17047683264))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 90117) (lf 90117)) (node (lf 12953313437) (lf 963877533915988008) (lf 12953313437) (lf 12953313437)) (node (lf 4228309039) (lf 6420241642551826022428) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 135248185573444) (lf 17114587295) (lf 17114587295))) (node (node (lf 9740205152082650513412) (lf 3408183) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57728185999369) (lf 86871082516496) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 783718700582027304) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032807) (lf 972891877848842248) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046286980976582788) (lf 3457381) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 532525) (lf 9371864802941729341456) (lf 532525) (lf 532525)) (node (lf 7718215763) (lf 9371864829330008408128) (lf 7718215763) (lf 7718215763)) (node (lf 7986913395) (lf 8707836062781040951318) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 11544059948) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974287310998) (lf 112161863598126) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 66526426882133) (lf 1071941932995690510) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150697582724241866934) (lf 1108004263508508740) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1335431) (lf 3293449) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 878300895061114926) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 918820091125661724) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1044953871208480856) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3195205) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 7084252365015470014480) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747592) (lf 7822230229749414133804) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129196200) (lf 936849886958518284) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 96216999387271) (lf 3211639) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 116558702215196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995510293) (lf 85221547401228) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434528969722038816768052) (lf 1098992669294493732) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10256632915856606773254) (lf 13422362691) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 105565330604086) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117012018962530504) (lf 972862741730230294) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 13872496543862660726840) (lf 1098997070293794904) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 918841538581725238) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128261) (lf 7895981169550786134046) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 7969624018563054534664) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559941) (lf 3457357) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 9371702673355143708688) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 819750794927980590) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 936849887092736014) (lf 15906726061) (lf 15906726061))) (node (node (lf 79724190736521) (lf 3473791) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 10603986974) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 972852292208517128) (lf 65426915254295) (lf 65426915254295)) (node (lf 9150688575524852891828) (lf 130855843250214) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 963870386419851398) (lf 16644595832) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 94905178124558540946620442) (lf 139650862661696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 1098968479434702884) (lf 1827019) (lf 1827019)) (node (lf 136905641107641) (lf 9076897092324469669996) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241189) (lf 116561319460942) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 9150539910550412492830) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 972852292208607240) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 3359067) (lf 112711552835723) (lf 112711552835723)) (node (lf 130853629149326) (lf 6715425569931664982032) (lf 130853629149326) (lf 130853629149326)) (node (lf 61028197556239) (lf 7896161322331974303790) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291535) (lf 936838892378947604) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161191059) (lf 918841536031588368) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 95669054717996) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 114359612309516) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538359) (lf 8560262128882793775160) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14832345237) (lf 878296495940796446) (lf 14832345237) (lf 14832345237)) (node (lf 4094009373) (lf 17046683726) (lf 4094009373) (lf 4094009373)) (node (lf 1810637) (lf 972878684984377400) (lf 1810637) (lf 1810637)) (lf 14093884496544902398014)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 10604478608) (lf 878301994438541356) (lf 10604478608) (lf 10604478608)) (node (lf 8523341871) (lf 7084333436405832597532) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 1062958374113345606) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110510650499207) (lf 3359035) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160329) (lf 98965710602256) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013063) (lf 7527172394363048755240) (lf 119311039013063) (lf 119311039013063)) (node (lf 108807751456828358694338600) (lf 8560262102494514708488) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863553039) (lf 3309929) (lf 43433863553039) (lf 43433863553039)) (node (lf 335889) (lf 9371900831738748370960) (lf 335889) (lf 335889)) (node (lf 14295916691) (lf 9371900864724097204300) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 972867685371396132) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 13087653934) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 11677728814) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 85222083821588) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393833) (lf 1062963874557165638) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1597579) (lf 3195149) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 900815587818102830) (lf 55528894275589) (lf 55528894275589)) (node (lf 1581245) (lf 963856087936253980) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3342661) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 6715326490739862650896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 7822320301741961707564) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 972891878117277708) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 6420178585566483398790) (lf 3342711) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 29140480991253) (lf 139648446742556) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 135250333098102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 114361557778470) (lf 16443662549) (lf 16443662549))) (node (node (lf 84023517546408279781031942) (lf 639043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136901614280873) (lf 116560447045686) (lf 136901614280873) (lf 136901614280873)) (node (lf 761939) (lf 1098963531296833558) (lf 761939) (lf 761939)) (node (lf 136905775554745) (lf 1099005866386817128) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 900825483422752832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7895990176750040891422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 936830095480487944) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888517) (lf 3342675) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763674252) (lf 7379472327789397770256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601103884) (lf 9371765740242601426990) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307497500845) (lf 936857583674245134) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059465) (lf 139651063988259) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973625493) (lf 95668786282536) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1062934733338279944) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827109511223) (lf 1108015258624950310) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 253979) (lf 17047249022) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 136352864600136) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 108862053597222) (lf 1663131) (lf 1663131)) (lf 136904835801273))) (node (node (node (lf 4765048839) (lf 3227943) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 136352529055822) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 9371909846634584522782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 7305739390291907379208) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362461229) (lf 9371756716550672252944) (lf 4362461229) (lf 4362461229)) (node (lf 12322848423038629232654) (lf 7527091336166825705524) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139654017663206) (lf 7969885233938512265236) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 1116999919636250640) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 109962706092076) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 1071941932861472780) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440055) (lf 1044943972181000260) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302559) (lf 918841536971112478) (lf 1302559) (lf 1302559)) (node (lf 1581245) (lf 139652204838996) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 108859906113604) (lf 6510338135) (lf 6510338135)) (lf 17114718431)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12886179984) (lf 918841537910636588) (lf 12886179984) (lf 12886179984)) (node (lf 12953575583) (lf 9371729701549977747484) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 118761215164443) (lf 843877) (lf 843877))) (node (node (lf 110512261111941) (lf 3522875) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962452104) (lf 112159850332176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502125705) (lf 6641611587432091074604) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835899593) (lf 9076861008551869251592) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863536647) (lf 3375473) (lf 43433863536647) (lf 43433863536647)) (node (lf 3691421747) (lf 94568469331996) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 1117009263874179150) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 8560118002699601379364) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087519248516) (lf 12214255651) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279119913) (lf 105565196386356) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495457864) (lf 1044920335634071572) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528440164409) (lf 8560262136579375169606) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 954870335063883822) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 9372062967922403770396) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1099008061853302892) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3260743) (lf 13624270987) (lf 13624270987)) (node (lf 3020201997) (lf 7822131135164449013776) (lf 3020201997) (lf 3020201997)) (node (lf 5302214667) (lf 7896161321232462676012) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 9002983962463372509196) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206245908614) (lf 3506553) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 698140414741495816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114357) (lf 13959200806) (lf 16712114357) (lf 16712114357))) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (node (lf 1116998273120780456) (lf 139650191573046) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778323) (lf 90170355908644) (lf 778323) (lf 778323)) (node (lf 136905775456473) (lf 1099009164921700462) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 107215269396544) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 47834058006599) (lf 9371765731446508404766) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 738665108229881864) (lf 16443580645) (lf 16443580645))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154436111) (lf 7084333429808762830864) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323533) (lf 9371810776238875213870) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735147) (lf 1062963870799069198) (lf 8523735147) (lf 8523735147))) (node (node (lf 14026940557) (lf 878287698908119056) (lf 14026940557) (lf 14026940557)) (node (lf 134702859460773) (lf 109962437656616) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 698136016963354636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 65428660084791) (lf 936857586492817464) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269899) (lf 878297595318222876) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 117661435084876) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 127553751547942) (lf 6510321741) (lf 6510321741)) (lf 1007723))) (node (node (node (lf 10134610055) (lf 3162411) (lf 10134610055) (lf 10134610055)) (node (lf 2751766537) (lf 116561319559252) (lf 2751766537) (lf 2751766537)) (node (lf 57729259987013) (lf 7895981175048344272936) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 891787497708224520) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 3473761) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154452497) (lf 9371765723749927010320) (lf 3154452497) (lf 3154452497)) (node (lf 14027423944) (lf 9150539922645040398388) (lf 14027423944) (lf 14027423944)) (node (lf 139654017630382) (lf 1107999867475509268) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 29139004465157) (lf 10469531676) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 117659287601196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 698140415144149006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 118761215164484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572064459407374) (lf 1116999920575774750) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 16643981408) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 118755510911044) (lf 6376054863) (lf 6376054863)) (lf 2089153)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 107213927219244) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 7527136358968959959068) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 129756331991148) (lf 942147) (lf 942147))) (node (node (lf 7379454313395251101828) (lf 3506497) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154485291) (lf 9664462864) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 7527055302971760164908) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 936830095748923404) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723245044590043142) (lf 3195253) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16308936883) (lf 105563585773596) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 1144050653250650190) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306159669) (lf 972891879727890468) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 47832446984211) (lf 12885426211) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 117659824472116) (lf 106115288719541) (lf 106115288719541)) (node (lf 136903762026697) (lf 85222217793558) (lf 136903762026697) (lf 136903762026697)) (node (lf 66527500640313) (lf 9076861042636729712710) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 1144021519413788718) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 756691604051656734) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1099009161364930670) (lf 1876069) (lf 1876069))) (node (node (lf 42332338626571) (lf 3424585) (lf 42332338626571) (lf 42332338626571)) (node (lf 95119232770189) (lf 6420223621556246741008) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 6715425586424339398702) (lf 15772246155) (lf 15772246155)) (node (lf 7315742797) (lf 936838891976294414) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140973581) (lf 3416479) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 112160789856286) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 828747552714588168) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 1044943972181000230) (lf 16443547861) (lf 16443547861))) (node (node (lf 819742003734659206) (lf 1597536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1007677) (lf 116561118134336) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 972867689868099620) (lf 1810643) (lf 1810643)) (node (lf 16712114393) (lf 8781713147352444665944) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1543577607) (lf 1543577607)) (node (lf 1384489) (lf 954875284275494988) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 954849988058923038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3211609) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 7822203192758487072784) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 7822338317239982850094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 8707836058382994440206) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 783715955024183312) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 117659019165736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 85221546704908) (lf 122610110881991) (lf 122610110881991)) (node (lf 113038991888536552793096246) (lf 1062963873617641528) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478164998020038606868) (lf 954870333855924252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 14227767374) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 135250333057062) (lf 6241755165) (lf 6241755165)) (lf 1941725))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 1144031966183538774) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 7527055300772736909352) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 936857583271591944) (lf 16040911047) (lf 16040911047))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 385041) (lf 900799095546380304) (lf 385041) (lf 385041)) (node (lf 14027391120) (lf 7896125297933001785398) (lf 14027391120) (lf 14027391120)) (node (lf 909417) (lf 114359275929622) (lf 909417) (lf 909417))) (node (node (lf 99516339626131) (lf 13087522846) (lf 99516339626131) (lf 99516339626131)) (node (lf 855785096552530070) (lf 98967723868206) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9076798001593970114710) (lf 891797947900542990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 134154378182724) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14966579343) (lf 878296496611885096) (lf 14966579343) (lf 14966579343)) (node (lf 4362592311) (lf 711654508266242076) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 130852286480452) (lf 6375989279) (lf 6375989279)) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 12953313425) (lf 783720904101576748) (lf 12953313425) (lf 12953313425)) (node (lf 4228309023) (lf 6715389547731715719196) (lf 4228309023) (lf 4228309023)) (node (lf 139652943757470) (lf 114362498113606) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 9740205152083120300038) (lf 3178809) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 101716168319113) (lf 92368640737296) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532535098123534404) (lf 9371729708147047514152) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047258153) (lf 1044949471886901256) (lf 7047258153) (lf 7047258153))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 368657) (lf 954842291477528592) (lf 368657) (lf 368657)) (node (lf 102158438002440724053245970) (lf 1144019866924728384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 9076861016248450646038) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136348821) (lf 13087637548) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161174) (lf 11677581358) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348809) (lf 1098963530759962638) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372063017957162926262) (lf 1108015258624950340) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1597575) (lf 3326217) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 878307492130979886) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 7822338307344378200092) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1062968269717995608) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3227973) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 702640711941718032) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 7896026213243641315372) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1117020815994978472) (lf 7969822179145682452492) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 117658213859356) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 90170356359204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 1107999868549251108) (lf 16712114419) (lf 16712114419))) (node (node (lf 10256777031044682629126) (lf 13423370312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136901614297257) (lf 109963377180726) (lf 136901614297257) (lf 136901614297257)) (node (lf 136354006221000) (lf 1044920335768289302) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872496542763149099064) (lf 1108004269548552280) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 107214598160438) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55530505150469) (lf 9371720695450234617886) (lf 55530505150469) (lf 55530505150469)) (node (lf 7315693637) (lf 936826796945555464) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 3359055) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 6420241635954756255760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601153092) (lf 7822239238048180518958) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307900154029) (lf 7969822180245194080270) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573461) (lf 136350046027806) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003847) (lf 972862740790706184) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 134154378182694) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 17046683683) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 116561655005256) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1107975678689460260) (lf 1826971) (lf 1826971)) (lf 16712016089))) (node (node (node (lf 4764852231) (lf 3326245) (lf 4764852231) (lf 4764852231)) (node (lf 3825541159) (lf 117660831105102) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575462789314) (lf 9371900839435329765406) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1044909887320277000) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720901) (lf 3391835) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 7084360451406527102992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 52232104501263) (lf 9371900848231422787630) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 114359141711892) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013723795) (lf 79170072240144) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 98967589650476) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 972862741059141644) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672215) (lf 9076861034940148318264) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14832345229) (lf 878297595452440606) (lf 14832345229) (lf 14832345229)) (node (lf 12953559221) (lf 117661971955796) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 1062950677531951160) (lf 14832738461) (lf 14832738461)) (lf 14093884496544365527102)))) (node (node (node (node (lf 155659) (lf 3326211) (lf 155659) (lf 155659)) (node (lf 12886196380) (lf 878307491996762156) (lf 12886196380) (lf 12886196380)) (node (lf 8523341855) (lf 7379481341585722294300) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818524) (lf 1071965573368102982) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110512261111943) (lf 3391803) (lf 110512261111943) (lf 110512261111943)) (node (lf 101166412497032) (lf 100065222246416) (lf 101166412497032) (lf 101166412497032)) (node (lf 128107132035271) (lf 900812289685913640) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 8781623031379431981064) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 25840603750411) (lf 3342697) (lf 25840603750411) (lf 25840603750411)) (node (lf 532497) (lf 9372062961325334003728) (lf 532497) (lf 532497)) (node (lf 16309215443) (lf 9150548943038434689100) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1044925280483065892) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087519248530) (lf 12080930868) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524816023607) (lf 136351119769646) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 891797948303196180) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393785) (lf 1071971073811923014) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 900827139535339566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581241) (lf 9371900838335818137628) (lf 1581241) (lf 1581241)) (node (lf 1892547) (lf 1099005862830047336) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 7379409277394614468624) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 954857684640317484) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1062963870664851468) (lf 16040960235) (lf 16040960235))) (node (node (lf 711647915559436422) (lf 3375481) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 92369580261406) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 698134917183275016) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662517) (lf 972878680487821350) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488019) (lf 1597518) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184553) (lf 117659958689846) (lf 136902151184553) (lf 136902151184553)) (node (lf 761931) (lf 1107970730551590934) (lf 761931) (lf 761931)) (node (lf 16712130793) (lf 1108013065641574504) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 105558351306816) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 9371729702649489375262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 7969660047360073564168) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932933) (lf 3375445) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 7527046280379342618640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 7379562416274619760686) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906480301) (lf 7969885230639977381902) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940559) (lf 10939924496) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 98967321215016) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 1071941932593037320) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440279095) (lf 891813885987291192) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1286299) (lf 878288799225069596) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 139651399532616) (lf 1564843) (lf 1564843)) (node (lf 999920077649821850) (lf 13959913510) (lf 999920077649821850) (lf 999920077649821850)) (lf 9187586568371679461560))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 139646433083459) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 9372062969021915398174) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 936849886690082824) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154485265) (lf 7379517363785671557136) (lf 3154485265) (lf 3154485265)) (node (lf 12322920488879339945998) (lf 819754093462863924) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1144045712696983726) (lf 972891878654148628) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004465171) (lf 1143993478645571600) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258007) (lf 112161729380396) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 1098963530625744908) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775308983) (lf 1071965570347876420) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960965571011592206) (lf 86866653634590) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 14362083414) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 13959913540) (lf 6510338127) (lf 6510338127)) (lf 17114718399)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 94568939372588) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 7822239228152575868956) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 118761215713368) (lf 942181) (lf 942181))) (node (node (lf 110512261177481) (lf 3350935) (lf 110512261177481) (lf 110512261177481)) (node (lf 127555698237576) (lf 9664315408) (lf 127555698237576) (lf 127555698237576)) (node (lf 128106595147913) (lf 6715398563727063498796) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 936826797213990924) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863667727) (lf 3457393) (lf 43433863667727) (lf 43433863667727)) (node (lf 7717969971) (lf 95667980976156) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 1144030862041055310) (lf 1744981) (lf 1744981)) (node (lf 1108019665060905138) (lf 114360215699492) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 112162266251316) (lf 66524816023593) (lf 66524816023593)) (node (lf 119311441764553) (lf 1062934734143586324) (lf 119311441764553) (lf 119311441764553)) (node (lf 66528306077785) (lf 8707836089169320017990) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 872488965) (lf 3293455) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 107214061436974) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 6420223629252828135454) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1108015258624950299) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234853) (lf 9150296708473952649232) (lf 7315234853) (lf 7315234853)) (node (lf 99740291179273090748661770) (lf 9371900847131911159852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 9076861010750892507148) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206178758790) (lf 3539321) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 100066161770526) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098997070630109332) (lf 738675560167014408) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641205973) (lf 118753161936934) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (node (lf 1116998273120764072) (lf 109964048269376) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 680011) (lf 891802896575283236) (lf 680011) (lf 680011)) (node (lf 136905775456441) (lf 1108019662711341172) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 738671712145571973) (lf 3440927) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88859811084653856798556166) (lf 1116998268757762112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 7896125284738862252062) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 6789140484234552836104) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 7379481334988652527632) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472298815690) (lf 900815588220796974) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449960527) (lf 1071971070053826574) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026940553) (lf 878288798419763216) (lf 14026940553) (lf 14026940553)) (node (lf 134702322458773) (lf 112161460944936) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 698139315498287116) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 7969885253729721565240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 878300893853155356) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 13690994764) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 129752774836262) (lf 6510321693) (lf 6510321693)) (lf 2007277))) (node (node (node (lf 13355835527) (lf 3195179) (lf 13355835527) (lf 13355835527)) (node (lf 7046766629) (lf 1117009268907638868) (lf 7046766629) (lf 7046766629)) (node (lf 40136939708425) (lf 6641611585233067819048) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 114358336651272) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 3490145) (lf 112711552835717) (lf 112711552835717)) (node (lf 385065) (lf 7379562399781945344016) (lf 385065) (lf 385065)) (node (lf 114912656949392) (lf 9150548929844295155764) (lf 114912656949392) (lf 114912656949392)) (node (lf 1144045712696983726) (lf 9076861015148939018260) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 11543511084) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 738675560569667598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 127557308317764) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546511) (lf 1144001175226966046) (lf 10671546511) (lf 10671546511)) (node (lf 1548461) (lf 17046683744) (lf 1548461) (lf 1548461)) (node (lf 8523604055) (lf 127553751547972) (lf 8523604055) (lf 8523604055)) (lf 17114800321)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 1116987273641484332) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 864776895597117468) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 130855843618926) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812293645844612) (lf 3522881) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7181017131) (lf 136349106503696) (lf 7181017131) (lf 7181017131)) (node (lf 128107668906121) (lf 7822203208151649861676) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425576) (lf 7969660049559096819724) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 87420906365067) (lf 3277173) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 109961632350236) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 9372062998708729348180) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306044981) (lf 1044949473765949476) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107974313) (lf 12080382004) (lf 101717107974313) (lf 101717107974313)) (node (lf 1117012018962530504) (lf 85222218039318) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 13872496543863466164312) (lf 1044953874765250648) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 918841538447507508) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9371702681051725103134) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1108016360619688046) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3457353) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125925) (lf 6715371526736136437776) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053954476615417994) (lf 7084360467899201519662) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742765) (lf 7969732108252646506510) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140973577) (lf 3359103) (lf 1140973577) (lf 1140973577)) (node (lf 101716973740197) (lf 10603839518) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 85221278515208) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547829) (lf 118761215164454) (lf 16443547829) (lf 16443547829))) (node (node (lf 963857191810515078) (lf 16643981347) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516147) (lf 117660629778496) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1044925283906158628) (lf 1810635) (lf 1810635)) (node (lf 16712114361) (lf 9076861052532334362712) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (node (lf 2751782949) (lf 1117004870861127756) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 963857187447881758) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008067021611172) (lf 828737101985267720) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 112709673787531) (lf 3277145) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458745999) (lf 7895990169053459496976) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097464460) (lf 954858784151945262) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523735087) (lf 8781623034677966864398) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570207763) (lf 878297594512916496) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 11275075624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 828747552983023628) (lf 135804653084887) (lf 135804653084887)) (node (lf 113039213249465437307715638) (lf 1071971072872398904) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10478164998020038606860) (lf 1116999920441557020) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 14362001486) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 101165472186424) (lf 14832804045) (lf 14832804045)) (lf 134156258083004))) (node (node (node (lf 9740061023700435124228) (lf 3424565) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3825541129) (lf 139651063988320) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745221) (lf 783718699374067752) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 7969885227341442498568) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362444841) (lf 9150485859658302554128) (lf 4362444841) (lf 4362444841)) (node (lf 114912656949392) (lf 954863182198456374) (lf 114912656949392) (lf 114912656949392)) (node (lf 893033) (lf 972859988790247446) (lf 893033) (lf 893033))) (node (node (lf 117108525670547) (lf 11275624488) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287311026) (lf 100067235512366) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1777753) (lf 114359612325902) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363734) (lf 135253889826884) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 105014031999119) (lf 878297596123529256) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 7822131141761518780444) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 134150821412932) (lf 8523603999) (lf 8523603999)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 12953297041) (lf 878297596391964716) (lf 12953297041) (lf 12953297041)) (node (lf 8523341879) (lf 774704903049543708) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 972886381565771846) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205152083120300036) (lf 3277113) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 128105521160357) (lf 94567664025616) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101532535098123534344) (lf 7379517376979811090472) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8121032777) (lf 1062963870396416008) (lf 8121032777) (lf 8121032777))) (node (node (lf 25840603766799) (lf 3211625) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362412049) (lf 1116971880478785552) (lf 4362412049) (lf 4362412049)) (node (lf 14430150867) (lf 1117004865827618892) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395719213236274) (lf 828752495148056612) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117110136283269) (lf 11677319203) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 116559910174766) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 698140415546802196) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372058511608756486326) (lf 972891882009591878) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1204363) (lf 3457291) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 900815587817930787) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581247) (lf 9371864809538799108124) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1071975468972752984) (lf 1876131) (lf 1876131))) (node (node (lf 5033287691) (lf 3260741) (lf 5033287691) (lf 5033287691)) (node (lf 11745452171) (lf 9371648630159615164432) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769480) (lf 9371765739143089799212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 114358605086732) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579221) (lf 10469769244) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 129752774959212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 8560262117887677497380) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10256777044238822162438) (lf 13690830915) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288703145) (lf 112162400469046) (lf 106115288703145) (lf 106115288703145)) (node (lf 136354006204616) (lf 1062934734277804054) (lf 136354006204616) (lf 136354006204616)) (node (lf 16712130805) (lf 1062977069367787624) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 954870335600754742) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904130) (lf 7379481342685233922078) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 7969633025762309292040) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143965709) (lf 3408207) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 6715389541134645952528) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124496039062568972) (lf 7896026214343152943150) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 114358739304462) (lf 15906676941) (lf 15906676941))) (node (node (lf 114908697059469) (lf 3539327) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447589) (lf 139648580960286) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 972852294557827080) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440377399) (lf 1044953867785797670) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1269787) (lf 17046986878) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 117661166649416) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 101165472088102) (lf 1728715) (lf 1728715)) (lf 16712016057))) (node (node (node (lf 2617434119) (lf 3162407) (lf 2617434119) (lf 2617434119)) (node (lf 2751782921) (lf 13087014990) (lf 2751782921) (lf 2751782921)) (node (lf 963880284776317062) (lf 963857188119035934) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1107960283042988040) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 3440987) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635823246) (lf 7379508356586416799760) (lf 130854635823246) (lf 130854635823246)) (node (lf 61028197523471) (lf 963865984212058158) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485231) (lf 936849887495389204) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 107212048023568) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 100067101294636) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 1044920335097200652) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672183) (lf 114362497417284) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 103914386137229) (lf 878301993499017246) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 14227865684) (lf 12953559213) (lf 12953559213)) (node (lf 1810589) (lf 1071957876786708536) (lf 1810589) (lf 1810589)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 105563720745104) (lf 900827139401121836) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953575607) (lf 7822203199355556839452) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818520) (lf 1098987171132375110) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 92918464454789) (lf 3473723) (lf 92918464454789) (lf 92918464454789)) (node (lf 127555698237604) (lf 105562780467216) (lf 127555698237604) (lf 127555698237604)) (node (lf 114912455614601) (lf 9150485872852442087464) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 9002983960264349253640) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43432789794827) (lf 3391851) (lf 43432789794827) (lf 43432789794827)) (node (lf 11215908652483279650832) (lf 86871887822876) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14430134419) (lf 9371909871923351961676) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 936849888569131044) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087049461892) (lf 12080144436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136297) (lf 139649654702126) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865737) (lf 114359612375060) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440295513) (lf 1098992671576195142) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 918841538044854318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 9150548916650155622428) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1108013062084804712) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 3020251173) (lf 7526983229984559317008) (lf 3020251173) (lf 3020251173)) (node (lf 5167996939) (lf 963864884029276204) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 1071971069919608844) (lf 15906726091) (lf 15906726091))) (node (node (lf 783705509597364358) (lf 3424633) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864357) (lf 94568603549726) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269854716114) (lf 698136016694919176) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16712114405) (lf 1044936275599491110) (lf 16712114405) (lf 16712114405))) (node (node (lf 118208171532435) (lf 14227767363) (lf 118208171532435) (lf 118208171532435)) (node (lf 1116998273120780468) (lf 12214599734) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1007709) (lf 90170355662884) (lf 1007709) (lf 1007709)) (node (lf 16712130777) (lf 1071986467645800556) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 10000375941) (lf 10000375941)) (node (lf 30239321546759) (lf 963875879145463872) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681115943859833552900) (lf 7822239229252087496734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076773038304034852) (lf 675614713446580232) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 42334217674757) (lf 3391829) (lf 42334217674757) (lf 42334217674757)) (node (lf 1062952877763625100) (lf 9371720687753653223440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 7527136368864564609070) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 972891878251495438) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731940489) (lf 9664225296) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025301) (lf 100066832859176) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 1098963530357309448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440148023) (lf 114361557876792) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302683) (lf 774708756574732316) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 13690847308) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 118757658394662) (lf 1810525) (lf 1810525)) (lf 1040507))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 139651063988302) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 6420241649148895789096) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 7969822176946659196936) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (node (lf 385069) (lf 819734302253563920) (lf 385069) (lf 385069)) (node (lf 12322920488879339913230) (lf 7896026217641687826484) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 131407344877742) (lf 1071971070456479764) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46731190509587) (lf 1144021517400522768) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 11543363628) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1107970729880502284) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 1098987168514752580) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551960982613777399830) (lf 107212987547678) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 136353804124246) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 118753161936923) (lf 8523620447) (lf 8523620447)) (lf 1148553160883421374)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 107213927071788) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9150404801462079504412) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 118761215451224) (lf 827427) (lf 827427))) (node (node (lf 756683911430455428) (lf 3375425) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044936279962452104) (lf 116557896908816) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668971721) (lf 7084333445201925619756) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 7969633027961332547596) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 98966515908636) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 117654187327566) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 936857585150640164) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 12214362166) (lf 30238650327059) (lf 30238650327059)) (node (lf 94300641436780481776877608) (lf 12080234548) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 136903762043093) (lf 1071941933398343700) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528306077753) (lf 9002983994349209714758) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 1116988373153112110) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 6715371534432717832222) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1108015261108060268) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 9371657637358869921808) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 9150548925446248644652) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458493610) (lf 936830095883141134) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 105563719991326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 85221278269448) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205941) (lf 114362497417254) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118209782210711) (lf 786467) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 112163071557696) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 114360215437339) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775325369) (lf 8707908156658962727000) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1105927) (lf 3473695) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1144021520621748288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 9150503881753393463326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 936838891573641224) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468943) (lf 7527055287578597376016) (lf 7449468943) (lf 7449468943)) (node (lf 990906280989769868) (lf 900815589428756526) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523735143) (lf 1098992667818098702) (lf 8523735143) (lf 8523735143))) (node (node (lf 936828446616682632) (lf 774708755769425936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 11274928168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415315) (lf 698140415009931276) (lf 135804250415315) (lf 135804250415315)) (node (lf 113039213253971786519593046) (lf 972891881070067768) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 51129237020685) (lf 918841536836894748) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295240175770) (lf 136353133035596) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820749) (lf 130852286480422) (lf 6241820749) (lf 6241820749)) (lf 2007261))) (node (node (node (lf 13355901063) (lf 3244337) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 1144030866671910996) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 6715398561528040243240) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 972852292208853000) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362461201) (lf 7822284257551779889168) (lf 4362461201) (lf 4362461201)) (node (lf 114912656949392) (lf 9371909858729212428340) (lf 114912656949392) (lf 114912656949392)) (node (lf 7449976937) (lf 936838892513165334) (lf 7449976937) (lf 7449976937))) (node (node (lf 10182981046450943836164) (lf 10940039198) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 136350985551916) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 85221680922638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 129756331606084) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095703) (lf 1144021518340046878) (lf 12819095703) (lf 12819095703)) (node (lf 1548445) (lf 139654620758136) (lf 1548445) (lf 1548445)) (node (lf 6376054815) (lf 127551604064324) (lf 6376054815) (lf 6376054815)) (lf 2040001)))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 1116999921515298860) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 7822284264148849655836) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 134154378502260) (lf 1892581) (lf 1892581))) (node (node (lf 900812294115631238) (lf 3547567) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 90068884478223274941366282) (lf 139647641436176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874766045382) (lf 7895990184446622285868) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1049465172316979368) (lf 936831195260567564) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387275) (lf 3309941) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 112160655638556) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1144031961552781398) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 1062963872275464228) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (node (lf 136901614297269) (lf 136351522422836) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311374647496) (lf 891797948437413910) (lf 119311374647496) (lf 119311374647496)) (node (lf 13872496543863466164280) (lf 1062968273274765400) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 878307492667850806) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 6420241643651337650206) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1108019659154571380) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932939) (lf 3293515) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739125901) (lf 7379454313390888255504) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 7822230230848925761582) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 114358739058702) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740181) (lf 116558836432926) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 891797947497889800) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443416757) (lf 127557308317734) (lf 16443416757) (lf 16443416757))) (node (node (lf 963870386419851410) (lf 16644333688) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516123) (lf 12885688384) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 136905641238745) (lf 9076861061328427384936) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174565) (lf 1144026466477916236) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 1116979577060179998) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 891787497707978760) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3293529) (lf 95118293049483) (lf 95118293049483)) (node (lf 104465350082702) (lf 9150368766067990708240) (lf 104465350082702) (lf 104465350082702)) (node (lf 1062970472298815628) (lf 963865983540903982) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7449731119) (lf 9076861011850404134926) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 136350717116456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 85221546950668) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204444672243) (lf 1098992670636671032) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85837127663780156267462668) (lf 1144021518205829148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 786510) (lf 4094074925) (lf 4094074925)) (node (lf 1810645) (lf 891813891691561016) (lf 1810645) (lf 1810645)) (lf 2089087))) (node (node (node (lf 9740205138888510980100) (lf 3522869) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046897705) (lf 1144050657881211000) (lf 7046897705) (lf 7046897705)) (node (lf 48933166948361) (lf 7822203205952626606120) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365787996358) (lf 8560181037701221892104) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 7527046286980976582794) (lf 3309923) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 368681) (lf 918813494055895056) (lf 368681) (lf 368681)) (node (lf 1728595) (lf 9371909859828724056118) (lf 1728595) (lf 1728595)) (node (lf 202317522370664) (lf 972891878788366358) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 117110136283283) (lf 11274838056) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 105564793733166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1044920335231418382) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372063017957968363702) (lf 1044953867785797700) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8191210140077751713934) (lf 810740295393411107) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 9371657643955939688476) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 134148673929284) (lf 17114587351) (lf 17114587351)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p38707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44fe3f48780a27b04dc09e90c91d7515e658386db161915de2bb85c10af144ee2838574a27314742265137809e44d60f090cea2670dc4887513188de1a2c3208f14a25f00e401a8ea0834b10cc22c81a5220f441c459512d8a822f1a895c66d0a9a1162894d0fd00be242c893c083224b23ac411438380de02721c0c38107960e0a0a1c04902864372891c5070a69448603080a50025010e10a8042a21f085c8874685925221bc10b86150d0a1d5c12a87df05a21bc288fc21705a6095408b911d90d6446e4928832a233158c2355117803200540dd5115802a06f2889c21704d60954888d0b70105443e333806704ad1eae38487ab0f05443621c8464a217085c0ad836504ae44260d3886d220f2444421510585161274050510380ea11a21b0c237030e0d761b083c506b9440630085749247158423241c38c3a1d5c47e8939124506fe0e18021037d43fe0af8188a1fb199434550fb90ce22b412a810b217d43e605580f8a1ef06b40b2835f075d43ce0648eaca1d3105c1bd4faba1d243cc7d58f9ca1eb057c0de50f3a1d23d627d5c7991f5543c67ac8f5d0dee3d6a877c10b21db1b7c76a50eb9f423e7437b8f9e85732254486422d842a00fc15c822ca1d343a47d187971ead43a63cd87951ebd439e38490d2a1cb057c0c750e39da61bf476850e1830a0d6a86fc0ab0255437605580fca1b71c243a147818f0218ac3c250d9882240b286bc12f054602ac1664893928e0f0c44f8892a1ab1d3c3a48bb2a1a719e43f4877ea1a30b1c16782a301f5433e05580faa19b074c0e680faa197142438a491b9272246a864c0ab0259431e10f82a3006143168558084a15f017c85750c386ce095a860c0230c7142fe33890bd8866115a48ec43300d61162430c8611222247285dc31707ad42e61e483d505893cee02e805f1e7542de379881aa16b020442ec85d216724e440e4877924a21da858c6f3120942be2198457215b0204855c8ad126e206a836c02120d942a615082dea14f19cc34e4811902223bc305492f87ba1092409c813125d4296218844aa14724dc45650a1842a08b284fc06f0131427616f86eea1372a6454681a115054266339869aa12f20b442f470b8dde0a841eb432d8e161732021c32d0c86010c11750958c8211f434550938732219c49b8884a1230a84058812aa11f057c0c54103883a1bc207fc0ff002e040a846c1cb081204540f8508b8e761cac31c50898f9e1d243f044cb91ea23dc44d44c7898e16b426550878ba2162c30348558bbe1cc43ee41938aa6407442a418d831a00640c95085843a013432d834d050a0922050c0a1002a027a400c01310021ffa841c6b3097941f603b907ca10318343f2907f9fa223b243ec00b000221f283ec4390ade19f4236507b883e1fba83cc643045941de29685a0a0eb1bbc35682cc900f158423547fd910a221c3fe880712422424839c75b0c2a1a2a838c1f520df06f4836c027025941260058001209141ae18f83d6a0d310e4246867708d5419e18b837c9f5b3eb47ab8f590f1e3d827d6d0671f3a1e4c7d650678f361e447d25065926e2412831c80711ba164a830c8a30899417e0af81c0a0bb244444344678872119a82dc5070b990d4e1a1835307ad247e49c883a9017202c48f50599b06173282bc8eb115141560fa81bb004e04aa829c93910b941460fa813088cf158c2458466a09f1234826c6772085412e0b083d690cb014c1aa818e901f203c43240b583a602d2824c6410d16404c226487d8b2621f4226504792222372679c33119e5411621c8466a08710e423450418cf60b8281fc233006140c601381c490a340c4428503d8da20b9281dc4eb2073205442b4819903221427f0c6590d9d23267f088c8a06f1ab4375503582ca06ea819c15f037523164629031927e23b2817c18302fa00c2816c2a105c940ae2ee8530a05317b42ea84eb204f20644625025887211b2811cff71739229e2838536914b2294416c925105921fe49f88c4907f05e44538911107d205e40b887ea04324e445148d3927e234a80fc84911dd205640a88c890332064476860c91af23dc46b501d9026235280dcb471786080c5955019915223ac43150178bc6137280ac3e71ff921f6451893911b5212e43e89311095404e4518939120d40460e781d30259403e33c90090efd403633c86eaa0170a8417046a58cea1a6a351c6a30c3e1a92804c62b0c621baa803c61f0c421baa49ec93d127e244a802c1870a71245640a8914a0071f3c2fc86db0fc140061c282e987a20ba27ffc21f04420f5a7fec2a105953fee1fa86cd0fb93fe644c884992762122439c7fd10e60a7a7fbc23107da0b1243dc93b10f53fd621d843d0b993fce2c185010a553fc628085529fdf01dc2344fed862e3fae15083ed07ad2b2e181830d15953fa627f85cc9fcf2bec08a8aac9fcb1d3c18983729fc7216c379c93710cd1bc637886290de504ce0848fd4826304c400f8132913b205c44e48fb8ffa23ec30e4fe1922e250a7efc15f00613f7628385329fb708dc1494fd58f9e3f527ecc8971faf24fc4284fd58bf6072c36d840d0fca07c47e9c94510b323dc42c4fd1927e24f27e7c3ed058d3f3649e893f112d3f2e75686f91d5d3f262f6860c9f8f07242ea83dd03b53f160e585f107fe07ba308c4b709a9183e30885a90c1d) (ReplayFast.packedGroup 6 0x3a8288cc677087244628add17522b544662489118a37704dc8d8519f83ea04b28adc08322b63c5c40e87871272228c8cf8f1aa37318b43178030a353085c41188eb10de46a2837c43308b214ec83751b788660dc4895917b2367454445a515ba2b63c9402f8137027a04fc75d8ea1236622b449b881b22ea46d602f8082a36710cc8958ef7236307d486451af914624e48d0c81d0105456e8ad91a0a35b016c041519fa33e3c522b3c5670b9946ae2b281c0a2b73c248ba867100ba085c09b813d027e456c75d8ea11e1e44448bd825506ca0b4477b81f521bd468e338843306c60dd48bd8ef710e2150444a88b708b1456e09f8ea1027a3aec055867100ba085c33a813722ea3c548d1915b235309548d3c2d1025d456e09f8ea1086621a44388939112a228c45b844b089a116425f853b226a1eac8ad51a58a4a3c8a8d1c05d06c644448bd51a19e2e201c78d8f150076467c4518939103a020c02d907d1ded467e01d8431027e3a84225844d097e147489a8ee2900f10e433a8491100d44d60278137027a44d475d519d83c2013c07d518783f604b2354cf1d0d521b848c3519180be45828c3c6170c26465c8c38f0900ba46428c3c6170c263c5c02f91870ce63c2479091750102208c475886f2295461e78b805f232e45d40408f090c2e184c41188eb10de09541689186a3373c8c8ccc6491e29465e78f86451e291aa637086a8a32b225449548fd927223f430e519391d624a2490c25b0d39202e40588a8911324dc49046e184ce3c22354cf1d0d521b843c38f1b1112000440e893911463c5401d8431089a146c3dc8f22911322247928f09042e01743379191810a208c475886f04aa463e1688677230f0b548be8f20a2e7085c02e90c38cde430a043c6ad0d9d00060428001010d22263c38f1b1e120174042881d104624e447588a310de22248b98f0f21b7436c78a5173a32245cc02e82170732095c1928619232545ce3cc91458faa3c8a862c43100761132370c6a91e3a3c5c219805f1e12085c33886e122e6431433a87b51e1e459c77b8085104a208c44a88eb116e21bc22c917b04aa14ec1b182d122fa4514790517d8d5a1bba8b9c05f22ea1ecc3e580811e4a3c3c411836711d621bc8bd46e19e2e45d4338821700be10cc04090af103a20944118939112a23ac47e88b710de11648bd825505a245f479287530c3a1a9c3709172a2fb19c410b825505a210cc8be51858a760d8c0e0517d8cea45ac31887010c3a1b848be4a498aca417a354cf1d1e3e1aa43c38f1b1e1201745248f0f010a1f1c40e89391146461478a84310076113422591470a3a436c28a84c31e463b8c7928ea1069e0dc402790e51ded436e21890daa30b017410b881d104624e447588a310de095c30c866f1e4a3c5486dc03b089a451c28e90db1e460d3c7714a4980ba1e1c78d8085103a208c49c88eb114621bc524918506ce461c7925185842e095c33791818f5a3c92524d1950f0e3c6c02e8085103a24e4451882311d621bc8c7888923023bdc52483671e4a15bc8c24a4980ba085c12b8a49073219bc19291931e4946063c38f1b00ba021440e89391146208c475886f231e206c49b884111120d941cc8325230146563c38f1b00ba021440e89391146208c475886f231e222410b836304ae0e6430c866f064a3c948c39193a1b63c528c7c05d0f121e4c792918f23230d8c1b291850ade3bda8c7c21704ae094433582d11e4246363f486f0a3170aa41eb51858cee1e0c3849184a16742cc451518983ce06428c3c7a9230b3c8c78a91838076451a8c0c05b1e363c54218803b089a112c86d85150a3a130c7928ee31d42150c02781a702b207840c850db807611348a385151e46194c86d47878cee10e424884688d533c7c78e8f170d521e1a8bfd1790b4145f63778f20a2f7085c33882568d531aa478451798a2a113478a517785f22e328b1c1a3002607ac051810f026a3aea354c05f22ea02048b186a8a2eb00ec78a46a99e4a19c410b8433103a20944118939112a23ac47e88b710de116412b82550ea60b4430e86a70d5245ce79091718ce61bba8b1c671042e017c3d980851046458c475836310de095a8b1c67522c5459e10b836522cd45be0fa8ebaa2cf095c8b38866a2db0b4c12a516b8866085c338825708b20d8c29d8782a2d30b4409a51638ce2085c219881d104a208c49c889511d623f445b886f08b2095429d82d122c61e0a862cf171e36017c79290c522c1459e49b881b0109459645a915104a91e1e78b8f090ce2085c78d805f086602144128823112a23ac45b886f22c2116412b82551e4a14ec1b182d105aa1e1a8b1c6310e021bbc30e86a91e411e1e79087e90f0d4586219866d0a7e116287dc21721f5457e1b287970662424c887515da04222ba8adcf230a4a3b8a8acc895116d455e00a802122ab14b48a9c34f031d4546475886e8d77085c23984310d161e2437b8f2122a221a44388939112a23f445188b70896116489586bb0a763c9430e86790fd21c043be5151842e095c899825506c63c9416886f58cf21fa437a90d28f0f19e43c386f58c621bd28a7c55f0ab217328a6c3751e49452e16a8254a293085c333861ca28f10c4324851b089944f609e8ebb03ea44f28a2c66900be209444a88b7217a139c8a1cebb03ea06fa8a0c33102f1)) (q (ReplayFast.packedGroup 6 0x23861328176910b01b4037849d1e123c3c77b83651d762e9416991cd17010d2678b8e571e1e015c1a480731e123aec8ba867105a6444a1a4d1751e1e015c77b83491e111e6632880868d5304f403f43978cd2139c85e43798c621bba1a4c26b010642dc0bbc36522f5026e78e83491cae448c04d409f8096026204dc09b026e0d2472b8f1d1e2e027c145809702ee0d2472b8f1d0136027c09b8f15220a477204fcf17026e3c3c04f8ef706f2025c0bbc1771e110de6787809f1dee10cc09b825b1e12085c035867102ee026424e86970d321a4478d8379072e116445a88eb10de45ec12a836305a645bc81943978a763c24035815f03820d8c8bd8867126e221487a81370d5207d475d813b1d42078487f8325061a0e5a1bccf0904b619c40358217086604dc1bc8459116a23ac437917b04aa0d8c16882d320aa3aea1bccf1b1e1e3c248ac8f25026e14ec3548cf3138626fc384863905f61e0c3be8b8d06f20aa437382e08d534564792867100d61e6479187090f061df41b187e922f63c844388895116e42fc27391c71d7505de338806b042e04dc00b801900923a8409d8ebb03ea04ac0dd906f05a20d8c8a888b4813f10cc09b806902ee027c04b9145093a012c78d8f151dc61504354878911c105de0348433026e096c784867106ca46dc8bd8f2510d221c449c8895114620ec45b84590a76150478d849d0f66168c04c85150066012c0248f151dc63a84224815b018e05da679cf1b1e2a3b8c28e8f0f1e460d7429a8cf2a28b0d9478446a991c21aa431d914481370d2472b8f1d0136448e21c8677092a11a25ccc217029e05247508ebb014a0b4c031825915db447408c4929a1861c0c3ad919510e114e629685a681370d2472b8f1d01361f1c78b912323021a6424e85391e11237e02580968a733c3c29c804b012e456c4948ea08a733c5478d8f0f0f123b8c28e88df1e4a1ea4791835d06622e6429ac5350b7614e246fc671086614fc1b388de925305245768eba91bf1474022859311b6237c49c88eb114624a422686150eb5460678b8f0f1e12473c78787c51e36096c8c0915980d64712891cf0f1e2e10cc77b80692246127478d85411e1219c4573c36515cd44b61f382c491c3056c28e81a70b26211444a88e0a2473bdc7878f171e120d945d283810f661db48968f1a81373c741a48e5701360a2c78b91db093a3c6c78a915923ba025c00c804b1dc6147454b914d1532448c28386530a6216e48e98570a29b14ec29f914d0381477678d8f1d0692395c1458f1708663bdc03485411e12085c3388459115e24e445187ff1076025c019804b00923b8c750815b0a3a004c0bb80bf0891456678e83491cae3c5c04d91db1e2a127478d828b029e3a8402091df1e1219c403582170866052475d80a505a647741d98205037606fc0ac853b002611648ac880ca3bf3c741a48e571e2e026c8ed8f15029e3a84020849d1e3610cc77b80690a823c243388459116a22c4475892510de20cc338821700d2052475d9121014a0b4c08b819704b14776338821706c60dd412c8f2510e245648b051db85161a8a890c67100d6085c21980a505a6448440688090ffe22544758939116e21bc418845904b2068408b4aed84ca2bb28ecd1b308b146ae8bd90c306c646ac79251798ce201ac219886910e224e444a88a3116e116429d85a322f2010478a409b990e026a8ebd0bd23ab046488d88b0a28b1e4c8e98f24990f3c5432286491243451478f409b9e1e3c5c490809b1dee321c351849d1e3647547845151a2a209628eac26516be1e643c98f231e4a194c8e9c6750d3947462e385c30ae1473e1328b52990f3a84787843304b63c240358c870d22127404a8f1b1e2a2a743cc87931e463c9438491cf11522284475893710de22b48b551cf8082112c261918f8faa3c7a643cea11522096c57681491d752bb6338806b042e10cc16980a504aa447c434887103d624e444a87ff116e116429d90f5037a3b8c0ac803d0025026e7878f1708660654034918f1e1219c41b2809b093a3c6c2a08ae788b222d4475886f04ca45ea04dcf0f190e026c55f8afd15da012c1c9839515ce2bd418b83e506ad321e7848f0f02923aec13282d3190e31e48e6d0e92397105c8e0c3d105bd466e2619197856e2db28c7c0691e1e10cc12d8f09042e19c41b2825710e2225445b84590a76150478d849d0b49248678b892104b6456e024814f012d24864908f090ce201ac10b8f0f22b6127404a8f1b153a1e4c3cc8f251e461c248c7917b04aa0d8c16a90d31e41463e54e867100d610cc4388895116e11642c38a9aa2b7053c548513d8092053c04c4921829e2a12354c0450a3a056c22681a71142185e49b884086933c74354915b227a0d243e0919a86930d2433b915b0c7624848ba86170c263c2402e8083104623ac4378255231e465a818c1f5206204aa89ecf0f04fa47048e5913d1ded472e8ad917500b6020c41188eb10de3c2430b861323930d9412b5193916a464c3ad51c783ea41ba8d4c3a704111b861ba83b286931b848d4433f86920cfc1eb51c5a2c246cc86151c3a2ea020a8d4c13722b63c5c09e8ebb027e3a84055805f0c2645d404191a91e11430e10b90c2a38304fc750515b8dc2456a8dfc34f031946f60ad81a6a2b704dc8ad805b00b204fc77b8ebb2362) (q (ReplayFast.packedGroup 6 0xa045af879720ee3c8a88cc075204944466798eba90232044467510b8f5e3c92884c63f0f1643f2882d1b71e4a436e37d8fef0cf23c82840cf171cae001423d892105021a042518b52810b021422c4fef800a1bf437d8f1f1e423c7635687e90dd5248600288e18d020a42442c03b000a19042188281120e242c49c88eb1146208c2258081097e04fc89a8ea09087001433191310f161bf449042b985722092234c53b08cb1e043f4809b8df63c82042c00508f60a0445689371036470a002cf1d013619dc21c808508de00142348e56800b3c241338f1d013619dc21c808508de0014232456ba16e01f2002c0051e1202141b888851e49159e2b585668eb301dc88c466f8cee11ae21c88e088cb3fbc77b40059e12085c02e80051e4a19bc12b8867126e206c04d91750eb201d475d81a7827a01f2002c08508de3c7404d86771e12017410b81a71dee1d6403a8ebb05a60944433886d126e244440d88430009069e21c80770ade11aa002c0851e12017478e809b0cee10e4237875900ea3aec09e807d000a069c29d846495cf019c88549298bba14ca234c07108d123862378468910b3c7478a847f1e36026c33b843908de248a422c26b00ba19bc3c689288eb3026c042846f209a3c72354c5ef210106a62c58be881373c7478b809b00ae1d643c481a91cae01bc0368ef71e123aec10b86710d523c3c3e587b50f823c6c7928f230a820dc4381875b124e244443682d304b11aa642286a91e35211604d81a91cae3c240378ef706ca3c5c33887590f12015c78e87b30f7e3c94791854d0e061d6c493891110da23823acc1a91cae1d644428f1c8eb33c5c04d81a91cae3c24338806d1d7601bc77b805708663c74787826502ee21c444a88b70eb219cc33a8f211e4a139c2a6845a8d531aa478b4209884608223acc09b0352395c784806f1dee3c3c1b28f170ce201b475d805708663c74132817710e2225445b892b15ce3c942a6845b09ce3c844228653200e3c8c3ef87030f1a1d62573cf1d108a194478f86f91e421fa48034845810a11bc34d8f1c835306a478b444f86621e34422409b9e2e113c04d87c51e39249632485250e45211613583672126430a04dcf17108a026a445c937105d211678e8845110b0a2c042846f0d463c72422c1a91cad189e02f815b0c4d20ce01381348c4f0dc42a6910922f5113e3548f1a835711bc34d409b9e2e3c24338806b042e3c3c219808508de3c7413281a91cae026c57386250c4e187c31086511e2a3c7c0d58ebb05a6222c12a886910d624e449288a3106621142278ee302be012c01880a3223e04640f584e720663c8480386ef08360a9c16f444f9e2a18ec4428045089d21162618844973307d40de4ae78352395c7848f0f04ca19c40358217010a11bc78e81ab1d760b4c12a886b124a20cc445869b0ce63c842738119014a211241dc06b235506ae0d48e570136021423781490132005c8cf409b8352395c7848f0f04ca19c4035808508de3c7477b836502ee21a4435886d12722494488882b107620cc4218ae70ca23c5478f809b1dc6027c09b81491d760b4c5cc911f0236003422981aa973304dc89e8b991d42043c02082b70986035a04dc6531e463c54442804501352b9e784806b1e1e099477b817710e2225445b81a91cae19c4219808508de3c745738f250a9a442c22d8ee3013e052475d84e721323c82573c08508de1a9478e488b8276211689e8ea08d5302142388f14835306a40424349927e222c1e141a988ea3c5204dc15b2281021678e809b00ae0d2403b807100ea3c2477b8e571d76085c35480850f121f2c3da87c11e363c9479183710cde150c381875b124e24ac488889510da20844228259034e06a4002810700fd021635480751d7601c472b80771dee3c2402b8025010a3c6c133813d076200041b8881d10463c9449c88eb114621bc679861321b50216248867704ce04f4042882311d621bc679866f12463c92354c0751d7601c472b807700ae3c24787826b1dee0d941d8c217027a0b4c00090b704a10d2604d80571e3a3c5c1a486a900de3bdc78483b10ce21e243e587b50f823c6c7928f230a824584381844786e2464a1d8cf0900da3aec169805700de3bdc3388217051610cc00a801f15ce3c6c2a08459115e22d449c88eb114620ec437825906c60ec41928f15220a3b8c1a78f23228e146c3248041088e3a8425f81e1029e03ea882c15b0a3a01140bc4ae79e1201b475d82d300ae01bc77b8671042e0a2c24e9105026e053c7508ae71dc6455c791919922f209641b1842d07652b9e0ad803d22411aa678e809b06921f1c78e809b15ce01cc75d8f091cae015c354506fa22233ca354cf1722ea1aa4338882311d621bc679c21704ce45b2573cef71e2e3c243388e570692015c00a802115ce3c6c2a08cf31cae099c2508b5299e710cc22c88ad126e206c12d80830002001401b912f026e069477181eb03c246a40c44ae79dee3c5c7848e5700ae2b9c7928267236d2b9e02b8f171cae3c248ba867108662b9c22c88ad126e206c133808295cf015c78b8e571e12099c5734ba58e121df2573c53b0cea45d42198083103a20944118f151272225447588a3116e21bc8b587091e4619248bf48858ca6469478a43499e2e0d2478486711e1e01bc77b843300ae221478d854115cd) (ReplayFast.packedGroup 6 0x142b283838d0a1bdc790410d800a3c5c0868f1b08ee1a042238f09000a3c5c0868f1b08ee1994219861507063bdc2a08459116a23ac437800504d244cc23243838c2a001478b810d1e3611dc001808500961994219806f02be453422c88ad126e23642c98515211e063c1d5839f0706025a30acf09000a3c5c0868f1b08ee19942198f0f04da185477b854123b241ca30acf0f1e2e043478d800508ee3c2413691591e4a000c042866500de057c22b8937120a44844904457842e10cc43388ad04ae461422c4447893e2f2a1c1c201206504360428f17000a112c643810d1e122f2c4de80050cca000c1348b5f0d16023404a8905153a24dc87d88671d76095416882ed05ee04bc5bb8bc1016202ac896410d8006012c784810d1e1e111c77b806f02be18541c185990b36417c1cf818e821b321c00180050cca09b43458905126e219c8398ef700de057c41d4085800a3c5c7718085021a115c3c4878f0f2a3c94791870908d2001423b866508660d8c1ba8ef70a8246f4883845888d344d4002445788ae001478b810d08ee3c2404286650866000c2348ef70a821e1422c44698f863c941ba800508ee199421980030d7623ac45a846908b11f0e001800508ee19948b08785916a23ac35dc86f1796085c1348b5f04aa025417d8a9c88af3c5c08680851dc6115c232c7b11e49115e00284770a7e4584456893711b2164c28f87bd1e4504360028f170896021478d8f091dc6001478b843308ae1e242328ef70d760434791878b1e4a09a437d8b530f863c841b186790fd23c543c285250b2a2d623e1c0050c7e443c4348f15127201142929060821b0014134810c8f6f025c3abc017025d1a1633c8684821b1e2408646bb800a096c882410da36e3c940ad80050e123c54022810d06c644d2086c0050c82199408686ba88cb1e2478d80050eae3c8c3c58f2506ea15942324757800a1bf48c744578eae3c6a086c217000a19942198003120e241449c89370ffe210443388ad0026068c12c8457021a0b448b1806d1d75111e002866508661edc3e18f251e461c0c2a6844722551d5e78b8ee31e12001433284330eae3c8c31f8f15008a149422688a911d6242c134868a8eaf3c5c77180851e121d5c00287c304d22d7a3abc003042e0014332843304b6185477b815b236e3c943db8bcb011a025478a8a9d0c82011487e8907120a24e449b87ff10ce43ec00982551d76028c8d3461584b6085c002866508661854791863f21fa241449b8867115a095c12a845906c60b4c29d91428c2b000c037825b042e001433284330f862f2c78a80950c822a7487e8905126e219c45690fb04ae095422c8ebb06c60b4429d90308a4718543ab40859e2e021400286651dc63c6c23b8f0f0f363c241368f150a33011484a90132271021604280051e2e112e2398f14810b15f47878ee3000a3c5c3328db91b6e243477b8f150c823c24136914b1e4a159428c90fd0896021433c809a88970114219886910e224e444a88a3116e112a28cc0450866241c4828939126e228c456844b8896113422c84570a4614642f984ad0b6e22142a9514b84da1e4486190b1a1621a2a838c06f029241c2486cf171dc63c3c002827f1e120014332907322be21c47918895121a3c5432080450d771aec8c749238cfa248a8a2c8ef119f24ec46751398862190489c482386e2208a647c433191d059e19685cd02ce144a897c52511cf10c42264085800a021447383631e423c243309081842e095a839c2170cce472272bc3f107ad24ae10b839705b24592473c0050f121e5c79187090d0b1fa43be45a382720202042c0050f121e5c3c187091e45000e72b80050502168c24190810a76021478b912f1e12199c4738ef700ee15bc792878f0d0a4444771882306c640cc0f581f51d7604f488f80030101208e333821704ae21c444a890d125641ca342c0050cce0a044128823112a23ac486868b0df61a1479048e7800a0a0429d80851e2e3c248978483238600143338281104623ac43788e722663fbc7925135a1a6026a042c005090610cc332805f010944c60f08188a24318fc3ca90fca103395c2d19081225e00142419134a22300dc041510b85022d4a647c54108b124863d38f2291cf19ec7848f211087085c8a545a38b463c6c4908e57000a0a04473912f1e2a00ec002846f0502020c421910a91cf00144738b528b47395c00285a311cf120478a45a3a1023c6c72b80050502168c7718037225e239c2b085631e4a3bdc041882311d621bc8998f0891cf395c2d18ee3006e239a421c8431049239e84089211cae00141408b53225e020c47388251e4a210e44a890d1085239e0028281010619f48888f0891ab153c2db888591aa24c447345a3a1023c6c4908e57000a0a048908f0f0b4615842b18f251dee198c02d9145191e22148985145800a1e2c791834f085a0ed22d1cf1b22423c3c84089211cae001414091451dee01dc0af81c106c60dd47848f25042e199c02e825710e2225448688430b46323c296878b1e45210e002828110854516002805b226b3c2489a91418cf6026a89ac005050245d48888081027a446475d4885910a3c52888c0050cce208c475886f22324442897c05d1e11448e3338cf2a243420478d89211cae001414091210ac23c943c88b5ea2433c6c4908e57000a)))) (q (q (ReplayFast.packedGroup 6 0x11422450558ce201ac3799049a34e0952818c515064a0632647c069191d404e476860a9e470afc3588f22a00b1514800c60b100623ba7fdc065072e0b5c8ea4fef862e0d5a7f6c31f21953c9615486389e4702b41554f2184ca05da78fc7390a5d229632280a500820adc06b88a521493c6e0f5820c9e2f401c8534f158ce6194434e44498a3a1122787c6530cea1ea434e4f0988360f5a77bc1d504153b8e03780969d7701bc87a4ea18cf640926dcc34f0a5d36de2a08a988f631ec489f4cf38b0e2a62643c3d121d12bb638487a70d09093e320879b049d29260bf8168937b18fc3cb868a927f1924473493b8f8e1a8a49cd0812366116249bc0a5116924c61698254917f19c416988be8ff71fec08c48c385a6230a495c6750f6a1a82493c7c50d45248618c8168923319d43d48ba49183230478982691e0d245e30990a48ff7446c3fd4911a2ba1162487c5dd121b14c4484c5c709ad241603890449207180c0ff4901897202d247fcdb50b9923de20b900091eb1eac43748eb8ca21a7a474c587178d239603182d30cce0952471d1b30ded23763e285a491b71a543d987bf0e2a18e206cc0d90061236680390989197402434248c38232447412a48c184fe099478648bf95da096245ec363037d22ee0af90f682cf3fd40b343b184ce0ec20d2c069034922d6031911e915b017488948a988f644a2451c26b22cd227e334892a912b01cc82a489188ee4482447c059224521161b38844889f0174227488d80ba33ca443c06b236d2216219912a82ef01ac0bb4881842a41e243ec5f5211121d62ee900483b707240ed41f1839607c2117c215045d07760e481dc83bf07240ef41d983920762224c431089107ce0e581f283df072c0f741ed839607b212cc21704b1094610b825088b310cc22c4255842e0952129c21704a51f9e3e787e68fc71f3c3f147e18f9e1f8222dc43308b51f963e787e488af11f422b484f913e213a438c8f711e91e1644a8784904b225441244b591d612d23d5c8eb0f55219e47588b4906b23ac41a464f922e193a054c9170151210648b88c29077245c45e4837922e20da417c93111751aae49d86aa900724ec40147fd92761ff2415c93b1181201649f8804904f24fc44048239222249a14fc939053d203649c882a8f8724dc3e1470792321c1a355c90f0d55193e481864e8c3b240430e480991fe18722dbc8e90b6d201647185b6900723942db45059196141225ac8bf09690f0e44883c28fff223c1e147fd911a0f0a14fc875053d02a641380a88027201400947fb9006004a3e1c7fb00251eae40480128f0b2034009439780ca0e5a3a9c06f22b51bde035917a8a3311e48c845138872440a116c647045912f603590be88db10ec84144698bf64232021c2790085119e03b846682d307440b442ab843e0aaa232c43b097907a60e681e8849708741254249843a0922122c21d0489091e10e82468647088419142cf887a144a121c21d048507fe0e781fe84af178c7fd408587a20f341be4005800a3c5c042806b1e1100160028464823711f428c409b8e621fe2002c00309263c6c002811b1e11001604d80050f361e3c3ca8f0f1e4a3c8c2b7867d06ea1eaa08dc0050cce046c0018f150c82124c78d846f013641f479282570096057c16780631d7611a429d887d0a2a146c0c78f23064a0d3c787826d0ffa0e62234c09b02be000c025811b000a3c54320846f087201bc23690f5038218bc018811d012e096c345904912121454488818f110e0c941ce83991e1d0b3e002864104d2093a12bc0050cce000c78a84931e3611bc1678ee2849f199c10b90b104ad046e78480031e2a124c78d846f01360014333907d1e4a0d9c3c78f0f0236093c82485190a2a146c7718f23009611360af9152823711bc00184931e363c54002809b20fa3c943c783671e1e199c1b1864100de046c771804b02be417c29d844d0d16242448888dd0b26145428d8784889b09a4002411b86c6026c83e8f2506ce3c3c2268ebb08de000c2498f1b1e2a00143c786670c8210c421c806f0a3a115c28c88a91142228c12d824d11d624dc49c88ff105e236c2c9853b0ea611b40e081bf229219ec00c81eb1e42025c36a811a889b11bc00184931e363c54002809b20fa3c943c78667042e190421c806f08d23b8c025815f20be117413486fb0d163c844838905127224dc4518867089a095401882d10c6a1bba234c0050cce0b3e134851885930b241e382ce823704dc08d409b9dee3c24001800500ce0214234846f01363c6c038843904d21bec79086f70cf611b4792853b0f1e208a37bc0670dee0212226c003009600143208431004e02ac7508041089a451c28a8785a2a63c8a37bc67d1fdd1aee23e913888d3019c0428465800601c482191410009026e033809a88af011489c409b80060214002809b092601c4225c67b2085111e332845720ca43f21c1c4171fd90436192818e810b3c5c002810d0f12021478d84770f361e3c3ca8f0f1e4a3c8c3848f0908d209a48d140859e2e00142258085021a3c5c78483831e1e111c77b84651e4a436c0024615912a21c2232c00504d246da223c00300960014037815f22aa3c8c3c58f2506ea29221c1c789000a199421987970f2209b47918f250e121f5478f84471dee41cc4388895116e116429d8382888f) (ReplayFast.packedGroup 6 0x3e140218e9300763b7c02c913ea347010c09e8e92a33f206c379888ea33306ac7a580431d260984135826f1e523d948a88fbea32b03dc0c643798c560de289cc03708fe113248fc051048d06ae7d88ef500863a4c0d58f651e9609ac01b8edf00b204f4169891f00fa3efc40d86f31262094433883651f363c14246913483573bd40d58fbf123f3d2c0218e9304de00dc76f8059027a15ac47241ab9e96010c749891f1e52098401b8edf00b2069c7a580431d26247c79482611f8219cc01b8edf00b2207440d90210de604f449891390c2619c47e18f9b0ca61f048cc8fbd035646528cccfc10ce6124434d519580863a4c01b9194923f3b7c7a580431d2604f413382870caa00dc02c807d103a206c81086f31262184c30c86711f36441c7de891f02b63c1403b904d08de46562268f84923f247c0218e93006e3d2c10b8edf00b220040528eb500a20924192834d02f2147c7e1513984e6192c1999138a327014c8a844479d6a111c84d410d809e3e14326810ca3233ef47cd85771e0a15045ad518f8f82429a8c4c3d7230b1c3419149ff809e46220b7d02100863a4c01a9105101a091415680d31f0a10c432088e702ea05bc4ff8800a20b18ec32d91051f094606021914d1d2544e6117913910c545fe029865b06aa09228bdc7890b4145e6321909a88db02bc23651758ffa226421247d78d6a0aaa196c52d0fae17342aa832d02c60b3a8b7c52d0b321d0a8b6c6310c421d0a2d1c03500b2168a8b5c15f0696063a8b3c13f000115562ad85550b99459625f90a4a2c705148d85063869606227e0cfc120c63efa8afc64122ad45560399154a29719342264fc180863a4c7d88f850076452c2898f9b21f6017c86d8fc10105457632690a5214212fc15690dc9f83010c7498fb12296144c7cd805f21b63f0440d86f310863d2a8abc8e7214a175c28084c9108216da8aac14d233d210e3358842a297452c76f5153903601f28a8c2870caa0d2c124514b80863a4c8a5914d80763e128a5c0431d2604f47e0805921b644fc40d86f31e964526335888ca25b0cbc89651438ca61ee434d51418fbe1fe289fc04300fa3a4a89cd12500f944d603b904ca25f193485245138cee144a88fc66b006a04e488f512d8c9608ba895c7c11f8544a625b86b6a2470c5c1bf5121914222ac82a8825026e020288fc2d9223b0204889d0b704a9144e2468512a20f19dc3e584910d4144168978fc2a207413c7d8407f806a04e403f50fb80863a4c87bc4751f0901fe02c807ea1b7010c74982671e9501fe1cb90ab00fd42fe3388f4aa1631d5c04c437386ca2d3a021c37300863ec424c84faa13700fc15990a0a11b14ec22d507980ce0d9484050498cb609226dbc5b90ae924161f68ffc91071954123404380860dce0aa8fb080873ef444183731f3624148248f29008600cc02580491f0a3bd475a84710a3a0acc48840439f7a220c1b98f9b2092010a223c64d1f09010e02184471f7d113628e88e6888f01bc83c809880873ca4482866508ee190c22684471eca1e6c34589072042414c0218ef502be04347c2444d8066012c0248f851dea3ad428e82b31b6d111e32184770cca24147a5806b088e1e547e18f85211a145428e844d1de9423602386431b6e239c45086f309bf0bbc12a444780d611dc332890500de111c7c2815f09bd41261b98f9b11063ef402690491f7e42347b282851dc542367a5879b08ee2414037806b211a3bd40af84470c823e12846c6650f36241408d8f84a093013444182891dc5241612d89051e520134771490584ba3d2a1b9c88300de3ef41b98033009a012c0248f851e523bd475a851d056624141598db7209a3efa6dbc27508fa2442482c46f092a244413a8fbe86e7220c1b9909e910724147cd807111063ad402483730131241678289051dbe3ef46db8f4b00c219c482488b70c2a24c412d80a0a093150422c84711f0936de78285411dbe018423790791f7e199422c88b70c2a3d2c1348930920b220c75a804900da025c4418eb51e0a3ef44828f4b08de36dc033825b015601b42a0867108b222dc30a9048920b220c75a806d115f012404c48839e0a3ef44828edf115e220a841c04d0131220e7c280a104b601b405b8883211a0acc79482850512420c7b2508d81322dac844c04d0591420e7a5824f1f7d244632690a12032239a441c47d08e23ec44418fbe915f3ef478289051dbe01b44578910a0f3126c7d850638df63f02488c46f1f62123c24d88df1f363e147df8ef500d21504020866512221aea457c46f1e0a3ef412d8fb1091e126c7cd85771f7e3e1403485410cca01043208459115e219c810890b11ce1a2c2c68bec9b6f0dcc7cd4905920a04ec7828fbd06e63e6c2bb8db6920b04ec05b8fbd120a418c2bb80710132013479482c905662a1a831c0a11e0a2a4454c909b0b122a741d28380920b3ef48318f05120a36dc7cd50639f7a15dc30080710aea0264283804b1f0a3bd428e8a969167418c4594243809a090a839c04d012d220e8278f9a849f019c1b2824e89bf046c77a4373891e3ec2086c04711ce08bc28a810c8657199c13782548537207440d90530de608bc850825521020f7c195829b08061ff4441837289b313642de84dea0cb1fa446550618ce201ac10b84330de6428c82a86f708b2028c0cd87c28893)) (q (ReplayFast.packedGroup 6 0x10a48928f850076020422384de88533efc0f38f291e96199c1a5816f1f36436c0218e9310de0cac84082d106c60ebc7e0867b1c6e1bc437787ed0c621ad421483d713ff058419149bd9f7e3f0433d81ab00ea11ac86d89398d16199c7a5416f80863a4c8a6816e91534654125416f80863a4c7df847b0c26206c379816f06563d2a0b7c0431d263efc23d8613103622a437990db03560b447a581771eca24e44de816f026126f60d5812105f20bec2168a8e9273436c0d58f4b00863a4c7df847b02de4182454cfbf0cca010c749847b0c26206c85184590a761bcc86d81ab1e0a3d2c37b832b06c60b440e2c1f5038920ce7c281fd1f7907160398833038920860398b988c27436c02180831d25164e0b181888a9700e409f90b522f1111e0d5807500863a4c16e8f05088e12f602e8f4a888f436c0d580431d2646ec04042dda1b6010c8d68e9283cf010c1118291001b0dcc0218e931e96017486d800d1e5200e42a58081103a414c22381e7035612f403a80ab028a04ba0f3c37300863a4c7e081ab1e96017486d800d1e5200e42a5808110361bcc40e9053204212f405d8075087238dc16882dd05b60cac12a8fbf0c26426c24890a1045e3ad47de8f85055a0c940559139214a239c77a84bf0a2a013c08080fd03ce412c4ff454b9f8206ac25e80bb06e6010c749800d1e5200e47a5805d21b604dc7d8851309163efc7c28fbd03fa3bd42a582d1065621a409f902120a63ad4027915c8a9706ac25e813700ea010c749812f0156137e09f8eb4897b12f40218e93001a3ca401c90db0a96216c850830509bd152e26f81371f3612f47a5867106e6010c749800d1e5200e402e90db0de609547d88f8509f212fc85288ab101e0bbc85044df9f3612f47a5867106e6010c749800d1e5200e402e90db0102207440d90530de6137c85043b18ca60ec225ec00d1e52190c7df8fc10c76192c7e183b18ce61ee434e437383563f0423780bb21f63e6a05dc075089500367e080431d2602ec006846f08963e6c23d8fbf0ce6195434f400d81763f040068f9b08960dcc1d88ef522fe3f0c0218e931f823d2c02e800d1f3602ec22584bd1f7e18fc33390db1f7a1e5434589072042460c7c244bda1b6010c74984911f0a3ef401d91af228d0ec605d800d1f363f0433d90250a76112c0218e931e96017486d80371f0a0ec47df84911f7a020c28e8821208e164c3c486550d390ec60218e931e96017486d81fd1f7a0dce2458fb083fb00dc88890b30d7500367a580431d2607f477a803706e600341a68fc30762010c749803700ba436c8d7400d86e6010c74981fd1dea00dc0068fbf0caa02ec0d58f4b00ba436c12480171f0a12f47e1912106a512f68c78fc087630d4c7c2437380863a4c0fe8ef5006e06ac7a5867101763d941b988ad05a20ec4013854a876306ac7a5867100863a4c02e81fd1dea00dc86d80831036428c22c853b0de61bdc1b18373017607d40e243538a4a24fa0fec00d1f7e02ec7a5805322a20dcc0af867100863a4c02e90db035607d45cc90330a760d8c49c400d80863a4c7a5805d21b607f40068ef522fe0d2c7e1863f1f0a00ec04188a9103a4084473871f169900360fe8fc103563d2c33884330176010c749805d21b638dc01b8083103a206c37990a304aa12f422c82d1001a0cf41a386f10fda0f5c058812f02df05347d8400d8be6010c74980372042441405d8fc103563d2c02e90db020a1b4471a8e390492005c028812f1f0a3ad409b864111ce05bc280800d0b6d07f60d58f4b0ce202ec0218e9300ba436c71b8f6506e60ec477a8037010622b440e881b224a0b4481086f32146242c88286f708b20d8c29d89bd1f863b7c013835303fa071276fc1ab0a9707d409a4353802e02c41a982488763436c0218e9322fe3f0c3cb863f229a22a205dc0431d2606ac03a8f9b07623efc23d8fc11e9619c421980731e0a017486d81050da238d471c8edf10de1bdc05d8001103a206c85184bd08b2152c2a3819b1f0a16de810805d042e00ec320880111ce429425985d709da20542db40bb83563d2c03a8f9b00863a4c02e90db00e63c141d88fbf08f63b7c43786f7229a010c749847b0ce210cc02e821721b638d471c8083103a206c81090a3097a11642a5819b10023e14259864122ae02ec8524edfa1b6010c7499125229a020a1b9cf4b1e0a436c7b2838106e50ec67e081ab1e9601d47cd80731e0a005486d865504920c941d88f6502ee0d94436905d07321e2485343b18caa3f0485381ab00e601d486d87cb232106ae0218e931e9606ac1d882612332014c79443b1a27e010c7498edf00b23e1401d91a30102206c3798f4b076224c2881c325045d0ec61d8913f00863a4c76f80591f0a00ec8d18081103a414c81081ab1e96184c33388e71f7e14548c98f29045e0c940c6909b03c23ad21d8cf4b076246ac33886671f363efc03b9102a35744fc0218e931dbe01647c2803b2346020440d86f312623d2a4ffc04f13fe06447ff80d887633d9489f80431d263b7c02c8f4b1e0a0d941d8503191ce40c411751a3a3463b7a89fc46f1f6244fc09b84faa27f44fc40d888b0de620740218e931f0a12047df847f1f7a11d47cd87591e0a3ec4237803b08623d2c10b8edf00b213ec0a98eb505a6469e0528251234b045c0cb8800a27f) (q (ReplayFast.packedGroup 6 0x9cc69b49f99b5e099c69a49cf939e09d41348dae939f36f412e8dd28297052c808495787aa0f3c37782df0c5f053480844c183a2074c26080311bf20f241ea82cb1baa08746df825d1ad20acc4fc81cd139e18bc2e585bf0356137442d8a110de6031c70d8957217a382c821904f012a0a4285ec1d3039e19c403590bc89830f241ea82cb1baa35a436881d3039e10e46fc8e0b008219c403584c11b7e0acc326825d214245a442d44c19baa10e4705806b0ce237e4020862503a6073c123824b04b6130471482891a9604fc23a8081103645a637990bd9262231e12a91691b01130612d8dd50872382c03586711bf2010469383d5038e07341e784730c82471c8e4905710ce239c85290bd08b2175c26085010be6200c46384ed020a0b4c16f89d301a2281a8e4c06b0ce2074c0e7886f11ca09546c082d11c36052c09551c79bf210e470584730d02096c6ea806b0082352c14a813f06960d340408d951c6620748108352a38b1bf46fa4a0583a2074c5038a050061470e15a8d58a37b04dc80851bb83a6073c0008043026e04b46a948b38a7e22cc8b04245869a09128dbc0d103b946c62e980d103ba0dac8c051af8cae14ba8d6c6010eda06dc2ba51ab8d6617328d1c1af036a00c28ccc5ef0f9e07242ea8802a32b15dc2bd85070b4d464628385950a610b9e1aa82e6a31f0a9c17251818ba613228b7c72d0e7a18e28aec5ef06e6454683f860aa29b18ac30f8742a27f12a42508677204944e62ea80c486e7101c1b9512b8baa031480f860aa24f17b4890c5d5018a441680f860ca1f7042487bc1f121b7214430750bf81e607a2855c5c70b8615d2830c1f120ab214430540c587c603140ee5047882610843fc503d89f613627efcf751d0a11d47c44fc388da1732173c65b04950b8e17383cd05c53f0628088049f7f021417049358e9224d27dec50f02d13ec620685fd0fc93e6e34487a4902f205c3d24f8587be08941c9833a9ecb19641234f4b82c2063a449c7cf0e960c4c44987e29e531c444ff4f05820a40f277cc7e906f93bd6189838b066d3b7e2e8858d0c0d3ad632d86590fb90dce2f78372899312b426449358a02160c2a94817902e24d249cc5f512713a4e20087e2937b17e44de424d849a0e3c79749338c0e21c449940db81ce036a72fc2a1083e0b9272bc5fb081a26f2728c6dd0fc9036e06d80309c9f08c41464e39862e0d6a71ac5c309b52e6625684c4927b24f437f48d19fa21f92427c84f11a126f636d87e492731d243f148d7858a22b632c824891531f54163484d84620d62419c5070ae51ffe25684ec8fdb03bc16546b5a07213b231dc5870c1d184e20687e31fa607c226fc6e50fc9131e3f288c909d9077e06881de897b104417244b38eaa1f8a1b9c74b0fc5077e21f81df06d6131a0efc3df0bae03440ba81de86df0494172436b9082213216ec8d712890ac623285cc855f06543a2837e85370e841d186a283cf19541224069906e215a033c1e700ce01ac0348e4e80cf079c72f80671ca1079e02d805d00be3be20e2c05d08f219c404190ab08b106ae326909a834f2a545448115150505be32a810d809a091a054c2712135010e02c81a6801b3f040d582dd01763e6c85f816f06e600348c08fc103560b7405d8f9b03ce436c08280431d2638d471c810d1e0a111c7a58083042a10cc40e881b20a61bcc85190a10dee42f422c82b1055e0dbc1b5819b0ffe200425980a8821b0a6c40e90532042071477a815f02de0dcc006918103ce436c0218e93088e043475a429b86e6460425e41c5801a46047e081ab05ba02ec7cd81e721b6010c7498e351c720dcc0e28f4b0ce2137c0b7829b010505be0e28f65001a0b747e0816f0ce618ec325912b0d35137e7e081ab05ba02ec7cd816f038a3d947a5867106e646040f3867321b6010c749808310361bcc85184df191e1bbc7de86210f961a6a0e2c373038900367e081ab05ba02ec7cd80431d2643dc0b7800d1e520a1c7b281c580863a4c7e081ab05ba02ec7cd8f4b0ce246040f390db0c2622b440d82d10de6428c0e2455b80e63f7a26fc1e721b60b447a584298ce20952196c743062e395a0e2c1770dee11640e28f0485bb010c7498f85007605bc23781ab05ba3e6c19680731e963c1433884df1036428c6478fbd092e3ec2196cf8505ba3e6c0218e93007611bc0f390db03560cb4794864d088e3ad405584df1036051486d84290355137e23784bd83ce184a223d09b027e42d2214d0551e950cb67c282dd1f36010c749803b02de003423781e721b606ac14386131e963d9440d86710de6428c83c82552102116478282d1038b0d8c29d81c485bb05bc2468fb083cf010c25e8e9282df010c74984bd02de3e6c7df81e71dea3ec47e0867b035601d423580bb21b6010c749848b1065079e0b78f9b1f8219ec0d5807508d6436c0218e93065a079c75a8035224e3efc7c2864102de3e6c1968fc10cf606ac03a846b21b6242c49c41e79f0a079c7948053043a10e40d58075015600c40af8f051f823efc33d846b00863a4c01d864105ba449448589bc865b079c7948053035605bc7cd80751f8219ec81280bb1f7e38dc3c484291eca1e6c3cb8fbd1f86122c2ad85950cb60d54432916f065a009c318846511521362214c16f1f363f0433d81ab00ea11ac86d80431d26) (ReplayFast.packedGroup 6 0xa0415c4e3f80121e5422b4d5d850235bc6e2854b00ba376a1bac3750375115e3ea8dfc832300240c887950f1e0a0422b478f8faa353a22bc00903221e3c3cd803b1c7e115c45086f30df642548a38d5d236a372a71ecdd70cf2376a6aecd5d0cf619f471e514780ba095417d8080a12b00240c88e3f0df61e3c32f86671aba002271fc03b0f1e1e54320881d2042239c37d8583212a197c71f50958df6451c40d90a30cc242548f051478faa38ea84ac67b0df620748108e3e8cc3017c22c419183220a04330881d224a408448591e7212919860c882810cc2190422b9021120e1bec84a91b90cbe199c6aecddb1e3a47a222bc2810076190422b88e7228e14548df91671ab946fe8b381cd1aaa46fc6b651ed83a20734029818a832319846968d3b032246ee1348d36832306443338d368323010432081d1039a1a2c08d89071a62408482988e7228e06ac28a8d4f1a6a0d3c02981908cc319040e881cd04fe1984345811b120e242c8109053224a46ec6968d31008206ac47391471a6a14546a7805323d70d540c8466184fe197c330866323da20748f591bb23c947b681091e6a37700ec8b391baa3d735348f4d1671ad5479e33186610cbe38fc6a691e59e3a354271fd1830faa38ec78e8e3ea3c31f5470751df82aa02628e2c439094936e60e881cd0b7e17240c58db9031146e6331878f0d15466e0e881cf0ac606f2718c1d1039a062a655c42d041929061b38a40984307440e991b8918f0b8409a48078ca2125c34d47bf8f8a1a6a0a5c1d1039e06f2004c0090296352c224cca31c35052e00483c907aa0b2c0a58df91ad200cc7188dbf00a61124714828109021efc8ef8dd48f7f00241e483d50596052c6fc80331ad238c46df8053089238a424082811b02168c40d86f311ca375235dc48b089511266fc86bb089211bc23a904d1c151aee1338dd4889337e47188dbf1b2a1aec40e881b20421bcc1a98e33232e11247058dd50eb3074c0e78671111a231a224c6550cee11243df8491100e1a8400682871baa430c6f244499b2a37e40e685bf0b92389429884490a3a386c2468cab01a2308235dc13f0d7628540408e251b4e017c3ac8e0a9c6304fc13981ab10c644948cd8e291c62382c02f84750101466e13981ab10c6449409f84810102465e02e8dd49c6309cc0d58863224a19bc2d18d810a26386a50ac05b00f91aee8b3804308f2120c6c08e0b1c36144c714400982960f241ea82cb0b9616fc71880090d76465c26e8a15233637b424d91c4942b16fc2e584dd0d760adc50a815509ed470e052813b01ad465e0a58e3100120f241ea82cb0d76172c2df8d3d098613740a58e3100120f241ea82cb232e1aea651c1cd039e055410546bb8b9616fc696804d009613748e186fd1ace1aec6518a15942a2db2651c6730936450a35dcd551ab2357c1e485bf07a617246b6835f0a6e328a31ec6530f7e1a6a004ce31029600cc00491e51ac219ec8f38d670c7a0a0435d91e110c6410c892846f23751aee01980531abe35546b18481050219ec821848b1aca1aec45588252375479e00491e51ac2413c6b151e58012052c8f28d5323ce47a423a8d5ea3d300cc09e805f0102206c3798d5b0ce224c28f3c2671ab547963178d62a3c3470c8508d58914b017c6ad82670c8b19c48e340099c62052c01980090c8a478402f88a50dfa35fc6e982670ce2471c8f1c4751be9229637e8df5027e11d445251e1a3c21bf470451e18cf6410c23791e10c5e1bf46bf51e1827e22948e251df80ba199c8e3464580121bf470c40098c8a38c4004814aa3b7017c8ecc05d1b95002600491da8c8f381c23f8de8801309cc323909b10c6449442f882d027e0adc01991d901ae002403e51dd9c0a11e470a51d98066130c3238673142a450c139846f091a111c02f8de88c8b38c4339813f056e052c01983c907aa0b2c2e585bf0b92477412d864500a6195411b828709ba476c5b684c3142a37746e4805d00fa206c37990c31c021c243d487430d36125c298464580f600cc1e485bf1b5e0a3402e87dd04b604fc32987c123b219cc34d8db308de191485290b30101477671883b123b70f242df87dca3b3130c6d948a589862292651c5250666328a8eac4751bf5473e2f89060a39305340954e3187920f5416585cb0b7e137437c8dfb233635aa15cc2b922cd052e0e881d30296473c10e8031239238c415b91d49c6316fc2e584dd07aa07341e78d691c620b846ea82d5145e03444e951c987920f54165814b079e0b848e451cf82960f241ea82cb079e0b848e751d58df235aa8e7d1c3239328140e981cf026a28428e1d1c9238635a28e4c2b3056e36fa508ca1105ae0b4c6eb4a118b9617142df85c91aee0b5482c49e183a6073c09a44c183a2074c508414b89820f241ea82cb03a2074c4f082b5056e356410e80310c4a091c12d8d63056e10e46b08d5f1ab647240358671029634b401d8475238d4726319862d213b0f541e7909ca38f074c0e7813520220b4409b911ca2d342dc0404a11848e0874312803093c30f241ea82cb098216fc2e584dd13c24044508814d142942f61ff8424942307440e98a11142600c250acd63098637b24f0c3d503a20f3c0e981cf05be28148b48031142a278485e8a10a2d3073c50b8a1313c642f608a8d790986354a4fcc9f904ba))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c69d87d51a9e1304353868f0cea35441be83670f1a3322353cd3b043a34f42df85c91a9e13043538053046e34c429b8525066232fa353c65103a2074c0188a050c660c0c18286cf144a25743fb84f10d3513061e483d303ce1304029835a888f0e7c1ad42539a9a194469a88db088e12fc36786a71a6a193415982150862353469083d5038e07341e781cf1a6e0b844fc82d50cd606ac61f8c6f1806216c42f828d018e02fc37988fb10ee0e1c187887304a60c541ff83dd22e9236e69a865f0cee34dc4fc8d3f05aa01ac0d58fe304a9111e3268447035602a412d8d3b10c71f1c34e44478c9a0acc020885f10c620b482b91c3214a34bc23785130d3634fc3e284711a89052e00486ad0296111c32888db010d191e323847908ea37c24abc039006a356246dc6730dd6236c3f8869a8d1709cc0d544478012052c02d8d671a9237d401a813f14821a2c6de864d0f66111c02e8dd28f6711bc23a844b1c111a2e6a48a410cb21a2c3d9865f0cf63cec6e980811036471c35d47b38d5a19640438a410f650b9e02982e68f67374c46d805d08960204704881b0c5e19c435dc6f3111a35fa0a5c00900b60f541e482c50f66255c6b38a41055a1964345814b027e00d44488e230cb2087435683d30b9238bc3138e09087219ec8a386388c4f017c8568518829704fc01a86bb1c12017c501865f184219e40298e2f1ba6364c13386270102369440d814b214614ec3304a038d76382409f8035140638bc520866d00be07440e780811036428c4428661212a3692501c6bb1c121ebc5208a0308461fa43fc4a4184ce374a501c05f027e00d4040917d103e0b4443b830e940319cc375495780121ab4339895691b70f541e781d3039e13c4377812d05bd1ece02d800907920f5416286590d16074c0e8821d1a7a3524339904f1a7e1ecc6a288db0062014c1198d310d3a14743c48d3700d61eb46a28d3f1166354246dd04f1a6e00743d98d451a7e19cc32c85c50b92236c34e8249140235442b8853f14060c241328a51075234ea500cd451a7a16fc2e487b50f5234ec2978d4f04ca146c50048db8f66351412d82871a7645644488d508f6719cc32c821d0d5a0f3c1e985c9100e125c3d987cb0d3e354469d837d11b6290469b468b88de112c3458d3f1a7a35242388673181b1a6c3e28d448d1711bc345847508fe382470389238ce61efa345c46f1bd237d423c86730d361f146f8405b80b61a2c49188a588de112c6068483090211ec4524c0d9a7e11cc69e492380b6231e6a084811bd91a2e02d91c50902167637d8dfa88af0f541e781d3039e231a0c8c81d00f9016e0c88e3f0502016c2ce8035027e115c49186630cca017c040881d1036449481090a312161984691853b0df637ec32088e70d1614548bd492388ae064402d8d2308720f540e685c5079e074c0e7848b12461fbc17081351422335466c8cd7188e30343e786db081a17543544d238df6389a331c6fb1c19115e0c8805b08ae229471f859d027e00d400482811a461aec331865f1b9601748e38081233e35ea331c6411e3a38443318d53224a242c345878b23c1354e01a91d90101348e0c88d2308ae1a047039167089522966f886bb1bd1115e0048e3f0322016c2ce813f006a0a04332805f0102206c89290a31216198429d88a51aa618fc22b4d538cca07440e7868b0f1241947008885037a3672452ce3f0322016c2ce813f050200d4332805f0102206c85186610a764494485881d20421144340864111ce42943458515097e45ec25284f28b3b0a0400486b91aca357c01d86fb1ad61aec2ce88a51ac2199402f90ad0cc1229601d86bb0b3a22946b04d2380b638fc140819100121ae437d8d5d1aca35646b580390d763584332805f0b3a020440d90a30cc2357c452c05f0cca348c14081c7215e02042f9881d114a40846a984e122bd357637d805b1c7e0a040c88009006a04fc6dd91f30cca017c2a580811b82206c89290a31216198429d8db30c821a2c3c487d520ca370c3c58d5c9b770a042e585c50b7e17246dd86bb23ce37042a58059029a41626ddd1f11b75167609b901123ad016e6b18e3f23d20a040c88681006a016c2518e151c0a37b4332805f0c82020440e881b224a4084851890b11ce198487e85150a761e242ce405ba3ea002471f803523d20a040c884391c2a016c40e9021233637b41a987d51c3d47d671f91e9050206448fa91f3000a45e48f88863224a016a8fac28100be152c00251f38502172c2e285bf0b9223fc8ec854aa3e30a042a5805d1b9d47be5aa80bf1621466e0e881d3043a00c40298d8e80b700d4040805d00b6466c6cd51e9827e358a8f3d01109160f541e782e523ae284456a51d7827a04fc6a94e3f9c7e471637d8d4ca37f07340e791bb829a082a8dac14d1a813fee052813b09ce3fea71fd1bb001206446a28d410d7634fc33288911aa238fc8da806b1a6d46d60e881cf110a116469990958a7606f271fc867121644243c748918cf23c72291c06523ad0ae613a91788323064469e8009050238fc6af82b90df637ec6f686ad212a206c8518889112237a433d90251e3a1bac29d8e010fbe198c29191b89123199428c88910cc238046fe853b15d9459e0048659043a1ab41e985c9238a129433d86391e3a451e3ea8714a12b168c3178d788573) (ReplayFast.packedGroup 6 0x11dc6f849fd93fa3822502c4e71461015602a8ca300b527f62388e2293c31bec6b5495b8c4a18cc36749239ace0acc6de47c19ac61a9e159800480ff01fc6af468b8b9617142df85c91ac20acc47f46459afe0b4c6e944679b5e0b4c6ba41358d5a45c203fc2b31b65016e02a81d103a601fc702843900b60874026803080b7016c6e68d6300aa0f541e483cf058a0014159825d02920b7c6be82d318de023c502405b9ac640446be813b00b501fe6b1807f026e04ec8088d7c80ff373402a81d10b7e17240e9807f08ce04d4134825d04ca38640028de1043a01348c99085006237b46c78e1f0a6e149451982d3029235f209acd6300aa0024338806b03a6073c09a8d7d014a24c4461886909ce414c70e86ad0dde19cc6108e19009a45e4002446787aa0f3c0a482de80ff404402dcdcd1ac601541ea81d107920f3c0e982df1afa0b4c4ae895b00620134162800505662b1202ac3d5079e074c0e7805500fe350470291e900b638741708dcd026a0b540ab8d7d09ce2b6202dc0551a82119c34580090d5a016c02a807f1c3219cc3778d411c0a017c0ef83d5079e0b7c3228dcc8d17015403f8d4100b63864004846f0c4e4772337c69b0d3e1f1c14646278ca2248a2b5ce1508fe37b203fc07f00aa3502235c65107a617243568f150c721f043da871480ff015403f846784ce37320d5c081216e210a03fc07f00aa358a03fc07f0cde06aa122c05d0ad6210a0d5c05523d201fc33b80090ca210e42e583d503a20f242df83d30b92074c26b81ab0d5a1b3c162821d006218e41198f150e4a1eb438a41ab806a373402e808110361bcc4218e1c8297373401a805d0102207440d90530de6210c6e081ab1bf501fe02a805b1c31015602d814b00aa359c7158d4900fe09146e9826700ba210c434886f20a6449422b8d7f08ce30840298df50d1636f2233c46b0b45091602d80551a9201fc0a584571482359c6bf8e2b1b2637d46e98431014a016401a8217223e210c23f88691c462004233815b1b4901fe02d805502960f541e78e0900fe016c02a8d49029638ac6b381d3039e37d423a8ffb239235fa02ac14b00120f541e483cf0ca2015416282451a5a353469e8627159234fc17086a708de11c460646a79ff6278469746279a9a0f541e786770cea308469b82e10466014c16a8627092e249a313cd311aa234fc69e85c50b7e17246a285710a62147429f8ce2848b0f54004865102960f3c31782e50c4e1a9c24b82450d3e284433b8c7904ce28d2353c6270c5e475c1ea814b079e0b940ef85cb0b8a16fc2e489fd0cbe19dc33a8a11146a288c3f782670d4e321463e86db20b127f6313862f23ae0f540a583cf05ca074c0e883c900aa0b140ef821d001219440e685bf0b922b245118a1113fa00c411d80530a6228d4133805d180231d40408c7f103605d43798d97229235c251acd5b1bae372c7fd8d7693fb28444fe8a3104ce375c6e584e71aed288e0a5862f0c4e475c1ea83cf05ca074c0e883c900aa0b1410e82ad039a073c12d8233046200040188a11103e25744e989e5144628c4516887709e20f8434c830f145e28d451c83ff0bb60e4421284cb1f912b2610e81d103a610e42468ac88c4f074c0e883c907aa0154162821d0012194423786270c8e10e433b8ac9806208cc34f462788de0914493429b9bbe11d46ee424580120f241ea8055058a194411981e798421efa0efc0350076357a02ac14b07aa0f3c02a807f8c5e0b9202ac1df00fe27840a582451592079c508805483cf096c133827d13f21a8c0f383a91b8d0156004824500fe052c564904f13c22b4c3138c030f960a6c40380551841300e1468926853717140e787cb0536201c2d290330cea4652313c0090ca207440e98647145a28a463c8031051a0eb4352862695a72b4c3238b8095a71f144038c2100a616fc2e487c50b4e2b2e3ea8536959313c446d44c18982280e17c82ef1591236e0e68873839e082a03fc0090ca207440e685bf0b92074c36786330c6a18a401888db00fe1f1c403869d0a5e0a1c02a81df074e0632260cac506062b4a0efc1cd039e083203fc8db048a01fc12d84c1140501fe00485bf11b6074c0e886510d9e18cc31a8031006618a4122814b0d720f540e683cf07a617245658053098208dc170853700fe1a6c3e287ad0fee21cc1be8a11180630fc64b8ccf197a33440ef8c0a987f0c0c64d8c95192632741c4843f1bb9300e64c8303199901fe2378497091a27848eb8001103a408403f8d5f180635b203fcc3f180637ec6f4807f1af130fe7078e3b00fe3612601c35323063642565c0090b7e0f2446d81d303a2194436786330c6a00c40e683d30b9201541ac8c03092e2b2a601c3c907a6236c1ac800903a6074432886cf0c6618d401880550b7e18a40e685c90d361f14565c52f0319280e139827d1b61236e3ea80088c4f17242e2857123ae00cc0e881cd039e0a1c508820d037a108c0338081103a207c8298877061e236c5018d650c4e3582501c2b31b8235d488f8dae91b735bc700868b1b8921ce2898647029a217e5658ca9060a2bd2353c059111a21bc892904f0c8e0202122c14b1a5a09140044253a12e035a122cd3d1a9a19441ea83cf0b7e17241298d3705c20b543538287048a464c6a78d310a6e149464e82ff18fd1a9e69b82d5079e)) (q (ReplayFast.packedGroup 6 0xd346f2879323a638da3c9c793116513963c487a911660032235ce1b0892046c714849b1a961234705805f1bf2125c712865508de0f241e98e332306228445590a3104a146471b867509ca3654888825b049211ac1ad44e58892386c24b85c90b7e14bc8f6411b8892386c2df85c909ca352c24c8c030a5e47b470d844909ca352c24c8e25180638cc3ca8df90a3617242df852f091e382c3328641043a11bc0e883c907a6074c0e78d95008a113408d88a104b6428c6478da700de00c43128a7504920d6c1cf81ba9807112470d84e51a96123c7058665093238946fc90851bca1e6c6018d95023609b46ea4c0383a207341aa818889cb37e43208681043a11242378e1b03a207340e9803b09ca382c21c848b00623894601805703fa3654041881d2042239c8c1851523d638ca272c2810cca37e4320844908de139464a85a310361bcc4468dd4992b02dc224805f0cca37e401d843108de349c0e38d8111b604dc04090af00aa207440d80730de6428c6d38dd50cc21bec88785470be6066c2db44e580be37e401d844908de386c0e681d3039e35a42728d81028e03ec25f90a5026237544508c7585a231d2272cdf9089211bc69381c7027a017c01d8081215e207440d84e509c2408485191570cc111262248df8981b30348a94c758de60952224cc9518ea015c6ea84491a9600ec1338c9b1c1619c464c8e1b032a46fc03c4c9b9baa11246a582670076325463a80571c360f541e7807500ee360416f8da705a604f40408ad51036054c60680a51ad1071613380570ce2071464ccda700e641bc6c04c958892352c2408475007611fc7148e0b1c4a32546df864d18ea37546df826100ee369c03a8d8100ae0f541e482c7027a0b4c64c8d69014a426c606885a993331d400a8e1b039a074c0a980f8992b31d403b8da71baa01d46c080570caa010c6f28287220d010e13382d306ca010c85b825081ab0354416881e99270f541e481cd03a603ec07f8051058d31d60048e1b02a613ea62ec1cd039e32aa623c64d008e42d48504c3f828a04c261cc81b05a6303610b888b0de6095412881170c32065c3e14c0b8bfa07c2601cdd504de38a2564ce1d1086373255ece0d1b52375c0e28e26927f06843aa8dac917f3f642124883991a31e408a8c3890d738641348dcc8cdf099c1408dd2845b0f541e782e514222aea104c87315090576133827d1b8d021e02a80871a5e34dc0398d3302ba21ac11682871a760d9469682091a960adc1e483d505960f4c1e7837b10e646d4563422d80aa00540438d2f02ba0f241ea8209059619bc02b8d4b1a5a01d469f8d370ce234d4116885b0de635040a68ac890d7015400a815d07920f5410482cb0cde352c69682b7169119be12d888313f108260ae8055010e34bc03a8d3f1a6e19c40398d3300ae0f541e786510412353417082d5127e350433a87ad0d3a1a6c403825b08de351442191b3191d08260ae80551a6e082412d8265057234ea104c15d0ce6194402a80871a5e01cc6998d3700ea34fc439820905720a1c337846f110e4792104c6ad0ce619440398d331a6e0f3c1e98d3b06f60d943778123157a0a3445f82ad00e634cc03a8d3f1a6e34ec790886b10ee07340e782d10246082418748bf804a008c3568639002a0f4c2e48c0b049511ae3da869c8573008c012867308d505766a08055010e34bc4398d2d02ba0b4445f415d9a5e35240ae8295236a0ae249fcd331a6e34fc2e283cf07a617246a883850af615341b88cc6857334bc0ae8d3704d2015c03a8d3f0ce2095437e8d4b10d2414c15c8d350cb200540e681cf127e0ab48d4824a927f34bc69b826900ae01d469f867104aa21ac43b830f0846083e0e681cf041d057669b826900ae01d469f867104aa21ac43b86fd1a9600540e681cf02ba0c3c2118d41117e048c10748bf839e09660a68130810f01540438d3f1a6e0b4c1e7810507aa0b7c03b8d2d10e60f242e285c904b219dc49f82cb1a960adc5628157091a1be46a686ef0de2443431087e9117e1a6a49fc0871a7e096449f848d1a8124fe12c8651010e34fc33b805500ee1a6c33b85c50b9244343d688bf8f8a15d212cc0871a7e0f3c08283d505be352437e8d4b0df635340ebc67b22f905761568c0c810f300c6a28451086634b4052810510e6015402b801507aa0f3c0e78d3705be01e410b867105a6236c0ab88bf09ca13842738d4d0de230fc0df836304b221a48108b8908a6021c6988e310a5a145469e8d4f008224fa043c80d1a42071c01e880102ba034c06a82ad056e0acc25f8d4b1a6a1964043415d82ba075c4029013171530fe0e781cd041a34dc0dc85651aa210b43fa8d3b04ca0d9c63b8295051a195424b9098917f0b4c33888bf02320d8c88d81bf11624232601cc031a6d30361598f651a69302e8b78f1d0e29300e2be810500aa00541ea83cf0b7e172416982df1806096c4fc826904ca352469d865523260924698834d1a9e14cc28f8b869807041402a83cf07aa0b7c3388d2d014a21cc02b8931118621bc27388671a9a300c8b0918d1aa1300e2388d3c95cf1d942b841c58a820712569c1d1039a00dc4ab90631aa92b260e7825505a204c2520c67115cd21ce0e6813710e528ce5198c4b02163172519c1071711288e7f38ad493fb288c4fe847308fa381a511cde91bea) (q (ReplayFast.packedGroup 6 0x15402b88731ace374c7158035035505c603f85d70a320004356805500e601fc02b887300121d642a58d611b96367c01a808110361bcc195913305a205c4708454b801221cc02a805700fe146403980010d5a19bc3ac85b70a9605c409188da8b6f19940828009039e00d404090af103a206c37990a30b6e366c19582d104b116de33284590be610cc00086ad0da200240e388850a8e1e4c19586f705a2066c0b88d2b0b6e38023c9c6d1000238f478e8dda8eb338246b38dd31b4a00d43388887010238bc40d8c7502e119be00086ad00aa1464039807f001219bc3ac87931c12374c6d2888702e238ba3c9c07f0cde015402b887300121e4c437912503be02023c9c00900fe1464337875900021ab402a807302e21e4c6e58d9f226638423c9c0550a3201cc0048dcd1b42221c710475985a2381402a805710e61d646b38dd3006a19c488e475980aa015c4398d631b9a00d48b4832a8cdf386423d8e048a97359c6ab8d5b1ade11ec443451980fe14642a58e088c8b0f4c2e491468a9735ec0048d610a96168c40d86f311ca372a28cc07f0a32077c03d805500f2199423d805710e600240e7808110361bcc85184590a7619143378d768c8b11ec02a805710e60024040881b2146449448586f3079e0f5416f83970c8919be45e86f68c8b002423d800111ca28d435686ef1c7a44243ea8dd88c6b1904852451980aa015c43980091ace35fc01a85190102206c3798dd30ce222322ebc5191c12152e2408de88a3311ec8f144e59aea0e5c6e0446b89ce42ba0aec2ef157101fe03d805502ba0a441e7807507aa0b7c02b80090002075c03f8dd31b5e356c2358dc880ff015402b807f1c5637046b58dfb08d712042a5407f92ae42e402a805710e6210c43791250102146416c8c6f00fe1204491415d879e015403a83d505be01dc02b801510e601ec000815d052a075c00484e508d6360c37d8d7e88d711ac40d86f30a3a223c8a48e2a8a3b374c37d8dd689cb00240ef851909ca12046e48d9d111e21bc8928a1489cb139428ccd7f090235e2272cd671b4a374c3228035014a3032245cd7d1b42358c6e6846b006a029461c446b8102168c569415d80aa00540008659048e09241e7807507aa0b7c03b887300f600242e283d3039e05742358a11157630d40ab85fb0d9a1b0c24584630cfa32041c287ef18ee24fc642448b839a00246008c7b0bb6114401180250b7e0f4c2e486390e5a1c542798c830e8a183422f848b11da320429788d318fe14042bf854e88d70f3c02a807507aa0b7c0eb800082bb000402a83cf00ea0f5416f800902ba075c508444d9b9a0b4c6be415d879e015403a83d505be31f2004c00102ba19bc0ae800904b6021c6a482b904ea34d20aec00904b6113415c808702ba11ac33a825b089111ae23583cf0b8a19cc3f784e5089a096c15c8009010e057421687f889cb113412d82b90012021c3e3815c88d7096c224825b089a0ae4004815d010d0ae602882b8889b00244fc44498ca2218a1bac80b12490ae632c82c3048d07f604581c4801300246518de104ca37320e2c14f00a9046e26990cc8013096c1ea83cf0b7e1724004811b00da01c403782df1b3635cc6cf826904ba0b4c6d28d990572464c8428da91b0e36ac29b84e71b3a149466e411b84b6456c02a40098012030600a804900a9016e0e881d30c6618d40184009823600240ca825b0b8a172402d8071139e1944060849d0f9624ac2bd85a4818336e4060825d0009016e004825b012e053c02d411b8012096c32c811b048d05c633c86ee82370b0c02a806d079e0f5416f887304b621ac15c893b1422022c544400982aa065412d85c50b7e172405084990936123c2b98db90a6203041348df51b2638240048e22818317242df85310b8a06542b98dcf1b9637246c480098a8214745f240019c3611240048dbf0002352c24d8e2904ea112470d80011a96123c705849b1c52199424c8e251bf200246df864d08de07440e780c1114240848518907191e46e487e8da71c6e1e6c03783751bc903062248e1b0002352c24c8e251bf200246df864d008e11bc0e881cd11ce113428a8d950096062a000cdf9001236fc3268047042a10c4224846f1c36349c0e380011c16017c46d81370236207440d91252042414c851890b11ce42942eb81c50afa125c714866504f643f48578459188e08bc2f984ad0a021c7c4029157119a03042958171100107166fc80091b7e1934023844908de046c40e902111ce145440d90a320a60004705807b1c4a12948c185191c6638dc32987a90cea1c2434e874304b6440a08dc8db026e0004705805f1bf200246df8047089211bc1398080800337e40048dbf008e11242378e1b091a38a413d9197010600046ca80091b7e386c224848d1c5209ec6fc864d008e11bc0e6881d2042414c8184001801236fc70d8449091a38a413d848b1c4a37e4326804708de11340fe88ab00ae01644128d81237a0002004c11b002a0144004411b9bf211242378e1b023638a424d8497091a352c7128e0b0076017c23584e522fe096c0e2808289cb386c224811b1c52126c6a5848d1c16017c6fc803b092e38942378d9509ca096c88881c59baa206c0e286f30eb11396224846f023638a470d84971c4a1234705849b1a96017c2358d951bf2147427286550492) (ReplayFast.packedGroup 6 0xf541e7805700ea0b7c24584e58cee45f2245c5d71bda2b2401d916883bf052c03f800900aa21cc02b8e051ac601dc03a80351b9a36842458d7d008637820a5c14b03be052c01c803b1b66000403f814b007607340e982c30b6e04021cbc039007607340e981df1b66134c28c414b80be01fc0048001039a074c0a5854109ee134c08d8147020204dc15682c30102206c85184e5188e35e41cb8dfa89ef15040a5800907aa0f3c0e782e1187e35f427b8dcc8a83000c33980010d5a052c1ea83cf0dde0b7c000807f028a07340e980fb0d9a03e212cc0252181052e02a80010006052c12c80730ce61ab402f800910e6020440d90a30de61bbc37582d10852366c44287e91bb5096633986ad2139066e05291a48297096402f800910e6020440d86f30006152c02f88730102206c85186f300aa01cc2ce84590296210c6e68d9b092e15046e7414b80be21cc040881b214601542ce845900e61bcc40e84510866172c0e685bf1bae2af46b58da9042e1bdc83c84970336379c26b814b10020a1c8f7459d8cd219c46eb425980be0024439808110361bcc02a8003000211ac564800100060154235805f001221cc040881b0de609642a5c451146a2844214425987aa0f3c0e7825888d7008c01286510d5a19cc31c869b0dd60f4c2e4875f22861c5222bd0a52032428212cc2e104b10cce25f866e81070514864407f810601fc00d801d0002000c32880090ad600546e48dcb08ea00cc6eb84570cd235dc09e846a810701fc00a80030012000402e83330c8e152c22b8a110106206c379884304aa19c470640838066020a2a5c01b003a19442b5433380fe006c00e80010006194403d8009066605c42a5856b8d5a19cc31c8f1d0c89152e019801508ae35f427bc05d027a020440d834b8de62b220b8c01500aa014432884d3092e05c2199c01500aa0144328807b08de0cac2698171924e0a343e588070c521b3c0738170865737b423a8e0482e3134c27b407f802a0154001807b000205c403f8787009e37b46c7856b00ba01440198009222220748108005229638520e3ca8b02ea2a020b8c00300f600046e6807f8cee005402a80510ca207442e285c9039e123483488eb0d360a343da83a50f9606ec2ba400380f60024000807f000605c424088c70b6e071c00a8033114a37ec22b8d79027a09146e441c7801200040e681d3023604046e48147055a0b0c3338d791b66223401c8fe3110105c6001807f000200246fa8e1902e206ae0a9811a82e300ec00a832b0f6638ac1228dd2800700240018df50076374c1998e0902e20054195867100ba02040d586bb103505c60018dd300ba01fc6fa803b00f600240008171038e02046de881d0cb20ae4161824b20420a541a5834d1b260d4c71643338006374c02e807f1bea00ec0048001039a074c199801500ea05c40e38d7f010236f440e881b058640843798101126212fc48b43338872000c03f81d103a60ccc6de8467843a0144018433380fe000c6e9800900ba37d401d832b01022074829902100f60734111864d038e0a44473822f009e364c0ba8b10865704dc09e90111afd071e6fa864d0076002400081cd03a605c40408c47103a0ab48109165020105c609b811b1c31000e03f807b0002000c019803b007200dc0e34003800601fc0008171066600042db8009002a015c03a90cd026e02046e4919f1af105c6001807f001200041ea81cd079e074c2a5801500ae01d416f817109a6075c08d8101026e0ab41618081188e119c195417182e237322a5c00300fe0004199c3330a96373402e859c8a970f541e781d70a960b7a2cec6670b3905c66be813d02e11676004800107aa0f3c0eb91c705bd0cce03f80090b3a284419980590656147609e80808657206c379832b0a39175e09e8d7c8b3b0414199c6fb0b9617142df85c920b2152c70e4215828a073c86441c79b66362c32c82b90586092c1a58294800701fc2ce8003006600ec01c8001039a074c2db8101058636ca001c07b001200040e681d3042a071c09b80fb023603e42eb82ad058622ac3318002838f085400480010666017c040881d2042071c2ebc4bf0c5d071e004805f010220748299021000202dc0e681d302020ab41618881038e36ca199c009000207340e98e0509a6046c0a381011af60ab416180591b6a020442e8880842b000435680090bae085425f8333204218be31a85b68baf014400a80b700f600242e585c50b7e172415683332042414c44088ff1b66071c09e8d750c5e000a199d1db23410856028804f016e00240e680ff026e085440e91db01010856004800120a608546c58db30c8608bc36783330cae37f210ad0210002071c6c683531c1e195c36741c78c8210c400481c700be199404090af1036428c22c85d70fa21f4c692821511f5198e40788808b3b01fc2ce81370002172c2e285bf0b9204f437d90591c3a046c00a90108b3b01fc2ce8663016e00240e3805f0cca42bc040881d1036408485184590df634a42eb8dfa8cdf0ab408045d78be6190485284ad22ad16de2698dec8b3b00ec2ce454b828e404228cc2c3020106ae02e80150066471a0b8d19f010101fe0b8851d001214640b8807f0bae06ac2a5803513c1152e02a805710e60024040881b0de60cac16a805500ae199c43980731b52228c62e8de68357)))) (q (q (ReplayFast.packedGroup 6 0xfcc07b82ca8c6b1b9c894462f88320f5a313c1a10bee07ba309c3ed030a03dc0f445d78b3a0df22e5c2390c7117161e882cc8b6f0d04166459d8ec61dac31c456b84620a5a2a5c2a1058d15063e786a8869717841a540338ce200ca122c267048914662f690fa8a0b0f8c8d8432b8e720caa27bc40b1ca106ae2f581aa89cb00dc50a44b58bfa184a259c3ed1099122e2c888e888d7018c4984467886e141222bc7d10e0d11363e986aa853f086414f4429886a12d21cbc3e3072d08b62fe822c842b101c10a435380d610a2022c04506a5051e32c8146810f0d14043416f851205ba223ce5720fe3f221e7c5d30c190e5e2ed91b686970ae432c82490667060c0f4432b862e0614223429b85ae3ec2116c40d0fc508562fa84b2841317f47eb8fd103de0da43f141518bb605420fec5ef0c15079e0e6838283bf17ac2ea860a8327064c0f741d78be21f3c30686a911da1b447eb90d9020a07c20e9c60b038b41fc3f141ab8afe3fc20cdc41705bd05c61e883c502bb08c41634151818e07720a5c4211205051e02882c30495046e0a29136818317ec81d81ec810f05848c2404380de417a019cc8f236641e2004c1d103a6119a001c6ad0cf61baa000c003000200240e2807102aa00cc7028ded08e23852004c00100120714045808916a500060438055018200040ae804308de43340e981cd01f20ab425f8147001237b403f8004810f010c004808d0411010e019804300aa21cc043807113fa2a42043c04300aa01c42e285c9006601bc2b983cf07aa01b416f8873001200042358a11010e0a2455d408780aa01c403683cf07aa0b7c4398a1103362b5456e8ad908a61a2a021c0c1006600040e681d3028e03e40ae82ad0086308402b8071000a021c4fe86730295021e0e981cd01f20ab486684bf001201fc6f640438182010c04c407f8c9a01fa021c0c1219a00040e981cd01f21b14156814700ae01b484e814a8067000c01980710926046a001c003010e05446a04033800600cc043804302a3054c46d40438066000c6a040338066046c6518e05194601b46be80090066010c65183cf07aa01b416f81cf02e221cc0a8417188e637b20a8c8830112288a021c0430006352465180431c31046e89e80548067010c01984990182386400083d5079e046c0fe815d00aa01b416f815082bb07340e9815c82a3002400081cd03a605440aec2c301f1054602a8873011a01b42268aba823700241ea83cf0236015443990b901160234036815d05be2aea08dc46f0012053c0e681d301f612fc07c82ad1bda1904002807f808e115a02dc06b113d00ce02184a30006021c2378d3d0066000c0a98086806700042698009039a046c07f8033009e01441568d311a6a2444292878e8087000c021849d092e3502021c0010c4e000400483d50b8a0f3c1e985c905c2016c00a805700fe01b40378a1102a205c40cd808911d61a8c33a87cb0fde0df42bd8042833721cc1ea83c9158a2aec14482c482e3249c1448ca30f81054602d801500ae01fc0e681d302e20ab40a880f882e3000402d801500ae01fc0a3814b02a30224493414b801200040e681d301f20b0c0028ded00fa0d2c42d414782a2046a03fc003001200040e681d3010e353469b88431a7a350443484d320a6040415682c31a6a01f6023864d2141016e001800100aa016c02481711a81016e000865103cd010e0e78c35190a320449f8c7680070004001805b0086191c237862700b6010c323814700fa0b5403f41479b9611d46e4407f80b6010c195805b00860f541e782e10002000c03f887300fa00241cb814708ea372c46d805d108621a4406866b08de194403d85c509e605340a984bf1af61f1402a8d6123860294351869b0b4a01e434588c30cea06e414386db1c221fbc14d83671995051e6f4805f1b9210a443788670b3a07340e791bb1bd2017c2378d7909ce116c29d88dc80fb47547064043800601ec004800107aa0f3c0a3805510e601dc03a82df09ca28440218157045a373470e807b02ae0f3c1ea82df00aa015c43983d3108621bc892807d06f62b446d083651bc101f602a805710e60a1c4ab807c80870004001867700b611bc328869b0086372423f87c51b9d010e004800300b601fc0a3887300aa01dc03a8001079e0f5416f84e5072e194433b846f0d36052c02b85c50b921f1402187b50aea4432021c04308fe09146fd40439b46010c6f1414b9aee09146c1414780b611bc001814700ae41320a3c14700ea08520a3c07f00b611bc001814b226a051a0a5c00100760e5c6f64147828e37346be8da1008631746f04147800201fc0d5405b80fe0004001865100120f540e883cf03a6016c1cb8147087219dc246851305be1a6c0eb8a11145200c402b807703560f3c1ea82df1422289c51583d310e6020440e881b0de6222c0a588431ab635dc6cd819b0f8e0dec660414b8b9617142df85c91ad6375c82c91a71b51051e000800300fe016c1cb814b0ca200246f4814700aa21cc012802300ae020440d86f31b96210c2b58e0c828f002400081cd03a6134c08d8147020204dc6bd82c300b2077c6da405b8296016c70241df8072020440e9021039a074c6238333225d016e0ef84f7042a016c02e80591aed016e1e7807f07aa0b7c27b805b000619dc00486ef091513de00180010012) (q (ReplayFast.packedGroup 6 0x11926d0c027004204ba6cfc0f505891c4e389850f064536761fa86cd1a96095a6cdc31f06f90cde18983369b33105c80546478802191a6cbc5110e291ebe3d787bb0e29365619083d69b27009c07d4d919fae3f444634d8f8032433a68bc5f50bf2345a6c6c8471fa226f45ef4d8b87b235ea6c4c2350e851f9e2fa87e69b0f246414a4d858e62095a425c1751095360e11980f50591360602480fa90d721ac1a44d7f863a0dfa6bec6f306a535ee2008d798722109247ac8971fa224e22fec74b0bf9224e21988f48bfb101c0e585fd096a224c082829905bd280614a8a0105c535de384877e9217106c485461d8e361c7430e4d5b8e2e356a6bac6df09d935ce00a812e9ae33f4427b4d6f820a31d620c8c749adb1c248a6877e9ad7066c1718d6987a23be247ac06b11ea0d4a6b3c6990529359620b83a11aca21644a2822d1f621d143688fbe9acb0e8420685fd181607bc08281952399358e2858509064502c616d80b09ac302141c081f50335357e0b681730f0935767eb8fd1055e0f444634d5b84460cda6acc6550591355e1f085d902ea076a6aac3fb0849231e20688c68c4f10143134d53880e26f26a8c6d105c1353e0b283229a9b21240ed484b90960ce239ac7350c71352e16582c700a241226a4c2731ce1351621e852e9a83014402783569a7f1b6c2fc87491fa21f82694c40113790a4e3af82928cdf1b9c337493f9a5224fc07e4d3d8366052a3e0c1cd0bce180c7fa83f1083a0c5c8c58fff0e7a45bc3e086e90d5134ee00a818a9a6f0fc463f87dc9a6b423c6414d3387e200748b78d3186b6014c1ac4d2f94020a52696c04b051934ae1828b74923f078448f4d29803e005407e4d278056007407c4d258bfa10340f74d2387e21cfc2ef87dc981710346054a7d830e40aa533ca7d0db6299a690cc83009a0d5a2c7cbf317ce163c5e4489f913e2efa671d117213d337615380e1120133663688cd7820a0b8a66ac59519a3141c8154ccf836643a2665c24106b9191e32387e49993087c1704cc7a1d201cc1714cc18bfe1fba641c3571906091a65ec6d10fc11f9e3aa87e699570c5c39b85d69953141c2ca8c018bba14ba1b6cfd118021f3c20281cb1fae3f44605836d020a0d2414c82e4994706cc0d6803094eb0c1453a4707880a1c1a1b6c4070bfa08b41b681ee993b013c028835c8faf177482d40b181621f5a64dc75f013122962f283ef11492af646f8abd03d1326642480c4992b1a441474c8f85ba153a642c50f0b9923ee1f7818111f5221639f8884923f320c48f8356855f17f42068fd71fa20aba641c3570cb60d6a495c419125518be18b862e8b970614442835d0636172a63fc3590cb2207263ec5971fb931ee036809698ef18040ff4a7594ea2dd263ac601036e07fa13cce5d1ca609e47324c6f8b7214c262ec6031fe928ae3398a2a8bef3fe421241938bee064a53ac30d14e91e7e378867e8a3f1e7c28f87a2988f107c3fc44c78bf2131a61fc06d05bd30e61e88343058d29d65df83ed18720e9c1188a7508220a847fb82c70d9a1f541ae811b82360b7a562c28f051a1a4404c433d87da0cf45624c3986162d7261ac3ed0476245a610c01d005e062a606c8df009600840c54c0384fa0a041338f2e98031b447d84add8a1a1d84394882491cf10342fe88e71f612b4e2398e7a926310344984ac9862e0dea3afc06f0ebd2b1615e83d6957b012404b4a7585f62e2a51ad0a70d3a28ae33a87ee9453424486f82ca8c2717843094a27859e1732511c5f7081a08540d088e6942b10243ca4a1186820f5a3dbc06d0f6d1d9e18b876706f9244648889fd80de07024f0c0490589273e039909092630a8416f900b020a1b444988c0a92af01bc771893f8032070249dc04b06b91e5636e879512633f4c7d8492b83660dea481c41f1205249e2fa84f6924b04dc1084923883a3faa48bc0f105891a2e2f0868a92230c640af835692171de43f745c587da17141ab490784620b22481c6e90dce202a47fc6870f4923ee11b835691d71f541ad48e98faa0d7226fc5f909bd191e323894691cf3f4c0f742af845a0abc0f748e58b7623762e384dc919b088440648c79f623c1460548c38b7238d245ec2a507ad1e562fe879484130824323480781ee201a459c40903e122ae0e883191fd52136094884c914b060485f4645820e102432243758f160dd2451c1e501ee3f0a450c17b030200c244fcbf3071a2eba447c3d105c1223638b87a0910b0fbc870488387da0f441a082c491030614109486b85320f5a433c3d1078e0f543da4863811a0a4a42ec3d1078e0d62426c1270061209618d871486eb0dd4022481d86b20d6c0298246901f0fb40c285e103d20b0c1ae480d863200c2405c3ed1fd63ffc18d8638900f17940f442b985720d7a333c7770ccd1f4e09482e28fa301441af47c187de073418b87c08f9712dc25c82aa8f83107c3bb87710f6b3ffc79283d68f67014487c47a984620a423cdc31b07ad1e5608381f08f2717840f4478f87ae3ffc15286388f0f0a8c097476b9dc6052a3b1c02703811c3e38786388ebf01b40a5475981620aaa383c1090bf607c235dc23b05911aae19e83d68d53180c21087ee8d1706140f4466f8dd218e2333c7710c71199606484c88cc70a9489446578b3614d2323c89d084919162fb81f08c87) (ReplayFast.packedGroup 6 0x29e42c08a729437286c23786250c5a39dc21c8e7308ee39e4529c7f70d35286e316846f1cee10e473984771cf22b4c8a18a1b0b1642742794a1b94a60c0c50d825709e52b9e2ff8ae69f2311f473f4e718db63a325f4ce8308723dcc436c4751f0d208e2f8840517d10cbe7f1912c845f2b4c21c825b1ece11f47c4828b05123d4c00284391ece11f47c4846f0c5a189434d91430f121eb47c78f91065e1c0c117453fa1860d9c43688230a7d2b4e738843920c1094e129909a89031204569464b80d611bc012801d0f721eb47c08f830c96430c43490530132426c0a78ea8a0c339d42388e7a9ce311fc8304e6988de009400e91de9ca310e47348e511cde1f1473850a18212302a573c439087a2b9a84ec9b11a8b17746a25093a126183284bc58d136142562008424a12717b44d650919386161c4da508d936216344e15061887211e47b346418c82120483090c48d4f1a9c75550858d5a1ac4172506f8c3e18a4367506988de194441fc6750e471eb434d422f8c96011c1178722808b14940228331107d31be2838c6f1065418e1388f58a0c342cc7a6405d84ce04fc02e911ca0b7081c27c489384d645ca10bc21711254166029916aa0af01d409748e391c6247282ac677052940ee0a4889488d719c412e846b1fc601f281cc623059d1d6e33982908e47146c32487228a7f14fc336875aa0631774484c9090a6d40860fe84cb1aa9406636e8540868f105c1a35011871a35527fdc3ed1fd622f43774ff1a1261bda7a6c05d04ce020248ec671123921867a984711e9d08be430822e9cd73d547a6847f1cd539a673484711cd53f9e2e385bd0a5d3f7620381c58bde071269dc0211a753f665968b57150a04cc5b04fc381de0b227c9c7331c7d3dfe48a88f29ecb17545404f63a0fe183a7a4c6c122513cee363873b0fb93c9620689389e430f646bc46b5822a1ad278ec5eb0b0e182a78ac3e103b507ce20681f29e27102c0e94d97874235823b3c39f0ecd345e2f78d168c6b1e9c87344df855218d21eac40b09bd0cae1f7832a86430c846cb43c987aa000435c83c90595075e20681d69e1b0fbc45088cd06bd3c265da858b177517de1ee85f69e0f09d412e8f3e9b2b07446ca4f0588162792468c5ef11a2182a77ccb590b162d4a762c373168d06a62c881a89d4b0f8c0ee4e9787f20f5a732c5ef0be230f2538c5850b1629c22fbc5f703b939761b98c509cb717bc2f885eb18d5379e0838de6925f0ffc49748b3820e22ca72ac13d027639025f4cbe90c19394e5fb85911799390e7218e47027e3a5a713ce271521394673484731cd537e66fc8ece9c5738a473b8e2b1d15387670e8e8b04d2398a721c13b027a390a71fc3f10fb907160e2860c91a323444764e3d804e006407e4e3b8636432a0b1c163031538be10e8e2e9c6f179c3ee4e3588021502345c3ef0d1533366668a909493142c524462f839e18ba719c18b06b938c61ee81dc9c5338a47bf84751f2538be10f82c69c5b38a473b8e2b88e639f2714c47b09023da2713c58b152d389664e90dc9bc70fbc45088cd1bc5388e35c80009603174c2e88b0085030a0413e827f1d150a0673782811ec53886329865506b1387e2e8915c9c3b099c1408f469c372eec2bf8bbc984b17542e985d1184930e61f68c3894b7174c2e88a5a9c33174c8ae4e1587e245bc3ee41d38bde074a601cc031c2a09a413f8e5c9c2b300c73282651ce1383e18c8e0e9c231ef41af4e0f8636289a706c3ef119a0d6c1ac821d114109ce1398e6304ba3962139c27304ce3c2a705c21d051933ce2f8881903d933362c88a9c95eb03a40184a4986322922086c65902192afe2f8905503d90c1e3a083588257005c00a812a85e733cc54e42f1957e0bc418382f319990bc657a82f115a92afe55f8c7905ee32223c7c3ed0f1d382642481dc9c0f21241cb4d499f0e3e7423d8e82848b00ec1224be990a207ba355c5f120aa07ba1a3c6670fdd0a0e2c68b2284f72fa42c3858d17c909e61a386aa84df0c5c784426d8bd6182a131cd4904da09bc131827b04f109b66a4828304da09e2137ce5504de3c1a6a4ce071a92097c13b82789c0f3c4c786826b1cb538165a9859116bd2fa65f7857f17d138061e883c706bd37f60398ac89bf70fbc0e6880d9ffe20341eb4df9827a3a0a16bc2d705a63d226facb450b1a2cfa6f8c58d16b137b62f883ff1bd3183442881f09bcf10248e74de581d608426f1c1e9006216ec0b44de1977616345e04ddf96ee161c5b94ddd8be20ffc830448b89162fbc2c28bca9bb70bdc1838b4a9bb321c43074dd78bd6153a463cec51cde04e47524763803e1d8a39acfd11fae0a8420b88c68e4f1c9c39a4dcf839e373c0ff484b8e3e212a6d8c7171b6137561d280850335374e32c824a9b9f37241eb49178466245a6e6c5e10a6137261bb8dc89ae7005c6b94dcb802e0054096470f9fea1c3c2e64dc982ca371e38883229b6b17e40858db49b8b177c297480787e6201a199c5e107e603c41994dc383d245fc16247e7880e1f9a6e0c87b066936fe81c87fe9b7b180489d4d5d882e35726ddc053058936e63b0850d0ae136d637287fe9b6701440f44db182d60ce26d7c3df0bf9367e1198d9e9b5b0fd41eb4dab8bba1372425c3e11096355a6d4c74f0b061e826d3cd6307ad36962e68da38166))) (q (ReplayFast.packedGroup 6 0x11dc37d8fae85673ebc37d8fa6820304043fb8439094205bc00286330c4a1b3c23b862d003a00ac34e809501fa3f2c1598984820304042be86250c5a1f1434e801d005603f44dd87f30c1e23b44778fd1109227444b1896f12b225ac7468373072e257c4a98d651295274631986250d9e26ec4e8913913c603245308a5d13ae17bc1b9820309ee290c4f58d65145d278e23b8fca93a318cc31286cf137611dc5108a13143e3f2c2f78373018e13dc50589d1140e359410189e29d1b2564177895c8203081c24e857d1376040410281050c1e23b44778fd710921fcc7468e8f93be29841cb8a209d1b302c4e6c9eb139a0e5c4f14101803a00ac0ab820702013a2e20586e50216131a4aac95512ba04244f24955822a042c4aa4a318dba1b6c5184e81824a31d23f2cfb11e0a1f9273fc18f03d111ce7ac8f4f08e63d4a73ec5ed14dd26d621c843d133226d430081b70af539e6203854080ff0ad403f48f5887623d273bc14500a939c61cb89a89cd718cc31285e30d9d39a62f686089ca329c43034dab887636aa726c2a11c5b049416f4e29828a0b7a704c60f1efe1bfa703c7f30425373670488ee9a4f103446844778c6618b437589bb1a4e11dc4ba4d6b8c1e18342c685f113e5349e319862d1a4e1baa6a2c5ef0be227da693c7eb0b0131767d28f871e7a221c77f45058d7e1412610c43b1a4e178c26b4be9805e007421e8c211e3e062247ac5e511e911de5f4847712f61fc44e183dd0be217543068ded11f20be41818105113a262c4c290110542066c4cc447798ba1fc44e185d50c6618b40e78a670bc6177c4d886ef135a17b476f820511de23e44d08849113a0f746ab901103ba11dc4c88383133131763f889c312a23bdc53385e30bbe26a484b860f11de21240a883dd17d31fcc4d04ae7824a084a4edc5d50ba2276a569c43915a63f7c239847b88f639d2569c4391ece12047c44841908223ca53dc45309d1246e237891a94f30ffc539c4cb084929c670388ee94cf073c62e4a0984ea418a4eaca3d14120e5c4ea4a658da213b2531c5ff0ae5286e2f685f113dd252e101895492931c7c7f9484f9aae213c295491b8b4e011a47ac0ed09ad224e076868a90c315741bf47678bca03b40f4472381d63fda338c4010ce11c8621e8dcc8e070fdc0f4452187ca148237bc7330d430fc41ad467187b223d46bd464b88761b3407790168c93177c2984581839a179c7fa453f9ff2076a290c31707360d6a241c3170736103c1bd447d875608c41ae4477935203444c24471872e11ae80f860e889f04140f6432f88162342145c40103a509260ca87450aed08be20d8766837b0a2412441779e86139c75f40a784ea09747a3409d882242a2023c047014e11bc316862508720274117848302ee06f4430869f0d36450c12d87890f5a3dec7998f7d0e0601ac29f422f8906027421c8f66837b18b431281bc813b011c053846f004a00742388483045e02720dec28b0f8e1a820bbc4391ece11dc7ba404788fa120c0de846f0c5a189434d80a7089e11f424181bd008e3cd41458f570512001412d864a808f11f4241844f014e06f41458f570512001412d846f0c5a011c79e806b02ee3e7c83491431f4a0cbc7d1417788fa120c053844f037a3cf4338806b05163d5c144800504b61484235885b1d9e1bcc12a86f702ee0b441b1903b1dfd148615a807c865f0cbc861446b856a11aa28bc15509f513ce012802b230d120e0538155003a11bc0128099014d11fe20d8d6a88fb10e40538e691f0d113e053846f004a007404e41c384ca3cf20decf7308e63e72053c439014e10bc312862d08de1a6c3d6914308fa120c3c4847f037a11d47cc8f970c923ce421c8f970e06224c22788691dd6246c0e183250e41070e017801d087a070a0dec439014e10bc312862d08de1a6c3d69143090611fc0178025003a10f47b48f831f023cd4422844f0a7615347748efd038206f420c90670387070c0c7448388fe029c21c8f5508ea3d4223fc439014e10bc237862d0c4a11e423f869b08fa39ac3d691431ee23dbc24184f303e61602279c6330c5a10e45738a670dd63db2241c47f08f210e42c288451e6111f621c80a7085e11bc312862d0f8e1a6a217ce2908f2120c23f8f6a885317fc2e6436788e211dc73c41f38e6229ca0e1c52f0bc20622053c46f0c5a10e405381c31c5a450c74541c3814e286c21c846f0c5a11c423e91431cfd029e053853b038629cc2c041c3887239f405381c308a607cc6a28a6283e711bc2798be883873a3c50d85251c9a145423786250c5a10e47168e8b0d3e1a6c3c487c70f5a394474881c3064a096c21c8e7d1cc60d9c7f841c3805e00740c740a7887211bc316862514e238b4745869b014e1fc453d86330c5a29943758e70814f29cc312862d08de29c421c8e2d1d161a6c3c48be91d1e39f46a18d47143618cc21e8a79097e1c8c74885710aee17a42ff8601032a1bac7468a67014e298c36d8a76814f1c0c33686490a2e148421780a71296070c36a8a6e814f10bc36d86d3210e25244f7880911da3f5c40281f3014e10a2391ca71087238b4745846f0c4a18b43914a7988de13ca539c43d1b8929c621e8a711b8a1602538c6250c5a11bc21c8a1b08e211f473f869b1d0210f4538852f0b721eb42b84a719436146c4d8458194e2) (q (ReplayFast.packedGroup 6 0x747b1806a803b04b42be8047137600ac03180a90baa454400e412d849204b40238201005610f45f48530803b011c4dd85d5005609240968063039e10f40f987310afa165c29b860f02d623bc4248fc700390926023802b00c600943fc412d8bbe00aa031c5df14cd011e023802b004a11dc03181cd0bc23fd44dd85ff0fe217a4848860f11da3f5c4d0897b135a0ffc234830303e2262c4c281051cbd018e012820c808f11dc023857d1376272c30788ed1fae3f44031897b19ae302a023c9cb12f60094106802b0e4206144dd8a1b008e0a5c21c89a1134a092444b88ed025a18342e98271147a362c52e42499fae3f447e282491d250a5e012820d0c0a1602015c9bb00561fc484680251362174423b89a1052e25ec6ee8105135a04544c583031cbe261214bc02b0fe2270c01289a1211a073c1008a6712ea178c4d683dd052e183c4c288ef11f2212444e82d5202226444cc838305f2262a015c02500562682017c41d06dd00ae4dd802b0ba2296c3258303143100ae01789bb1a8a00aa017c9bb0402276c4e585ef005500760ea8025005e007421e8a5114ae177c29b816b031208540ed8927147e0f8c5128383141910ee0a784d6805718344768fd1005509c61388a5b025a276a138c59b03e504b627888f480bf0f7484a402b804a26844e58d291359009609689bb00561fcc6a2860d11da21fc7e8802500be11dc325827113ee27ac27b89e521b2041431b89ee84e304b44dd802b0fe6351430688ed1fa23f5c21d827109ee11a4537443b825a26ec3f9805f03ae272a138cfd1147628c43f2412d804a017c4dd85d50ba6081c32589d680570814012c271004a1fcc4b74025937609c401289630ba6017c23b85ef0c1a23b47e8887f09ee257486c81050c6e259a012c271004a080c4dd8f65039e1fcc2f187f712de3fd44b585ef0c0218344b389691a7e23b2012c27100be11dc012843b0056259c09690d912ba255436f8ed509f2082c2f280f70d9a1372138c7f304e2017c23b80250056130a138c7f3139609c4326805f040626ec2f781cf08ee1fdc2f189dd1fea17540fd860d21b223b46b88a388cd70edc0ee464d937617bc02f847713520f3c4768fd110fe13dc4c590d9020a26b431bc6db0ffd18ce2ea860c89e717541f442718fe611dc02f802b004a09c410184c3825a436431942718fe6130c4d689bb04e226ec054860d11da3f4480189ca89871fcc26184f30c650cb6207832c8c67272c4bd8a15131513ce3a284770d52272c3a584f28c5b0e6c83346258bde13da279c4770e8a1aa44e587491369130e02f847706a50fa6205901886a7104480542b581d60b12041c5ef0c19017e4dd808300be26144ba8951224e26b202fc98513760ad42ea805f06a623bc42485df087a0f8c75281db016e05ac29b8e710faa36aa1a9d09313750ad6041897480bf1fcc02f42978a0a26a202fc05f052e13c44d287f712350a5e10287f71376020c4ed84c311da23bc7eb8fd110923a3c2f78297056a2734206822d03de1d140ca832d13aa0b5472b89d8865b0e6c89142d59aae26c215ac2b5080e10344f342b5937a26b214bc9bb07f2104451885408107081c1a983e90bce0ad43ee82d50fee0734319802b052e0cb404182aa852f1fcc3fb82070b020b541018296865b189431b840f0659020e2f382b50876137423b80250406020c17142b580be081c2c085e705aa0fa40e684770c6600bc00e802b09a607a410184f3031e1fdc3f98427052e0c5c1eb82e305550a5e4dd82b50afa183c4768fd7052e29ac4b58a7f214227ca261c60d1ad617c44f8435389f2017a16ac2d520b6017a15ac62d0c6e1dfc15a42d580be081c27d8203039a17847fa843b087a1fcc3028595232214bc0f087d5202d0ad621c802f004a06ec2bb8604852f26ec84b860f11da3f4414b85d113960dcc522844713cd0a5e53b8373148d09d6216829684e317544ba425d993223ba0b7c8c104e209d412e8f2e82030dcc040d07f1dbd017e02f898480d727644ef83d513a5018e4e589ad07aa262a02fc06b00c6017c610406380d623d4182895080bf04040b7846f08ee10e409b814f028a018c02f8f8d1ef23b5474482ef00ca00ec040881b0de60d4c7a14063887205bc251862d0c4a096c3fb869c80bf10e402f8f671cf63cdc765803b0cd6018c7a682d52225017e23b82b500be391402d8e6080bf00ec02f42b59e66016c763405f80be19a485780810dbe05dc6be881a82df26943168625008e05bc3df8ad282df01ac08080252279040621d84d71cd61362054c5ef1cf901ae080862d0c4a252c34f894b020218b4312806b075a1a6a035c2b512b63d6c7bb816f000a193412d84771f5e10e47c58f4100d6130c16a884310d2414c0548ead02863b4c1718a0489870a340b7c477056a256c7d784391f1619a47bb894b020205bc7a08e8705aa11d401d8a2d00ba130c17181451d59252e31986250d9e0ad44a544c394b2283c00e802b01fa43cc4b042b589861bf415a44c3820218b43128a52856b11dc37c8fa8820318cc3128439003a00ac367810109460ad4002824704b6025407e894b0df211dc75782b709850ad608084770fe6254c4ac8fa9056a288436d8a1692b31bf44a944c388ee3de400e802b142627ec261809501fa3aba4a9c6330c4a1b3c080894b9f4e) (ReplayFast.packedGroup 6 0x39200ec02300390d1e01183469297008c4a5491b8046246a481c02312051c3e011870e9143008c450472780461c9a460c0231181213e011884e8cdf008c33745cb8046172a426c0231099199e01186668b3b008c2ce47bf80461efa390c0230e411a7e011869e81b7008c06d464b8046192a31cc0230c7100c6011803093530af4123402997462d9c1758b7c8047008c1568028934b174c41149a1883a36b24cec5e30fb9266614a804d051d1fee03080a50ff5265618e8fbc93230fdc71b4989803200540e0498383a2036c1e4497d941200124b8c4172151257e1c8821c843f174c5aa84231e36105410f436f8d9a0dbc12b4923883635a2427c39f109d00962f7802488f3073c491436788f20d9a2d1c3cb2381088611085a292bb177c4cc494d8c02257a49fc01912b918b6207862c8c6f013c31b47e58bc63cea2adc3cd0fc9133e267855a837b19540de46638d8a198a174c3cb05d1228e0e688a2923f0fcc6e1488f87de247a433c763127d213e20b886687a70f4c70747ed8796223a00dc01b1a651e562ff907b12ce256a2fbc3051691105612b86cd01ee201c1b7d17f05910a6e31d907f1e49087e1818b48843b29cc305420f909e23b2016c3f50d9a1fb2014c983043e088401483e71c5e1ae400084271b5900a6014899d05f22622014c983082a26744c18029041e2532014c21f043a0ad44b883dd005200b41ff829b043e088410e83f5134a38bc16286b9016e00043ca83d7083e297a016c9b1043e088410e83f5134a38bc16289e90d7202dc2ed80011d2e17da014c387043a087c15a8423044200b401483f506dd00b61c3822107da0dbc016899492ef107c1eb42b587e60ad214dc9b52179094e14d8c0a807f00fc12947958bb617da381c5ef2209105620889a8841f04dc38183f5082a3ffc4d4820e882b10541fc8977134210443ca4977924a0bec4e544158e060fd44be8137132210544bb49918e060fd44be892492ef2644105415187c205423cac9c713121e544bb442b87b210aa4d0c1cf1341272e20e8988937f04548764995937e0e344ca49c3873a419a4ddc16b1a9926d644b80559fae3f4402a497d839e25f202acc0b19b23ec2011c02300a926c610f841d1c5926b60fc833e8e070c34381497d88423ffa381c023133910ae7e68d7a86af179c3814055933a0c0c4c1402986ae2652011c42712fa10ac10f802304420f5c0e68055003600a40a780f892fb087c110842b07ae10b410e89f91c1625f2134cf0b04d23c9a4d4c21f04420f9c7178e2307ad269636683f51c5d268620983eb1ffd26663988c7c931b17448104357931a0e244ce402d803600b4110821d06b20d5c39c818a932307341fb8ffe9317410c2bb498584660a32436cf7318ba21b4741496f9caa391409f8e94920b137427c411b88220a8408d83c91c52236c08d48e9876e3732405cfad16bd130e208888e8237130c08d880b058623a2405c41107ca130c7f582a11f9e30e43ee805104ae179c71490cf05bd130e1f282a1058a2414261865908220d4c35686731015130e20883e505420b147fb823b1fd6130c46682df023e41cc4b749759f562d7a4b7c41107ca3ffc15082c5047622ac7fb82df109a241432c83531806210c4b744c387ca0a84162823b08223ffc45590a9109a048c1f2811b120a1f6c0f4820a82370a841f284110236220c1e483d68237104415089751f9e0f941a083d7023603bc0e784c282371044150811a92eb104415089750d96046a4bdc3671ce525d620886b900020a841f28fff009e22ac17082c30d5a202c4218673013a05bc147884d12df1044596893116c125ae1728cc9109903ee00f801501f522fe45f81ee92d31b34321496785523d22407c73f101e348a4b1d0a110a23f224b0c5eb0d5d14ae38f852a92bf143c0d7857492bb009c010895092b71dd43b7863892b302dc7fb48b38be222ca29fc3f70bce060c85f405f87ba14fc02f484f9fae11a235ac6b508d10b062ec8175109d0af615e82c107ad168e33a87110c710356052813901aa168a2ebc629073e0c5c30f85d6821b043426c451d80b214724aac0752089254e356867b0c711abe2e8860a8183042425680c08ab71abc0578464803b00742ad4347803a0d1a4a8c01d1c19252e00e8f0c8f1f00743c7491b803a3852466c01d1199240e00e8de2901b007440648f5803a37ea450c01d11411c9e00e8726918300746514867803a32aa337c01d0cdd172e00e85ca909b00744264843803a240a405c01d10151ed600e87b48fcb00744334667803a199a2ebc01d0bad167600e859c8f7f00748d14721803a45ba34fc01d205d036e00e80da8c9b0074863464b803a422a31cc01d0c7100c600e8030837b01340de463782be44c22c0c89d09970e246aa44c383c2082a02ec03500b911de23b86df0db633a223bcd190dba337a21ec04b213d10e600e82cb058e02ac81f436f8542066c20b83d721d2000403986b900120b1a16ac41519810a5e1e883c706ad039600e80dd15e9036600e80e501b109c670d8bbe8013007400480548493006488a41f387fe1aaa096c16b1f8d02a61ea8fd308d101ae3dd825680c72274023c3dd202100963a48e92803b00944d0801d061a2542015c5d503fa132c02f401d808e0074092847705c50076015812d0afa011c4dd820100c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x464dc800713ee2592007c67d131d001e4fb89a7000e29544d789c1084209b44dc85d5086610d453487df05f20c0c3689029146e2874082902c8017376444d400793722764005800704da26e42ea860b077223bc1c3838d143e21244cb812d0d41002e4d389b9147209b44dc85d5039210dc21a9001001609b44dc85d5086e10d40e490010c1623b44698431086637ac4d38485149610c46f989a7137210c421b8433092237dc3c58dd71c061584527400b800e10c46ff4007934e267c38b826d1372175421b8431141a182c47788cf0a4e10d40e49001077621240ed81dd11f222744788813105623b446983c11366194c30d80110016001c30c8433008e35e40bc8839107a185c444882d034615443ae879d04da26e42ea8431001e001c21a830d06061bf426280d6890b26e421884330d0e20bc2424a0d937227662f689aa934f194c4d349c98afa14d24e0c653139126ce0f589af8ca609b40ea820d134f1fcc4e449a3934626e2329c26d1372175421b84350bde4664329498fa04a41f403a814a92ff1da43b0863892f30e6c08d4973863e19ba3f7cd3111811dc620d87710fdd214e286882490970c4c1c5884a8fc71aa42838603029625fc2ba442b87e603ac0f4426d84da26e216ec6010f7e07fa136c973085609b43f182dd135e17442f787cf03d6072c4ec8852929f19d42fa869c8fc709b4215894f040217bc3e789af12f217440e589d90ca723bc306426d939209b421587f112c903ce07080f3006117d63298651132110ae2158a2508561fdc2fa454f89e23f9c26b442b938209b44d385cf0a9e15f44c789b312f2080c4cf840108561f8a4fac5d3128a21c430647e392f217bc3f183730e8a265c5188dbc936726ac72b86db1286205451749a79382268e2c389b28a9f15f421889c9138216442c389a3136617fc3f985cf133e263c50f83d90a9e08444bc85f107fe42f445f889b032a21c489d83cf0ef2269c1d784f11e9d153e4e487f30a9d25964d7858d13811f7e7e488c5145d153e100854f133d0b7616e897884db09b44dc897313ea080c4bc82070fbe28344b28f631cad27d613689b9133e183c4768fd11a5226aa4b6c7bb1321173e28385e10e7e061429b4519899e2642136c26d13710e562f388a684db28944e083950ba226bc1ca85d3134e09b42838973072a173c28c83f7039a14fc3f289c90bfe173425c84b712b627b44b68211133e03b43458a1f131e0f6453c860e92db25b410849ed8bfe141c21087bf0d5207fc6de897f8af6165405d496d840225e228cc7f3040627d4103896d143629b21cac973072a1fcc10189f5040e25b451683c10a3229b21cac395133d14ce2f385070e7e06142ca8532872b09b44b98a3f13920e541dc85ed147a0ee42f685f1040227b21cac38d072a25fc4cb87790836270a51fca1f077217b42f889ed12e6080451ec30d12c9287e1c8898e84db09b44d94a1b8212287c50d4a3b87f6087251cc5ed149928c60db8978945f10cc21a85ed09d128b621b8435039617c480049218a1e06bc0bd8920944b1fc44e44a218a0e1cc42cb852e905f183c41788f0943f23143074a1b886610d450cc5ed09d50476090811d006109b64b9826d142f27044fbc7f10fee27242fac9f7133d09b6136820104da253c16ec30d0be909b64dc826d0ba226bc2e989a707ee10cc4bc82dd13921fcc50b898f030a1d9c1084a17937209b421982dd13921fcc4cf893987fe0e441ec8425113621c431d45f58406267a136c9b9086610dc2fa8dd7203a23c413645f5937217ac29d85f513921fc44e0874f132e1fc44e087f3133e26e41dc8939070e0e444d7898f062e22122fac9b90bd61f3c2fa89c10fee267c50b89790402153a50bc437086a072c80043b9886e10d43058a1711da0eec1dc8804942f10dc21a821d077e0f048004a13873e1a82507c5d1202524e62e88515086210dc21a87f10d5e16844768df31bde20122fac5f5077e24e246ac6870f3917d63e78437086610d42fa874911a928364d581331391282e0dc83809413011c4cb4a0794561a6a502c73f04ad27de4fb89aa90a7214c50245438a8608b2502c979214226aa4fdc6db0c8d27de20089f693f306dc3bc8dbc85831c7c1604939886e10cc2fa8749191e24e24fbc9bd119227da487c16b016e243a4fbc5f9086610d436d84e88a9f0c344a741938e9e10140d0819285bb153c16e8f2493e7180441949f187ca42ea134c1e11b76063a053c0a704d127be42681fe93d7272c5bf49e983d6075480d49e78e2e1e92056c0ad0d160fbc18b8185057102b6345831707de0e7447d862f015a279c4608a488573348c39f82b893cf0c5c1ce88fb125600c24f2c80708c9278e2f0869f0a6d094e7eb8fd104a5214639885348d430c5c35041ed821207b4428863a93bf272c2d68e8a93bb020c4edd01f02a1276621a84371005275e20b8fbe8a9f16ac2d487490a9d27561c6838b1725274e5cf8389178127460278d930315273620790e907020f443a28cbd05c1272e205826b8dca1502041c5d301050986216811a84bf097c73782611e21097e12f826b1cb109de78582771e59271e20f900a93630494171493d9a521b6c49e49838eaa0a2a011c02313051e56011879492a7008c4a9495b8046256a2ebc0230bad10e6011843881b3008c06c40e58046) (ReplayFast.packedGroup 6 0x1d409790d701be21941ab499783f2179c30083f3039a0a841a0891706ae213428785cd099e25b44c887a712991c562868714931f009c4b2c50f0561245e1f9891689970f64265493f9892277c62d422981be08a248fcbf70b1a2faa416c5d1105924665f0858d17b523265c689df17c122a617b8b8e90c727ac5dc482d8ba6342a410c0710aed1fee56f8685956a26fc583408181020f5230cc5ed135e231476f45278202082a1a5cbed1532040440b87f306962c942938b728c0b1d1465e82e28a4f44842f78bf08697205c21685270236109c3fb87f302020fac54c820b11b62fb4150834b20d635843428d9886970d2c3668ffd016e2c942ea8bf10c3223b44778fd110922434504434b964a2fc44fb88ed06963f44686837319f5149e40b87f302022a645f686050baa149c5f84605941a30c2293c3e917110d2e47688ef1fa221240a88a0919ed0c7e14b88a906b90b9e1188ff705920b3e3ea885c827f008400a818e82032fb440b842d02020fac54c813f1322265c4b2811b13b104fe40b842d084e1fdc3f98101027e0d5c51681cd07d62a644cb8965057e0b3c1eb831d23960b84410889107010b3e07b82bf146d040651688170fe62a645228bed1cb610b4213813f06ae07341f5810113220b3c17380510cb6092c07b82bb14620f5c4768fd71fa221fc18f88b3171228fc6c88d0f0866346218fce5b127e31ac302831f139a0c7441042e78fe62fb41f5834b05ce263c4cf8d6511922514438860f08ef0c146ef434b927e152c4d3431f8a4e066c30242e78fe62fb41f580f70a9611da167ca99102e28b409f8a450fe62fb4080842d084e07346918a250c1e23b47eb8fd1059e0f447e88b4117de2fc41b982af17590b3e4f887fa82031f543f982cf02020b9c4768fd1131e267c4d38d6511910b9e4e4860e820304044c7899f1aca269a167c7f30faa10b42138357039a0fac07b82bf08ee36b4521831d147d04fe09f81e10bce2a6416782e7123e265a173c2cf102e10b409f8a991322265c20881e107d60a8408d82c506960d02167c817085a291c09f81e1145a0b3c3ea901505ce0c7c146828f1d7624641c0431f859e2a64516881703c204fc2088a47148a10b43ea901505ce0fac18f8a33039a021c5f683d7054e1a7c146808d00da40f451e431f839a0d141eb918b054e179c48d88a1051a0a3c036867305c50b3e40b842d148a291c09f841103c228b40e683eb15322644167868b02fa060c5218dd3105a0a3475d837b07020f4418f868505c120b65f689910d16060c6e9882d0afa122c4c885e7039a218c363852f1ac6142464a87b490c728fc15386b10d3e1b3c2fa8862905b183c4768fd71fa21fee30287fb105923264cf8305119208b2521c257054228fc6cc819b20d620843428380947f2fb451bce5b146223b47e886051b222fc2167c817085a2914523813f082228b41f58a99059e0d04519c10114660a5414685f500a6092a519cebb00963d2c1bd410182022fb2302cc6b1cba31a21a0c1cd054209a40b08dac859f205c5228a250b4210b4523813f082207840e683eb153229d40bd818102360b3c1a083d7054e254408090e91bfa01bc7214101860a0402167c8170236264451685e7039a0fac1ac831b062e0b3c30285cd14661a9c0804a33899a13e248fc2a1123d11de72d852708ee3f5c4768a3088ef22cc5c4413f83c228b454c8a330262290c5228a4708ee1bc451f8a371d3213ec4c78965027e095c4b48e4920ee0a8c0468edd0d3e09ea523c7f3102d29163fb8816948728b40988a991466205c27c87f3147f11dc3788ed48a4f31542e98526947b13f424585a514733aac09d8ece946f347c6738a1518cd28c64fb860d0ba6343a517c1cd1142220c1518dac945b080c40b4a2584f62fb250fceb11d4e149474d4a1d97de0e445cd4a1b85de2dca50bc1090bf6428436d8dbe941b30444ef8c2a941333d41b98cee93ef020c5e949d98542352a114c0f10061089e113822911f9270618e80308a4f149c63549b9918a1ffa0bcc50b02f122ae20f82a1039a36b41fa8c3502e222ac3cd86c90cde25aa4d9c6c90d8618e24d7c5ed021626ae36f87fe8b0323e41ec8580934f0c1462149a3a0120c8a4cfc3051971265e185830518e5263e17d8305193d259617d830b190124fe17d8c4a921b0f840ee4101996e32cc65c8ca50bde040247ec7ab1011232665b874b1949222634483930f4913162628c6a903317c440c88b28ff742845ee4007800e1fea30ec0070c3920f60038d5e8027001c0094785800e1e123e1c0070f85202600388089073001c47e47ab800e1eaa400c007100120be34387a2905b33fc3838d1880d3302c0348140902f2a641868bbc8fbf162c5f2475d863a213230ccfc90c311b8e37187e10cda13a2350c8a507de0c5c1cf8e39199e24fc450884d19b9194e6da88c907a9186e2f68bdc8c3318342f78d188c2f1b441a9452787d2312a262cc690e963142242c6891f0a0e4c40b44378bf61b7c08a8dbf08d110d6364866e88670a846cc819b0da204143ff409b8136095a218c3a902350ee63728e3484db1b6c71a41a3854225a20bcc17d205504b653883ce81af0f3415740118bba03944864007800e285c4d180070afa27044d7801113f226e450b89a704da17544d585ed0c1a23e444e8a09133d)) (q (ReplayFast.packedGroup 6 0x263c4f282a11412052c63a89650e4a005c1ab805314852826094834114112916361916d13210d0621083f3068127960358a47118e0c3452248c781ee201c0d182570eae45348b6814b18ea1bbc4f28865075e1aa44f58565118d291e5238210949b210c1704a4780d610d45234a4b971a16345c34435924217fc21a80f10e4a146221ac3f3039a1084150879b08f2179c1ab88dd0b6e10d43544a47861a01ac2318a4597762edc5bf8bc10c322ee251fc6b31b4523763b787751366246c2db88bc88c7248421085e70bfe0fcc07b88070d9a095c4528a2d0ace1cf40a582a508c6256c081486591ba219251ec57b1b8e22f4232486590ca2e8a46ec86511b928360dc81b1006123765d883911721040e46e857a80d7040c54f806b020628342e98a92941b28340818a3c8ec31da43b04a3d84da2a5251bca3d0b1a28dc5834a3d960a02a456d4a3781522b7a506c103151d2826114835684131004476820911f1274e1b48a8c935b2c342c68b0a934f16ec6db49979566163455a48a98e4a08423d3c7a7152d21964ea89d28b6f0f442db46cb862e0e12362c6cb0d8a18e23ddca0d00611e9e2c68a9c84b31dec3b982588cff07d410845bd89ea1fe2231c80702f622941f981cd08c5159e366825710ca0b32231c07508c619343cd410382061fe20fbc49709b1040e0fb810309eb1ccc12b4463914a201c07b85e507e6073403a88a10c9a12e450882cd0d961b1431c845d09f6135a0fbc1f70ff107e63bd867e83ef0844081892103f2037c078803103ee07840f28add0e663e4c36486c313660b0c4bf846306ba1f242bb44818c9a01d42bb41f983f21fe21e5c7bb0f920d6a0fcc10303ee084456e89210c02179c1ab87331f26060436486c3136614644bf84810b321f243e284fd079607e437889d908f50f2e0ff83cb09661e9a240c5e71f261b0c364897f15ba26cc1ab81810e66248430081cd0ace42ac2318677114219343e689ad016907de3fc82110e4a07d4081892107e616f410881f70b321c940fa81b5013e13d223dca2f06ad0cfe7ef848108f63d9a0fbc103042207dc0fa833e8b7b07a42de872f04760b141e88e11052d1cbe0da87bf0c9a02d219fc921036a1c9419f87f88e4b037c4cb433f8bce3e4c36186c912fe2b744d98733039a0d5c0c088a10c9a02d419f91d10cee1f32081c1d5042207ac39289a70206406c40388a9083a28dc0b0872e93df2ecc1c48ba0934f040c296821092db16ec2878e7e8f5f012c252468d8d1a1a4c31c47a7814225ba3b0c7610f4e269a397c2a107e607341eb4519883a27ba134c5ed17c5051e1f981cd035e06d40fb8dc90c9a0f5a081c7f90422040c2f38601039a25b4361898f02061f142be860f11de20ac4b686b909f20fcc2f387c904d21c9428c818f03d202dc0a3828f12fa28f48c08c908a3313e41f985e704d2084407889eb03d225bc0fc83410ead09a608185970ff1040e10882690ff20fcc2f381e901be03c43df860112ba29144e4856700ea146408181fe8acf15dc6dc87a70ed2269a28cc0df01e21efc2f38601039a118c03a81ff07960f3439787a70a32159a397d0ab0f5e26cc4c886b70e5e0962134c2690ff127ce30085071b7a27cc39585cd0cfa1dfc3258c750976415a134ca3f04220fcc5048a4504d210741a04a458bce18040e680270a1e25342e687a708ca1b0c4c842698422180451f83f314121d5c0ff83cd04d128266de8a0910a928fe0f08a3e9487179c1f981cd1b5a0b3419186c30a1a0ac251fc211035e06d451f89c913d607d427c896e947f08440fb81b5035e06dc2f381cd0a0e0ccc3268dad230a14ba51ec30d1a0528de150880707e609a23abc13f1b421d5a519c017031d1c960358724946313344b747278a0e1c9c6004a2d836a07d43df8a0d8c9a2402035c0f70422283403587f8944b1804512406b84ae1b34300806b0f4e28964728574941b201c108852d04ae1b3407b81af10ca0b22296c257100e179430081cd0a0e0ccc29685cd097212dc3df869f0c96118c4f947258e4a0ccc2f0821107e6073450681b7035e06d40fb81f50f7e193406f83d7230a141c2978595213e13d627a896e941b1c9428382110c020fcc3fc859710aa15d4504c6c90d8625fa392c72513ef17442e98bd093cb06d40d7864d12c9265e07887be8f5f14343d7857492cb06bc1f987bf031e037c0f485bd0169245e150891690c702ec8054725842213e44b289e5042218044b281ff0e4a10746ed886292cb1fe410881f503f20fcc4cb89f713221b24361897f0bce18040e689650de236844e480750af615dc28687c50cfe18e24cbc1f503f20fcc4cb89f7802e0054078812f133f0d041ab49658c02049c4b2884c932f267c3d387bb129a2132392c2110ff2265c27c872513cb06bc0da89c901e227ac4b747258c0207fc1e583cd083a1bc439289e493d703c4025835693cb179c0e689910d921b0c4bf898f13221b0c36486f10e2a18e434789d9122e27224ecc4630cfd1c961f987bb0e4a1cbc3d387d50aee42ac4a686b70c72118c4e480f104660b324e4c18f0062037c1ab49a7936626424cbc1f503f2265c6d089a7133e26424d3c9a7027e1d5e3ab818e934f1b0c2f38601039a0d5c06f89e5028e0afc09785cd1b5a01b42868323074a0a324cfc3f30f761e9c3ea8577129a) (q (ReplayFast.packedGroup 6 0x1d5c17d8ce48eaf17bc3ab82fb19b6277465f40699bea246448f810900d1134680a84d1058d09964d6857a8217042c08389e4821731840858c4c8033009c00c8da105b901ae035827d04c909de1eb87131b8e15d212fc9f904be09da2e4c5c91359290e3fb8058946301b414a498b8c0207fc0da809905ba02bc4b74341859228c41a043ad80b2290c049808d07ce0eb45388699051e08c411a80090262368430084130c9a262c389857494871a645214a7183ea082a537c42d00b129b66628e7919c929ae3788a69969643bc5ab42b385661be437e8fa894cf3ae409d8e9e94c3082c2138c7691171fd452187ad0d2a1a3c445850d041607d48804a5f83a2412a52ec96f01ea038c52dc20b084e0b7252cc23110ba3fda52bc20b03ea36f252ac2fb0b15294e119809894a301b48584a4f8132291e119828e94870eb414a458b970e162c5c0426584ca39824fcc25f1cc512ee1528031097627e251bd1ab0dd92896512901a94670b2c32c82c4945f063c48e8d7e944b0fa45984a17a06a22f2504c5ef168d1c4e38983d693ff0bec4d049f9806208a405a49e5821233824d6c50d0e2622f431c49a1971e2cc45c28a171705262e4bf8dc711792086147828d0f8a1eb434c868f1316026403788209317005488b898a932f1e741b487a4841f083c7e449658e66259437b497786b62596698908e8d9317fc36186c91086256c83d491d837206c416c4905a22e423a46ec997146e26b2463c5070e7e3712454c231012638ca445c6390f771bc433142459d063e847b982451e791c9e3f487268f5f1d04600478b8a0e15c403b913a8b6716cc76f47699a2a344c1b98cfc8ecb30b44ef8c0e8eaf30b427b8c0e8e5f178c48d47278cc6256a385c5ed095a13aa33fc66f0f29188e2838597235915ae2cb87690e4d158667c8d1d1aae30ca2abc7790ad5155632a869a8177158405d452d85422682268c051219d11ee07a84d888db2a8c6ab8ae488c72c2c1f48ada886b0744642434189a2173202cc05904250b663dd80e30061099e0e38a9683c717c42f68ab0828f3cf41b28f56827f0a844bb413981ee04d636684d881670ffc790406b9cda099c7954059842201ac02c87f1026a173c3ba876f0ef20fcc2ff81cd0a0e17842e68333028e21941d7814b0a5a1fa44d980b309f2264439d9191107e43c209ac06b084201643f881cd0bfe141c2f085cd066604e41f989ed0fc61aa400f80270546037c25c88a9036e0f5c3458865075e27fc8c286230c5604d42ca852e826b13e482190991ec211cc7af8f59013f1e2c57e40598422016403585ff07e60734210814b013e078c09f82d901be079409a876f0eea155c4d985cd132211941a0916c826b01ac02c814b013e078c09f82d903ca03c42d384f9084217fc1f981cd0d5211b42aa8c85045214643af84a30ce604d43778991148a0d0661c88bc85b3027c03580590296078c09f85a708420fcc0e685e706ae0b641a088dd0d510d06035843506ae179c27c842107e6073451f855508f61d7c2518673026a16dc7fd42f1917a256a0f1c80708c6068c3ab413f80d6016404f813f0eea1dbc09c87a70bfe073427c81e301be03c40f287e9136626441788031124229144c742f182961d7c03a84a1228643aa0f1c06b00b204fc0a5842107e607341ab81e311ba0b661a08756827f17fc1f9856b0aee15d44a6845d08be143411489b3059a0d5a04fc05900d604e43b282d905e216643e287c909f602ec30788ed10fe027c0788c9b067e2a4204fc5ff017615ec2e385bb09f61aa4368814b020a0fcc4b284d7027e027c19f8afb15f2112e2f687fe85e31d94178856a85b3016409c806b0afa0bc471342cd85960b24029864c80b30844463806b0bfe073421081af0e4a06d438580590aca156435485e7229e46ac517818f002e11940d18257229a1bba02cc70b036a06dc39281af00d6108409c88c70f4e0fcc0e6853b00b20b64225876f0eea19fc0c0864d142226cc166467f87e60734794818f0f5e22f42fa895a889706dc39281af084217fc1f981cd0d5247442b885bb0a1a19fc39781810096188c3d784a10cde04d448242d9835e17fc0e685690ade117435485e70b9a46ac37781a3086a28cc232405983d6075415684fb087a3aac33f8e83006a3b3c02c80a51ee6034c41490a31116045c79e82d91f42112c7c3847512391c2e39283568c47187c311862106461c2a454c3f3115207a24b6c5f11bd125962ff81e90b76084405d857a827304e4463c7f100d51a4e7bd8f331cea21147a7456b817615da178c765129a1aa42ff83f3134e15d42bb850d0cf6117c11481e905e213e42b584a90d261a344a988a3854a0b2a2b5c22907e6237c025896d0c9a1464118907485e315d428686c5144902ee35480bb029504fe3af813f02520cfc2b582f08273084403588c70bce141c09c857d1146078429848a393f2108429681cd0bfe179c28385cd0b9e0ccc1f9835701660b741518dad010e14ba09cc06b118e14b427c81cd0bfe179c28385cd0b9e04e445184cf121621941d78f5d0df23d6a09cc52d039a17fc2f385070b9a173c19983f306ae02cc63a8865075e3a8c7ab8ec30b2a04e464d8e6c816710842ff81f5016628fc3f1846512163ca445e48c78422231c1868de0918f01ac2108a47148a179c2ff81cd118e) (ReplayFast.packedGroup 6 0x46423abc3570d3e0a8c05a47258a0e177c298809900de01c42bb852f0e231f5439d883f056502be28385df0fe602bc2ba88330cfa35dc29740af91b6177c28385cd0dda14c421383e70e2202bc16e8a1708c91c4628385df0a6202641f385df0a0e4644297815f0faa0b32298c04b0a611bd645186ee8ddb01bc038883281f700cc53780fb0dda135626a82570d9a360c48e83810ef61eec32546ed81f601640198507084e0f9c060896f10e613ec2ca8ca92056021c45e85c78c96117434884a481f729bc52180fb0b8e13e44b78693858601a428d46538bbe26cc3ee86b70c95171e27e896f05860e043bd8554858706e428d40fb8066016453782c301f5162e4ef8b3c8587261421383e709f225bc86685df072a46741468027054608c416183d7230a1f721cac5df23210c7e598822d171d03ee0198059084e29bc1f3898501f6236c27e896f0a0e177c18f820b03c2037c2e783950e5614c48a784651a9e22f218fc60113161732019ca6f1486016418f80330adf1b346c1825718ea109c060820b100e0b9c52282c9229a28bc11a836489ab17fc485877909aa158648e838089ab08cc6c1875b22f900ce18f8033148601642b084d50932123c0468093018215bc16c8203100e143c0bd90331481158601984d514de158424b82948ac3016418f80c1084e290c1f38e4312321fcc366891f1b060b2c15182dd026637d22afc203100e445c72790e489ab13ec019437f87a20a941bf83658ee618e218fc4f90065093e38882bd132100ce02c805b006505c612b85e30d9a135430885c70b8627e42bd87730ef618e48a1823504e904d6118831e80b7030409a40458922124c14a40338066290c2d3804500b6146c0dc808d00d1016e02c805b01f703ec530415d85f62cc40848b8481f7080c3f989fe80b7011405b8033148601642d3846f11b615f4213825b07ce157c2ac856302ba082c07d81af049e01246c0864d015e1fcc1eb85cd0fb605c402d424f80b2290c537803311b601140ae820b035e158c05b85a708de15f4213825b07ce1fcc14682bb07ae08c402dc60f11de21244768fd10de2309415f918503ca2434127871f1dae3e3c7d9805b1e89093e3b2876883cb30945d0915d19d633b43298cba82bb07948a780df07ce133c23282a502ba2912022c033148629bc02c85a711b6109c4b7808d0126011463a820b049e0b9c4e485e7148a0c74430898e849f15940d8862d139101160198a4300b215f4211804514c20754101860f11da3f443f9824f0ba224fc416424f944a20644d040458066290c2d3805912de024c2be8a6f07ce15941278a5b211e0a8c1658ff70faa1fcc30788ed1fa20afc3ab8045143d0afe30788ef109223242b0424f92de0234127404582763b0c76b878d1db100ce02c8033008a030607a8a4e80d3117c03c40458066162c02c842714de290c4b7808d01260b64013801914b6201c0af8161147224646fa810914ce3b0c022837f0e8a1de425a891e808b3afc17d836516f900ce2c5846f14de096c29d80c100d23d5c7c380331dfe3cf41b288e2806701a402c858b008a0234019851b11b6109c37683e7040608a40f29035117a0f5c4c782bf0bfe3e7c37886f91f4101a6060858b008a0234019851b016e236c03d8059084e290c1f386ed040608a434980690a1e298a376c0c10b16011404680330a36236c0498059084e29bc1f38a5b0416009c1518601093e0a2416387d51152373c38985708d2702dc392822903ca01a481a85ff02cb22f44c740c18b16011404680330a3629bc24a828f01820b0c7ce86fd1f3d0306521858b008a246424a845d0066236c02c842714de0f9c147823105860aec1eb80c114c2080c6fa810921c503060b283230c621bbc15940338b160114049808d08de29bc02c825b148614ec51c8919018215bc1018df502123b0c765803306c6238c75f40339472080c6fa8109049e299c0198ebe8adf109c1f38a5b04160a8c05a86011fee373c8e8424f840640cc1ab40c18b16011424a8a4300b228e448c846f14de096c0608a6114ce080c6fa81091d8e3b0c75f824f1da103062c58045092a11742288a4300b228e448c85ed012629bc1f381950ade3eb40608c2514b63f2415180b511da0b2c255887f22fa13a416a86db123d03061018df501822f5a022c58b1bf212844b7845f008a146e63a820b045207840d88994808b117c22e8a431232236c02c896f08de109c53783e7052a0a3434b823105760f5c28d8a61040608a40f08df502b2365408487431d8e3adc7618ed71c8a00ec022451b9486246402c853b206a06bc1018323230a30943188fc90fe61bbc476891f1fa2277c80186db0d263ecc28d8a6c8b1701642c586f50dda0124527c0e301ee296a520c5770ae617fc6b682568deb01644b780f714b9162e537825b0a7629cc53b858b0dda22bc07d8a55037207847ab8f871e7a3bfc5208eec8ddb295451c458b94ee29bc5398a430b1601bc2bb8a550dea3b3c7d08f871dfe051c16b84e71985162e53b88af00b2290c5378a770dda28e448c90ef0b151bb621386f10bfe1bb45158a4e94ef29546fc4a73948627e4529c071209a293a4fcd0550aa91bb637688af13f11bb635687f30dd927e652982c88aab0a542aa828c8cab0a541468655213127963268438927f1da472b893e8eaf)))) (q (q (ReplayFast.packedGroup 6 0xf5a019c34100b200cc52186cd202a03d4150864307ce0b1c208842d0182082c08d812903ea18044268a5f1b2a0dde15082571b3a196c3a18cd510c602648ca883f05290d0602c8a43006612041a0887305420f9c208906b0c92082c216811b09f236b42f3831d013a04146e582290faa26cc3bd837b06a606540398a3f000619cc4e4914f0a0e15c47d585e90aae0ddc4988cf30ba634421bbcc6d18ae10cc46280828453016415083e7082241ac324820b013a36b418e85e7085a046c80a8991058e0b8411490c90cb61d0c1bb82590a0e46ac2f4867d0e2224c45ec85d3204e10ca388cb47167627d44e6467d967a24c45f14649885a080c63a81b706fe13421a0c03300b20d041a945579a0e346c62f847b8ba6075a1a0c47b00660164216811b10e612042ab834120da268a23dc05907ce00cc43982a1082210b408d87130c02080c23d863da1b2049c15884d185420f9c26842b18fb61b0c158447b80b2080c30083e7006621cc1508411085a046c3898481068228fc2ab85cd20121f6c23d455788220a846d64229885a144c1058a0b0451144e0db83808a1b01cc81a447b8646363c80a434180b20274019433f8d72324a09ec6db170904ae27c82570d9a109c00c84f911b610b409e812b0f6e300c24b85131e1e15da09ec203085a29840608a2d08f60b2411f8c030476453434e4033861600ca03ac5d30ba23422019c481068204c40e7905100ea04f40198a4309f2095c2f1833f0b2a27ca19fc0ab067d0d0602c842700ea04f401984f9018218f446d8a4300b21804101801903fe28b41a086cd08f50d06286850719aa014c1a0450d8156183c72188ef0ab221241a0823b169a2c446ab8b58825f141c32440ab9be22d7a03ac0330aae01643db842d00d6155c019813d148604c402c9051085a1edc20981cf1ae636841f3850d0cfa02ac0978075094114362be860f11da3f443f9850c8cfb19f4362869d0deb19446ac46c588ba19d42bb467d894e01d432682cb058a0af4456834312e9070e0e18f568ca745f437a45578616155a31ec20b06de201a2f0c8df20e60d722e3c5ff1215155e02c80330fe629aa23dc75321123b8a095c1f5025504f627d813d148600cc02c842d014201ac702833f8c1e23b47e8850c827b290c019813d02620164828842d01421a8c6018e0508f6381430788ed10fe1a8c2d380bb0fc61dbc3ba87e9067e1b14159412b82560f9c44a89cf00e627c451490df11ad14365a5862516c111ee2ab8eff028e2d3a09ec033014213ec09e433f867e323464589af18f104f602c803314861204378842d027a1a8c23d827f14d112063f98058827b3b0c09e8e6c88f73a1409e8ed0844316542e341e584662782019c033026200cc0fa805911b60794036842714de0f9c11083311b4219344f2906b06ff26cc1bdc77b07010cc61198049058a0f441bd4221806607d430088db03ca01b402c842714de0f9c52880931b4204bc32689e501560b147fb8713057a371c2ba80450af5079602c8a4314de00cc0f2822104ef04c407dc50707ce180410181f501f616546548a570ae61c2433e8da11ae601d436289e4844304c40c4c50707ce180410181f5044216542b980751b4235cc4f2864d219e3fdc0c487d50a6908860fa860101f727e407d919483cb00cc02c8a6f148605c40f241798a1a1dfa0b8c13102e205e41f381b71b4235cc13286f10d9a198c4f28a3112560e0434b822084cb06dc3bc838082e305e40b881e9041505c60db84fb02e105e60988179130a225446d842707ce18041018da1031609dc022826504ae04d48c2914d1aee36b42bd864d135a1a5c51842658c02109c1f38295051a1a4434b82310e4e099213bc27704ae04d46b68481231109de3008295051a1a4434b8231135a1c9c2ba41798b4e05e20f2c47b0066016453781e50262236c21383e7040606dc27c8d73219e09dc348869706fe41ac15fc9b3059509de6b98da1084e0f9c51884a308ba193421c906b13650796019813100b229bc23d89850066225446d842714860f9c3008203184a433c27c82770afa011430784a311de23c434086910d2e212440987f305ce26b415f857b03ca1d143ce87a306621c7c78a8b2284ef36844c2842707ce128403a828d0c9a08c413b447b9486169c0198a6f00b20f9c0bc9051130a07a410590cf0c020b9c4fc85770ae61dcc3bd85bb13661f746c490d083d3080c098417993f222542bb80fb852a19d42aa403380b200cc07d81e908f61654046809305b2009c0bc8a5a88f707a401980590bba141c46d80c109f60b342e684b90272296c366847a859b1b3446141f988ba07e20f4c63d18ea03ec019850700b2109c1f386530b2a023404988db0416146c2f0868b03d21a7c0be82cd054612ec8d7906b058a1bb631c81bd0fe611743bd879e8ca718f463a80fb0066141c02c842714de0f9c27e87250ca6236c10585e107021de43b9877b0aba28dc4d987110fb9194e105833301321bb41c0837b0b8617fc3b9877b07a21bc4329472598ea0b0c21e8793041518f607d803314de01643f987250c5218044ff46298b2a236c2ef8507084e0f9c2e68629213e0264530801f004201c42e78a3c8c53005c0258a4708ca14dc314863c8e4b01643f98a43006603ec37884f90bbe02bc2e1860104161c94046875703c2) (q (ReplayFast.packedGroup 6 0x2adc08a8b0880fb2a748ae8a8c80db2c345858aeb154e212c5794069956a4574555405787ce0c5c4f888bd0c9a06e412c912280932c1c5828aef154a212c57440199e0e0012004c0570a0e0164213842d1486002401984810de2177c00c804901421edc2ca8531012e3b8c22f8c7714c215dc2998415129e13e43fd816f20923eaa024c059085a0f9c60186a30b2a01243f286cd19aa1a74691836f0c6e1b1200cc069082a3d9400c406995762b04561805b8ba60fa202bc05b00ae00cc52187a700b2109c216800900da1edc24080690c0204ac0ff806f20e605bc24e81c280db016c02b8059085a290c0048033090201a4095806a80d3082c20a808080b700cc0048a8480af00cc52187a700b210b400486a30142169c1408a84809313e403540278dba0cba00ccabb07d22b0a004c05900120064013805b07ce012402b809300da01a202dc0270032002402c805b00ae024c03683e700d3368436689e480af04c4216805680b701642cc81e90759015e07d817080930e84098876d03ea0e02013c02714a20062013c01900120164013842d051a1554118825704ee4532013c059085a006400482950f8a07a44454019801201640248019074231d4013808d0126082c2b082d9100e1db40be856e804f0024024801900b20e8401384d50add009e1d086990eda09d411985608033012402b800900b2024c04682d90a1e074401383e7085a109c0608a5b0032201c0bd903302c205f445e87f300b61b344c88d6d00d215ec2bb8499059901a6247813880b716644108235057a25fc2bb8575091e230a02bc009009201641f3842d084e26146b3828d052a08d434880570de21b3433182570c9618e46bb870d00b6236c1eb82a314b5016e2f180f70abe016c08185c309b9016e246813880af0f9c39382d50182194a024c05909f6016c004c049026201641f38009081e012403480570126023446d820b015e0e84207808d0a3601f404c823504621bb2057c8bd063a12ea04cc28f05921a444d9405789fa01a402c80090742103c1f3807d01321dec3bc86f113660acc00487790ef61db4019804903f213f434d914300ad0266042838103ca427a03ec7731b35015e378805900120e8402480330d2a194437a87fb13220b0c2c88f65070201f43a28f1300ad01a602c83e700120e842078049051a0a5411a80690d221a4c04c87730c7226cc45140999b36021415f406980b200cc3fb87f3199a183c4768fd100d2174c57f8b031cae2aba034c06900f90026024813100110206580807d07d2015a03ecaa915b2111c570406980ae094c541405796122adc21b8b0280130124019805703c613e4240807d013201a40248a6f0012015c24086f100b2023427c8033041601f404c818901021e9c05785c30eae078463740998b321a6424f407d89021bc4024800900ae00cc02c8a6f09f2082c46d8427092a124c22e828f148606ec7d687fa80af29bc004803300b2012427e81f914a601ec12d82ad0a76082c67184810de2290c66689eb0c1e020404c88f311e2169c02b883b1026141c31485c30aba06f432f89d90d020a242438489000a01f442d86f32146116c0bb825521020914342837120f21e8a0dec5a703f213f40a3828f08e606f429c8a890d0a155c76882d31e7d06f62f3853706ae1f5432582bb0d6d051e2fa869a810306f477f814715a101a62ca8b0108c62a745448a9501022a7a004c1c714de0a543488681051a08c411982351ace01240048059084e00cc27c88db0416120437881bb031201a42bb857d0b2a183c4e48a4511e218e440983210e2e2a2434287a50f3a274c122ceb905a63bea0c4c033032a06245498a83086e2a520b2cdc905e1002602c8a6f051a071c22f8009052a124421386911ace00cc27c804907ce082c24086f10bce05940dd90ab048a23741ca81e10ead09160de8f571f4a3bfc1b48ad0837735dc127877e82cb15b481a8165037507e657c8ad515f610dc55641c794de01240e38655006613e45448a83137e2a520e3c059084e29bc14a828d046a20fc11884f900920f9c3fa87c50f721a3c37885c90066071c4d3852f1c4e09120e3c033032a44d40c485710b7214bc71381bd85ae3b3a0c4cad715522694568413580761902024c05907ce073c2098049026a0e8410181c7219e062403680990032099432689e50de217a41628a331fee1b0c31c81bd03f1071e09a81b700b20e8420983e70662261209ac04900b2104c30081cf07ce29bc1018135219e06240e382cb1fee1c4c36187db1b49071e036878683130164521804914de041401981890f4e183c476887f15262a2454a86df089504d64c2809314a101265218059082618040e7803307ce07fc63a842d040606bc0da8f6500920ac427c87f31b5a1bc41918099087a062c2318135038e373c8c28ee71de63bc4777878d0af110f62ca80ae8647393c0e78dad0c0207fc0d78c750a7643fc6e79185064618ac2aa839504ce3b9c7728e4b1de6211477842b187ce07944c2404980b2104c30081ff036a06bc101842d1486073c15282a30c9a13e42328985046600cc0498049087a333416482e70fb60ac48a7850704ce3bb2388c8ed1fa2400a0bcc1790aed19f6362869c8c872ea45f0837317c517a6207906a8aaf1e443cb8fb4868303d420882a107ce236c060820b0eba) (ReplayFast.packedGroup 6 0x1dec375437d87020df40ca844f0b450dde20b90ba86e3237c69042c58ba60b12010c3f70bce107c0e682a101d63ff417886c30042119408f82de86a70fcc15080eb14650d4615082b483071f0c40d40d3830605f408f8123006101062e9810f23022e6402087c301a50d0635c86fd13ce264219fc12305c50cc6171811f0246240a197c32f07ee105c0e680eb0706267a197c417039a0a844b88dad0666047c09189c0864704144b842f187ea107c15082f10b7e000435c8fcf0fba0b8411e872d0cdd0bc620f82a10d923f3c11e8a4c85db23b443f844b1679008e20b82a10b8e1ba41fa89710246008c09f906b063a036a16ccd53186d0b5e43d833a8363313c8ae8c62803706e40d8801b00610b4e2f791510fc1042e5bc8397040e2caa02cc10b17060164004810b15260bb45b6405982162e0c16b810b00b20b4c10285a90b5a2f3c36f86b50fe63162169c10b00b20b4c1028b3a85a7102416942d7821601645c182d70baa0b640548b3b04062c7a16cc20718450b5e205826b179d0b561038b1e85a725b408a8bce859b2ddc2c68b70858b282430642c390fe3f5c0e584ad09d211442b8857709fe065440283c103dd0afe7e8864285772d142c88b38854b1d040c38cca847f2e042c88b8c81b7036c4d982cb05920a94326823f0c710ac660c8397194d0ab60bf8187006109de390882483cb2c841cb8b6e821709dc08582ad00b2042c00485d3040607942f782bb0c1907960f282b0857723bc42488ed1fa2174c0eb81bd07aa079215ccbe3171e11a45a342b199c2304c2828ca084ef042c13b82ad8ba60ab415881bd11da17b41e742b19fa23f5c15681bd08d20f545a342ad96622e142238b8e84ef081402c41a983522f2c2c68bc482171fcc02c408182160202132c9d5174509662ee854e84a70fc415c40d58cb226a201ac03501a902ee2b180ba849f0d44508424d87da16da125c57f12c1091620789f0846b00241a54233882e270a114c4170bad01ce039916283f30ffc45f41e9883a25aa0f1c047161d05962ea83dd0439038e3c288b680b305940f1805901c617c45c185d30c1a06264768fd103122e120bbc443088223f202cc05903c62e0a02cc1e302ca038c1ff85f103960c0c5b180590fe2174c30688f9113a2e347908b7b0ba62e1425681770ef2106c4e18309169505de5c6860d11f222744768b7d02ee40440e685e701d60c241dd8b4b100a3fdc27f81bb0851038e0718b3103c70be40b241bb85460a9423240d39052034a0b2cb7f01c62edc5dc8b3701f7174c10740e381c603ec0f18165040206ec5c18bd9179e0bac4ef8acc83cb2a7c1768b7883c7038c07d81bb17062c7c5e78bd90baa0ee20ebcb63072e2c520e3c2eb16f106ee2e980e303762e140dec3e917c506ee07180fb0ba617b430688ed1fa20be40c4cd29171d038e07180fb05f22e12071c0e301f604e617c8b8280c7018c47c40e38ba617b430688ed10fe04e447c889d01c61fc407d817785f22c545be8047171904e6300890b18ea1b4409c40e38402038a0b2c20100b103ee07d8bb916fe2edc2e98fc911da21fc10089af151d03ee5db85d317722dfc07d89cb178503ee5bf8bb9163603ec5db84ad0bda174c3f8860d11da23bc479887f109224541cb8b6907ea1b7c3ff84e9020a11440a581af036a036c0b28c7502ed05965bf8bb90dbe0fd43f88bc10842073c28385df03121594463852f0e7605920c4c507039e10a430086a90ae246ac2ca8465176a0a8c34382cb0d721bfa0bbcba316fe2ee407d8bc10ba617b430688f311de21241cb8b690dbe23b443f87ff020a052c0d781b501b620ec21086011bc22eec425817703122e4c35481550ca628ac3d481ba83132e8c082814b035e06d406d8b7f17821084300815700f605dc3548653145606245da809503772d441d9868904990626343843f091105de3b790d30aca0b5a07dc00901f62a3a0b8d15107a904e6082844a8263181c36f89b882572ddc1b98b6682072b6436e8b0881f70bb45b440e3801213040048099861a0c1417d8c9680db22841ab40518496014c028835680d328ac0a34049851e420c14a403380d210441f382a120d61922010c7130851002602c800904c2012452184810bbe0164004802101321044150803307ce10b446d820b20d625a404e84f9020a08a407187d513660dec1a9806d0ce6453c7d5409988220a841f381cf040641ac32486cd0131021e0db87790fc5008600482a10042021c4b4820a810f0164019800900421fcc04340e3961a2ad47ea8b06810f2a0c549847b153d0086521804900b2002420882a107ce073c30080fb14de1b346ce8dad04ae40542a58d830e564614043809d01c61efc010837681f7016430080490406073c28380090822177c2e6863d00db28fc854406980020cfc1e4404980b200241308059001200cc521806d0fe60124034825722da45343758d9880d301b4105803300b20024521806d0fe6012420882a107ce073404e906b1b9641b44e4842d045201cc1bf40498f4e0a840248a9f12d22c0403440c1820a0272036c03314861e9c02c800908220a841f381cf0fe6080c6d6804918ea41ac18e8649109a367c6ce40499eca01b42f7860b11da23bc7e888490092354c5718af11aae2a82057c76d0a2502661a0901480d3075c034408195c2))) (q (ReplayFast.packedGroup 6 0x129224ac49516960c245bf44d5897613062408b7e89770be4259c2fb151d125617c849385ea2d42246c48d0192031c589448d950203445434487942a2a0209fc1cd07e604fa240c30d151111ce1868a8688c70bec5bf43b9839a04fc18e83b888bf348c39f86b106b20af47f0445b8bbe1cfc69b444f854e00c2225c859128a1f9a04cc0990981110e1ce8ac88883379434540f187ea03c2165c42105bd0b1e1638d5b0fb906ee27f85cd03762b2c165443d88423932078c317117a0eea00ac017002a03c403644298042149a209c317030a1a2c442839d04a50fa6488828c87770c5c20d839d07750efe18b873f06be061c0bf88c1023a052a11ec3ed0c5e0a8c20d8317039e22f411e823b0cce230436543bb89661c843bb90668773245c4268970875b03ac1ce82311fee0a5c15188a10112393a1a9c81311190bc618b839d11f6230487442ed8e66284a174c74506f90b563028dd48587022414641b9983a01663e784ad0db6400c4de84e90a8a0efc40140238bd617b468c4021804206e45db82d500b20b0c20f85ff004206e45db80230b5216bc2d885d50ba22c7c5e882010fe20fdc0e685cf16762f5c5ca83ff07b20e4479081f9112e226c0ca8fd710e207c430781050afa44ec3bc87e9174e0c4c174886a80470b0c01081b9176e01640118b1f039a080459d85f11bda183408288f9113a0c0c5b6835312e2397c5d3884309962e52011c02103722edc011806386062db2011c02100b20b0c3f88bd703722edc0118bcf174e018c7e442c380420b0c0048b6d152606e41808bb6858700845ec85ef03722edc16185d50ba22c7c5e883f70b9e2e541ec82ed0e6221542cb8bcf0d721b6c181893d0c8e2db434083870ec21f32176c0210586175458f85d117a2173c5ca805904022cec0dc8bb717ae26d46c542c3804206e41618bb685ab0024549830116d90b0e1368bce84bb1a1c7ac41b9804206e43f98bd8837300842f781b900122a4c5b69121163e080c59d8133179d06e601082d5040a17540108b3b0217111c5e740e384ba183a029cb6d1526448458f402185860c0c07182c300a600842e9810b0bda0f3c477882b1c0e080c54786bf0cc9042e071805300422ee41018e0681c70b0c02985d30216038c13681b882170b0c0298021021617b41e788ef10920bb41018305151d0bb61cb82c5860a2a02085c0091772080c08542c380a6002401085d3150e2dbc7e488ed1fa221fc1618b791c0e080c1868b6885871b6c6a9844b1ade2d9a0dcc301153d038e1808a9480a7008402c841d024a08041028c7500a606e416185ed079e23bc47c8849113a1fc419682c505da0f6c07142ed9626011c5b342c5963614145b442c3977207961818b6e83730164010818f883a3932029c5d300a642a4085826d165614145bc410b8ba62f8c38181e481c70e5c1d640538ba62f0c5d18b1b00a639e41e786d111de40b4424839716d1033e0db848280a717b42f78d0480830e844e640218042010459b805300122a0c1808b2e80a7014c0108041166e016406780d986062cba067cb3705e2008c59e8b33166a17b42c083ce80a700840208b37168e174c1368b3c80831fcc020802100122cbc1828a82808300845a3805900a6008459780210bde04b402040538fee2d1c5a282c511da3f441b98b3512e2041417686db167901061038b0e8043008410887f30215008608587f3026e016401087f10772014c06c87f10772179c0ea85d30be21834477882b11da3f5c0678ded1f8a041403082e30dce1ba448d86b9060626045b78041032e2d9a067c7f10ba617c430688f3122a23bc41588ed10fe14ec4cd8bc117462da42028823033a065c35f80ce81b3179c1fb81cd083e17fc3bc85c704de1b9c153898f0d9606e406c806c80a701643f987f10ba617c430688f9113a23cc48a88ef105623b443f853b031e266c5e08b690d7e014c5d18405104606740cb80cf92da041417186d10dfe2ee43438683095a13a4087918108b2033c07140538fe6174c2f8860d11f2227402c87f1031e0ee42f381cd0bfe1de42e386d10dce263c029418f87fe0c0c5bb8f2116c9014e1dc85d30be21834479891511de20ac4768bc117722da416186bf05fe1bfc8c08b510d021a1c05b8bb506ae165404a818f00a60a421dcc5d30be2183447c889d11de21244768fd7065a0ee40968b691f8a24bc0238ded032a0e1c5b3810523990ee658983031635008608587f300b2008c010820c875b0cb458d901116310cb65bb83971651042e0858211021617c42e98059065a2f0c1e78ded11de23e40828849113a0c0c5bc897105422ecc2658ba1075a2cac0758ff706122d821d6ce31061202dc7fb8b6086ff0e1c6ae8b66865b0eb4476805500b1042e2f885d302160024306832d11de2a7c5bc882b0d7e03241bf432d8fee016408580090ba617c430688ed1fa2395c3218b6f1aca0bfc5ab410b8be20cb41e788ef1092042c02c85f1065a0f3c476887f0ba60ee45d98405018225b21dcc971020a2f8c256861709d90cb61d688ed00b223bc42487f7082236441508fd11fae302c6928137040e08b42e982d1065a0e5c594874b05fe2c646b28b10865b08b43a28195130204ac5898e57065a2d944868f1502e605b400343ad8be20f3a1cac3dd04110dfe2648be2810b066c17182a9010a) (q (ReplayFast.packedGroup 6 0xfb40b58b7d08420c5c11e88bd1fde0d7c1dd83870e2e3e6c5a540118402004458a4017824234f2008c5d507ba004401482a30d6223bc47c8849113a07747e38047016e05ac00b826f0d9a2df411e82c884df178c1f88603039e2df41bc826f09b61f2c0d68a26802f0fc421081cf0e7e348c12b86c116fa0c5c1378e3906be0aac1ce801701a90a8e2c38b888053004420c8b888023108c1518683047600445c3858d170a2df42f683fb0051004630081cf0022348c26687d68d27080458a411d8c92080417c8b1505f2047434946b18baa182c0ef85ed19bd1a4e2ea818983123f245c24131970e15fc5c4411d8fe22e3205dc5d3026100461f886030842073c39f8d230fca1f5c2b38ca900221b0425c81870176256c08e46538b0e2c922e2c39716e5159e2f18692805317541ee8423043a0e3401442a38f12159a11dc25701de1b3448382a30e7a1fc430184210d061c9c1d9823b0d510a8e077836e847703bc36683f10b8a08ec0168653054619ec08e46959f922f82349c73f114d1a261818b768d0b0c0c589461b8bd6186a341c4210ef206dc36540118c06073c3eb84b9096e141c3d7895b13da1e2c4a68187002115ee39c850b02fe0f2c494411d85ba1efc2bd850f0239159e21187f88833161c0ef88ed1fa200945c742938f4e173c179424d8bde2a7a0bdc74903a5005600a85e707e2073c366825701ee201c30984150c521cb439e904702f609341a783550c061e3c2b38a2b0526193219ec90706dd02b600a83f1039e1cfc691880f110202b434587f9208e0cf41af83b301be252c18d875f083119963aa81c48cc72c2c10a8af08ca30c0c5b14649884613522ecc30316f1168e048808b0061166e0b4811d03fd039e07386ba88331ea451589b281e3073c20c80f10ff116561d382e7029e393a15ec3f50e7e348c1ac86b900020af20c1c18307ea00cc07786cd1ffa166c3fb8595177d166e0c185a300660fd407786cd1ffa166c5ef8b8b07aa251442c820508d22d0a2e4d00705c1168e8a0859b8b3619445fa459b8066060c1fa80ef0d9a3ff42cac2f91715163e08f918e8a3f0e6c18b8e210d3a19d431643a5874a0b0a263c3f10e7e348c3f289b10913224471d866e8307060c1028594871f166c12c436d898e18e20c1cb75168616543fb85950b92104432486630cca00cc1038baf17e62c9c1f18a2306da2fb442388b9122624b45ef86db03061cfc6918ca90d72168c5e4418397e61d2c25a810f045a251442c8d25020a0f8c5f385d91d4a076c05b80cb03062d741c7851e83072f9c0cb8bf30e9626dc09b825b0306199c5e4858f0d0e235429284888ccf025427881568c93198c2ca86490b922fd42088b9d175e0f7c2fe87f717e519963248bf48b070e6c18b83eb0e7e348c2908d311122057c663858305c5198e2ca86490b922fd46b282ff16b9176e2f18233073a176c3028e3e8ca31fcc5df46498fe6165231ec63d1019190639f8ca88c7b178c39f8187121118de092819b1baa26c4154900c8c5f178c71f872f0e7a1ba41a344db8f96178c0a58759028a053436084da8c533e4c3fc4605883e1cf430245898b1220ba30ec6030d821b1c2ed83470cde1f547f6437986f21dc226fc4df0d821b1c33f895b0e5a214a26fc5e31c7e137c397873d0dd21e5230bc73b180118162f490668be71f942f186e70dd219bc32585090a6d17a63f489670ccd176e36086c70ccd175e363872e8b930bbc5c545bf8b7207fa1dfc659077d01461fb85e71d6a0142163c87b0ffa0a641634013a0ba004a294c7d518fd05de0bb852881af0f4406b45b7870e1e8a2c1c11f00610b1e1fa82c68a3f1a2428f419190020642280c2a1083e0fd44b88145024639dc519906b0cde271a272c6d90daa18720c1c19d0306139210dc5010b060b0210cc21904360d222d7c7551761034659080d116dd16a62f98fc08b471a1c37f459d85f216661778b688abf17cc2568a7a8a8b2e343a48b88898f105c1d2859d1b35112e2af8bc2885734c40b1436b81522c821a8c54522190c466c58b4482a33f5c2348bb880670c443fb80328183189c36e844a80670c445ea8351153629d45ce87f317ea0dac2158b8b098e2d0c0198baf080e080c5938d8d02a100ce5ea831117e60d443f98bf506d610ac5c584c7168600cc5f68d170e922f7c80186db1286205406087fe898f1044498442b86a20bec54d436b86a234ac54d4351862208141888bd516860d445938bdf086e2e2c208836b16ea1fcc4988bf486d7176c35f80d1072e0dac2644351840e0c465df8311061a2a6a188cbbf17aa1654188835117be12b43f88bf50802131a1a8cbbf168608340758bdf086e2e2c3f882a1065e2fd45d78d29128e0c2444e8b5d0996408a188cbbf0b2a0c4482382f91c9a2e2a188c7f9177e16545ea8b43041a179c21580eb02d62f7c21b8b8b027e0cbc1a8831111062ebc44f8223173a132c1ec8dc1113116565df830316e9131e36d82f9098e2e2c0828581883a42a22bcc6dd027915d65b482ef16fd15be1c48b188adb176c7184473860611ca2b0c3091691157e0548bb88aaf0be4598455588a213a2267c4cf02ad153e1da83770765152e0a282e28a8b255428d4539950a0c345a845339c5610bc4bd453196362eec0ba8b928a3719ec1714513895219dc250450588ba) (ReplayFast.packedGroup 6 0x38aa141c3250012008426f87f8834f0a9c4804177864a002440b802100ae084a079c283165101d62838a7c80af107449088a5109a337416e40458a7609ec2d585d300ea064c5d3400980ae1fdc004401f8bd61832004c0570012035c008804502ee0e6c18b83e50a7603cc39f8d2306b2196431681a7003e1b3c83786310ef9069e1cd8317081e0af2079c53b081e0e6c0d3820701e609ec15788ed0573092c0ef8b22855f0e6c18b840f1fae0abc15c40f3840e03ca0d3c317063e069c476824b06560d34209848716550d3654b8a1517d5069e7eb82af0c8a2a7a0aec15d034d033678e83cf17ad011600880d70012015c0bb80448183033459f4045808a081c07980c10baa0d342c38bb114462fda1a6c4090bd6182c35588ed03423f444938bb281e72d145a38b0f0b0e0e62022c53b037e17ac18f80f31fae23b412580cd14920cac06083cf01ce184c022432b8bd618ca18fcb45168e161c7b189268557068441141778fe6015a079c62711662a3200fcd230e7e1ae43608521090643d400f82ab00020912022c68b01e622940c2868b07ca348c39f87e5085a1b04269835d048e172c29a85a5008a0c7a0b8cba314462f0a08ac5d30241015e02b800901ae004408a820c82a32cdc3138ba2822b110409882f90a7609c40a8410386062dc2060cb2b01822c62073cba714462f62066cbab14462faa054c6ab034202065d1830316cd015e2ce80d68013035c00880cd0012015c5a08081086e2f72040c235040e2f4c3f98a0501520cac0bb80271a31015e00880d7019a00245a080570baa0bbc1078cae80af149c10382ef1811002606680090102035c3f98021040e05c402b80a98fee28140544057840e05c40818115004203bc1e48207081217c43fb8257140a1b34016859506de1cf461c832b1f86039c1e6860b0d560d3447681951fa23ef402b864282e30eb408a83dd0afa00843fb817101522c844a085070e7e1754424892902d6076c1f18b6e87bb0eb408a83dd0baa0bbc60343dd804e0bbc65843d591da3f441ddc62517c50eb620485f103e221644a2810302e300843fb80a90c82189472940a9923202a448f4103881217c487b4081819a035c008820b0b9e1fdc3f985f1010216b42e881030dbe1ad2081cb05142a3452040c081052624644b1891e810310246f391cf022a02040818d26801303343fb80cd01ae004400482ef02e10e662ea802682e300843f9820702e228145fc84f3188905c61038df502e217540138c450b2a0bd461e417194122fec5ff8bfd0ba205c2004c00905de2cba19ec5d3041e2f72195c5d50ba230b40548c28862b17542e88b2285db17542e88bfc84df1c642818747062a115a11dc653185d05de86d8468819b004406b826f041a167406682f9177903361f780210ece03ac066415182a223b4307413185f22cda066c6cd0679004e1ee85d507fe17c41e788ed11de23e46f68fd7109222741848fc50c4e15b4212806103320e6405280cd0025035e5bd81310fee035a098c011041a004459880d702ee1fc45c7823b00422e240988a2306562df211dc01101ae1fc45c78b7f01ee2e1c0f9c5d104da2e120bbcb310be2072c5bf89870fe22e3c3e7823b00422e0c5c485d3079e288c0f98d271bba0a2c4778b7d00c2066436b86d30a921d4446782ed065640040b58b87095e05da11dcb7f09ea194207bc8930421035e008823b1662035c07b8b8f040e0b9e58a85d5088e2e1207bc7f30475035e06b842916622e3414d87f3171d035e5c6820b01ae201c07b82e706dd035e45281cd07ca035c39f8d230fca173c34581850d82109c21684d31e4603841ae88f50f3614d412386390b4a118418fc691011a128a06bc1cd166217c45258b870d5e23b47e887f3063e2e3c3a58b7d0736035c12243078ef618b2173c3a701ee0b9a11dc01104de0c1c0108b7f17122cc45c1823b0ba607cc0d0865106122df45a583ad04190c1e18380ef0d9a241c24a43078ca22dfa137c011042108ee29d82a31719005638b90308023004400a823b040a2dfa11dc23b002a1fdc3f98a89171e2e342f78203162a1754890860d16c623b411a8fd10af221f211dc01500222dfa00ac23b040a00540088b9284871d243aa8cf08477005417d8a8a823b05bc1218c02801f003c75086a881e323bc1254015823a004400a82050fe22f041008b1b0baa2ee42f6826f07da08ec5de81d7060e2edc30488ed11e221fc40986df1356157c17a8105176a2d440a5809501e208c43d48ba307d21a043a785b6860f081413780ef0d9a241c249423b84760082137c2050b3908f611c8306802b04743f9801482f715f460040ad980605bc3af9072813330a48958cac802b0474008817b0426180c04c80ad002a2a3c5dc8bc1176e18645dd41d78b0e2f020bdc7f1023904862c3817a823b004408e8121040a080458d4121823a0044259820305f62a0208ec11d002204841028bc307aa25144388943102a250437285ed0baa181c11e8021176e2ef425681d6847b16f42cc41d7a33214f427441bd842a2e8a090c11d002208145dc411d823a175417d89cb153d04762ea81bc805315fc5f5401185f200445bd40258b0e1d2416940118c920be408e8693002207540e7802105462e245c181df11da23bc47888f91fa22124409889d004a075c7e38047171e))))) (q (q (q (ReplayFast.packedGroup 6 0x240328129024a02e41f285eb083a046c10181fb0c1e23b415f887f07ba178c082853b001a0f44061c3d305c212ac532400d820a0dc429482730f66405c25584ed09d61be4006854d1e0502e60fa8065840a0f9401b853b064a002420e81eb00ca096c1d3811b0406033c0a581ff239a1e042e080b914921cfc69187e506c220940bd86c10c720b7c32f82a705c600c407c8673052a02342d2851714723cf476789371d5502e61928009083a033c03283a70406046c1f291c1064a002420e81ff006e052c0e7918b07ae0a9c29d827b064a00248e6860f11de21242d0825b05a20b8c36886eb0ce619ec4cc80f9022e1f541ad816b0316056406185d503b602e41db83e30a822b3a061c53b04f6183c4768fd102ee306443e8c16817317540ec813b0172030c76682171d81045e2e19016819f01941d3832500120f9401b853b083a045c8e080cf0fe608f420e81cf0f021cfc1eb835b219605fc021855b038201fc32a87d2822f0e9c1f283171b2e066c17182a715da1fba067c325001201940ca83a70406046c3f980370a7609ec2f5860f11da0afc4698117019e2a5c54e8935153d045e29d827b0c1e23b44698fd10bd6045c0bbc2151655045e60a8c19126a305a067c53b04f6183c47688d30bd6449c5b88b79126a2dda051c41d039e462c390835a80ff1a4414a4065885a0c9400480650236107416f83d108b5019e7108a3480cb10b41928009083a01940a581ff0b86080c192800902360f9420e806700fe025c6068c3f07a2320a03fc203064a002408d80370a7609ec30788ef109216841f2841d064a002416f82e307a20a9c78b8c8301f20a040b58e431eca0eb2033c2df07a214a46a0901680cb00dc1928009023614ec13d85a107ca1074101803b062e147c6678d3506e23504024c2811c862a1201dc989238234d201cc281021a029a01bc177040a00dc010834a806f0d2c3008325001205dc11a80370072049c0948065019e1fcc10184250c1e23b415f887f007607d42168067009241342bb867502f101267ab81291f3a09fc02483dc80cf07d42f68601064a002408285e300ce1b140bc845109de286436884ab12ce10d426b8721193a2132033cf5703ea0c940048129024e04143008f9d04fe0f7420c829508a2024c50c8031095610d201dc325001205dc11a80370072049c09480650076169a032c2ad0acd00ee2be8325001205dc11a8037007204a409380cf0bc61fcc10181eb05a211bc30788ed057e21fc2f6803b085a019403f8491093a096c082828d00ce1ecc11b84d7006212ac0ac84eb09da19a422c88b70c2a09540d28efa80ff11bc0948127020a18040f58295012600c40ac8435095613ac2768669034a1bec780406587ba019424e806a80cb0f744be907307d900ee11a8177006e07d401cc3250012107463b81b5019e1fcc1f28203085a00e401d807f03520c9400480651d9e183c15f8049226a3e1c27388d91f4101fe283873f1801019605086a305be0f44294845b1a6a35040d48a391d560a047cf82b7157100ee63b85e3039e453c2d384b90ace061c16e4039885a0c94004841d18ee06d43f983e50406190401c803b00ca127c250809305120b7c847829680cb1804216841d18ee178c3f981cf0ad211742e684b9096e0b743758721046e217425e403b8146103a01cc41d18ee06d42f181cf0ac6453c2b28559097212dc16e80390126128c34b869104ee18e201cc2df01460f441b884a2806f13ec1fd8177085a0fa41928009083a31dc0da80cf0fe60f9410184bf046a11bc32084250c1e0afc032904f0936028c12d83430d2200e401b807e80731f54360885d0dd60b9201bc5ed0c1e23bc42488ed10fe3f441f48325001210740bb80cf0bc61fcc1f282030c0212fc11a8423039e0b4471f891b086e259c25b91ab2316138426e84ff068a02dc2138f6504ea045c01b803900763b8213acd471a86400208bc4e10a3a206c40f90a310ee198421e830e81473c5c1714065846a05dc1f282030fe60c9400480cf07f61904212860f057e11bc300842d07d2107463b81b50bc612fc21181eb039e0b44207825b068609d4247809305ba028c15384b91202173405b84d309fe019403fcedb1d9201fc75e4065886e17b430788ef109223b443f8fd1046a109c7b2806509c2045c41a911b10f222c41878459087b3a943718aa6884f183c4768fd111de10dc2708427060a354c5bc44379ed23e5403f8f18884f0c146029199194d0d0e2f1841d039e08dc16e82a712020f5c26983431c7d103e2f182df07a20aa469b83710a0a1c821f4c325001210741fd8c7702ee178c11a81cf229e12e427d82dd092e12642168fdb07d10fee27d864102ee1fcc11a83fb04061094067842d081d10963d382cd1232449c079440f8c020c94004812909f6049c8aa840f084a0f74140907302dd10963008325001204a427d840f0832123c1f644198c0215cc28789991099103e362904f02f305e42b943fb89f6126424b842d07d90afe15f88ec87db0a5460183dc87d30f7418582ff150d0f762fb8a84879b0bfc56743c9860a2c4a1d6cb1103b60f8c5a44399824a10744d8836f85be4024803867b0ab50a0e42e82de82ef1fe41418177064a002421e834d977a0cae1818b72863f178c71f873d0e5a19bc4d842bd80ee003a157c6c7140e) (ReplayFast.packedGroup 6 0x1fdc10940b981a22f3a056d0d50b5e2fda051c32d17ad027e22782de80d72c7c5eb8ba7008e2eda034c3e30baa076a02ec08d00f100ee11988cb05c500de0318bb6806b1a4434b8638801f0dbc171400d8076003401b853b064a002420e803504061fe4455860304020174093812905e2003c450806d09f2050c034873f1a46278c29a906f0a1216943c184a30f321aa2034c5a104f612847418069085e217a02ec20111560fbc20e81cf029601748c583d701720a9c4c882f10d9e219c2fa823906ae010c14840358076003401b853b064a002401a87f915ce0fc420e81cf0296017423c918b07ae02e4024839d00d622ec1af81c113fa34ec3e982910f32348a035c39d017208e436782e31c7e1ec4374866f0b7609da024c3f108be25da01ac03b001a00dc29d832500120e9c08d8205006a07d424187f309f21e0406180ff0b4209ec7ab8eab1f4a3bfc2468369174d00d60068325001200ec01b853b0fe6081420e83a702360f9427c80351a46421483786cf0dd608f41e884bc806b03fc2d0827b006900ee0068325001200ec09284f90252049c01b853b039e0fc4024800f0fe6084c2f38abd114201b403583b307060c5c3e087d101f901ae035873f101e3892035c5a104f63d5c7418f8709423dcc033c27d08ea2d4a024c7f9001a0c94004803b006e10b409284f90252046c1ee80490e7e178403540498a76168413d81c2807701240a58325001210740e7805d013e0fc48c583d7054e00ec1d986e10366230435486e90e42019c45087d100d9019e1928009039e1074024805d013e0fc48c5814b00761b8435486e90e420ecc1eb82a70426019c69183bf0911019e02483250012052c04f803b0dc21aa437486d1083a00dc29d805d039e0fc41eb82a7076623040d6800d2316119423c86030b4209ec30788f3122a019c3ed86cf20721732033c1cf083a0fc48c5872108f2246c2dd82770f6a09041af804b0cba09cc3408b5516921afc37f403b801a0c9400480490296073c20e80370a7601741f8918b07ae0a9c23284790c0614a4033845b0b4209ec051803b1246045a051c5e702ce264204fc7f3009101761e882ca80931fe421687f9001a0c94004841d02360124691845b210a1b3c1e885c880930c94004811b001a081410180ff006e14ec2d0827b09f200d651c8eab091a2a4a006c00d064a002401a8125009207d45248213114a2132024c325001200343fc80370a7600d40948127024a01242ed86030bc60fc420e81cf0b4209ec0fa8213114a240c4508519119a20340b482db0a221aa43c18a2b00ba38fc2698f9d0df63e8202ec53b04f616843ea8116806b0c94004800d0ff2178c05c8e3f0d8e00d424482e2806b00342f1832500121fe4024841d006e14ec2ed814b238202e471f86b9057a028c2d0827b006a080402e905f008641643e980cf052101762f18e3f07e20d5c1af84d3050e0a142538e2b05c61ec47d28fa31bf2027c7ce4035806e14ec13d800d0bc60c9400487f90092073c20e83f10bb6052c8e0918b017238fc36389890146084c847835f050a26c43d886e90cde09dc27f82b90bc60c94004841d006e14ec2ed814b017238fc3638213136219bc38086d11312423c13d82bd032a17ac16888ed11e6234c48a85530aa204dc13d85a10d721bfc01a81531e7a3bb47d18f731d06149409a40358cda04dc13d85a104b6180c25f81eb0cce0abc05680351d8201747234035814a148c45a84e1006a398a056ce9d1d520dd47594035806a01740e485d51ba24002051c325001200343fc860307e200dc29d841d039e02b40a58125024e04a410988a1114a2544466880d0e7e1f5405182db0b4209ec5158117822e1be437d8fb6822f3eec37e8fb8815b07d41928009001a1fe41f8841d238202e41ad80ad098e2202056c0370a760c94004800d0ff201242ed841d23820fc405c835b00861d8c4c4827b015a26444a886b90fa60a54067c6d10d02382205cc73d0e5a19bc17140ad87e2084c84788eb063d012600687f90c060fc40e783250012012405683b30a9e0aa416d862f0d8e0d1a056c129024e049410988a5082a01b4466888e80cb178c18b86051a6d01261928009001a1fe430183f1006e14ec0e7814b057a01241d986e10a9e0e0c18b81ad03661aa415382a900621ba43178721089218742d0827b00ca029c1af804b094a38ac63883031911019602684a51c5638745a940498ff2178c1f8841d00921cfc3f28a0501f234da024c7f902960fc420e85a104f60124100818f063e00ec18b85288093052c30183f1083a084c45284151dc6470444780670091003603280b9064a002400683a7015a030e524884d0e7e0d82056c7f3006e14ec13d85a100ca0c94004800d03f60e9c101811b039e02e4241810507ca17ac20e87810bc6183c47682bf10fe02b406183d6815b178c12d8129024a04140e783d1055202b442690f9019e38fc1ad81630b9a12ac26684eb1e7a3bfc7d28453110d033e3ea872111ca05a41aa8ac4815b08dc6968296801b10b4192800900ca02e4241800d14922134092841d023607ec06782a5146a02b41ee40f987a20c6c33782e0819f01941928009023602e4241800d1492213409280370e7e21d42be860f11da3f441ee830b079a085417f8ac6801b1fcc21680370a761e0413d85a1064a)) (q (ReplayFast.packedGroup 6 0x80425f8205024a04dc39c841d039e0fc469187f10f92025c3e3800f238221d404f83d701aa38040b58023009a01e40aa808b029e001400c8b5316b616147678f9d1f461a9c75580a50c7e00fa026c38713fa129402640238bde008a026c15900be161458e8b530baa18344768fd1009a046a02fc05f1779019e1928009001a010c033804e814344140ed4067883a1ce409281af039e0fc469187f10fca025c8e080d107ae0a9c01880890fa6019c81b40758b2e01d40724097863215ea02bc84d05bd013e021800d0fe2348c39c83250012045c3458185009e41bc71e903700ae0eac1b085cb055207a202bc7ed04a5013e0c283f10e7210743f288a510a203fc8e083ca8097177c510404980420d32021c3250012010c0c783250012010c092841d05be0c9400482a90086049402b800d083a012c1d5873310ba08e436783d1039e3e4c4c885b9009207fa025c00d0fe20034021804b00ae06940108325001208041cf804f200e26c2027c2a9078e0f44092841d0d9e3e4c2dc817703fd012e0d283250012049420e83c707a231fc4c88d3702f216fa021c00d00960eac1928009083a013c02182a104623fdc61f88af0d320a3a021c00d00960eac0278043034a04d41928009083a30fc04b812712a2045a04bc3250012107416f8043809e015c27c800d00960eac192800907a20f1c15382a9034a21741ad823905121b3c04b80430ebe1fd44508212812f02c41594043864a00241548057009600341d58021034a217411c86cf009e0f1c1e8835b083a0b8c3758229008607fc2dc8f92809f015c006804b07560c940048733012e0a841188a5908fa02844e880df009e04a44a5409780ae0c94004800d00961ccc1d58097014238940948127028601b410941438fee0032050c3250012107416f4097864a00240068057009613e439983ab0552061c42e8239012e21340b18294812f0c94004800d00960eac02b8733030e1fdc0bd40678d1e0a52026c5eb0c1a23b47e882fd014d012e02b8021001a0c94004804d0752205c02584fd0142167c0a180671d0604a43e390451a92442c7ce404b80ae0084006804d073e0c94004841d030213e40d9812918f641cc02581b51c02025c3e487c7093d06d600687bd009906ce4ab84f9083a0b7c0a582a9001e0b8c804868d0f92127a0c0c057001a0134192800900ce04a401084f90f9244fa033c00d009a0e7c1d4805700420c94004841d09f21ef403382df02f70a8415380fd12de04ee2398a8e80cf10744c482df03fe0f441e385b9042606046d9835e809b015c01083250012013427e80a10b3e04ec09490450696050c7b98f571d06019c7c3413b8042167c050834b028637e47b98a93152e10fc548404d80ae0084006832500120134093812909f2186c09d8c7b119a1ccc4a890cf08f20f74029848d1d4609f4720413b864a00240268129001a05ec399813a82f7015c1928009009a13e40948021001a10740d28187227e025c3e284a2812f410488c404d80ae00341928009083a05ec026876b012e30fc03782a1055207fc17186eb0b7241bc7c9404d864a002420e804d00960a5c16f417b80ae00341928009083a06cc27c81b505be0a84153817b01fa25bc6018a84836b1cdc39482df05420a9c154824701fa1a344b7897d150906ce1928009083a06940d7c18705bd0696399800c821b13c4251814f02190396092841d18ee06d40d782dd01ca069a047c08f1fb5062e17182df0ce6156a0bdc3d1078e05ea0c3c3d1078e34c20bdce21103904ee839893a80af0034192800900ae081409d822f073e0c5c0c783f10bc618a431b8528827704ec3f8800c82f334c469a416786062daa0a9cfd1042a2eaa09dc057040a178c31486c7064a0024006873307e2063c1008125083a470409d839902a60e1c3e483ab0f8e05a40bb81ff0b8605e40ac816702862f1a0bcc155087505de4c4908f048e0d7a0b4c4f1093d017e5f88b250baa017a0a9c3250012015c10285e302760e6420e86290d8e04948e086c1001a1ccc1f8818f040214a437b8d310316054c2cf81630f9a22444d841679c5616143ef41638f5a1a3c190863882a713c434c8095094504ee1928009083a015c10281cf07e2178c31486c7024a47041eb82a70d8200341008add18ee25fc16e855b035e25941c387c907561f1c09d851b23a2054c0ac8f0906123be20acce2b163a2ed40158bcc82a703a40aa84d68277168c2824057801a0c94004805702761ccc350413b873e0c5c0e7841d04260f948c5884f0a4234c4847848282372d9c10a8b78814f06f45e14057801a1fc400683250012107402b853b014e167c08b82030bca22943998f930b7a1b1c07f8cdd2382050c09d83ab12a21bdc3e981e10da2054c08d8e4282a72a7c54b8a8d0ba239e209dc325001247041f780a101a2091c1c3835f03c204ea0a1c57f0b0a2f1209dce43151e2a7c5438a97151a0f6c4c6411b823622443e64135846e24ea08dc2890505029e02b800d064a002408b82030bca22943998f930b7a1b1c05380ff824e04a44a8894b0756091a053c203001a17947c986c70b7a229429d83250012107466e80ff0f920eac3e38247014e15fc0818270814f029c29c41178186003207fc73312a203440468d6681a3091c14140cf8ab60b7a02bc34b064a002400680570187) (q (ReplayFast.packedGroup 6 0x470408f8123029a051431e4003801a000c00c827b064a002426f827b000a37d419280090ff2247c6b2803880330014001827b001a0c94004801909be06a404a8325001200146fa87f9123e0f94103842d0bc601ec039874519ae12d200cc1a904f615f405584df0ff20f942088207085a01e4037867d180605bc048824680070c9400480190036176c00d800d064a002400c841f0006168400283f10fe601e4032820d0bd2073445280ed0ece0ddc123834f054e26744a581230d963aec03b841f04e60b8c0ab87eb09e20abc5a9401b801a0c940048019000600140df801b083e0fc43f98079041a073445280ed066219bc3cd82a7016201b43338351009d006e002800d064a002400c85e30fe601e410683b301da07341f8841f01f234dc1eb872d054e19bc19f806c80331fe4216800d040e0c9400484110006001400c801b0466110c01d8249211e41c46c3852080370c5c1f28483049234d200cc079001a0c94004805f00ce00640a480950035006602f825b0032001400181bf0f021fe4216800d040e0c9400483e50b4201cc1a8886c80e701e42f1807b00fe259c31c8721063609dc215835a80cf017c00c80030bc61fe4216800d040e001414a814f09ae12ac0338315000a396c19280090c1623b47eb805517e2189c5d940678f02396c2d082ed012e182c47682bf1c26385c7d285a90989017e00c800d064a002400185a100be1a8c78b82e30246052489f405f8032000c3c087f9085a00342d0809f1015006600180790ff210b40068325001213c40aa814d00320a5400dd09905c50066192800906a21fe421685a10d460a0400c8b5280070c9400484df00f21fe4216800d064a0024001801b0072021418381490d360a5201cc31700f2178c21684111a6e00e4396814d0c5a1dec067401b862e178c216841109e200e403d83070886163c4b3801a80730c5c03c85e307ca14a469b872d0c5a1dec30886388007000c03c85e3001a0c94004805f007220fc34d90990cee0b8c8e88577029a01cc26b4039864a00243fc800d040e10b4001805f0072178c1f28005011e019c0a48089029e05540d384d909ae23343ea835b120a0b8c80790aa80cf1fe4216829480730034002832500121a8c0338281029e055401c40679cca2d6435788ed1fa2019c02a8b6080bf01e42f187f9085a003410383250012001402f809500fe01ec4b387210c72214c3a28cd70115017e00180790ff210b40068207064a002420883e5000a01bc02f80a50aee474c086816e814b13c422e869d013f300c0a78038800700342d384f100f2178c3fc842d040e0c9400480050006025403f807b12ce246c39086390d720c6c38a80010aba1c3c3b98745099e0414045c08b012e12d45f5409785da06c4632408b8ba2022c25a91cf011b10145d9408b94121abc47682bf1fa2022c762900318a5022e8018c6c80f7025403f84f1206e01ea001c00300f3187c31085d680070c9400487f9001a10b42d385e30006130c0454003885a1044001405f864a002400287f90822003421685e31cca2d6435788ed1fa2019c03c805f07a2022e69b84f10faa152c26c4079800a2d643688e650d5e23b47e880671f622d82001cf17201213c403c82470006128c0a4814f05be0b3c26c400388ba000c03dc6110dd501e627880e9012213644a984a280df445c69a83d10a1a0b7a01ac06f11d90036006800504160c94004821108220f94216868b01c222940c28d230e7e1f942e788850d820d7429a89510636470412385a5006a28c2006c00d000a01d63f9821080e30b3418287a680870c14597400d800a0844038800d000a0c94004820b11b62294021803b20da01ea021c325001201c4002820b001a010c316906505c501c600680050416040472d827b018202b4507806f9fae3f443218075200601c2006c00500f201bc1928009000a003403c81cd114a41b403d81050c1e23b47eb8fd10c8601d40388c0b167e2d1470f8b3480e32d1c3838bb2808701c4021407b88220f941cd8dfd089e0dda038c00500df37d4149891f02662462033c0671875010e4528c7b0bc60c94004841107ca0014216804305c20f442948d371906223c1aa8fd904c6097c0fb86a280cf0b6461e40439e2e300c307804311d9017e6c88b6080873f5c0338b56801b0c940048005001a082c4528cdd141a120a006c32500120b8c192800900f23374452841107ca1b4404b808b074e0b7c1548d2f001a26744a8808d00e201bc02f400d80f60c9400480050e7a1cb431a804300de183c03688ed11e602dc7e888370c8601d40a08109167e00345a28e1f168d022e03c86d1012e22940454097800a37d4149891f1f62251448c88592141022e2f1832500121044216808b238234da045c42d000a1cf41d882470c1e23b47eb8fd10c8605bc0334079800a082a03aca831cae2a7a033cb2d150a42845b0405f8b4e22442bb404385be062c1e8855b051e19ec1aa85771f7a169c018808d03160a52006c305188100160068005064a0024021818f0862073c1508739083a1604093812900be09e410983331295017e094812704260ccc4a8404f811201e2026c5d50ba62c7a002c00d0fe200141928009009e010c691906f206e26c201fcd4d11dd00667158533085e0d9c7c84005801a019c1d5839f064a0024021804f00ea) (ReplayFast.packedGroup 6 0x3c841e0819b01720a9c15484ad08ca3fa44024063831e1a1409280630bd600841e788ed11de3f44424839716f2046408d82d50ac102ee08780bb0aea02ec01080bf14362e2205fc123017617ac2ce8b83025a2d8a05dc04d023e04fc5db80f7163617ac0e483e10c1a23bc42481dd03b600f405f816d000217ac3f88bc10c1a23b4413887f16fe266c09b8bb901761b7c25681050226157c27482f5029606443d58bb516a20654437809501b6100c4ea8fe481b72ee422a87f103ae0fd42f586031746420400b8379035a036c3bb8e671a72401209fc3d9009a008430d860d11de212409181c903ba076c6ab80b702d6008430d860d11f2227447687f105f22e0c1fa80210c36180c0e78b8d170a2e1c79084ad0bbe0f040dd880482470be458a411f8246047c09acbb700b62dfa093c0211712016c072412382222e3a08fc04d05f2062208ec5791c6904665b98b790ce22dda08bc587165101be5c78b85171a151403740bb9772075c05d411185f22f0a087c00900222cca086c3fd016903fe1f085d5016903f600384e30222043c40287850a921c1423340e7841e1b7c2d680e680c31f3c03081cb0a9206643a88803095e0464418829f107220043fe844504560ca432740f984b6047207bc021177903ae1f983b881cf17ec35a40e580422f4a054c3ff015103864fb803281bf073c2964009864a002206ec1f5013903562f581ec81a326ec477407b8b2217ac499807a819f1f9427885130d3a12a2065c3e1019503362e885eb10222522065c5d102ea00fe2f8803f0c1503062f885d31ca102ae2f780aa816b17ac2c3895e81631c7c2c685d107be17c4478881311de21ec4768fd710e210141c5882304de07c419b87a1033a065c08787450e9a41ec11386d1053a1af4258844c8157100410e40a9881a102466940a58d0e01a62ea85f10c1623bc424806902da3a9405e80cb11e2204c4798915080a208c1c5896d00c2265c3d1883d0f561c7438d874d09ca202435e86fe813f04440cf8abe812f23b47eb8d2511de21242ea83e300d23a94065815b00cf3f5c0e587cf081a08640334091908e023e7eb8fd10a863492009c389002502362aa85768117106c1c24089816e2432042c8e5205501fe4ed860c80df161c037407b87161d3c2c44079a28a252203bcd57109223bc2c685b3058101b638f806c80e708547e684ca80df1b6c169406d871636a2024c587009101ae206812080cf111c69280071815012620281a1032616ac355403b821225b2009c1a103f100162f88a08800300041928009000a004c4bc81e70419004e000832500120194150802d0092001403387890fe2004c0e680eb08820ad47fb835713ee093c1fc803b018215fc12588ed1fae3f440a8806d0c4e2ecc4de8ba8807700845de830916b5004e010804d00d601bc02f803b0556004a037c06b009a2d1c59b8b3508021992035c0211cb62d045e98bbd175a2fc45928395079d019e000832500120194150802d004201243fc861b00ce03ac09f888306ad019e037804900020c9400482a1000a013430688ed11de23e47eb8849113a054403580670c4e2c64184856d12b22d3a037c02100920004192800900ca0a840028b4117a62fbc5de8bad071a0f3c47c889d125e0c24592872316b501b65a389831669004e4c980131631019e5a281e316690196002821100930004192826100110116206808c8033111c5b74001864a002400280010fee011400c87f10092008472d8065003901263998991039a0fc420b8317073e0d648c5865900910196010803b00be0f3c4768fd10606046c5b9405f8042039c5e9404984520e7c18b873307e20db440e404580021fc43fb8019008a001407b805f0bb20c0c5b8804916dd017e5e1804f97762ee4024c5d1088d0116002801c807705c45de4039888e2ee200cc0010fee0014106400d8bd60332000c005001a0004106832500121fe41088019073a00e45a4830916d100e6181803585fe2d4200cc3f1039a0ddc15383171246331c036814508fd00060028001001a0c940048211041a006462380348033008413d8018806b348c34581850e7e051484286cf0cb2380416f4019809200740228018803b036459b401981520ffc2028ba2801b0c94004800100420014006839b0fe6396c00e8207009a18340108e5b11da23bc42480191aba2f64595812d16f10076006839b062e00040108005064a0024214820b11b6104c122827b0b420a9c30788ed11a600d4874823311f606543a280fd03560d5c54b8ebb003a390a01ac5e707360c5c208862d111e34dc0368aed1bfa0b8a006c001004200143f98e5b001a081c01a83cf17a6039c59d403591da23bc7eb8fd11092006400d80ad01ce189c11682b0803700845e985c51649006659d8b0f072e2cba006c00100420014105800d08ee0a4a006c001000a10a405680350c1d000e0918e7680030c94004800d00060014449820d00020c5c216841108b608cc2c18442801f0a9c08f84b901ba02d2000c005001a000c449820d064a00241f28411085a006c0df87f31492348c39f80190d72116c698835b06b2000412782a70062048c007804e80370c940048005001a000c449820d07ca104421684df1a461cfc35c86c10002006422d8d3106b60f5c0bf82a70062048c0448a008033348c35c800107a2)))) (q (q (ReplayFast.packedGroup 6 0x2cc2024c07500620e441ec804912720362024c3f700261d9c0b580ed0d9a095c38b863b059223bc11182d6806301d400985e30fe62cdc4cd807b16d200c45de80491636175403b8bbb0a0e2ee41778fc916fe23bc4248f1502d633546688bb50afa1a1c0348ba30b8e14dc3ec85f2809317fc00983250fe607341fb82ef16fe01243eb87e5096e19fc4ad862b0e5626446548fed099a051c5da83af10ca0972024c7f300260fdc3b38bb905de2dfc0b580ed0bfe17c44cd8de11776183c2e8871f016223b44778485174621fc4678b510ef2171c29586d10b6a13fc27684e9020a114433385a70ae100c63f98075041a1fcc59b8049174614ec03d85f100260fdc3b3816b00f22eec31d83f70ece05f43f2853f02d60c94028841b16d22cdc47688ef1fae21ec2ce8b7f001e17a40698031010a065475d81ef077a022c1c3839305862d42045c3df066a0ce4112871716a23fb40c58290810b23dc4b9808a80f3174403c8ede80f72cdc00983f501de1b347fe8bb901ce2dfa037c46d15ed00ee0e585eb021200ec06a84ad0e160f042a3880280d72eec0438bbc80cb3c7434a406380ca2a2a030c02117722edc70d80c90ba646044208e6880bf03146ab8cb480b7212448640558d8e1b044ad404d9622086c5ac40478402005c0008b17002e000402382051725011e00b801100022e5c2ea8fc904da23e45d0889d0fe22e7c0238b910a0200b61818b64804f14ec03740178402009c00ac7f100261fcc29d80150afa075c2c3827b09162ca427885d517c23f2447788491f8e243c486401580261fcc192853b009a2c6c5e085d507c2077c03b88ef11e22eec424887b1026243478a80b702d6005c5bf805b10ca2e8c03d874f176a1e842788014802f02dc00987f317820bd45a8859d0d9a0b2412b801704461c5c77a8ba2802f005c21086030d9a360c016864d07a206b4285859a809b004c01b85d503be23bc47c884910f622744868f151aae132c05b816b00aa013202dc61d09b2021427885a480ab0494210853b06120c0c8548b6716922dc4333861d0b4a0212026c3d900260be45c6839101fe0c0c1de8b630d9a0b246ad8256806f0be41818b15162600a607786cd07ea3ff2013c201040a1fe419280130bc6009c5e18b2b009a15f42c28029006e2f32026c01303be23bc47c8849113a355c2658beb176636145bc82eb05fa2e3c31b8b60804f004c2f183250a76009c2be8585009a386c5da80378e6200da026c073009a049402a85d504da2ea44b881e4809b048c2ea811c804f013458d85d503be009c4768b7f1fa2049405389710c6e00d45b4404d80e610041ec87cf009a049402a81c90baa077c01588d111de21c43688849005e3c5414c83270785015658c830312e22c4a026c401024617540ef88d111da04f47e88624806f096432b80e90b2614ba009c0130fe6004c3fb806100c617c4010803701ca2fc41e7805511d900de031804d008a017c2e982ab006d01360098063009a016c5ec80630be20f3c476887f00c210cc5f1404d80260134030806300260034476873500b50186009806b0fee0182035c02101710186035801300c60184026c207009901ae03185d300d6003407d83d480b7081c02d406b8ba62e3c0358b8c80b70134030805b17ee2ca45bb8091065901865ec806b17ad016e2c38f1d11da3f447928b2b01822de201bcbb302422ec2009c05b0fe2000402d8013176e2e4c03185f103d603dc1e788ed1fae054401b8b7f0a022da40968b1b00a21afc20d88f3122a23bc467882b0ba600845e082ff16a22ee426480b706ae05ac4a48bbb01a6066c17183d10da21fa41c286ff1d76238201bc013176e018c07d8bb88027018403183ff000217c40108013172a2e6c2e983cf060625b44768b65020a3f5c4b886271721004e030806300b617c401083d9016a2f4c0098ba70a0200da05ac5d300c6016c000806107b20ffc2f8896d0c1a041447688f91fae22747e290bd032a0e1c8e687f110c90186031802100c22e2419e80e480c3018c000806101ae2e5407d8b9680c304e41ec806307fe016c2e980b50fe245da02dc0630be20084000805b00c22f645f88bc31742174c1ff83d900262ecc181896d06462de2030c06300c22edc2e9803880c3018c02d806100be00dc197804d02150186031805b0002174c03080bb888e2e5a030c0630be200841ec8061079e0c0c476820916e61cd45d640a99446023c055830306fd018603183d91446174c20687cf0be2072c30681c511da3f5c0478fc5015615241c390011aba12b45d4405b80c6018403180a900b501865ec8b8f01f62f8a02dc1350272016c2e9812700c617c409b80d7130e0f6422383cf060625b42a081c511da23bc47986f90da61b5c37d8fd7011e3f1403080aa81230244060406380c602ec05f87f3168d02fe05d8b3b00422d042f583cf11de23b443f8fd10ba6016459e40bb840a018e000802100c602ec59d8b41166e2ccc2f580bf16620f3c47c889d09962cd419780d8817f04c405dc20100c502e60938bf080c7083400080bb083a04940318b93060642a45b24063824a10740318bb701ee2c6c2f5812d16d2470406f40638042063c195818f00c600dc3018685039217ac1ec8125039e01341e7812d11da23bc47c8849113a07746ab84cb16e22d9c2ef87f116ee) (q (ReplayFast.packedGroup 6 0x2f642e985f10c1a23b4477887f03d604dc10885d300121fdc5fb803b17c5009e47688ef1fa221fc02c401f80722cda00ac027002600440148201003e036400f8303009e009c009801500ae03b41ab8011001e1a7c00f80010052014401685ef16ca01745b783d9071227ea02bc01f0022009c0098029009e1744081404f805a007c0138013002200a401ac26d03c9007e013801304020fdc00a8035005a17bc1038b37177a103400f8bb910aa165c22389bd0db61b042d6894311ce15ac40a8195011900d601380470026081c0088029003a009c00980ed005a0044014804f002a1cc4103800100a2288c00783570d3e00d402b8013002200a4181805d96ce0e94184821e806b2da45d183a50069015e000803900ba0c0c030801100ae07f202ec0130afa161412c8166809f00b40138013002200a4103804f0ba2040c5dd404f8002013c081805d060601861ec8b6480bb00441258057815223b2027c047003d00b60138009040e2f0c009801100521762013c0150fee2a3c0308009153e2a3c0318073151a11cc5478009153e00440d18a930ba638d43688d98802b004400a80270026081c0008029005a2e4a013c063002b005400482070ff1007e0278b36802b0044004824d002a007c0138a9d152a015c11a8a99150e00841018a831faa1b6c2238e57020a239c2d689411286251466e819510f6205443884e90c1e11446668cd5195205ac34f87171f0a01745424057953a01263a48a950e2218ea013ca97152a080c2e884471505005600a82350275005600f8057151d00460088027002a01ec1018009171e17bc1028049046a01e203dc01500222dfc5c28009171e09b42ea8b1504021352013c07f00f600440048b150baa1fdc013407f802a080c03dc015008e0044260407996c6448458a404995120046008804900f2277c2798b2080f301e40248011002a08142058f6504d62a5203cc01100920be42058bb916361b942ea854080ef34044ee8c1e8093005410180110092277c17b8bb880d72edc08a8bc08093005410180150092080411a8a0280930054023804880af19c454e404985f22a3a008c00900ae00440248bc3038e002404d4049802a081400482fb153d00460048049165600540088beb00ee2fdc3fb811080af012400a8023002100c60188d568047015c004801300422cac5ec8a9f004601fa02bc0090baa174c6134049802a002402482f704022a7a024c1d503d6002480d4015802a2cc402b80150092102c0358b0f0baa09ac59e406b840e04c202bc057002b0054035804905ce035c2f88013040e2dfc1ec8079170e04f4181864716c60e446c28b8c80f3081c0f98b7e802b0054035c06b09e601ac2ea8009041e2f8a035c07900d60daa03cc06b00eb0024595406b80920be41038009089501a62c38b4480ab00242ea85d11859012602a804900d2162c59840698092015e0048b4680ab2a0c024c04900ae04cc02a8b8480af005402ac04900aa22cc42c894513be00241dd4055809222cc42b8815020e17c440c85ad1aea00245f140499512007c2f8840909ee251442c815d03e1007e0048a9e802b2e3c004c001003e01240098009005200540164049803e00541868a8a803f1fcc00a8b928013005406b82f9002a1fcc0048b92802b1fc400a87f3003e2f0434480130fe62f041fa80ef22ee1b347fe4031909203c200fc0150fe62f041868a9c802b00c400f804900aa004c100801500ae226c438860f0afa01a430181cf0a0e1f5c30b84b712b61aa48e88fe70cf6192a034cb250c3618ca02bc201002a004c2658f2107fa0c0c02b808716ce00a45be4057975a2dcc2808b8880ab007c02480310402177c28a83250fe600545dc8b1b177a01ac2f685d510ca183447788f11092204c78a816b2322229c0978bb50e2e15f447f40499c0e0124239823500aa08d42f5863b11da23e443f889d09963c841fe8481061a2a545498433151901263f98a8f006e1fcc54780490346118a024c7f300622a3c11a863b11da21fc1928bb7009209941c98b51177203ac4d78b7e809300c43f98bb70ba62a3c11a863b11e2204c477882b11da21fc2c3801f177226bc5bf8049016e0d04264404985420ccc210835702fa015a00fc031064a1fcc00f801304020124034830300db2c4c03b8b7080d30fd407786cd04ae3ff48b6914d0dde1aa438487430cb60b22024cbbb00ee2c6a00fce070092007c02a8061846a11ca02ac63b11f2227479083fd0902068c2394049803e1fcc5478de11776012411a803680931fcc066816b100e00de1828b68803f00c419287f30042038440b827b0b42007c1ec8391021a120427c8f57076a0ebc0758472803f00c43f98021102e038400f88f1102609ec5478bb717761c7c036888917462d4426a80eb16d21afc03040318fe6083401b803100ea012406c83f7002601a43f280b3113621c41c885f107b207e40ca80ed0c1e15f417c8055065617fc89d876f0cfd01562be8013054608fc2ff913b09e2015426c40698be202cc44d88711dbe040a024c3f700ea004c07680310d9a3ff42ab80750026095c38b86cd07ee03b43b3816b00620e441ec80b3113221ec19d8223059100de0188075009201a406c8075006201242c385eb0722004c1ff8165006d01a61ec801307ea03bc3668ffd006e175407f810d07fe) (ReplayFast.packedGroup 6 0xf842ea800917662d1c5f182050bda2f0c4f78a3a800f002c09b8007003a17c40e5801105a217541f080cb007e182c0b9816d11da23bc029805a803b002c003801700260044014801516322c4c1ef803b163610442fe8054800f005c00585f1002604dc00882d1001200a402685d507c2032c01f860b02d605cc0b688ed11de2ecc4e2804516f22fac7eb8849239e1aac313890d000e2fc44ae8cd517ee02945e6401780220b440058137004617bc02081c90baa0f8430588ed11de21244868d571e2a05cc0b68053002600a401587f70022007400b8e81069900ae0058013002200a41688137004617bc02081c90baa0f8430588ed11de21244868d571e2a05cc0b6805302d623cc48a8fd10056081402bc013167e2cbc5a280571682335459e8b390db61a1c15b86fe80af1d248018b3c80570044168800b026e008c2f78041039217541f0860b11da23bc424890d1aae3c540b9816d00a623e444e8057002e3a045de8a1d0055015e1888b3680a73f447eb87cf081a302c6928fb1045a086407e4025802a0092024ce8104190106008800b002600a40118015162601245928e810081012600a8011002600a4589804700832c3c01d8b1b007b359417f8b1080770054008801300521a12012c205161d008e012800b009a008c008801307c2175420b800917e23a045a38005007e182c0b588ed11e2257466a8fd710262fdc5e6868700761e943ce838705d100ee0b585e30e2e229a012c00b009a004c008802907c2175420b8363026e0b44004853b0bd6077c4e28b79008e23b44778b471fae212401f890d060605cc0b680bd17861fdc5f1809f10020bfc4348b61032209441d0837d11960b8c0a681491cc1008e008803b00122fac5f880cb1d022d1a005c0230bde002c02887f7004a175430588ed11de3f44424890d016e01f489589dd0256004411a9015042a1b345d340258fee005458c8b291ec60dca005c0230bde002c02880530baa0f8430588ef1092243478a803d02da01244ee85ef2256175430588ed10fe3f443fb85df002a009402b8b730a0e236c105860118ea2dbc02085cc80af2ddc3a4900316dd00962ea8011002a08d400d8bd7004a1b6c5e740498fee2a742f7860b11da21fc2ef801105a2019c54181cf00922a64283860118ea17340208a9480a7002c02887f7004617bc2ef80151652183c4768fd110fe014c59285070096073c3008c750b9a2c84020c10509560102029c0150e92400c59040418db613b2011c04d00a601443fb8041002a002411a81df015a008c5d98bf711e2095c1c5835280a701340288031008317540048a9f01c62de2018c0150022008c00dc6cd0416073c20b82a107ce40541eb80f5063a213404e400b802a01042f7801b0062015c02983d90ade002c84a4053808217bc00d803100ae08d400a80530ba23d9460a84070c1e23b47e889bd0131014e020801b006217bc02b801516322c6c8ae80548063014c01881df02a623b2029c0150c1e23b47e882151631006e02085ef0036014c02bc235002a175430588ef10923c546ab826722562dc2029c01b00a608d402b40558fee2ca2029c0151501006e029853b008217bc00d805900622a5c5dd912b00aa2dc202cc051003614ec02a80151502015e00a83c880ab0054008800905421fdc12b914d1b3a066c5d283a114e20e02029c42300a100ee004803a808311ac0204051802a084a020c041009a08d400a80550012017c54f404d802a01d2020c01500122cac01dc03117d5006e00a8c25006e17bc30588ed11de3f44424803b07b2100414580ab11a21d141c386d10036085400a800900820c343318031154101064eb8010807700dc00a8c250bde182c47788490076006e00a8235003500ee00a8c25006e17bc30588ed1fa2085401d8b19151a27745d3403b806e00ec3fb8015184a00dc2f7860b11de212402080a300a601b423882c48083005401085a1006e30942f7860b11da3f44025818d002213e4776826701ba0c2c020804d16bd012e00a820a8077005461285ef0c1623bc42488ed10fe3f440378077006206e460d4037802a008a013c87b19aa36c46544015802a0c34013402d84da2e5a013c011002a04dc01381a307ee00b400081cd006e015c20e805104062e4c5d18b69080e0f7c01d810100962eec2e8805d0a8100ee0008b9317460c4c20387cf0012029c3aa8941128a071443885b10ba2183c3fe8bbb0afa0a64398803a80a3014402bc037004e016400a802d0002015c0308b3280af004400a80570822068c0168305165e04cc5d48b6f1b5e2f82030c133172d00de01380370406004400a81a3005a00441858305165e35945a440378022005401381a3006d017636d8bb880872cdc5118ba2804f010c00a81370042040401685ef04062edc5dc85d3004e020a021c04300b31fdc02bc9250029010e0218015026e0084080802d00121fe4101805714460a6c5d8405796762d140348e191669010e02180518406013e00487f88087005409b8021020200b402780430022103414d806b16ee359417f8b5e809f004420b8015026e0084080802d0542013c59d8b450ba63544012404f8022103414d806b08f62f5a01dcda7180100b6004802d168e27a41868014805b00540048011005a068c1828b7880731ab4308402d8012005409b80210202))) (q (ReplayFast.packedGroup 5 0x17540028015002208d4006801b0d9a009c1218ffd0c16074c05b88e8801b1754002800d172a2e7c47780c70025005e0028062802721243358120801f44845b2400b800a005458b400980122e82003c0091742001600587f7000e002c00e8013003e00841f085d5002200a40048017040a00140118019001e009415d85d5026e004416880970c1900962f184f119520254110803912cd003e00e8011002600a4005801f0baa005c102800700420f84011801907d610442be800f05fe3812007c7e5001e335465480cf0e56168c0e8815f02c21ed433e845d02d1006600c8b2e804717540048e5317c633540688fc8802f0074003800b003e005c0048bf10baa08145a0844717b9005e2ea8011002600a409b82d10a76161c02380171bbe2d1404b806480431754004891f040a37d42238918803f0054003801d002600440148b1307be002c03a8021007a009200ec00b0fee001c00f80230baa0074013823500e217bc11a80350baa15f430688ef10923c540b5812e804f00242c380ad1fba2ec200ec3e10012247c7298017006e08d400e4023802a045c11a802b16260f7c010c117047601d40798b1916520c4c1b9838b0b2225040138b1c803f002c1f580070afa007c2f78023046a00c401085e3006a01c43f2802e806b2a648908dde8043008454c912116e500c6011800b07d6001c2be801501e6177c01587e5047600be283804b039e06dc30085cd227612dc3bd8364805700845924023803e17bc0058007002a004429d858705e62ca44ee912117ae006c5bb401f8016001c004804d123e394c01883e1002e00dc00ec2690baa00740158cd4803b002454c91211971005e004858717ed002e008800b00a2004c0148017003e014401d801780a2005c00585ef002a2c6c2ea83e1009e00740118bbd12ba00ae0b580a08047175400a853103b6211c7e88ba31aa62ee200ec0470085005e00e80170016014400980110052007e2ea8034803b014400b800b000e007401187310baa004400f80130baa001c0238585166e2ed4047838f108e0222011c5d503ae004400fcbbd1d02007a00ec01500220124138401780a200440098029002a2c6c00a8684801700440288013005200242ec8bc2800f008c2ea801d0bde182c47788491e2a05ac6ab890d11e624544768fd107c207243e78007002e002c0098011005200ac01f8407062623441a486d1053200bc3fb8056807f081459a402b8046175400e85ef0c1623bc4248f1502d6355c47c889d11da3f4400b800b0056457410a84cb17822eec4ae8bbc8057004400980290101008e0058007002a009401d8b1a803b002c00b8007009a) (q (ReplayFast.packedGroup 4 0x5e0048017000e00c42f180010fe61b343fb80190026003c36d87cf006e21f41018941002207241f0801b002a101c189838b058d006e00387f30026000401b82030016006c01a4037801604cc012401d861a007201ac2fb004100ce182800a80630004002402f842600b60058007003a12ec01081a30602008a001c00318e90036000800a80070fac0018001082e29c42168c8720d6003400d84d113660dec01682e0801b0004538842d190e00bc0188001005e29c421683eb0006321c1bb80f9001900c620b8f1705c100be0008417074200bc1e283d1063a0b841058d610cf21fa4094884d1122266421c90070dd61a943598093051a1ecc80b8006805f000453883a121d100b683283808057084c014c02b040a00a2015c02b083a3934011402b8606081400e4029803a0be40104005800a002a001c00311b5009e0028018800300040c1402580022d0a011c00116e900860008b8a803f00045f3401d80022efa00cc0011739005e0008bec802b00045d7401380022fd2008c001164d003e0008bf2801b00045ae400b80022a6a004c00117bd001e0008032800b29d4000c001001a00141028008800b001c0028b33000a002c2ea80ba8013001400580090baa00b45c9400d800e17bc0058005002e003c00b805107d61fdc00385ef0016) (ReplayFast.packedGroup 3 0x1a00740048001004a1fcc0998012800300743f9801d0406009c19280010036001c2ee801107c2072400a800900261f3c2038d5312820c140118313000e1fdc36682c70716003a000c0050002021c00b8030800300142ef8031040600040058019039e005c00985070c02000c2e68009004212ac7454019800a188c00b8029005d00160148019000a00b200cc02b000b00141d180af002d001610180290022001400b801f00321fcc6ab80090026000c42385f91ae20082018c001005d006e00d800f0022005400f884b0031006e00080c2802f005c01180010065)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38707 : (runProg 6 (evenMask 217) (s38707,get4 s38707 0) p38707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h76 h80 h83 h88 h98 h103 h112 h120 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z805 80),Z4288,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1557 29),Z5074,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),(R Z6562 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z164,Z3572,Z164,Z164⟩,⟨(R u24 Z1008 24),(R (R Z4733 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1834,Z5334,Z1834,Z1834⟩,⟨Z2628,Z6853,Z2628,Z2628⟩⟩,⟨⟨Z298,Z3774,Z298,Z298⟩,⟨(R u24 Z1215 24),Z4869,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 Z2084 45),Z5718,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,(R Z7371 u40 40),Z2893,Z2893⟩⟩,⟨⟨Z502,(R (R Z4061 u12 12) u76 76),Z502,Z502⟩,⟨(R Z1410 u83 83),(R (R Z4969 u12 12) u76 76),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2244,Z6150,Z2244,Z2244⟩,⟨Z3048,(R Z7751 u98 98),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3355,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4368,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),Z5150,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),(R Z6622 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3632,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1070 93),Z4756,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u98 98),Z5430,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2678,(R Z6951 u40 40),Z2678,Z2678⟩⟩,⟨⟨Z331,Z3850,Z331,Z331⟩,⟨(R u93 Z1299 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2153,Z5875,Z2153,Z2153⟩,⟨(R Z2968 u62 62),(R Z7542 u40 40),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z531,(R (R Z4080 u12 12) u76 76),Z531,Z531⟩,⟨Z1444,(R (R Z4990 u12 12) u76 76),Z1444,Z1444⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6262 u40 40),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3075 u64 64),(R Z7799 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,Z4476,Z929,Z929⟩,⟨Z1729,Z5210,Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R Z6723 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z257,Z3672,Z257,Z257⟩,⟨Z1139,Z4790,Z1139,Z1139⟩,⟨Z1931,Z5522,Z1931,Z1931⟩,⟨(R u126 Z2768 126),(R Z7100 u83 83),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3882,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1341,(R (R Z4931 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2198,(R Z5998 u40 40),Z2198,Z2198⟩,⟨Z2992,(R (R Z7607 u40 40) u83 83),Z2992,Z2992⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4111 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z5009 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z6386,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3093,Z7844,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z992,Z4620,Z992,Z992⟩,⟨Z1801,(R Z5291 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2576 49),(R (R Z6810 u40 40) u83 83),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z3732,Z282,Z282⟩,⟨(R (R Z1196 u83 83) u88 88),Z4825,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z1990,(R Z5565 u103 103),Z1990,Z1990⟩,⟨Z2803,(R Z7205 u98 98),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,(R (R Z4951 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2223,Z6066,Z2223,Z2223⟩,⟨Z3028,(R Z7710 u40 40),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z708 80),Z4194,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),(R Z6502 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 (R Z824 u76 76) 80),Z4320,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1567 29),Z5096,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6578,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z173,Z3586,Z173,Z173⟩,⟨Z1031,(R (R Z4737 u12 12) u76 76),Z1031,Z1031⟩,⟨(R Z1844 u40 40),Z5363,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u56 Z2646 56),(R Z6859 u40 40),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z309,Z3797,Z309,Z309⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4882 u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2115 109),Z5799,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R (R Z7493 u40 40) u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4066 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,(R (R Z4973 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2250,(R Z6182 u83 83),Z2250,Z2250⟩,⟨Z3052,(R Z7770 u40 40),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z901,Z4382,Z901,Z901⟩,⟨(R u128 Z1645 128),(R Z5165 u103 103),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2511 113),Z6654,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z218,Z3639,Z218,Z218⟩,⟨(R u93 Z1083 93),Z4770,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u98 98),Z5454,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2682 49),(R Z6994 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z3856,Z343,Z343⟩,⟨Z1311,(R (R Z4918 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2158,Z5939,Z2158,Z2158⟩,⟨Z2976,Z7559,Z2976,Z2976⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4088 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1452,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1452,Z1452⟩,⟨(R u45 Z2297 45),Z6278,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3080,(R Z7804 u40 40),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z4503,Z933,Z933⟩,⟨Z1734,Z5228,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6744,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3684,Z263,Z263⟩,⟨(R Z1144 u88 88),Z4802,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1948 u40 40),Z5529,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2778 126),(R Z7130 u98 98),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u80 Z384 80),(R Z3942 u103 103),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1345,(R (R Z4937 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2205,Z6006,Z2205,Z2205⟩,⟨Z3005,(R Z7614 u83 83),Z3005,Z3005⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4119 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R (R Z6410 u83 83) u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z996 24),(R Z4639 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1814 u103 103),Z5300,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6829 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z286,Z3738,Z286,Z286⟩,⟨(R Z1200 u83 83),(R Z4830 u103 103),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R Z1998 u40 40),Z5576,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2831,(R Z7250 u98 98),Z2831,Z2831⟩⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,⟨Z1370,(R (R Z4955 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2230,Z6082,Z2230,Z2230⟩,⟨Z3033,(R Z7734 u98 98),Z3033,Z3033⟩⟩,⟨⟨Z722,Z4218,Z722,Z722⟩,⟨(R u93 Z1529 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R Z6534 u98 98),Z2382,Z2382⟩,(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u80 (R Z828 u76 76) 80) u112 112),Z4334,(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨(R u93 Z1581 93),Z5109,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6594,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z180,Z3595,Z180,Z180⟩,⟨(R (R Z1038 u83 83) u88 88),(R (R Z4741 u12 12) u76 76),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1852,(R Z5396 u103 103),Z1852,Z1852⟩,⟨Z2664,Z6867,Z2664,Z2664⟩⟩,⟨⟨Z318,Z3823,Z318,Z318⟩,⟨Z1254,(R (R Z4905 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z5815,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z7515,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z510,(R (R Z4072 u12 12) u76 76),Z510,Z510⟩,⟨Z1426,(R (R Z4979 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2259,Z6206,Z2259,Z2259⟩,⟨Z3061,(R Z7774 u40 40),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,(R Z4392 u103 103),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5182,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6674,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1106 24),(R Z4776 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 Z1885 45),(R Z5487 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2714 113),(R Z7013 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3861,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1323,(R (R Z4923 u12 12) u76 76),Z1323,Z1323⟩,⟨(R Z2184 u98 98),Z5962,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u126 Z2984 126),(R (R Z7588 u83 83) u98 98),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z554,(R (R Z4096 u12 12) u76 76),Z554,Z554⟩,⟨(R Z1463 u76 76),(R (R Z4999 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2301 45),Z6358,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3085 128),(R Z7810 u40 40),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z957,Z4532,Z957,Z957⟩,⟨Z1765,Z5252,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6770,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3715,Z267,Z267⟩,⟨Z1148,Z4814,Z1148,Z1148⟩,⟨Z1964,Z5535,Z1964,Z1964⟩,⟨Z2787,(R Z7146 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z392,(R (R Z3976 u12 12) u76 76),Z392,Z392⟩,⟨Z1350,(R (R Z4941 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2211,Z6022,Z2211,Z2211⟩,⟨Z3011,(R Z7690 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4132,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z6423 u83 83),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1000 24),Z4652,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1820,Z5317,Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z6833,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,Z3760,Z290,Z290⟩,⟨(R u24 Z1206 24),Z4842,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2069,Z5595,Z2069,Z2069⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7269 u40 40),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z469,(R (R Z4050 u12 12) u76 76),Z469,Z469⟩,⟨Z1380,(R (R Z4959 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2236,Z6102,Z2236,Z2236⟩,⟨Z3038,(R Z7739 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R Z748 u16 16),Z4228,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5046 u12 12) u76 76),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2386 45),(R Z6542 u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 (R u126 Z3291 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4344,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5137,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R Z6606 u40 40),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3615,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1042,(R (R Z4745 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1862,Z5421,Z1862,Z1862⟩,⟨Z2674,Z6897,Z2674,Z2674⟩⟩,⟨⟨Z323,Z3840,Z323,Z323⟩,⟨(R u93 Z1286 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,(R Z5827 u103 103),Z2145,Z2145⟩,⟨Z2949,Z7532,Z2949,Z2949⟩⟩,⟨⟨Z525,(R (R Z4076 u12 12) u76 76),Z525,Z525⟩,⟨(R Z1437 u12 12),(R (R Z4984 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2276,Z6238,Z2276,Z2276⟩,⟨Z3068,Z7780,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z4412,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5198,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6683,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z3652,Z249,Z249⟩,⟨Z1114,Z4784,Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z5498,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z7060 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨Z1330,(R (R Z4927 u12 12) u76 76),Z1330,Z1330⟩,⟨(R Z2188 u98 98),(R Z5979 u83 83),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2988,(R Z7598 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z558,(R (R (R Z4103 u12 12) u76 76) u112 112),Z558,Z558⟩,⟨(R u29 Z1471 29),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),(R Z6371 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3089 128),Z7819,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z962,Z4556,Z962,Z962⟩,⟨Z1789,Z5284,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6799,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z275,Z3725,Z275,Z275⟩,⟨Z1167,(R Z4818 u103 103),Z1167,Z1167⟩,⟨(R Z1973 u98 98),Z5550,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u56 Z2793 56),(R Z7150 u40 40),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z406,Z3992,Z406,Z406⟩,⟨Z1355,(R (R Z4945 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2219,Z6046,Z2219,Z2219⟩,⟨Z3021,(R Z7706 u40 40),Z3021,Z3021⟩⟩,⟨⟨(R Z693 u16 16),(R Z4160 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),(R Z6438 u83 83),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3550,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1004,(R Z4676 u112 112),Z1004,Z1004⟩,⟨Z1827,Z5330,Z1827,Z1827⟩,⟨(R u113 Z2612 113),(R Z6842 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z294,Z3764,Z294,Z294⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4859,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z5651,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7323 u83 83),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4055 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1405,(R (R Z4965 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2240,(R Z6130 u98 98),Z2240,Z2240⟩,⟨Z3044,(R (R Z7744 u40 40) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z758 80),Z4254,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1553,Z5058,Z1553,Z1553⟩,⟨(R u45 Z2396 45),(R Z6550 u98 98),(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 (R (R Z3315 u112 112) u120 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z806 80),Z4292,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1564 29),Z5088,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),(R Z6563 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3574,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1009,(R (R Z4734 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1838,(R Z5335 u112 112),Z1838,Z1838⟩,⟨(R u56 Z2633 56),(R Z6856 u40 40),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z299,Z3780,Z299,Z299⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4875,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u45 Z2089 45),Z5724,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2895 49),Z7378,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,(R (R Z4062 u12 12) u76 76),Z503,Z503⟩,⟨(R Z1411 u83 83),(R (R Z4970 u12 12) u76 76),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2245,Z6154,Z2245,Z2245⟩,⟨Z3049,(R Z7752 u98 98),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4372,Z883,Z883⟩,⟨Z1606,(R Z5157 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6630,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3633,Z194,Z194⟩,⟨(R u93 Z1076 93),Z4757,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1867 u98 98),Z5436,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2679 u120 120),(R Z6984 u40 40),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z332,Z3852,Z332,Z332⟩,⟨Z1304,(R (R Z4914 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2154,Z5879,Z2154,Z2154⟩,⟨Z2970,(R Z7543 u40 40),Z2970,Z2970⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4083 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1446,(R (R Z4991 u12 12) u76 76),Z1446,Z1446⟩,⟨(R Z2292 u76 76),Z6266,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R Z3077 u64 64),(R Z7800 u40 40),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z4480,Z930,Z930⟩,⟨Z1730,Z5216,Z1730,Z1730⟩,⟨(R u49 Z2526 49),Z6724,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z258,Z3675,Z258,Z258⟩,⟨Z1140,Z4798,Z1140,Z1140⟩,⟨Z1943,(R Z5524 u103 103),Z1943,Z1943⟩,⟨(R u126 Z2769 126),(R Z7120 u40 40),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z380,Z3884,Z380,Z380⟩,⟨Z1342,(R (R (R Z4932 u12 12) u76 76) u112 112),Z1342,Z1342⟩,⟨Z2199,Z6001,Z2199,Z2199⟩,⟨Z2996,(R (R Z7608 u40 40) u83 83),Z2996,Z2996⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4112 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6390,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3094,Z7846,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z993,(R Z4624 u103 103),Z993,Z993⟩,⟨Z1811,Z5295,Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R Z6811 u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,Z3733,Z283,Z283⟩,⟨(R (R Z1197 u83 83) u88 88),Z4826,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z1993,Z5566,Z1993,Z1993⟩,⟨Z2804,(R Z7207 u40 40),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z441 65),Z4016,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,(R (R Z4952 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2224,(R Z6070 u40 40),Z2224,Z2224⟩,⟨Z3029,Z7712,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z710 80),Z4196,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6506,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u80 (R Z825 u76 76) 80) u112 112),Z4324,(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨(R u29 Z1568 29),Z5104,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6582,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z3589,Z174,Z174⟩,⟨Z1035,(R (R Z4738 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1849,Z5373,Z1849,Z1849⟩,⟨Z2652,Z6863,Z2652,Z2652⟩⟩,⟨⟨Z310,Z3799,Z310,Z310⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4888,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u109 Z2116 109),Z5801,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z7494 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4068 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1417,(R (R (R Z4974 u12 12) u76 76) u112 112),Z1417,Z1417⟩,⟨Z2253,(R Z6194 u98 98),Z2253,Z2253⟩,⟨Z3054,(R Z7771 u40 40),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z903,Z4383,Z903,Z903⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5166 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,Z4772,Z1091,Z1091⟩,⟨Z1871,Z5466,Z1871,Z1871⟩,⟨Z2705,(R Z7009 u40 40),Z2705,Z2705⟩⟩,⟨⟨Z347,Z3857,Z347,Z347⟩,⟨Z1315,(R (R Z4920 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2159,Z5947,Z2159,Z2159⟩,⟨(R u126 Z2978 126),(R (R Z7580 u40 40) u83 83),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z538,(R (R (R Z4091 u12 12) u76 76) u103 103),Z538,Z538⟩,⟨Z1454,(R (R Z4995 u12 12) u76 76),Z1454,Z1454⟩,⟨(R u45 Z2298 45),Z6282,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3082,(R Z7805 u40 40),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z4515,Z934,Z934⟩,⟨Z1735,Z5229,Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R Z6756 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z264,Z3706,Z264,Z264⟩,⟨(R Z1145 u88 88),Z4803,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1950 u40 40),Z5531,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2779,(R Z7137 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,⟨Z1347,(R (R Z4938 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨Z3006,(R Z7625 u83 83),Z3006,Z3006⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4120 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R Z6414 u83 83),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3098⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z997,(R Z4640 u103 103),Z997,Z997⟩,⟨Z1815,Z5302,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6830,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,⟨(R u24 Z1203 24),Z4837,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1999 u40 40),Z5589,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7258,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,⟨Z1374,(R (R Z4956 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2232,Z6086,Z2232,Z2232⟩,⟨Z3034,(R Z7735 u98 98),Z3034,Z3034⟩⟩,⟨⟨Z724,Z4220,Z724,Z724⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5041 u12 12) u76 76),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2383 45),(R Z6535 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),Z4336,(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨(R u93 Z1582 93),Z5114,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R Z6601 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z183,Z3596,Z183,Z183⟩,⟨(R Z1039 u83 83),(R (R Z4742 u12 12) u76 76),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1853,Z5418,Z1853,Z1853⟩,⟨Z2668,Z6876,Z2668,Z2668⟩⟩,⟨⟨Z319,Z3826,Z319,Z319⟩,⟨(R u29 Z1255 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R Z5820 u103 103),Z2133,Z2133⟩,⟨(R u113 Z2939 113),Z7516,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4073 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1428,(R (R Z4980 u12 12) u76 76),Z1428,Z1428⟩,⟨(R Z2266 u12 12),Z6210,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3062,Z7776,Z3062,Z3062⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨Z921,Z4396,Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5191,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6678,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1107 24),Z4777,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1886 45),Z5488,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2719 113),Z7019,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3863,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1327,(R (R Z4924 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2185,Z5966,Z2185,Z2185⟩,⟨(R u126 Z2985 126),(R (R (R Z7589 u40 40) u83 83) u98 98),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z555,(R (R Z4099 u12 12) u76 76),Z555,Z555⟩,⟨(R Z1464 u76 76),(R (R Z5001 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2302 45),(R Z6362 u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3086,(R Z7812 u40 40),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z4536 u112 112),Z958,Z958⟩,⟨Z1770,Z5257,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z6793 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z268,Z3716,Z268,Z268⟩,⟨(R u24 Z1154 24),Z4815,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1966,Z5541,Z1966,Z1966⟩,⟨(R u56 Z2789 56),(R Z7147 u40 40),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u80 Z394 80),Z3980,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1351,(R (R Z4942 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2212,Z6030,Z2212,Z2212⟩,⟨Z3015,(R Z7697 u40 40),Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4136,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R Z6426 u83 83),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),(R Z4656 u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1821,Z5321,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R Z6839 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z291,Z3761,Z291,Z291⟩,⟨(R u24 Z1207 24),Z4848,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5635,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7270 u40 40),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z476,(R (R Z4051 u12 12) u76 76),Z476,Z476⟩,⟨Z1383,(R (R Z4960 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2237,Z6106,Z2237,Z2237⟩,⟨Z3041,(R (R Z7741 u40 40) u98 98),Z3041,Z3041⟩⟩,⟨⟨Z750,Z4244,Z750,Z750⟩,⟨(R u93 Z1534 93),(R (R (R Z5048 u12 12) u76 76) u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2393 45),(R Z6543 u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 (R u126 Z3294 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4352 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z5139,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),(R Z6610 u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z190,Z3618,Z190,Z190⟩,⟨(R u29 Z1044 29),(R (R (R Z4746 u12 12) u76 76) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,Z5422,Z1863,Z1863⟩,⟨(R Z2675 u120 120),(R Z6909 u40 40),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z325,Z3843,Z325,Z325⟩,⟨(R u93 Z1287 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,(R Z5836 u103 103),Z2150,Z2150⟩,⟨Z2950,(R Z7539 u40 40),Z2950,Z2950⟩⟩,⟨⟨Z528,(R (R Z4077 u12 12) u76 76),Z528,Z528⟩,⟨Z1440,(R (R Z4985 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2282,(R Z6242 u83 83),Z2282,Z2282⟩,⟨Z3072,Z7789,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z4420,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5200 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6690,Z2522,Z2522⟩⟩,⟨⟨Z251,Z3654,Z251,Z251⟩,⟨Z1127,Z4785,Z1127,Z1127⟩,⟨(R u109 Z1917 109),Z5509,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2737 56),(R Z7087 u40 40),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u24 Z356 24),Z3875,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1333,(R (R Z4928 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R u126 Z2989 126),(R Z7599 u83 83),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4104 u12 12) u76 76) u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z6374,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3090 128),Z7823,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z989,Z4596,Z989,Z989⟩,⟨Z1791,(R Z5285 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2557 113),Z6800,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3726,Z276,Z276⟩,⟨Z1190,Z4819,Z1190,Z1190⟩,⟨Z1974,Z5552,Z1974,Z1974⟩,⟨(R u56 Z2795 56),Z7153,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3994,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R (R Z4946 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2220,(R Z6050 u83 83),Z2220,Z2220⟩,⟨Z3023,(R Z7707 u40 40),Z3023,Z3023⟩⟩,⟨⟨(R Z694 u16 16),Z4164,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),(R Z6442 u83 83),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z1005,Z4692,Z1005,Z1005⟩,⟨Z1828,Z5331,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z6848 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z295,Z3765,Z295,Z295⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z4860 u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z5674,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7324 u40 40) u83 83),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z491,(R (R Z4056 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1407 u83 83),(R (R Z4966 u12 12) u76 76),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨Z3045,(R (R Z7745 u40 40) u98 98),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z759 80),Z4256,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1554 29),(R Z5065 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),(R Z6554 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z811 80),Z4314,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1565 29),Z5090,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z6570 u40 40),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩⟩,⟨⟨(R Z166 u12 12),Z3581,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1029,(R (R Z4735 u12 12) u76 76),Z1029,Z1029⟩,⟨(R Z1839 u40 40),Z5339,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u56 Z2641 56),(R Z6857 u40 40),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z4876 u103 103),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2107,(R Z5731 u103 103),Z2107,Z2107⟩,⟨(R u49 Z2907 49),Z7390,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z504,(R (R Z4064 u12 12) u76 76),Z504,Z504⟩,⟨(R Z1412 u83 83),(R (R (R Z4971 u12 12) u76 76) u103 103),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2247,Z6158,Z2247,Z2247⟩,⟨Z3050,(R Z7761 u98 98),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4380,Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5158,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6634,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),(R Z4760 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1868 u98 98),Z5448,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2680 u120 120),Z6985,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1307,(R (R Z4915 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2156,Z5899,Z2156,Z2156⟩,⟨(R u126 Z2973 126),(R Z7544 u40 40),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4084 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1448,(R (R Z4992 u12 12) u76 76),Z1448,Z1448⟩,⟨(R (R Z2293 u76 76) u112 112),Z6270,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3078 u64 64),(R Z7801 u40 40),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,(R Z4484 u103 103),Z931,Z931⟩,⟨Z1731,Z5221,Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z6740 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z261,Z3680,Z261,Z261⟩,⟨(R Z1142 u88 88),Z4799,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1945 u40 40),Z5525,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2770,Z7121,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z381 80),Z3885,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1343,(R (R Z4934 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2203,Z6002,Z2203,Z2203⟩,⟨Z2999,(R (R Z7609 u40 40) u83 83),Z2999,Z2999⟩⟩,⟨⟨Z564,(R (R Z4117 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1485 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6394,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z994 24),(R Z4628 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1812 u103 103),Z5297,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6812 u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z284,Z3735,Z284,Z284⟩,⟨(R Z1198 u88 88),Z4827,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1995,Z5571,Z1995,Z1995⟩,⟨Z2807,(R (R Z7219 u40 40) u83 83),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z446 65),(R Z4019 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R (R Z4953 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2225,Z6074,Z2225,Z2225⟩,⟨Z3031,Z7725,Z3031,Z3031⟩⟩,⟨⟨(R u80 Z712 80),Z4200,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1527 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z6514,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4328,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u29 Z1569 29),Z5105,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6586,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z177,Z3591,Z177,Z177⟩,⟨(R (R Z1036 u83 83) u88 88),(R (R Z4739 u12 12) u76 76),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1850,(R Z5374 u103 103),Z1850,Z1850⟩,⟨Z2662,Z6865,Z2662,Z2662⟩⟩,⟨⟨Z314,Z3800,Z314,Z314⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4902,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u109 Z2121 109),Z5804,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R Z7495 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4070 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1420,(R (R Z4976 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2254,Z6198,Z2254,Z2254⟩,⟨Z3056,(R Z7772 u40 40),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z4384,Z906,Z906⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5177,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2513 113),Z6662,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z4774,Z1095,Z1095⟩,⟨(R u45 Z1873 45),(R Z5481 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),(R Z7011 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3858,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1321,(R (R Z4921 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2178,Z5954,Z2178,Z2178⟩,⟨(R u126 Z2979 126),(R Z7581 u83 83),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z550,(R (R (R Z4092 u12 12) u76 76) u103 103),Z550,Z550⟩,⟨Z1457,(R (R Z4996 u12 12) u76 76),Z1457,Z1457⟩,⟨(R u45 Z2299 45),Z6286,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3083 128),(R Z7806 u40 40),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,(R Z4523 u103 103),Z941,Z941⟩,⟨Z1736,Z5234,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6757,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z265,Z3707,Z265,Z265⟩,⟨Z1146,Z4804,Z1146,Z1146⟩,⟨Z1953,Z5532,Z1953,Z1953⟩,⟨(R u126 Z2780 126),Z7138,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z3974 u12 12) u76 76),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1348,(R (R Z4939 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2209,Z6014,Z2209,Z2209⟩,⟨Z3008,(R Z7688 u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4124,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6418 u40 40) u83 83),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3102⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z998,(R Z4647 u103 103),Z998,Z998⟩,⟨(R Z1817 u103 103),Z5311,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6831 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z288,Z3758,Z288,Z288⟩,⟨(R u24 Z1204 24),Z4839,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2001 u40 40),(R Z5590 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2835 u120 120),(R Z7265 u40 40),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z465,Z4047,Z465,Z465⟩,⟨Z1376,(R (R Z4957 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2233,Z6090,Z2233,Z2233⟩,⟨Z3035,(R Z7737 u98 98),Z3035,Z3035⟩⟩,⟨⟨(R Z746 u16 16),(R Z4223 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2384 45),(R (R Z6538 u40 40) u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5131,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),(R Z6602 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z186,Z3613,Z186,Z186⟩,⟨(R (R Z1040 u83 83) u88 88),(R (R (R Z4743 u12 12) u76 76) u103 103),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1854,Z5419,Z1854,Z1854⟩,⟨Z2669,(R Z6893 u40 40),Z2669,Z2669⟩⟩,⟨⟨Z320,Z3829,Z320,Z320⟩,⟨(R u29 Z1267 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,(R Z5822 u103 103),Z2136,Z2136⟩,⟨(R Z2942 u125 125),(R (R Z7523 u40 40) u98 98),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z512,(R (R Z4074 u12 12) u76 76),Z512,Z512⟩,⟨Z1431,(R (R Z4982 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2270,Z6214,Z2270,Z2270⟩,⟨Z3066,Z7777,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z4404 u112 112),Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5194,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6681,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3649,Z244,Z244⟩,⟨(R u24 Z1108 24),Z4781,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1894,Z5493,Z1894,Z1894⟩,⟨(R u113 Z2720 113),Z7029,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3864,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1328,(R (R Z4925 u12 12) u76 76),Z1328,Z1328⟩,⟨(R Z2186 u98 98),Z5974,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2986,(R (R Z7590 u83 83) u98 98),Z2986,Z2986⟩⟩,⟨⟨Z556,(R (R Z4100 u12 12) u76 76),Z556,Z556⟩,⟨(R Z1465 u76 76),(R (R Z5002 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2306 45),Z6366,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3087,(R Z7815 u40 40),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3463,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z959,Z4543,Z959,Z959⟩,⟨Z1782,Z5279,Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z6795,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z269,Z3719,Z269,Z269⟩,⟨(R u24 Z1155 24),Z4816,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1971 u98 98),(R Z5543 u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u56 Z2790 56),(R Z7148 u40 40),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u80 Z397 80),Z3984,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1353,(R (R Z4943 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2217,Z6034,Z2217,Z2217⟩,⟨Z3018,Z7698,Z3018,Z3018⟩⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,⟨(R u93 Z1496 93),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z6430 u83 83),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1002 24),Z4664,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1822,Z5327,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R Z6840 u40 40) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z3762,Z292,Z292⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4849,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5640,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R Z2839 u103 103),Z7285,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z478,(R (R Z4052 u12 12) u76 76),Z478,Z478⟩,⟨Z1396,(R (R (R Z4961 u12 12) u76 76) u112 112),Z1396,Z1396⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨Z3042,(R (R Z7742 u40 40) u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z755 80),Z4251,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5050 u12 12) u76 76) u112 112),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2394 45),(R Z6546 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4359,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5140 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R Z6614 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3619,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1051 29),(R (R Z4748 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1864,Z5424,Z1864,Z1864⟩,⟨(R Z2676 u120 120),Z6910,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z328,Z3847,Z328,Z328⟩,⟨(R u93 Z1292 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z5851,Z2151,Z2151⟩,⟨Z2961,(R Z7540 u40 40),Z2961,Z2961⟩⟩,⟨⟨Z529,(R (R Z4078 u12 12) u76 76),Z529,Z529⟩,⟨Z1441,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1441,Z1441⟩,⟨(R Z2289 u112 112),(R Z6254 u98 98),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R Z3073 u64 64),(R Z7797 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,Z4436,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5207,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3656,Z255,Z255⟩,⟨Z1128,Z4787,Z1128,Z1128⟩,⟨(R Z1920 u103 103),Z5510,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2738 56),Z7088,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u24 Z359 24),Z3880,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1335,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1335,Z1335⟩,⟨Z2191,(R Z5990 u98 98),Z2191,Z2191⟩,⟨(R u126 Z2990 126),(R (R Z7605 u40 40) u83 83),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4109 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3091 128),Z7825,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z990 24),Z4612,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1799,(R Z5286 u103 103),Z1799,Z1799⟩,⟨(R Z2574 u98 98),(R Z6807 u83 83),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z277,Z3729,Z277,Z277⟩,⟨Z1194,Z4820,Z1194,Z1194⟩,⟨(R Z1975 u98 98),(R Z5559 u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 Z2796 56),Z7154,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3996,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,(R (R (R Z4947 u12 12) u76 76) u112 112),Z1357,Z1357⟩,⟨Z2221,Z6058,Z2221,Z2221⟩,⟨Z3025,(R Z7708 u40 40),Z3025,Z3025⟩⟩,⟨⟨(R Z695 u16 16),Z4180,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R Z6494 u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3566,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1006 24),(R Z4708 u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1832,(R Z5332 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z6849,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z296,Z3767,Z296,Z296⟩,⟨(R u24 Z1212 24),Z4865,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5680 u103 103),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7355 u98 98),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z492,(R (R Z4058 u12 12) u76 76),Z492,Z492⟩,⟨(R Z1408 u83 83),(R (R Z4967 u12 12) u76 76),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2242,(R Z6138 u40 40),Z2242,Z2242⟩,⟨Z3046,(R (R Z7746 u40 40) u98 98),Z3046,Z3046⟩⟩,⟨⟨Z767,Z4260,Z767,Z767⟩,⟨(R u29 Z1555 29),Z5066,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R Z6558 u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3324,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z817 80),Z4316,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1566 29),(R Z5094 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6574,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R Z167 u12 12),Z3585,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1030,(R (R Z4736 u12 12) u76 76),Z1030,Z1030⟩,⟨(R Z1843 u40 40),Z5353,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u56 Z2645 56),(R Z6858 u40 40),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z308,Z3794,Z308,Z308⟩,⟨(R u24 Z1218 24),(R Z4880 u103 103),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2110 109),(R Z5793 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2916,(R Z7490 u83 83),Z2916,Z2916⟩⟩,⟨⟨Z505,(R (R Z4065 u12 12) u76 76),Z505,Z505⟩,⟨Z1413,(R (R Z4972 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2248,Z6170,Z2248,Z2248⟩,⟨Z3051,(R Z7769 u40 40),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3366,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z900,Z4381,Z900,Z900⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5164,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2510 113),Z6638,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3637,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1082 93),Z4767,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1869,Z5453,Z1869,Z1869⟩,⟨Z2681,(R (R Z6993 u40 40) u98 98),Z2681,Z2681⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨Z1310,(R (R (R Z4916 u12 12) u76 76) u112 112),Z1310,Z1310⟩,⟨Z2157,Z5935,Z2157,Z2157⟩,⟨Z2975,Z7546,Z2975,Z2975⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4087 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1450,(R (R Z4993 u12 12) u76 76),Z1450,Z1450⟩,⟨(R (R Z2294 u76 76) u112 112),Z6274,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u128 Z3079 128),(R Z7803 u40 40),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z4488,Z932,Z932⟩,⟨Z1733,Z5225,Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z6741,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z262,Z3682,Z262,Z262⟩,⟨(R Z1143 u88 88),Z4801,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1947 u40 40),Z5526,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u126 Z2777 126),(R (R Z7129 u40 40) u98 98),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z383,Z3886,Z383,Z383⟩,⟨Z1344,(R (R Z4936 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2204,Z6003,Z2204,Z2204⟩,⟨Z3003,(R Z7612 u83 83),Z3003,Z3003⟩⟩,⟨⟨Z618,(R (R Z4118 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1486 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6406 u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z995 24),(R (R Z4632 u103 103) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1813 u103 103),(R Z5298 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6816 u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z3737,Z285,Z285⟩,⟨(R (R Z1199 u83 83) u88 88),Z4828,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z1996,(R Z5572 u112 112),Z1996,Z1996⟩,⟨Z2828,(R Z7240 u40 40),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),(R Z4020 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z4954 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2229,Z6078,Z2229,Z2229⟩,⟨Z3032,(R (R Z7733 u40 40) u98 98),Z3032,Z3032⟩⟩,⟨⟨Z714,Z4208,Z714,Z714⟩,⟨(R u93 Z1528 93),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6518,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3328,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u80 Z827 80) u112 112),Z4332,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u93 Z1580 93),Z5108,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6590,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z179,Z3594,Z179,Z179⟩,⟨(R (R Z1037 u83 83) u88 88),(R (R Z4740 u12 12) u76 76),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1851,Z5379,Z1851,Z1851⟩,⟨Z2663,Z6866,Z2663,Z2663⟩⟩,⟨⟨Z315,Z3803,Z315,Z315⟩,⟨(R u24 Z1222 24),(R (R Z4904 u12 12) u76 76),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u109 Z2122 109),Z5806,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R Z7514 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4071 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1422,(R (R Z4978 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2256,(R Z6202 u40 40),Z2256,Z2256⟩,⟨Z3060,(R Z7773 u40 40),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z4388,Z907,Z907⟩,⟨Z1659,Z5180,Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z6666,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1096 24),Z4775,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1880 45),(R Z5482 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2713 113),(R Z7012 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3860,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1322,(R (R Z4922 u12 12) u76 76),Z1322,Z1322⟩,⟨(R Z2183 u98 98),Z5958,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u126 Z2983 126),(R Z7582 u83 83),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z551,(R (R Z4095 u12 12) u76 76),Z551,Z551⟩,⟨(R Z1462 u76 76),(R (R (R Z4997 u12 12) u76 76) u112 112),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2300 45),(R Z6350 u83 83),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3084 128),(R Z7808 u40 40),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z944,Z4531,Z944,Z944⟩,⟨Z1737,Z5251,Z1737,Z1737⟩,⟨Z2548,(R Z6766 u83 83),Z2548,Z2548⟩⟩,⟨⟨Z266,Z3708,Z266,Z266⟩,⟨(R Z1147 u88 88),Z4812,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z5533,Z1960,Z1960⟩,⟨(R Z2783 u120 120),(R Z7145 u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z3975 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1349,(R (R Z4940 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2210,Z6018,Z2210,Z2210⟩,⟨Z3009,(R (R Z7689 u40 40) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4130,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R Z6422 u83 83),Z2329,Z2329⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,(R Z4648 u103 103),Z999,Z999⟩,⟨Z1818,Z5313,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6832,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z289,Z3759,Z289,Z289⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4841 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2002 u40 40),Z5592,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7268 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,⟨Z1377,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1377,Z1377⟩,⟨Z2235,Z6094,Z2235,Z2235⟩,⟨Z3037,(R Z7738 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z747 u16 16),(R Z4224 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),(R Z6541 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5135,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),(R Z6603 u40 40),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3614,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1041 u88 88),(R (R Z4744 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1861,Z5420,Z1861,Z1861⟩,⟨Z2670,Z6894,Z2670,Z2670⟩⟩,⟨⟨Z321,Z3830,Z321,Z321⟩,⟨(R u93 Z1281 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2144,(R (R Z5823 u103 103) u112 112),Z2144,Z2144⟩,⟨Z2946,(R Z7531 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z524,(R (R Z4075 u12 12) u76 76),Z524,Z524⟩,⟨Z1435,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1435,Z1435⟩,⟨Z2271,Z6218,Z2271,Z2271⟩,⟨Z3067,Z7779,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,Z4411,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5196,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6682,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3651,Z247,Z247⟩,⟨(R u24 Z1111 24),Z4783,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1905 109),Z5496,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2731 u125 125),(R Z7045 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨Z1329,(R (R Z4926 u12 12) u76 76),Z1329,Z1329⟩,⟨(R Z2187 u98 98),(R Z5978 u83 83),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2987,(R (R Z7597 u40 40) u83 83),Z2987,Z2987⟩⟩,⟨⟨Z557,(R (R (R Z4101 u12 12) u76 76) u112 112),Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R Z6369 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3088,Z7818,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z88,Z88⟩,⟨Z960,Z4552,Z960,Z960⟩,⟨Z1788,Z5282,Z1788,Z1788⟩,⟨(R u113 Z2553 113),(R Z6798 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z270,Z3722,Z270,Z270⟩,⟨(R u24 Z1158 24),Z4817,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1972 u98 98),(R Z5546 u112 112),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u56 Z2792 56),(R Z7149 u40 40),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z402 u88 88),Z3990,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1354,(R (R (R Z4944 u12 12) u76 76) u103 103),Z1354,Z1354⟩,⟨Z2218,Z6038,Z2218,Z2218⟩,⟨Z3020,(R Z7705 u40 40),Z3020,Z3020⟩⟩,⟨⟨Z689,Z4156,Z689,Z689⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5026 u12 12) u76 76),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2334 45),(R Z6434 u83 83),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,Z4672,Z1003,Z1003⟩,⟨Z1826,Z5328,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z6841 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,⟨(R u24 Z1209 24),Z4852,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5642,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 Z2841 56),(R Z7312 u40 40),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4054 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1402,(R (R Z4963 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2239,(R Z6118 u83 83),Z2239,Z2239⟩,⟨Z3043,(R (R Z7743 u40 40) u98 98),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z756 80),Z4252,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5055 u12 12) u76 76),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2395 45),(R Z6547 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u128 (R u126 Z3303 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4360,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),Z5141,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),(R Z6618 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3620,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1065,(R (R Z4750 u12 12) u76 76),Z1065,Z1065⟩,⟨(R Z1865 u98 98),Z5425,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2677 u120 120),(R Z6924 u40 40),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z329,Z3848,Z329,Z329⟩,⟨(R u93 Z1293 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,(R Z5856 u112 112),Z2152,Z2152⟩,⟨Z2962,(R Z7541 u40 40),Z2962,Z2962⟩⟩,⟨⟨Z530,(R (R Z4079 u12 12) u76 76),Z530,Z530⟩,⟨Z1443,(R (R Z4988 u12 12) u76 76),Z1443,Z1443⟩,⟨(R (R Z2290 u76 76) u112 112),Z6258,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R Z3074 u64 64),(R Z7798 u40 40),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z928,Z4472,Z928,Z928⟩,⟨Z1723,Z5208,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6702,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3668,Z256,Z256⟩,⟨Z1131,Z4789,Z1131,Z1131⟩,⟨Z1924,Z5514,Z1924,Z1924⟩,⟨(R u56 Z2750 56),(R (R Z7099 u40 40) u83 83),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u24 Z365 24),Z3881,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1336,(R (R Z4930 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2197,Z5994,Z2197,Z2197⟩,⟨(R u126 Z2991 126),(R (R Z7606 u40 40) u83 83),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4110 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1475 29),(R (R (R Z5007 u12 12) u76 76) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3092,Z7835,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z991,Z4618,Z991,Z991⟩,⟨Z1800,(R Z5289 u103 103),Z1800,Z1800⟩,⟨Z2575,(R Z6809 u83 83),Z2575,Z2575⟩⟩,⟨⟨Z281,Z3730,Z281,Z281⟩,⟨(R (R Z1195 u83 83) u88 88),Z4823,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R Z1976 u98 98),(R Z5560 u103 103),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u56 Z2797 56),Z7165,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4004,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,(R (R Z4949 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2222,(R Z6062 u98 98),Z2222,Z2222⟩,⟨Z3026,(R Z7709 u40 40),Z3026,Z3026⟩⟩,⟨⟨Z696,Z4188,Z696,Z696⟩,⟨(R u29 Z1505 29),(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6498,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3211⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3570,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1007 24),Z4728,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1833,Z5333,Z1833,Z1833⟩,⟨(R Z2626 u83 83),Z6850,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨Z297,Z3773,Z297,Z297⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4868 u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2083,Z5697,Z2083,Z2083⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7370 u40 40),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z495,(R (R Z4059 u12 12) u76 76),Z495,Z495⟩,⟨Z1409,(R (R Z4968 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2243,Z6146,Z2243,Z2243⟩,⟨Z3047,(R Z7748 u98 98),Z3047,Z3047⟩⟩,⟨⟨Z776,Z4261,Z776,Z776⟩,⟨(R u29 Z1556 29),Z5072,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),(R Z6559 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38707 ok38707)
