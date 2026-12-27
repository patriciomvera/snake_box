import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s17699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158724870216) (lf 57349) (lf 57349)) (node (lf 12282405043) (lf 882796796362391590) (lf 12282405043) (lf 12282405043)) (lf 9003074085041038983332) (lf 3408255)) (node (node (lf 7527046286980775231620) (lf 1130493675819008012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094074909) (lf 140748628820006) (lf 4094074909) (lf 4094074909)) (lf 9298240007368015970476) (lf 7896107269240841109532)) (node (node (lf 14966579351) (lf 882795697320525860) (lf 14966579351) (lf 14966579351)) (lf 5436416069) (lf 135805995245751) (lf 100066832859176)) (node (node (lf 128104447402149) (lf 1130538762238869612) (lf 128104447402149) (lf 128104447402149)) (lf 1827019) (lf 3359007) (lf 109962840309806))) (node (node (node (lf 4630814725) (lf 15033172052) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675319574692) (lf 140753058824296) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1892519) (lf 783720904101576748)) (node (node (lf 11745353871) (lf 137998776778766) (lf 11745353871) (lf 11745353871)) (node (lf 4362592311) (lf 140753326932016) (lf 4362592311) (lf 4362592311)) (lf 16040943791) (lf 139648446742556)) (node (node (lf 1351717) (lf 1044926383417786406) (lf 1351717) (lf 1351717)) (lf 44535388872717) (lf 2056427) (lf 123156577386536)) (node (node (lf 15771984011) (lf 90169080938532) (lf 15771984011) (lf 15771984011)) (lf 8523603999) (lf 3211569) (lf 8265006135112823734324))) (node (node (node (lf 10134610055) (lf 138554572243056) (lf 10134610055) (lf 10134610055)) (node (lf 1107989974220062870) (lf 107762206507076) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1080992018976014504) (lf 900818892459933748)) (node (node (lf 98966046916740) (lf 90170356564004) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 9076861061328427384936) (lf 17114325175) (lf 17114325175)) (lf 62129454063665) (lf 112160789856286)) (node (node (lf 8412526040113556504708) (lf 138004682096688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040681615) (lf 141304358953151) (lf 100067101294636)) (node (node (lf 1062952877763674276) (lf 6051171644292049518604) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1892581) (lf 3318163) (lf 138550545711156))) (node (node (node (lf 11476787339) (lf 10402988112) (lf 11476787339) (lf 11476787339)) (node (lf 1564851) (lf 1044925280483147812) (lf 1564851) (lf 1564851)) (lf 139104396091627) (lf 8264852999531353325596)) (node (node (lf 1302683) (lf 137999716368420) (lf 1302683) (lf 1302683)) (lf 125907840344261) (lf 68727329415221) (lf 8855211866882985787432)) (node (node (lf 6715398561535624495238) (lf 138004547862608) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14430134423) (lf 1157564759124345024) (lf 117659287601196)) (node (node (lf 1071961176664260774) (lf 1098955282677628940) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7852630117) (lf 3482023) (lf 8265060184905422045248)))) (node (node (node (node (lf 1106053) (lf 1080976068271833164) (lf 1106053) (lf 1106053)) (node (lf 16308953267) (lf 134150351650864) (lf 16308953267) (lf 16308953267)) (lf 7047274535) (lf 783715955829489692)) (node (node (lf 1215997190170861578) (lf 137998104920076) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8389107741) (lf 107757508788272) (lf 8389107741) (lf 8389107741)) (lf 69826572574767) (lf 1080949679992766492)) (node (node (lf 1581215) (lf 1044925283906158628) (lf 1581215) (lf 1581215)) (lf 15638012101) (lf 135805189939383) (lf 105564391079976)) (node (node (lf 127554691580068) (lf 10067542152) (lf 127554691580068) (lf 127554691580068)) (lf 2056403) (lf 3195173) (lf 8855355985369596788782))) (node (node (node (lf 13221568645) (lf 8855446079352376918102) (lf 13221568645) (lf 13221568645)) (node (lf 1098981675319459988) (lf 882795696984981540) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 13282128667113555558440) (lf 918828892922937388)) (node (node (lf 1155209) (lf 137998239137806) (lf 1155209) (lf 1155209)) (node (lf 4228309039) (lf 1062957271447371844) (lf 4228309039) (lf 4228309039)) (lf 17114718383) (lf 94568603549726)) (node (node (lf 99517413531813) (lf 1071947981182058534) (lf 99517413531813) (lf 99517413531813)) (lf 112713566560397) (lf 141304224719085) (lf 138549740404776)) (node (node (lf 59926672416805) (lf 91268592566310) (lf 59926672416805) (lf 59926672416805)) (lf 1827031) (lf 3350935) (lf 8855355988668131672116))) (node (node (node (lf 1237127) (lf 137998105640972) (lf 1237127) (lf 1237127)) (node (lf 450601) (lf 129752439291984) (lf 450601) (lf 450601)) (lf 16040943787) (lf 12215148598)) (node (node (lf 118209782145171) (lf 10403086384) (lf 118209782145171) (lf 118209782145171)) (lf 9371810785588483047582) (lf 141303419347177) (lf 117658348077086)) (node (node (lf 88858040197222780681601030) (lf 17181925424) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 130856783528078) (lf 9445881521099733975230) (lf 7527172396562072010796)) (node (node (lf 1062952877763625100) (lf 140747421614092) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1925351) (lf 3342691) (lf 109963377180726))) (node (node (node (lf 9887797112474035109892) (lf 129752775065708) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466539) (lf 8560172045895129923620) (lf 1466539) (lf 1466539)) (lf 130307900154029) (lf 94568469331996)) (node (node (lf 156132597514252) (lf 138001863852100) (lf 156132597514252) (lf 156132597514252)) (lf 1026932878649892996) (lf 139104664576181) (lf 7527055300772736909352)) (node (node (lf 1384489) (lf 138005219033168) (lf 1384489) (lf 1384489)) (lf 712789) (lf 3187075) (lf 9371954890327439704108)) (node (node (lf 35737416622125) (lf 738668407435853838) (lf 35737416622125) (lf 35737416622125)) (lf 7852564517) (lf 3277175) (lf 12885590080)))) (node (node (node (node (lf 1204359) (lf 8855446073854818779212) (lf 1204359) (lf 1204359)) (node (lf 7852171301) (lf 1107993270405742660) (lf 7852171301) (lf 7852171301)) (lf 16577798375) (lf 774711505823563816)) (node (node (lf 1171595) (lf 1044920335097200652) (lf 1171595) (lf 1171595)) (node (lf 16980123837) (lf 129749620490288) (lf 16980123837) (lf 16980123837)) (lf 140203907735783) (lf 9298122869240100470812)) (node (node (lf 1843393) (lf 1130537657895387172) (lf 1843393) (lf 1843393)) (lf 1679563) (lf 1112522164304265398) (lf 9371846801737359360040)) (node (node (lf 127554691563656) (lf 130851816931438) (lf 127554691563656) (lf 127554691563656)) (lf 9224371956932425629850) (lf 3162407) (lf 123156980039726))) (node (node (node (lf 11074183301) (lf 138552827412566) (lf 11074183301) (lf 11074183301)) (node (lf 135801968418967) (lf 91269531828262) (lf 135801968418967) (lf 135801968418967)) (lf 132506789404841) (lf 1135001675037114412)) (node (node (lf 14161191059) (lf 1044920335231418382) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 1071984262045827152) (lf 8523341871) (lf 8523341871)) (lf 62129856946257) (lf 8264961087021922041886)) (node (node (lf 125906229469349) (lf 107762541953072) (lf 125906229469349) (lf 125906229469349)) (lf 1062970472097464516) (lf 9445872513900345131196) (lf 8264925065921484406828)) (node (node (lf 90673421184014633310388236) (lf 127552476479536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 17114587295) (lf 3178821) (lf 8265105214304626065460))) (node (node (node (lf 11342520453) (lf 90170356465700) (lf 11342520453) (lf 11342520453)) (node (lf 499755) (lf 747687701318516772) (lf 499755) (lf 499755)) (lf 68726792478765) (lf 13423108168)) (node (node (lf 819742003734659206) (lf 16845537360) (lf 819742003734659206) (lf 819742003734659206)) (lf 17248559293) (lf 140753663525096) (lf 9371954882630858309662)) (node (node (lf 88859811120685952352403462) (lf 1130531062973005892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1513271052884082760) (lf 141304359002337) (lf 109962706092076)) (node (node (lf 61026184060943) (lf 738667307924226060) (lf 61026184060943) (lf 61026184060943)) (lf 1925283) (lf 3309929) (lf 8855446061760190873654))) (node (node (node (lf 11610988677) (lf 138005084962932) (lf 11610988677) (lf 11610988677)) (node (lf 2056363) (lf 1098968476817162276) (lf 2056363) (lf 2056363)) (lf 139104396091565) (lf 8264952078723155656732)) (node (node (lf 14832345237) (lf 138004682424430) (lf 14832345237) (lf 14832345237)) (lf 1892553) (lf 138554908754100) (lf 9371729708147047514152)) (node (node (lf 3288670247) (lf 1130537662458789992) (lf 3288670247) (lf 3288670247)) (lf 696393) (lf 3162383) (lf 98967723868206)) (node (node (lf 62126769446959) (lf 1153012773601722382) (lf 62126769446959) (lf 62126769446959)) (lf 15638241477) (lf 3375485) (lf 123158187999296)))) (node (node (node (node (lf 729663413244969092) (lf 131955086458956) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 103915996881045) (lf 134150351650896) (lf 103915996881045) (lf 103915996881045)) (lf 1958119) (lf 900812295390167080)) (node (node (lf 1302671) (lf 1071941932861472780) (lf 1302671) (lf 1302671)) (node (lf 12684992669) (lf 1071984262045827120) (lf 12684992669) (lf 12684992669)) (lf 140203907735727) (lf 9371954881531346681884)) (node (node (lf 1351843) (lf 882796796832153638) (lf 1351843) (lf 1351843)) (lf 1663115) (lf 1040507) (lf 11274977320)) (node (node (lf 11611234443) (lf 10067443792) (lf 11611234443) (lf 11611234443)) (lf 14832738461) (lf 3326247) (lf 138550143057966))) (node (node (node (lf 2617368583) (lf 9372026976508780085344) (lf 2617368583) (lf 2617368583)) (node (lf 855784546461073558) (lf 127553416003632) (lf 855784546461073558) (lf 855784546461073558)) (lf 1080992019110461640) (lf 1080959579020197934)) (node (node (lf 99516339626117) (lf 1130537656418992142) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953575583) (lf 1108015258624950352) (lf 12953575583) (lf 12953575583)) (lf 62129856716849) (lf 8265006123018195828766)) (node (node (lf 6641602578041397330052) (lf 127553751547952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8707854107422429315212) (lf 14093884496544902398014) (lf 8855247897879028072492)) (node (node (lf 130303739125901) (lf 127552476479568) (lf 130303739125901) (lf 130303739125901)) (lf 876645) (lf 3178833) (lf 9298167918430513791028))) (node (node (node (lf 1138699) (lf 10402988080) (lf 1138699) (lf 1138699)) (node (lf 1548467) (lf 8781397866791225835556) (lf 1548467) (lf 1548467)) (lf 68726792233005) (lf 17046986878)) (node (node (lf 963870386419851398) (lf 138004548190316) (lf 963870386419851398) (lf 963870386419851398)) (lf 46734412161093) (lf 16577880275) (lf 6420241649148895789096)) (node (node (lf 127005875314855) (lf 1130537660042870852) (lf 127005875314855) (lf 127005875314855)) (lf 16309182611) (lf 141304224686305) (lf 8855355984270085161004)) (node (node (lf 131403384971407) (lf 1153011673955860492) (lf 131403384971407) (lf 131403384971407)) (lf 7315726437) (lf 3162479) (lf 131953610063926))) (node (node (node (lf 13758734477) (lf 698136016963354636) (lf 13758734477) (lf 13758734477)) (node (lf 4362575917) (lf 8781695104366632828964) (lf 4362575917) (lf 4362575917)) (lf 139104127393965) (lf 864776895999770652)) (node (node (lf 1288081174635470874) (lf 747687708499165220) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 1892567) (lf 69826975031351) (lf 8855247895680004816936)) (node (node (lf 57727649128485) (lf 1071986464089030764) (lf 57727649128485) (lf 57727649128485)) (lf 1810635) (lf 3391773) (lf 8265006131814288850990)) (node (node (lf 62126769446953) (lf 1153052356020912142) (lf 62126769446953) (lf 62126769446953)) (lf 15906676901) (lf 3506557) (lf 8855355999663247949896))))) (node (node (node (node (node (lf 286725) (lf 131954818023496) (lf 286725) (lf 286725)) (node (lf 12148170899) (lf 91269397872678) (lf 12148170899) (lf 12148170899)) (lf 1892455) (lf 3506559)) (node (node (lf 1171471) (lf 747682759690207244) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 1062940778772955174) (lf 8389107765) (lf 8389107765)) (lf 9298226494919463764140) (lf 109961632350236)) (node (node (lf 8191210140077751713934) (lf 1130511269615927332) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 57729796874309) (lf 140204310323415) (lf 7379562412976084877352)) (node (node (lf 128104447402121) (lf 1130537662861443182) (lf 128104447402121) (lf 128104447402121)) (lf 2056415) (lf 3408159) (lf 918829987132964910))) (node (node (node (lf 9463472261) (lf 16107044948) (lf 9463472261) (lf 9463472261)) (node (lf 1098981675319574676) (lf 140753864130676) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1908841) (lf 810742501865848876)) (node (node (lf 9597722761) (lf 738675560569667598) (lf 9597722761) (lf 9597722761)) (node (lf 4362592303) (lf 140753461166128) (lf 4362592303) (lf 4362592303)) (lf 17114718439) (lf 8264898036627138740254)) (node (node (lf 29140078370853) (lf 1130531060959739942) (lf 29140078370853) (lf 29140078370853)) (lf 59928820162573) (lf 2072701) (lf 9298167911833444024360)) (node (node (lf 8633859947400709554314) (lf 1044925282631090212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15101321431) (lf 3244337) (lf 105565196386356))) (node (node (node (lf 11208351879) (lf 139654083887216) (lf 11208351879) (lf 11208351879)) (node (lf 4362526773) (lf 1044942875756658756) (lf 4362526773) (lf 4362526773)) (lf 7449976939) (lf 1008905283517022260)) (node (node (lf 810733704834072708) (lf 137999716352036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226783) (lf 9076897092324469669996) (lf 12819226783) (lf 12819226783)) (lf 132507192107241) (lf 9371864810638310735902)) (node (node (lf 1368103) (lf 138005084799024) (lf 1368103) (lf 1368103)) (lf 1958111) (lf 141304358887647) (lf 7896071249239915102252)) (node (node (lf 1062944631225090188) (lf 738671712144752652) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1925349) (lf 3514795) (lf 139650057355316))) (node (node (node (lf 7453250302387237781643) (lf 16845439056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564843) (lf 1071946878650023972) (lf 1564843) (lf 1564843)) (lf 132507057873069) (lf 86871887822876)) (node (node (lf 1269907) (lf 137999850586150) (lf 1269907) (lf 1269907)) (lf 112713432342661) (lf 68727329169461) (lf 94569274638376)) (node (node (lf 8486285992611741450374) (lf 130852286480464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14967038103) (lf 9482770506746634698944) (lf 8855446056262632734764)) (node (node (lf 1071952929991475342) (lf 9076861010750892507148) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7315693637) (lf 3277173) (lf 112163071557696)))) (node (node (node (node (lf 1138821) (lf 13690896460) (lf 1138821) (lf 1138821)) (node (lf 16308920467) (lf 17181081648) (lf 16308920467) (lf 16308920467)) (lf 7449927719) (lf 864780749122306076)) (node (node (lf 1215997190170861574) (lf 882790748511567884) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953559221) (lf 1044942872669356080) (lf 12953559221) (lf 12953559221)) (lf 13503521126143666995246) (lf 10469670940)) (node (node (lf 1843359) (lf 1130531060825522212) (lf 1843359) (lf 1843359)) (lf 13490495625) (lf 1144050111280365782) (lf 7527172394363048755240)) (node (node (lf 1044928033423917192) (lf 9933226032) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1728667) (lf 3227941) (lf 1080959575597416494))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 90170020462628) (lf 1499191) (lf 1499191)) (lf 13282160193960348811304) (lf 94568939421740)) (node (node (lf 9530605704) (lf 882790748645785614) (lf 9530605704) (lf 9530605704)) (node (lf 4228309023) (lf 1098986069003206724) (lf 4228309023) (lf 4228309023)) (lf 9372026984762366017710) (lf 8264925058224903012382)) (node (node (lf 95119098552453) (lf 1130534359494672422) (lf 95119098552453) (lf 95119098552453)) (lf 130306960629957) (lf 141304224653501) (lf 139649252048936)) (node (node (lf 59926672416781) (lf 140748629540902) (lf 59926672416781) (lf 59926672416781)) (lf 17114587351) (lf 3375425) (lf 112162266251316))) (node (node (node (lf 1368199) (lf 85221681725454) (lf 1368199) (lf 1368199)) (node (lf 532533) (lf 17181098064) (lf 532533) (lf 532533)) (lf 9224444023324234301610) (lf 1080969474624847936)) (node (node (lf 100615985488007) (lf 16845537328) (lf 100615985488007) (lf 100615985488007)) (lf 1581121) (lf 132507124990184) (lf 8855446048566051340318)) (node (node (lf 88859811120685952419553314) (lf 107762542051396) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 62127843418185) (lf 9445881521099197104318) (lf 900814489111822380)) (node (node (lf 1433647) (lf 738672811656380428) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 3178857) (lf 8265060179407863906358))) (node (node (node (lf 9887797121270128132100) (lf 138004548092012) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466523) (lf 1044925280483409956) (lf 1466523) (lf 1466523)) (lf 139104396091621) (lf 7379481341585722294300)) (node (node (lf 156134677913626) (lf 16845553744) (lf 156134677913626) (lf 156134677913626)) (lf 125357748953220) (lf 139104664461493) (lf 7895990182247599030312)) (node (node (lf 26940786663461) (lf 17181925456) (lf 26940786663461) (lf 26940786663461)) (lf 794711) (lf 3514795) (lf 131952938975276)) (node (node (lf 62125695688749) (lf 7231862345302922264590) (lf 62125695688749) (lf 62125695688749)) (lf 6778560549) (lf 3342711) (lf 8265105220901695832128)))) (node (node (node (node (lf 1335431) (lf 123158993305676) (lf 1335431) (lf 1335431)) (node (lf 99517816152213) (lf 140750642905156) (lf 99517816152213) (lf 99517816152213)) (lf 1908967) (lf 783718705078321192)) (node (node (lf 11745222791) (lf 1130531059214909452) (lf 11745222791) (lf 11745222791)) (node (lf 12685058221) (lf 130849266335792) (lf 12685058221) (lf 12685058221)) (lf 16175194343) (lf 9371909845535072895004)) (node (node (lf 123158188507292) (lf 140754334023716) (lf 123158188507292) (lf 123158188507292)) (lf 15772262603) (lf 1144050110474928310) (lf 918826688598081576)) (node (node (lf 1400875) (lf 134150351814772) (lf 1400875) (lf 1400875)) (lf 15101305037) (lf 3211559) (lf 9298167915131978907694))) (node (node (node (lf 13221666949) (lf 139652339056726) (lf 13221666949) (lf 13221666949)) (node (lf 105015642742935) (lf 882796796496609318) (lf 105015642742935) (lf 105015642742935)) (lf 132506789388457) (lf 864786796906020910)) (node (node (lf 14161207443) (lf 1130531059349127182) (lf 14161207443) (lf 14161207443)) (node (lf 8523341855) (lf 1108013059601662032) (lf 8523341855) (lf 8523341855)) (lf 62129856946225) (lf 100066161770526)) (node (node (lf 99517413499013) (lf 138001863180336) (lf 99517413499013) (lf 99517413499013)) (lf 990904631520952460) (lf 9445872513900345000124) (lf 95669054717996)) (node (node (lf 90673421238059478307651596) (lf 17180983344) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1843297) (lf 3195205) (lf 117659824472116))) (node (node (node (lf 13490004101) (lf 137999716253732) (lf 13490004101) (lf 13490004101)) (node (lf 516139) (lf 7231871364596804927524) (lf 516139) (lf 516139)) (lf 68727060930637) (lf 1335380)) (node (node (lf 963857191810515078) (lf 127553751908456) (lf 963857191810515078) (lf 963857191810515078)) (lf 140750441922748) (lf 7986913395) (lf 131951999451166)) (node (node (lf 100617059377319) (lf 1062957274601717828) (lf 100617059377319) (lf 100617059377319)) (lf 1513271053890756680) (lf 141304359002305) (lf 9371846803936382615596)) (node (node (lf 61026049777679) (lf 7231862344203410636812) (lf 61026049777679) (lf 61026049777679)) (lf 1990819) (lf 3195245) (lf 123157516910646))) (node (node (node (lf 13758472325) (lf 138005219180662) (lf 13758472325) (lf 13758472325)) (node (lf 2056347) (lf 1107975676206120996) (lf 2056347) (lf 2056347)) (lf 139104127590605) (lf 98966515908636)) (node (node (lf 8117414155484147122316) (lf 138005085077620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1646727) (lf 134706416615604) (lf 7379508369780556333096)) (node (node (lf 57727649128487) (lf 1130538761970434152) (lf 57727649128487) (lf 57727649128487)) (lf 794697) (lf 3211535) (lf 7379517380278345973806)) (node (node (lf 35737416605737) (lf 140747018207246) (lf 35737416605737) (lf 35737416605737)) (lf 15638241445) (lf 3391869) (lf 131954281152576)))) (node (node (node (node (lf 1089541) (lf 138552156323916) (lf 1089541) (lf 1089541)) (node (lf 134702859460757) (lf 135249863295056) (lf 134702859460757) (lf 134702859460757)) (lf 16040911015) (lf 1080956277062172707)) (node (node (lf 1433743) (lf 1130534357749841932) (lf 1433743) (lf 1433743)) (node (lf 16980091053) (lf 140753058463792) (lf 16980091053) (lf 16980091053)) (lf 16175194287) (lf 131951865233436)) (node (node (lf 1368227) (lf 1130511269750145062) (lf 1368227) (lf 1368227)) (lf 15772246155) (lf 2072827) (lf 1134999473396285480)) (node (node (lf 15772000427) (lf 17181098120) (lf 15772000427) (lf 15772000427)) (lf 16980353181) (lf 3391789) (lf 8264961099116549947444))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (node (lf 1107989974220161190) (lf 129752439291952) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1080992019110461608) (lf 11678277678)) (node (node (lf 810733704834072708) (lf 1130538755930636302) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17114341567) (lf 140753326932048) (lf 17114341567) (lf 17114341567)) (lf 62129722695761) (lf 105563719991326)) (node (node (lf 8412526040113757855906) (lf 138004279394352) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1062970472097415308) (lf 14093884496544365527102) (lf 98967589650476)) (node (node (lf 130304812884133) (lf 129751499767888) (lf 130304812884133) (lf 130304812884133)) (lf 942181) (lf 3211601) (lf 9371954894725486215220))) (node (node (node (lf 1006739467) (lf 16845439024) (lf 1006739467) (lf 1006739467)) (node (lf 1548459) (lf 1153012775078117412) (lf 1548459) (lf 1548459)) (lf 110016824881924623630630988) (lf 7084261378811794538524)) (node (node (lf 237595) (lf 130852286791790) (lf 237595) (lf 237595)) (lf 97926681115943860034904130) (lf 16577880243) (lf 7379472340983537303592)) (node (node (lf 127004935774343) (lf 127553751547984) (lf 127004935774343) (lf 127004935774343)) (lf 133055269986450) (lf 141304224686273) (lf 112161729380396)) (node (node (lf 105015105872015) (lf 76971183046668) (lf 105015105872015) (lf 105015105872015)) (lf 7852597349) (lf 3244399) (lf 138550679928886))) (node (node (node (lf 95118293049477) (lf 85222084411404) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575901) (lf 1153049058962374692) (lf 4362575901) (lf 4362575901)) (lf 9298240007368016167116) (lf 8265006121918684200988)) (node (node (lf 10551960982613777399822) (lf 1130494776941264932) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1761415) (lf 13798700558169410289718) (lf 98967321215016)) (node (node (lf 7046766629) (lf 1130534364192292972) (lf 7046766629) (lf 7046766629)) (lf 2056413) (lf 3473693) (lf 105564793733166)) (node (node (lf 11216124826914795126824) (lf 107762207064132) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 16443547845) (lf 3539325) (lf 112163608428616))))) (node (node (node (node (node (lf 90119) (lf 138551887888456) (lf 90119) (lf 90119)) (node (lf 16308936883) (lf 107762072191024) (lf 16308936883) (lf 16308936883)) (lf 7449944167) (lf 756694358065217564)) (node (node (lf 1215988393071165446) (lf 1130494775330652172) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 4094009373) (lf 9076861025044543668262) (lf 4094009373) (lf 4094009373)) (lf 9298240007367613317292) (lf 112160655638556)) (node (node (lf 1302685) (lf 90170356006948) (lf 1302685) (lf 1302685)) (lf 7047028805) (lf 140204310323383) (lf 8265006128515753967656)) (node (node (lf 128104447385737) (lf 140754334629998) (lf 128104447385737) (lf 128104447385737)) (lf 1826971) (lf 3490079) (lf 7896125293534955274286))) (node (node (node (lf 10000343173) (lf 16912449620) (lf 10000343173) (lf 10000343173)) (node (lf 1098977826827436180) (lf 747687708163620900) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 13282160193960349040712) (lf 864785697394393132)) (node (node (lf 1171597) (lf 747682759824424974) (lf 1171597) (lf 1171597)) (node (lf 4362592287) (lf 140753863868464) (lf 4362592287) (lf 4362592287)) (lf 140203773452463) (lf 92369580261406)) (node (node (lf 88255274378863047984037892) (lf 1062940781927301158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 59928551661581) (lf 1711436586065756220) (lf 9371954888128416448552)) (node (node (lf 1417261) (lf 91268592304166) (lf 1417261) (lf 1417261)) (lf 1843423) (lf 3391803) (lf 7896107282434980642868))) (node (node (node (lf 1171591) (lf 139654889193596) (lf 1171591) (lf 1171591)) (node (lf 450613) (lf 140750642921540) (lf 450613) (lf 450613)) (lf 16040960235) (lf 12080930868)) (node (node (lf 98966516703364) (lf 91269868191782) (lf 98966516703364) (lf 98966516703364)) (lf 17114325167) (lf 141303419363565) (lf 10603888670)) (node (node (lf 30239724216359) (lf 138005219033136) (lf 30239724216359) (lf 30239724216359)) (lf 1826959) (lf 9445881521099734106334) (lf 8265006130714777223212)) (node (node (lf 1062952877763674252) (lf 882786900220870668) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1990885) (lf 3162467) (lf 8265006136212335362102))) (node (node (node (lf 1155085) (lf 127553751810152) (lf 1155085) (lf 1155085)) (node (lf 1564827) (lf 140748494602276) (lf 1564827) (lf 1564827)) (lf 139104127639757) (lf 8264898035527627112476)) (node (node (lf 1269899) (lf 10403102768) (lf 1269899) (lf 1269899)) (lf 125358017413317) (lf 13724936101522781667380) (lf 6715398561528040243240)) (node (node (lf 8486322021408760414342) (lf 138004682096720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16577650839) (lf 1157564758318907584) (lf 123156845821996)) (node (node (lf 1071961176664260750) (lf 738672811790598158) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7315693605) (lf 3162487) (lf 963875879145603136)))) (node (node (node (node (lf 1204357) (lf 8265105227498765598796) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 107762072289348) (lf 1482805) (lf 1482805)) (lf 7986798631) (lf 10940022812)) (node (node (lf 10671480971) (lf 1130511268005314572) (lf 10671480971) (lf 10671480971)) (node (lf 12953559213) (lf 1062957271447273520) (lf 12953559213) (lf 12953559213)) (lf 140203907735787) (lf 8265105201110486532124)) (node (node (lf 1581213) (lf 1062939682415673380) (lf 1581213) (lf 1581213)) (lf 15638012041) (lf 1144050111280365750) (lf 7896107275837910876200)) (node (node (lf 1044928033423917192) (lf 107762072748100) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 2056395) (lf 3260709) (lf 8265105211006091182126))) (node (node (node (lf 11074117765) (lf 9371954913417183887446) (lf 11074117765) (lf 11074117765)) (node (lf 7986405415) (lf 1044925283570614308) (lf 7986405415) (lf 7986405415)) (lf 13282160193960214593576) (lf 1080958479508570156)) (node (node (lf 10134659219) (lf 1130511268139532302) (lf 10134659219) (lf 10134659219)) (node (lf 8523341879) (lf 9076861041537218084932) (lf 8523341879) (lf 8523341879)) (lf 1974385) (lf 8264952079822667284510)) (node (node (lf 125905692598437) (lf 1130537658029604902) (lf 125905692598437) (lf 125905692598437)) (lf 121509793800333) (lf 139104664527069) (lf 7379481350381815316524)) (node (node (lf 59926403915789) (lf 107761266884656) (lf 59926403915789) (lf 59926403915789)) (lf 2089183) (lf 3408193) (lf 9298077846437966217268))) (node (node (node (lf 11342520455) (lf 10403086472) (lf 11342520455) (lf 11342520455)) (node (lf 434217) (lf 1071984264730230888) (lf 434217) (lf 434217)) (lf 1941613) (lf 12886237248)) (node (node (lf 118209782210711) (lf 107762542608452) (lf 118209782210711) (lf 118209782210711)) (lf 1441187619047702576) (lf 140753663541484) (lf 123155906297886)) (node (node (lf 88859811084653856798556166) (lf 138001863278660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 62128917192777) (lf 9408965512754617893054) (lf 7896107278036934131756)) (node (node (lf 26941189316623) (lf 140747555831820) (lf 26941189316623) (lf 26941189316623)) (lf 1892515) (lf 3211625) (lf 12214501430))) (node (node (node (lf 11610988683) (lf 130852286693486) (lf 11610988683) (lf 11610988683)) (node (lf 2056371) (lf 1062939679261327396) (lf 2056371) (lf 2056371)) (lf 132507057823917) (lf 8264925057125391384604)) (node (node (lf 1279055281468424204) (lf 138004279771240) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 125358017388676) (lf 138554908754148) (lf 8264925063722461151272)) (node (node (lf 2751782949) (lf 1130533264412213352) (lf 2751782949) (lf 2751782949)) (lf 712777) (lf 3195149) (lf 138550008840236)) (node (node (lf 35737416622121) (lf 738668409583337486) (lf 35737416622121) (lf 35737416622121)) (lf 15906709733) (lf 3187075) (lf 117660629778496)))) (node (node (node (node (lf 1335435) (lf 9298167931624653324364) (lf 1335435) (lf 1335435)) (node (lf 134702322573477) (lf 127553281785936) (lf 134702322573477) (lf 134702322573477)) (lf 15638257831) (lf 810740302842593320)) (node (node (lf 1171591) (lf 1062934733606715404) (lf 1171591) (lf 1171591)) (node (lf 12685058205) (lf 17180524592) (lf 12685058205) (lf 12685058205)) (lf 132507192058031) (lf 8855446047466539712540)) (node (node (lf 303139) (lf 91269867372582) (lf 303139) (lf 303139)) (lf 13758980235) (lf 9372058511608756486326) (lf 8855355982071061905448)) (node (node (lf 3154485291) (lf 10067443760) (lf 3154485291) (lf 3154485291)) (lf 16980386013) (lf 3227943) (lf 9371954891426951331886))) (node (node (node (lf 13221798021) (lf 131956428636256) (lf 13221798021) (lf 13221798021)) (node (lf 135802505322647) (lf 91269532090406) (lf 135802505322647) (lf 135802505322647)) (lf 128108474212521) (lf 900815593925050414)) (node (node (lf 7748434236364146507923) (lf 1071941932995690510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575607) (lf 1071986461069115472) (lf 12953575607) (lf 12953575607)) (lf 62129856913489) (lf 864777995511398430)) (node (node (lf 125906229502117) (lf 10402529328) (lf 125906229502117) (lf 125906229502117)) (lf 1062962225558880396) (lf 9445872513899808129212) (lf 7527082324569524437036)) (node (node (lf 90673421238059478307602444) (lf 107761266982980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 140752589668572) (lf 3227973) (lf 8855446060660679245876))) (node (node (node (lf 13490266249) (lf 91269868093478) (lf 13490266249) (lf 13490266249)) (node (lf 94905178124558540946620442) (lf 747687703466000420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 68727060930605) (lf 15033720928)) (node (node (lf 963870386419851410) (lf 138004279754856) (lf 963870386419851410) (lf 963870386419851410)) (lf 565315) (lf 16577896691) (lf 138549069316126)) (node (node (lf 127005338443943) (lf 1130533261996294212) (lf 127005338443943) (lf 127005338443943)) (lf 16309215443) (lf 141304358904033) (lf 918828887621337132)) (node (node (lf 96218744414351) (lf 738667310071709708) (lf 96218744414351) (lf 96218744414351)) (lf 1089999768121016482) (lf 3244397) (lf 9298167919530025418806))) (node (node (node (lf 11611119757) (lf 17181139080) (lf 11611119757) (lf 11611119757)) (node (lf 9224227824150015983770) (lf 140748494864420) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 139104127590573) (lf 8264961085922410414108)) (node (node (lf 1302559) (lf 138005219295350) (lf 1302559) (lf 1302559)) (lf 15503909065) (lf 138554908639412) (lf 810740297540993064)) (node (node (lf 7046766631) (lf 140753058881640) (lf 7046766631) (lf 7046766631)) (lf 1827037) (lf 3244303) (lf 8264961095818015064110)) (node (node (lf 62125695672361) (lf 8560172033800502018062) (lf 62125695672361) (lf 62125695672361)) (lf 16443613413) (lf 3416479) (lf 138551351017536)))) (node (node (node (node (lf 2483134469) (lf 139651667968076) (lf 2483134469) (lf 2483134469)) (node (lf 134702322458773) (lf 17181081680) (lf 134702322458773) (lf 134702322458773)) (lf 2023655) (lf 1080956280485314600)) (node (node (lf 11745222795) (lf 1130537656284774412) (lf 11745222795) (lf 11745222795)) (node (lf 16980091037) (lf 1071986461069115440) (lf 16980091037) (lf 16980091037)) (lf 17114718443) (lf 9372026939125384740892)) (node (node (lf 1400995) (lf 91269867634726) (lf 1400995) (lf 1400995)) (lf 1679437) (lf 2089211) (lf 8855401018067335692328)) (node (node (lf 11745452171) (lf 747687707224096804) (lf 11745452171) (lf 11745452171)) (lf 8523604055) (lf 3457325) (lf 100067638165556))) (node (node (node (lf 11208302727) (lf 139653010145376) (lf 11208302727) (lf 11208302727)) (node (lf 1107989974220161174) (lf 130851950936112) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1049465172316979368) (lf 819754099167117364)) (node (node (lf 85771907383428) (lf 140747891392526) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819292335) (lf 140753863868496) (lf 12819292335) (lf 12819292335)) (lf 62129722695729) (lf 109961766567966)) (node (node (lf 8412490009117514285188) (lf 129752774836272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1958091) (lf 141304358953199) (lf 9297969755648862617644)) (node (node (lf 130303739076749) (lf 134149546344528) (lf 130303739076749) (lf 130303739076749)) (lf 942187) (lf 3244369) (lf 131953475846196))) (node (node (node (lf 9597722763) (lf 107762542510148) (lf 9597722763) (lf 9597722763)) (node (lf 1548443) (lf 882795691481890852) (lf 1548443) (lf 1548443)) (lf 110016824881924623630630956) (lf 711654508668895260)) (node (node (lf 253979) (lf 138005085061236) (lf 253979) (lf 253979)) (lf 97926681079912863791333380) (lf 9224480056519836713138) (lf 7527046293573482151976)) (node (node (lf 100617059360903) (lf 138004279394384) (lf 100617059360903) (lf 100617059360903)) (lf 7852433477) (lf 141304224555201) (lf 1080958476085788716)) (node (node (lf 131403384938639) (lf 140746883989516) (lf 131403384938639) (lf 131403384938639)) (lf 7047258181) (lf 3285391) (lf 8265042170506912530496))) (node (node (node (lf 112710479093893) (lf 137998642544652) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389140541) (lf 9076861023945032040484) (lf 8389140541) (lf 8389140541)) (lf 9298240007368016167084) (lf 105563585773596)) (node (node (lf 10671546511) (lf 90170355744804) (lf 10671546511) (lf 10671546511)) (lf 126458200129670) (lf 140204310421719) (lf 7379517376979811090472)) (node (node (lf 7046832169) (lf 1130537662727225452) (lf 7046832169) (lf 7046832169)) (lf 1810587) (lf 3490077) (lf 7527172397661583638574)) (node (node (lf 11216124835161333678120) (lf 882795696850763812) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 16443547813) (lf 3359103) (lf 13422461000))))) (node (node (node (node (node (lf 548871) (lf 139651399532616) (lf 548871) (lf 548871)) (node (lf 12282388627) (lf 9932767280) (lf 12282388627) (lf 12282388627)) (lf 7986815079) (lf 774708756574732316)) (node (node (lf 1215997189164187654) (lf 85221546786828) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8389107757) (lf 1153052357631524902) (lf 8389107757) (lf 8389107757)) (lf 1957999) (lf 963856087936303132)) (node (node (lf 15100797085) (lf 137999715794980) (lf 15100797085) (lf 15100797085)) (lf 7047094345) (lf 140204310192311) (lf 8855301938875533361192)) (node (node (lf 92919873962120) (lf 140754334695542) (lf 92919873962120) (lf 92919873962120)) (lf 1728715) (lf 3178789) (lf 8265060175009817395246))) (node (node (node (lf 11074084997) (lf 17046683732) (lf 11074084997) (lf 11074084997)) (node (lf 9002857884217955877012) (lf 90170020200484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 108807456308923179341512744) (lf 900814494413422636)) (node (node (lf 1171593) (lf 1130494775464869902) (lf 1171593) (lf 1171593)) (node (lf 8523358271) (lf 1044942872669454404) (lf 8523358271) (lf 8523358271)) (lf 16040911023) (lf 8264916051025648255006)) (node (node (lf 88255274414891845003001860) (lf 1130533259983028262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 130305886871749) (lf 1711436586065690684) (lf 131952670539816)) (node (node (lf 26941055082509) (lf 882796795557085222) (lf 26941055082509) (lf 26941055082509)) (lf 17114603743) (lf 3506491) (lf 109963242962996))) (node (node (node (lf 11208417415) (lf 85221547507724) (lf 11208417415) (lf 11208417415)) (node (lf 532535) (lf 127553416003664) (lf 532535) (lf 532535)) (lf 15906726059) (lf 864791194952532022)) (node (node (lf 100615985488019) (lf 137999850569766) (lf 100615985488019) (lf 100615985488019)) (lf 17114325151) (lf 141303419363561) (lf 8265105202209998159902)) (node (node (lf 30239724199943) (lf 17181138992) (lf 30239724199943) (lf 30239724199943)) (lf 1958031) (lf 9445881521099734106302) (lf 105564659515436)) (node (node (lf 8707709974640019669132) (lf 81373256351756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1876131) (lf 3195235) (lf 105565330604086))) (node (node (node (lf 42334217805837) (lf 138004279656552) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056383) (lf 882795692287361060) (lf 2056383) (lf 2056383)) (lf 139104127639725) (lf 92369446043676)) (node (node (lf 1286173) (lf 16845553712) (lf 1286173) (lf 1286173)) (lf 112163609419908) (lf 13724936101521842143284) (lf 7379481348182792060968)) (node (node (lf 8486322024707295297670) (lf 138005084799056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1108007568553951382) (lf 1157563658807279808) (lf 9298167914032467279916)) (node (node (lf 1071961176664227982) (lf 6125057700878335901710) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7852564549) (lf 3252619) (lf 1008911876090396736)))) (node (node (node (node (lf 1335429) (lf 117661435084876) (lf 1335429) (lf 1335429)) (node (lf 3557187621) (lf 1044942875622441028) (lf 3557187621) (lf 3557187621)) (lf 16040927463) (lf 10940039198)) (node (node (lf 11745222795) (lf 85221547048972) (lf 11745222795) (lf 11745222795)) (node (lf 12953559197) (lf 127550328799280) (lf 12953559197) (lf 12953559197)) (lf 16175194347) (lf 117658213859356)) (node (node (lf 1843357) (lf 1130533259848810532) (lf 1843357) (lf 1843357)) (lf 127556839309448) (lf 1144050111280234678) (lf 109962437656616)) (node (node (lf 127554691580040) (lf 9933226064) (lf 127554691580040) (lf 127554691580040)) (lf 1663131) (lf 3309861) (lf 8855446057362144362542))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (node (lf 100617327796375) (lf 1071946881334886436) (lf 100617327796375) (lf 100617327796375)) (lf 132506789404873) (lf 11544059948)) (node (node (lf 12013707411) (lf 85221681266702) (lf 12013707411) (lf 12013707411)) (node (lf 4228243487) (lf 1062977062656868432) (lf 4228243487) (lf 4228243487)) (lf 62129856946281) (lf 98966650126366)) (node (node (lf 99517145063557) (lf 140754334040102) (lf 99517145063557) (lf 99517145063557)) (lf 130305886822541) (lf 9445872513900345131228) (lf 7527055302971760164908)) (node (node (lf 90673421238059478307651620) (lf 9127460912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1826975) (lf 3547567) (lf 12080283700))) (node (node (node (lf 13490004103) (lf 10403102856) (lf 13490004103) (lf 13490004103)) (node (lf 532521) (lf 140753058840680) (lf 532521) (lf 532521)) (lf 68726792478797) (lf 1135012670153392192)) (node (node (lf 118209782145159) (lf 10403086416) (lf 118209782145159) (lf 118209782145159)) (lf 17248559295) (lf 140753663541480) (lf 9298167906335885885470)) (node (node (lf 88859811120682653817520134) (lf 1044942876092203076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1513262256791060552) (lf 141304359002353) (lf 8855337969871575646252)) (node (node (lf 61026184060967) (lf 6125057699778824273932) (lf 61026184060967) (lf 61026184060967)) (lf 1990891) (lf 3228009) (lf 117659958689846))) (node (node (node (lf 13758472331) (lf 138004682309742) (lf 13758472331) (lf 13758472331)) (node (lf 1400987) (lf 1071946878650286116) (lf 1400987) (lf 1400987)) (lf 139104396091597) (lf 7379508363183486566428)) (node (node (lf 10537312397) (lf 138004548206700) (lf 10537312397) (lf 10537312397)) (lf 1761481) (lf 1135041812513980596) (lf 95668786282536)) (node (node (lf 57727112241189) (lf 1130534363923857512) (lf 57727112241189) (lf 57727112241189)) (lf 794709) (lf 3244301) (lf 139649520484396)) (node (node (lf 62125695688745) (lf 8560027918612425900046) (lf 62125695688745) (lf 62125695688745)) (lf 16443580645) (lf 3219847) (lf 9371909865326282195008)))) (node (node (node (node (lf 1335443) (lf 9371954907919625748556) (lf 1335443) (lf 1335443)) (node (lf 134702322573461) (lf 129752305074256) (lf 134702322573461) (lf 134702322573461)) (lf 16577847527) (lf 864783498371137576)) (node (node (lf 11745353871) (lf 1130533258238197772) (lf 11745353871) (lf 11745353871)) (node (lf 16980091061) (lf 1062977062656868400) (lf 16980091061) (lf 16980091061)) (lf 17114734831) (lf 123155772080156)) (node (node (lf 319523) (lf 137999849750566) (lf 319523) (lf 319523)) (lf 1925323) (lf 1024123) (lf 112161460944936)) (node (node (lf 11745468587) (lf 107762206965828) (lf 11745468587) (lf 11745468587)) (lf 16980353229) (lf 3260711) (lf 131953073193006))) (node (node (node (lf 7231862348606289805445) (lf 9298240000213807661152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135801968320663) (lf 10066985008) (lf 135801968320663) (lf 135801968320663)) (lf 132506789159081) (lf 918829992434565166)) (node (node (lf 99516339626131) (lf 1130534357884059662) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953575599) (lf 1099008059235991632) (lf 12953575599) (lf 12953575599)) (lf 62129856913457) (lf 7896071241543333707806)) (node (node (lf 125905692565637) (lf 16844980272) (lf 125905692565637) (lf 125905692565637)) (lf 1062970472097464460) (lf 9335178535360133824700) (lf 8264952087519248678956)) (node (node (lf 130303739125925) (lf 1044942874817134660) (lf 130303739125925) (lf 130303739125925)) (lf 843877) (lf 3293509) (lf 123157382692916))) (node (node (node (lf 900812293645844612) (lf 137999850471462) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564861) (lf 8560036937906308562980) (lf 1564861) (lf 1564861)) (lf 62129722466349) (lf 16912769148)) (node (node (lf 963870385950048390) (lf 129752775164012) (lf 963870385950048390) (lf 963870385950048390)) (lf 1613893) (lf 16443662547) (lf 139648580960286)) (node (node (lf 100616656707719) (lf 1130534361507938372) (lf 100616656707719) (lf 100616656707719)) (lf 14430134419) (lf 141304358904001) (lf 8265060173910305767468)) (node (node (lf 131403384971431) (lf 8560027917512914272268) (lf 131403384971431) (lf 131403384971431)) (lf 1876069) (lf 3309933) (lf 9371954895824997842998))) (node (node (node (lf 13758603405) (lf 17181925512) (lf 13758603405) (lf 13758603405)) (node (lf 1548349) (lf 8707908128071660404772) (lf 1548349) (lf 1548349)) (lf 130307497500845) (lf 100066027552796)) (node (node (lf 1288063580369010702) (lf 17181925526) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 14430052487) (lf 2023543) (lf 8264952085320225423400)) (node (node (lf 3288670245) (lf 140754334580840) (lf 3288670245) (lf 3288670245)) (lf 1810643) (lf 3375389) (lf 864786791604420654)) (node (node (lf 62126769446957) (lf 9076861011850404134926) (lf 62126769446957) (lf 62126769446957)) (lf 15906676933) (lf 3473789) (lf 139650862661696)))) (node (node (node (node (lf 4630618117) (lf 14362001492) (lf 4630618117) (lf 4630618117)) (node (lf 846776247694688404) (lf 1099005862360285288) (lf 846776247694688404) (lf 846776247694688404)) (lf 16577781927) (lf 11275624488)) (node (node (lf 11745222791) (lf 140754333827084) (lf 11745222791) (lf 11745222791)) (node (lf 1564735) (lf 1108015258624950320) (lf 1564735) (lf 1564735)) (lf 140203773485231) (lf 138548935098396)) (node (node (lf 1466531) (lf 137999850012710) (lf 1466531) (lf 1466531)) (lf 59928820162629) (lf 2056435) (lf 117659019165736)) (node (node (lf 15772016811) (lf 90169080676388) (lf 15772016811) (lf 15772016811)) (lf 6376054815) (lf 3178801) (lf 864790090139303988))) (node (node (node (lf 1122439) (lf 9372081019704308629600) (lf 1122439) (lf 1122439)) (node (lf 1107986125593821334) (lf 17181098032) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1080992019110232232) (lf 864790095440904244)) (node (node (lf 98966516703378) (lf 140754333843470) (lf 98966516703378) (lf 98966516703378)) (node (lf 12819292319) (lf 8781713156148537688168) (lf 12819292319) (lf 12819292319)) (lf 62129722499121) (lf 8265060166213724373022)) (node (node (lf 8412526037914533249156) (lf 138004547862576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1663119) (lf 141304358953183) (lf 8264961094718503436332)) (node (node (lf 846771849111306380) (lf 1108015259832991852) (lf 846771849111306380) (lf 846771849111306380)) (lf 106994141370981130044981282) (lf 3293521) (lf 9298239976024551850036))) (node (node (node (lf 11476770955) (lf 138001863737412) (lf 11476770955) (lf 11476770955)) (node (lf 2056381) (lf 90165322580004) (lf 2056381) (lf 2056381)) (lf 110016382146554406048989228) (lf 7895918118056491204636)) (node (node (lf 1286299) (lf 17181925524) (lf 1286299) (lf 1286299)) (lf 97926681115941660810297348) (lf 2007157) (lf 774711500521963560)) (node (node (lf 127005875364007) (lf 129752774836304) (lf 127005875364007) (lf 127005875364007)) (lf 1761367) (lf 1157564759124345056) (lf 1135001672419541036)) (node (node (lf 855780147877691534) (lf 1062926485121794060) (lf 855780147877691534) (lf 855780147877691534)) (lf 7047258149) (lf 3342703) (lf 109964048269376))) (node (node (node (lf 112711552835717) (lf 738675560435449868) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094074925) (lf 1044926379994775590) (lf 4094074925) (lf 4094074925)) (lf 8855504637150434525356) (lf 9371810766343270563868)) (node (node (lf 12819095703) (lf 137999715532836) (lf 12819095703) (lf 12819095703)) (lf 1646665) (lf 140204310421687) (lf 8264961092519480180776)) (node (node (lf 92919941079177) (lf 1108015261108060268) (lf 92919941079177) (lf 92919941079177)) (lf 1827027) (lf 3522845) (lf 900815588623450158)) (node (node (lf 3691421747) (lf 90169886244900) (lf 3691421747) (lf 3691421747)) (lf 15369543845) (lf 3383707) (lf 117661166649416))))))
set_option maxRecDepth 524288 in
private def p17699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ea031c9a1145600ec0a780f113fe02b408d802500320164031830b14ce0f7417f82ef0b522d3c53980f501fa101c4f68a5f0852172c2f68571010a018c4d08a2b029e03c44ff803b05de16a4539840705fe0c2c53383dd020202b408d802500320c6452f84290b9a17bc2d98905120e00041f38a7081e326845158421023600ec482890705fa0d841b189ff004a02b400c8319072203c4595414f94aa018c5c8806313422db41858a6714aa10245158b2d13fe172c05685ed0b22018c2048117134228ac01d82ef0392034c0a780fd007227b2046c08d00312db65158063134200ec2118b6c972f0ee42454a71965629c40788b8894bf018c0be8a5e842f085c13a41c985de08ac4d08a2b0076035c05689fe8387070c12d81c8972b126c2654b93895e10925b6c9ff031229b259dc05b010d2b660b98b3a8b870fdc5b645a7857a2b622bec57d04aa170c2d345a9815a2e4a2ccc5a90b3117260be85c8972708dc06b4b9182e6297a5c7c315066d2e36188833696cb105c5b24b3b822e073c25b8b3a971717042134b8989ae0e44059835a970f02c41c842df85aa0b7a5bdc42105f92dce08b814e96d30a5c13a4b658a7a142a5b1c3f516c92c6e1dc842694df027400c4a6b80920bf24eac3dd080a12dc21345df89522c6a2e4c4bd084d0efe2cc83bf0b5217221a2c34507210ef6024836505f9018e03182ff134200fc5bd8b6314e62e1c52a8a6b0826018c17f89a1007e0bf45b9835f081a0ef453884d309f617a42ee8597022e05a40a7814b14be00e40e78b68877b2e1c52a8a6b0826018c17f89a1007e0bf45b9835f022e0fbc21e843902d212b452f8b6314e610344ea803913da0d1c53781cf029616642d485df0bd6122c1de84fa93ab29ac209806305fe26845c38a5507de10f45b189d514e52d8e535841300c60bfc4d0803f16c60bf24eac43902d22d1452f85910bda167c4ea80a7039a27b25c3c06305fe29ac02589a103062dea2e9c5ef0ba52e1618883909707060c02b4b718bda15c22edc5e70bb529d60d583e3064a2dc2536c02500ad27562568a6b14ea07ec53681ab13a92e0617f805680c7018c01f89a096cf104c5b349d5815227525bfc4d50a152df61f68445098611fa031c9a100c629aa27ac11b09e9018e1868a2b00c62dee5bd805680c70c3420982fd06ca29cc32889050306014452a8a5f045a1f2406480a9014e00644f68319039a018c0ce878096f700944ff4b79851a06fa5bbc41108752db60178b6c96eb0c441a44b45822e2d125b9c22d16c629ca5b8c44308bd2dbe1e6801896db0cbc1744b6b865a0ca41c84b6787e22d9a2e3c5ef0b8e0efa0b2c11b02c917962f685e496d329bc1a389ec968b10345a24b67861210e259bcb3708f52d9626a852909d929d62648a7496c70d945154b618af2160a5afc19f04e903be077802b16552d76004801101792d6e1e784aa96b303bc05e4b37879e13b21f3c2d507ce0d7416f424186162cda080c101169d08fe11f826104812d5e0138b55807e015a5a9c09901a92bf62ca85758bce15d2577c00d00120342114c00901a508961148259044913d60258aee89e30b1457e40d986f60dd4160854881ab036400880d4890b093c3d1448189ea0f1427843c3890a0f0c24045f787260cea2f0c5f70b3b17842ce4b51857a08e25a7c0ad01a52d361e083c309552bae1fb8aea824b045400e81ad0249144e05680c08a1f143c1e5851295272a4454984af151d2d2e15b8afe96930ffc1764b47823a066400c4b45845a053a2f1c01307a916362c685dd0bc52d0e1008274968300cc05e4b3f8236106c1ea4b3d8b9e168e2f385a29677109c0a685c18b8a172a2dfc5c10b7d2ce60cb81de966f00a417544d987aa147c26c8390966b103c21d42dd85aa0b72599c37d071e0cca598c1150249135e28f84d6965f0b541ee830305b9135e26b8390965b0f741828428965702b405e4b2987620b1c2a54b278a3a0eac2838548964b037415580f8961f0a8c5874b23850e11642934b21888a031258fc2bb0a9514d61cb8534818b146c299853509aa0fd41ea40bf817e00340624b1d80660b9a58dc2c50a992c661f882e4962f12dc202842a8a8f0b042a34b1587de10ea589c20904e92c46100823a961f09f41664b0d80660302585c0ad01ad153628e854c916f046401a80188bb317b42ec48b5916e22d41c845b78b8216da2c4c5ef0b112c2605782748bff039403145818bfe1602583c393160b0c441994b03890e07920b3c11b02cd2c061e784ee95ff065c0f24afd8a3a0eb4254854a95f7046c210816695f316d42b7c5e70add17562f385d495ef154c23c874495eb0e5414b8af38a3614d2578c5ef0b652bbe21081648b3717d42cd45ff8bfe17c22a3c51d0a8d001e003800107ba0b742148aed8b6617bc2e64aeb888a11f2574c19703c12b9e208843888830f04286443f887e0f042204ae58ad617e256dc28515b52b8e08e811f04e92b860cb81c48a4b145c2924adf8b5a15e62fa857895bb04a414981be95b711542934ad984022b5e0cb829304e903ae06d80ea95ab17cc2d645c58bda16422b4c5690b8a0efa569c0ad003117ce2fa85f295a316ac567c5ff0b012b3630185858b8616122fec5ff0bf92b2e14981c095930b34563c5fd0bfe16aa2b5c56b0af92b1606d827b01d5) (ReplayFast.packedGroup 6 0x176c1858aad06762a1427a81390842058c2d3813d07fa2b0c1ae817d0e3104e619d8a85153e16fc5608ab9098215b426d803f06a629f40138139027e06941e08163039605f41d9c1fb167a10aa19dc5db061616fc560856d07660cea2edc03f09b60d4c53e802700ad17061498ae08b7f136c01f835314fa009c18680568b7701e419a456d89b600fc1a98a7d004e2e0226dc35314fa061456084db060e2ae226dca9f06a629f40c28ac109b605fc54281690856172c2e285d10ad916e601e80568ae70fcc09e456d814e27da2b1c5890b9a109a1a9cab9153e05dc2b1812106a602a44f181c3034e0c2c1b9836f0e950d4e18583530ada2b021a9ca9f060e13042ed83528adb00a44d04563955a00841f58a9f014e02a44fb8ab913c60c040d3832100b615ca1d9c2ff153e0c2c1868aad15822ae40b983b28a57103c53944db89822ae2245c41507e6107e0b28163027e169c09e43b984c607121dbc3ff02790ece20480a313c605442608a9e86772ae4556833b13ee2a7c1bfc4090b810cee0b98a9e866b0cd41bc833a869f108404d8162811b02b40468b4e83bb07742f6415195da279207ac35909b602d2042c0f502250016002808505fe018c186830b13de27ac05489c1064227942da85a502a20d42002c005061a02120cfc2b505a5040619782ec810f080410f4069883e058a002c087120e13d401e842102c60af40e580850616046c17f806300a602a4002890b121229a453089d7003e0c841f18a7700d20cf40eb84a10952126c2ff8019040e09d453d82d10a56158c1d98b07069e11ec2dd83d715e20b72034ca7914ce0d442dd85b915e2176416e83b9076e122a002c087010a0bfc0318005098205f4034849b085615b42df406980c6021417f8087000a130401e811b02fa10ac2e68af100d2040451489e5139501a603184c102fa10ac2e68af1138627f2002c2bd0396297447f88fd13a2016c4f2801f064216c42da8b710ade16940028069069e0d4407a80e7076612d4513811314ca298c11782d103ae09d2045c19f07a902261bf83870691001604580050111273e1d7810280bf112402f81a28e3b27941908b1a810f021c4f38063010a27a417f830d061627bc4f5840902e6130457b85cd15e2279405489c0810f021417f8063010e2944186830b14ae02a452984c1163e273c1a889ed13c90f8e1f1805b003e06ac2b9c06b15f20b722b6c36b0e39021e031808505fe0c3418580a900722ca4043840902e613042e885f50b8a016c2e58af713a5021e0e6803914d2275c02d801f0642021c2b98b7115e215b42dc82dd00d60d441db81f50be92ca65308a5d13a2102453089e515e217342f78b2c964f103c1f684c308752c8e18f8b2e963727b41a84afd86220cc252fc2c104e914be1ca852e945b0f6425d8424938727944e1490780aa02122e0c5d109821702042c9070109289624d84cc87b70f6c21449e5803e297a2edc5a50b9e10aa216c4d516c90216385808513ca10b40428063007e2b6c17e8403145a28942ed8173144d2bee1d78ad9857e040a517c1cd0299176e5168a25145e00e40e984b5029a16542e285db0b962c6c2454a7580b617d60e685f4920f00f45bd442d80c610b4014803f0bd2241c02b4a73898e10e2538c41116fd296608d80189457081c05a49ed8b4a16d2216c03f0bd22bea215c42d076e10aa482c3f717191c2e01f85e8810b00ec2f4808482a313044f4408580c628ac0068029004627b4042803b05fa2dec56d840301a6035c07a82bf075e0d240f3831102a227bc4e089eb13ce27a419081730e1505460a88905163e296452881d10ef924165388173039a29a448289d694e3298c52e89d103a62416190877c82a324143858a71163d021601d8ad915fa016c17e8b7b080629d401c80d301ae03d4115808514e615d40e6859502a12c7e4e7832114a52bb65768af68b83170457b4afd93ae0c0c4e94afb860e0c04534490593d2294453189d100722412080c0ad0202006418c83488ba300e40e68409029916fe1a985bf0ba12bde1ee842695b7106417e4ad993de0c0c4f54a7594ae0c0c5294a7394c20c0c52e4a71807207340a68afd0115299e26084b914f1297e1908b2e94ab091c3cd4a2b807627b402b49ff87b610b24f6c03b0bd2241a4d0c3f105d5241e5bd8188920b016c0e985f5810e2bf40a645ef8bde29840b88a568bdf05d40be8a508bdb106c0b145e988260bf22f3c55115ed177e2048ad88b930f642e445dd806a2d222dec4b314e9049e28b8b2281ef037407b40fb81ba03ea08ac115024d03b606d80ec81d3036c07442db85aa0b6a07cc0dd01f1054608b81508293045c0a4414d822e05320a5c117029514e628c85388b5f145c56d45278a2e149a29dc5190a7515fe2d7857e84ab17d412a45b38bba17a22d2c5e70b7915b62f7856c84ab169412a412587ca049229ac51b0a6916a628e8b1e816b038c05a44dd8a3e13720d1c11d0345151628e85448a9314742a4454b8a3a152a0b1c11b02c503ce06f80f2828304640a0413f823204fa09dc119027504f608c813c82c3046c0b0444b8a42112a299c51b0a6514c628d85308a5f146c2974139823204e2081c0e1020514de28d85368b230a242924571875a177a1dec41d077907261608b26829f147459440fd80962bea078c26904c6)) (q (ReplayFast.packedGroup 6 0x158c40c459f87ca0394071811b003200cc4264563899221d21f2c06b01c60394423886110aa16942b183e510da073c20584b90b6a22dc428801d034e07ec2d0859f0b1217645cb8b308b6b2184180885c8ac70f942d2885510c2211c2b1806b04de038c12e826501ca078443681cf097216d445b8309037e21440d3872c8b6b2184423838f06fa0ccc42e83210dd21df421b87888b4b21540b8806a8ac70b5c43243df960211f216bc2d7060e218216bc3e510da101403584b705ae2174423886102fa054216ec17913010b5e423806b003609bc071825d01ca22dc0df8851034e05e42b1886d088a0b5c262887485af0fdc07180e508fe2184260874f0c5a0b8c00c416f888a2cfa035c85905ae24e4443826f04ba16940358119023606fc47e8915031200741ef817b081205bc30c84290c2217340338af105ba0c2c498406b80d6038c072801882df037c08c860502de23f22d2c3071269101e20384288ae704cc0df435181c6037c05e433993ca16d42d2832106060d4216bc0e301ca0ce400c811904ba09bc0df83d102360ce400d83ed0ae60b5c21b847f12be2cca16bc11904ba09bc0df83d107da0b5c23f82eb166518a605383488baf038c0728b6e8ae7006c20983ed08760b5e26489468037006c16b833990b201ae01288c88037006c16b8869004a235a02dc05b00d5006e12e826f038a0b5c00d83e50ae60ce4014802511990ce61be838f00520ce4012802703560c9446088cf097e1d6402886dd02d6231420d897e8ae70e3c1be88470052009c19c88b516fe1d6a1f2c34701550f8e19283e2824b175c2db82dc803709bc132801b0136079200dc5730036214400d8573024a05a45b8817902c61054432412587ca18a400d82d70ae6236c2598443116a04942c585d508be0c8c4304629908e006e16b857311b622d4314887f003605a40bc816b11222264441401b87ca00a4259844300362434598462986fa0e3c16b80290672097413781c50ae6236c2598443116a18a439783e5024a24362c585d516fe117a397c02912020c9402886dc8c5300a42598169121a2404192872f0eb2073c31488f8921b05a4014817902d62434192894f11322462486c16b02d2009425987590c52231246dc86d004a236a44cc41502c515ce2b982d68c53058c20a84ca8ae700c4013884c85af2e0416b825d04de0714071826501ca15cc5b6862914b20782314c8b501c603945a488990c5225e40e78a59124918a65a4862901c603941918963039e296448e48999692038c0728899039e296444148b5916a2cf444a48b5834e06ac48648a5914a07440e68928914b0e3c1c2837d071622940e788b48ae7097413781c5071e0df449e8573110d0b5e12e826f038a0e3c1be82d7127a221c5c08573866e23f40d68629064624d216bcb8104ca097413781c516b60d1c0ef82d701c603945b48573003122ae48c81cd11552da6441887910fe07340d48b488ae70b5c0d5825d04de071416b8b5b0ae618441e3838f06fa0cdc3148b6916fd15ce5ad838f06fa15cc19b8b909703038c0728b808ae705a4441816b02e621fc2b988909723038c07281ab0c522dfc19188b7123a05ac0314b8182320062314c0e301ca18a400c4b7f96fe0c8c18f888a96ff223c192894a96e321440b5885492a7254c0bc817311f1254e484816b12410b5e12e826f038a2d6c07180e5112a249400c8119078e24340d3816b0c220b5c5b4895296db0e3c1be833696d30e3c1be895f066e0ba24afc30b0612062a16bc25d04de071408c890d112a069c1c7837d05ae0ce44af862896b7038c0728a5892bf0c844af4b4981c603943108018967b06a443f4b2f80ce03b2596c19d03c90e1e235846107a9094627484eb07a901f603e80f2836b0e1c1c08366836306d412881b085730ae416385649653054c0f14b1f853a14ca54fc39b153d079e25481e383ce098c0f14af78aaa126457b42438f4e090c3e44b1b82a62c0e07881e095f30fcc0a04af7858a152a05ac35701692bb61488af295ab1224569c2b3074214ea18cc3190bfd2b0e1e58b5a9583020c5814ab9875a16a2556c19503d606ca54fc29d15e52a1624d809b069129f618c80910bfd14960ae8b5088c711b423183d485070a0c271852493ef0a6c4fb4a7580e229d253dc197013612a416281e494f304a410f4a77891214ea53ac06d003129ce094818694d308041114a6787ee0baa531cad50a4d27de1ca89f694af105c06249f78ab227da529c1291452294629481c0945304a41104a2785f20f524fec043003127de2388af28bc311542d785e1035d27be13481c093db098c0e049eb90060dc441149e989f214e209dc3fd0275279e0df819b08f50fae0a981de86a70fac1a949e382ee0d4a385c30d0e15103e1f7840e93af010456949d389e613b41008b6881870a64061440f881e131c21d41dd808607724e8c02d0279272e01883fd043a04fa4e1c4c10855270601782e6937f0fec176498187be0d4a4bfc49b02c5242e22481a28ac70f7c20284b70ac60d4a483c3ff006a0baa245c18109150d1619f834487d308441f445ed87de10e21f4c3e90229176e189844a8b7f080411e4139827226fa2b6c42102c513d62d2835089b700e453a4353803a069c598433b87fa04fa09cca9f130225fc1a98a7d004e00fc26d85bf1582) (ReplayFast.packedGroup 6 0xe7c15988d30585084e10982748047008c0df49298c06161448c4921832e077c5748083090e248407d49258a3e0f52490cacd15a50e761ce884a923b0dc4410491987422c9248ac39917191bfe12782470dfd243610180ad043d2426283854c920b093c39049018252070a47ec317093a112a47cc12f043d22d624b88b491b70eb45ba453588de14d202ec26104d2017246bc53911a72b3407c4891854a2242467c5ad0599233608f885c918b2b4c56080fa918314840cd8274917b11540ca81ae916f224407548b5875a152a04fc09f14dd22c6071820315ad22be144859101d501f605c807c8b232b942c848ab8b3a15ea023c04702c522962768222914702dc05c8018912b091c3e9489195be0b32447c4450381222e1498269042606fa443c26904b60882441c20509b921fe1108223006204f23abc4550ead21ee18b844a90bb080c00c43158a0a2172189c313062a068a045c2c50a3a141427f8ae3011609d243cc20504e914461e283c10a2121d613a8ae303360f52436c135038521a603081a2894b12941ea485d89fe0f522edc19b0bb5216615f827490ab04a42d0821e90a3066c225449388a6149a1dbc3b7027a009c187448f891e124c1ea484f82520642426c3a90691178614485e082a30c0c0a8484b856229da302c3110c090d46202835085030a040754847852628a23a7c039145d1cbe1428b2e8a730e8429c42c3855a0b0a38ec3a516e91ba614480ec8dc30e4c5c646dd80762d3a2e8c1730ba102861d780a08db30fec1bf43b7806a0eda31bc39b163d18d60258b7a8c5b0acc56783a101f114e615985388c4f0a24310c57901d5186614480ea8c13054c5a842c3873a27a2081c3a705821522050c2c30142040a302c90506650176101805c8beb033457d45e787260ed22efc26304ae07022ecc39f01f116d6188839708f20cda1f5c2bd07d516961d882c70a91168613482590252070202ec1e103ca01744fe4563852604a44f78a28871f03b42bf85fb0a4d0e160198a66864f0c9c195839086ff00cc176435187b22e4a0fdc3f10481053601d8b0a818b0fd459b406b9716053200dc56303f6006c2d0806b018a0d4442640c5871e0e14062834880d7158c03585a5069907ee2b1886110ca0c1c42c84c10b42212c035858f0036037c07285b5069a21540e6837f0ba221742ca832f0b4602040d281fa8baf0f7418285de8b43158c2d045b780f211ea2dac06b0b4b00ac42645a1814a01aa132c0a9030d03162098009003a09bc13280c5068e077a2cfc0a50039130e04d81de818b003c1f6825d06fa111426183d50956031423d807f08f904061fb802f020103161c5859f01890e2e1c2826504d60e2c26e85290a91167e222853d098a12aa2c7c01b02d2163c2b6856300d515b6016856c8b1f158c42c817710a1162e5b888588adf105421d456d87f206f409e4563807e0d3e054801c803721a400d80a911290d3607180e50236012c00c42e9805a2e0200dc06510d200fc00d40fb874203ea16cc03117010b5e144852682f3012c2b6406b803a0124427405b807217d200ec2d7003600741a7805b00d6256c0c18b2680d70b5c00e811b01c603942d0805b00d600742c582d702361ba44a5838f06fa0ccc137825d037e0ba403181790ac61b7402986db05b21b7a02dc2d7003a046c07180e50ade01ac2cf84c10036007416b811b0dd20d3c20d8b2702c6163c13780e304ba039400c8027037e169438e802700b60d3402986da8b4b1304181849b00b60d34370459f8036007416b811b069e2c9c07180e500320094469458f803a0b5c08d80e301ca0064012887a8b170b5c2c5801c869f0b5c00e834f0b17046c07180e50adf014400c434f803a09bc132834e869b253c0bc890085d3223c0d3806280b71764445401d8b6a097413785a5037e167c16b806b003609940ef86050c12229430c89530c4200740d385e705ba162c2c7856f0b6e016c4f288aa80b70fdc014856300aa0ba418e805b0052175c37483f70616189c1a684c51179179e45881cd12410d36222847d095618b426081f1069a179c4ba462191f20734451461987da18d45be46098c0a099413781df04ba16940df82d701be18641e386210c12019c31b863584822cca30cc59f00d61814132826f03be09742d281bf05ae006c1c780e306fa039437483330c32006431a89530db2069c480830312111b6602886d88c6b0e3c1c286348dd3038c072802900311866035826504de077c12e85a5037e0b5c00d838f01c60e141be80e50666006430c89530c6b2df41a4461980a60144373460584de09742d281bf0b3e0b5c035801b071e038c1c2837d01ca220c43c887f02d60d2430c801900520ccc445860516fa0dfc448461980360e141c782d70b3e099413781df0b4a21fc035888302d621e40e6834904ba06fc1e3861300aa18d41208605871e0df4199888b16fa0c0c44845d9834e24022d2c2d701c603942d245b5814e0b5a2cfc2d701c603942cf85a58232168601380188b3f247444782d700d609bc12e8265037e018c0d3816b014e077c45781cd0db201445a4456381c60394308801887cb026c05542d785ae21941f2801b04de09741f68563088a130c5938181037e11fc5b38b32869f15b41a781e48ac70e3c1be859f0666006c035884710c221b442e84b90642))) (q (q (ReplayFast.packedGroup 6 0xec5364a238422288a540c077066916f60b68a80824b0c9400f81250b791296010835d042212941f44b9384fa22da3aec75d08b22022130c28b04c20b4a55ec06304222af24bcc28d12f1163608680bc894b16342524b918c322d8407c4b8b83ee296202ec205094201725b7c27d03ee11545318a588a6b0a442ad85348633027418c4b6d84162dba12ec26f0036113412e81c494a70a4c529408d808202325b4c0e316d92cf61b2894e934705f40bb89a2965f2b940934b25854a176252fc775087928a61c1838d0691213621083d485fb213417e41a18342112a4efc2970a6d09861308257044122f608c88bc92530e6c29b485981c22162462c27b01d922f608e81c089070fe424148ab8352069c4ef48a58d32132a43ac3ef07e6088242ecad114b120e613d82790cd108561498214906f0a5c1288536902302f456047fd84c2089a3bac1190ee901ce03980188fab0a9416647d1802e0f523dcc29310e91ed63f187470e5e19f23bac11b030d1a661fb82e48d2b0b0427f82088cdb14741008a5e87970bf41e5835a86df0dbc1b987fc8afb0104021894e8a332b8c42e82748a1b0f2c1e084ec89cb08041efc22309aa0ab21b5c36b06de207a156c9fd11490aa62fe8acf032e0af446242818e5e2b7c52c4277854e0a94368425580ce115c45541ff855e176206dc83701b613c4084810d0f6e0aec169828d052207fc5af81c90f2222f415782550d2d07fe34a86cb0f1e091415781ff0fa109561408577041f2b3c2ec882a83ff072441480dd84aa176206dc3df01b61edc3ba829105a60adc084810d055a083c1d080dd109618042bc82451715037651482550cd9036e084810d055a036c3dd86710d5a1ee43cd87b51231036e086810909ca095c13b825b051a036c04d81e5090e1dd445e8ad307422da430185770a31036e28680db0552037434c87950fae1da40ff81950afa03aa272c2d3056e13943bac2450fad13963ba87d50d9e1e4c1d084e48eeb083c1d08775109628a433687b58c4e160a3bac6010c0615e428cc585164a2e2a107c2450d61037606d88bd0742146410787d501ba1e4a28cc3a10e621cfc272c9291095083e272884b03d6083c30044e5848a1dd2156c6950d961ed43e884e504ab2dec2c140dd874203740ff82ad0a3209542c180f887bf067c15a825b05220a3c14681091072130c1ef87bb0ce21ab43dc88110e6d0f7e41c88bd07be2cbc59e876487bf1e4441d876508aa06541ef82110bc21a5a261c15309852cf60f587950cda20463168810965f1e4c0f58766917b198435388bd0d9d20e641c86950d961ed4552c28111af18b42bb48bd8ad616ba41bcb3d0e41036e06d80dd0cc120462f885ae87bf2a941ef8aa083a7074c540452785960efe59787b6822f045c1df814a89b309f4293427f883a136212ac19504fe09523b1c3c107f2059a28bc5f309250a1e15e815305660e8446b823a841f065414385170b36095410788bc8eaf1d5c40a876708ae20da3abc76308a61d5a3b1c8110ec52e2e140867497030a6c13a4b7f87f211ea5bec2c1075a2dc424e854c92ff0b1c28e80e115c62bcc233897e96f715e41404b71875a0f5418a84a30a990826104823a96df0d6426e4b6d8a3e082c13a4b69959e17f4462428385022b9414145c789c2171a5b3c1190236062203fc12b00fe070a150c2a1054e1f5a597c24b0fe124261608908955b104c1ea48ab955a22ac59742a985521dd4156879496070af40a98b0b0b0a180c29c8ad309ee121c5814b2987d609a4304490b89362ca20ecc1d912152d7e12287d287bf0fd41ef4b49837e0fe45a44b5b82ba077a5a8c20704e904fe1f9813e9693009c09f4b3f87e6070a52bc2af14ad2cf612687b6918b0acc4624b378556176259ac2b705a517e61f784ee8ad717e42b58280966707140e0802d0675139e016802b043d139648c8838894b139c1dd84e4835f09e40d7449f893e1292598c43703212c9e14b8251163f088c018822096170e8415980f881f70acc07d4b019582009c10f491d923a200257dc8950fe121fe4ba87208dff1bfc3e282490e0911f623e887e902311644084ac7862212a41a4447d87ea11f218cc19d063114960ae85250082078a560c21f13fa04f20aac15503c5129e2908b5e8943128425383d494ff032c063801890f3147c43c416583ca077c20d816492170184485407d87320a5403e4a77886e133a47cc357072102e614a80b911f129be5638a5984f20b3252bcacf01ed289e1a48317144d27464fe89d1043d28be189833694531aac3ca89190ee927f610f83fd04450e161c28b048093012406b48598402216243fc22107f221fa0b3c189032200f40b349ef915606ca066c0cd129d143628c8517107d0ac620e850c85530aa415887d693db154c4af8ab893d305ec53f4981855e0ac436845578576155c45a495f893a257a2eac5d50b9d08561348215038125fe2d28a57029d241648287f092f327b41694023852604cc011497584921f4a4b1c3ad0a96152424e831492bf128c128495b852613ac23a853091af13dc46b4953882a0642469c2b30742234c5694921856624824a7c20104710e3e144838e8b231644374494b90b605f44334939852624e24a3cb35087610442a6493d84d206fa49cc13507de088249ac0bd043d24c6208850c8587) (ReplayFast.packedGroup 6 0xf641a884cb06460c7c092844f014608ac1fe813b1139113e38a848704e2099c0f281790f1207442ba432387b212c4243827104ce0c8c05181e5115a05e4035891a86471134138825f038a223419181ab0eb10d46001830306a20ff4227413b82760532227c4b1090e113449984cb12860c7c16d4351800612c4243844d06060874290851f02320f5449984cb063e0bc43fc422b804e001c09e81a507b2000c10e844f111a0c8c1a885d50455113e0138007027a069420283d90006087418f822b0ba6110e2e68a2c85ab000c258844d12a20c7c16a893a876f0d7440542d592a2121c18184cb05aa0ff44b882db86ba202216ac21d06061fe4243800704ce046409883b712462ba40e7878882772bc42e6835080070874003852104e20e3428f82730706099c1bd851b0a3a0464181894d0816257409d800312c20fe423d8463026209fc49b84030832247c0f0896912ca05cc0e789d50de21b9c2e582f50b8a1bac27c814a800704ec0d2894d081625741ee82d5043a001c290838d04e60e0c1bd8119089a168c4b3800312ca110c257840506a217342e585d308ba24dc265817d0c3615a426984e112d21be409a827e8007102c4ae8003097a24da001c13b0232147c290841907aa04d4205895d0b2a168c0d2821d000e10ac2e689370006102448f817903960eca001c967129a2bc44ae83dd05aa146c1f3835d00060b6c38d86f5089e171a2d1c0071396234209dc40b12ba0c0c003825f04da120c4b085a312ce272c09d8b0110c5168e26f85a28907148428d84828b4716544b3894d0a360d7438986df08b21c6a2cac17d126d05d60ba89168aeb22cc4548173114d1456290851b16fd117e003897d0ada227222dc0a9112d114646c856d10f90cc60e786e68607001c1c6837b066615b4198421d85fe087417cc00716ad08ae22184af08bd087610e82ff045504b6437885704e2099c0f0885b02e604b210ec21d06060bfc0038b5710c50876003840b10ce0bfc5ab412d839e1b92003c007043a0604096842107c2217c17c88668263148428f884c825b08740c0800702d214841c6851f06f60464433885b08420f841ea885f07ae0fe41fe812d026221ac43884bd085617342e98af110c60cc418f82db08a2116c27187aa88a3146c40d84e308a21cd227ac4f50b9d0ac628f851d056110a6183886288170464205441d8f92091c3ef440b87e60f6e290851f15590be618188628457241c42f421d800e063c2098119000e063c1f98521124907f627c88f48293147c28e89308073091c3f94007800e00e43b98147860a0c1c4a641178ed61e5c0f487f280730614476818502fe248c08b85950aea051c05388b3007202a459d8892828f061449d817f1246073c0a34117830a05fc491800705fe0ef44b9822d081a24ec0b4874f029622cc0e7834712dd001e003818502d2045c2e2817f124624ec476851f0a3a07f445981cd00721d3c0a48b45080608ac214897283fb06140bf8007127617240b481170b8a248c2908271071a09cc1c1826706f604641a381e112de102c0e7814b03fa08b413f897283fb25bc4a8893b07f20ff44b6897106ba12cc265878a828f270c4b74007822e17140bf8169043a0f6c2e68af1000e051c20485d1114207f447a8521071a09cc1c1837b0232107413f83e107f20ff447488ef11e6053447541fd845a052c0e7834711e1051e003817f11c5001e0038403081207f2003c16902fe045c10e85c50a3e147400381470ba22dcc11582f9083a10a61b2851485f305a408b85c5168a029c45d414782fe05a408b821d07b61734578826704da051c11d81fd08320e341c182f9069107f60bf80270a42147c08c83d50262144c46341478a420e34139838306f6046420e827f07c20fe41fe891b123e249c0a6892c800f001c02a83bc800f029c214816902fe045c10e83db0b9e168c2e28007028e174411688ba828f247c0b484c1048e07f2003c1470a42147c08c88a703a224ac20c83e107aa246c1fc8007124e0c7c48f442984da099c0bf823b00aa1f2217cc2f916a508762e2891711ce10a42e68af10b6225145a2821d12661dce1ff8240843b000401383e71196250c10e85128b6310a42e68af10a420e34139838306f6046420e827f07c20fe41fe8933126e24fc0a68942822f05fc0c281690b96045c49d891708531024215842907ba24cc1f08937096a10644a041178b9616c40bf816907b6045a1f0c5210a3e04641ff83d4829b0f841ae831f05b5045e0c2817f0a420e34139838306f604642e48951022e25cc13f83d707f20ff44b6897106ba0b6c18f895c822f06140bf85c912a20b5449181690a42147c133826d023213dc206822d04761dcc1ea83d707f20ff44b6897109a6235408b896f029a270e0e6834711650536491822d081a05a40a585970b6613ec1af814d11d9045e0e78443022d1dce491822d04e2099c20c81e112de073c3b982f511da053446a45c992461484138838d0a3e09cc1c1826706f609b408c83ff061609fc1ea89730476106411681e112de073c3b943db8a42147c08c83db07fe0f5420c89c287b7148428f811907b60f5420184190b922c5c4ab45c987ba10a21edc3f907fa0f6c2048927125a12f44ff43db8b920f6c4be4b998982259a4e1cb1713862592035c03902e60734204806a972f)) (q (ReplayFast.packedGroup 6 0x50c00383070076137c001826d04be088408d813107ee0cc403183bb05ba1cea0c6c3fb07ea255201dc307023604c44b383fb028d001e0a1803b0852050c0038423000600ec0c6870e8077000c0a184230312001c12f826d058607f401d8b97043e015c01481470e06092c37941fd8286099c13682390006108c0c48007070614741c482b106ce07f439587010e3e13e418389688587000c0a184230312001c12f826d02120b0c01d8b9700ae087c1ed8029080a051c37942c38006108c0c480070706099c28e826d071208e415883670e3e1cac35282c30e0107f628e871104ce09b411c86fd07060e241b381fd0e190f6e28d848087770c1c1ed414982920eec39a84530e710eee22c84550f5105263d6873d08ae1efa0a1c3bb0292050a1edc21112cd050e28d812d0a3a0f6c0a1843305fb1584088855e8287146c28f84070bf20f6c1f883ed078210fc263885b071a050c0bc804b01360bf2203c25f04da21d41edc3db079a297a202c0031186084446e4149877604b413882670292101420a8183008e029c0f284c7087d1016096814904ce09b4202823b877a08ea202c38d0706146c28e84050abe131c31444058a42147c28d851d080a00ec02b811102161584068843108661f42202c10b15dd05261c6838304ce09b420281490472060c0bc8a85087d10161c1838906ce1c2a1ddc8d510ce000c1dd8189007a2d9c0128271071a029c05485ff003202b447643bb90ce00fc53688d486bf042c35e4331880a258216ec00304e2097c0df85c307b9050e138826703c2000c12f81c110be21bc0a1830110c5050e16e835f0352050c198892686bf000c47d835d039e1dfa16ec6db0e960d740a1c16b10ad04b643b803f025a24bc0a1835f05ba0e2431a838306ce046c0988003122625240bb825f04da060c1f78875172e288c37d435f825a24bc08d813106be060c1f68069144a10fa1afc12d125e050c16ec977060e25aa0a1c8f7023604c41eb8003122625240bb83bd0286060c3874143930e000c489894902ee25dc20385cd0b120b7444f80ef11bd04b647b81430006244c4a4817704ce09b409685930b2e16242d983bd130e08ec206822d06be0624380435f8006244c2f4835f09f60eec4f180a9113d04b6001891302ee0ef44c3840d025a1d3c4c28347117d01060cb83eb057a09d4304801b0082113423181c081cb0af40cb82010b4e22c4072825d09ce00642be8b5a836309a412d821e8247048c0d8407380de01ca257c6fb04961c22241c3f902dd118e174801c84530034114420989aa082222fc3690fd511765678b2488b70b042a54451856a16fa1ecc2bb07b1074e4f981d31545113e15b8ae8888701d40df44278aa616a2212c28501d5107e15985d8883317bc0bb816d13d1102e04d81e2834f06b40d38a9086bb000c481835d122110160018063035224da1eec27107b9100e12f8271000606fa1f3c28b033d0f8e0d489d887c30a945c543dd80060702076c285035603b212ac28504a90f66148855305a50f2613e8492876f145c2d643b384022b021bdc2cb02250d46001841e81e70a6c23885308183030407943238aa6036a190c55b08e22bb20cac19503d6178218fc39900ee03ca181c29d01e50be61458a6885b7080415a823885ab0e541d38551076909fe15b8b3884e70e541d183b4845702a40e1421d87560e420b9c1730c310776100829314f1072e597872e82eb07c4587417395ca0b5a0a8c4df115d052e032838e82770f041e4847e825b08b40e7814a824b1dd430b400782fa05d2001c00700060c2c17c400780060f841ff80070a420e34139838304ce0dec1368119081604c413f841910ce215c11d8873045a04b2035c0e70225000e20580030606001c08c806b024a04ec435885f0ada0fe428a8173109204c442d84ad080a054442b413b8276072c0b9845b0276072c0b981190a3e14844bd841907aa0ff44be835d07ba000c181832113ca2bc42e681dd098224fa0eec21d084a1024115892682e7000c18180070a42147c08c856d07f2145409883d5095a100c20c889b128224ac0a8c17302a1072e290851f023225544ab83f9029b10641ea413b80060c0c10e8119096a04ec4aa83f9090604c449981a5123605cc0e783b28277101400184b5043a001c1ee84250b9a2bc44f2813b08be272c228413b843a101400184b507ba10942e68af113ca001c08c83e70002116c2b683f9026222242eb8884824b01ac0018303043a001c29082710a3e099c08c896d12a215b41fc889302620f5449d8321124610644b781e1039e1df417a878506d21e0a035c21d024a04ec0358951014e22cc054893b07c6224a035c14d12ae000c10e81cb123624cc25d83d900d60d1c45641cb800e05e40e58933000612ec10e817d076606ac054888c829b04640a6813107fa087400382d51286260c0ee88b907c602a444e42d5829a000c18f84bb089a0c0c16a84cb05b50b561ae822b800e05e424d8808829b000c18f84bb089a0c0c10e80070a42147c08c822b08320f541fe814d076e24b20a6c40905aa05cc4a1814d15e2110a16ac409063e12ec1ec84f5084d08ae4958941099605cc38a413b80060c0c003885f063e252c38b41258006049442f831f0962121c2268303000e132c4a58714824b000c2588487089a0c0c10e800705aa) (q (ReplayFast.packedGroup 6 0xbfe1528b6e85fb038c53a825c83fb29fc05041df857a065c0ef815d0a360a6c0fe8a7501c62d420fec29b0a360af40cb825d162607f2174c2ef0709069e0d389da831b000c0c642dd857a130a161c003091505be2a7816e80bb0b1402e4299856a2c4212fc25f07b909fe23485da83db0ea451341d185822dc20e7c3ed0ec5003e0078b26839b0a6c4bf418b8582258a0a6c3ab047a1522092c553029a109a040c29b058501060e883d1079a046c08e811f02320104040828d117a06fc226801b039e0494238826b09560b3c31d80a5031627e40e68a86824b0a3408e8119037e01d409241cf823a047c28e82bb04e9049632b811d02320a340df8065117a11341c7860c8103074408e8119010222f4565829b05320a0a040c04103a2047408c8081024a095c0df81cf015209fc0f881ed0eea187213fc63903f21dd430941cf823a04640df8065089a11c408e811905ce18341c78656824b113400d811d023e09ac09281ce84d7146c5c041cf8232047417382dd05260a0a092c47102320474173865708e209aa040c44d008207440408065024a193c1c780750c15049631984710c9607bc0548124810311340e8811d023206fc14d82990526193c30582fd0c7d010602081d10236047408c864d051a0ba413f404183a2046408e82e70082093c17f40418232047417382cb023e1dd402a8007039e0204020829b05050bfe12581cf0c290ba605281be85cf0a6422141d18026184400a824f0c4903ee07d81d115a50b761e883c7023a04640df85b711790b461e683c716ce1dd402a8438858711c445e429f8912234a147c28f0026093c30f40cd857e0332141c65705061832147c65704d7183414186570c1a0a4c1354283866222ba135c11f023208ee0a8822083570e9c0d541d3874e2bda042c2cb0109073e14982c2835715542f340d1822a16aa00bc0990be9004e009877500aa1942009c0150c5e06ac326801302160dcc32a40138eea004c17f80a70236047400b811f01a20fac11d82c10c1e073c0f4863a839f196414f81ce835706ac0e9864c83cb0e6c18141d3823608fc0e941ab8eea029c08d811d023e13dc13583eb04720794283829f057e193432c860f035618ea135c64d03a7091c32441cf90ba2c2a0d5c1e914de14e2040c2dd0c7a092c32340158356005412b8080835b046c08c85bd14c906ae00a82b50c920914322418b890e074c0e881cf13e1005600a818b002e003c08680bb078e0f4c28d84ef080a19120c5c01504be02060078017023e04642c6821e802b003c08e8013023e00540d5829104d609d41be801b003a113404085370a6a0a0c0d6811b0232162c0c5861e85070f341e3843b0bda01543ba41ab85ce06b40d58631051e181c1458623050618aa0d5c2e7035606b608e8013023e0d3c13a41ab85a20b9c17480a9023206ac1f189dd035704640d681ab14c90b9e17387750c3e0a2c1a942e785a6047408f82d104ea046408d858b05cd0cc6198864485d3006c571828b05d20d4e12686448663138c32942e985ce187c147828b0c1a195c17482fd8ad60b5a174c055022219041b9864285cf046c08c81870c3d0b7e2d681318af217cc09842dd848a091c31f42c3801e005c08f8119126909ae06f851b053a2b8a0f2c3cd02360f4c08f8239047e0b0428541bd8a0e15c20b7c46102de152c1ba838115e6096c225416f84ae098c57983790895059618a8546813b140c0e0405d89321532021c153162100b615b828b032e0b74016826b04ba087c16f82e8805b0b0c15b819705162b8c56b8043005a0adc14582dd008606f4112819710f20fd405281e502de077a016cacb026a00b402e40438586169c15b8ad7032e0a2c56e81bf0266010c466809d02c9010e1458197037e0adc16185c107f221e457184a11696010c22742dd832e0b0c14582b705ba222c12e827485bf011402581de85bb0adc161802b11622d620bdc9a3136205ec4cf42c3856e0a2c1698111071a0e0c28d851d150a157a158c2a303d20a02138c5791589099e22c820c829b05342a4423d8a0613f41ea420d84fa298c16641fd832e2bfc0ef8ae1090606fa0e0c3ab0a8906ee14b8532836f128c24e83d4831b06dc0dd827482c30fa426985870bca13ea0a6c41716422bca0a3c4450299050e13e81f90fa904561d0811482631ba416b8065025b1134370411585662b3c2fe80fb0a76020c243871c82030eb418b849d0691028e017810105da00ee1fd8536804300a4173401f80d208f40b04007803e001c08d813107f600ec001826d04be088401087a7080a00cc1c486350706144c1b34021803e001c08d813107f6000c136825f044200ec3d383bd023604c41fd8021042223ca010c00311c1007e01d80070286000c01088ff003e1304031401f800623fc0be8903023604c421585cd15e2028c00f885301522202051c00312060f5c16f835d07ea243c5918062804300ec0a18423000605ec01081910e1d00860a1817b000e046c09883d7007604b428d851d028e063401080a3022a16242e6842b095a0bf2051c14302f600ec003811b0262108c0a3818d025a000c10683db0802250c0e0842b10061734262858914520d4c051889c83832e644a1418d800609c412f895912660fd40c681a903821d420a3c00304be09b426f821104421e9a01dc143028e) (ReplayFast.packedGroup 6 0x2c442df81c50a9907b60cb82c50536004c05280930b3e2b842518415085207b40af82fc826b04d411d458b893a06b40db823d07b906660cc8a7c8b1309543c840678e8a019c33d43d1854a0f422c3c7a103260a5c2a2415182a213121c6c2a70aee15e41c688ce82070474081411b89d2046a2bac19b023115b608e854c842b08545994503853611d41f7853689ff09ec248c3a107f5081e0cb82bd040d0fe6094815914e60624054841101e22b72045c231011505962a7816f0a060f040b2431b89fe047408d831a82cb12440b243219656089a079c16f064211c407980d907f204720d8c29b040223040d843f987de13420a3c24b0ce501ee005800900f6051a132c3f90441079e04d815303cd06c610082c1108e046428281591621055e03a812915ba06c40cc8283009a055c539415582aa2ca400782648a7314e4399425b84d2096c111453980861b8a16ec19705b9048e0fa81228523025402780aa833f156c148819e86d714e41b540ed8b5603b452c456b854e0a9436145698eb6206c5b78818892b026c24d8b950586078a129c45703ee094a1f5c0550155094e13c828104a60faa0aac49502a9151e1538b8a8a8b0af45a1453b854e1b5a1e7c2bd01be026c0de8013079d04ee1cd8a9f0276140a13ac51b01be0a7415e820104ea0674253815f02ba04641418a68895f026c4854485895e093424244bd8136004a236c48b00310fae397806713dd0eee236886c838b106c023413781fe10a40e281c303362d1c09b8040802b0fe400a40cf9586033a10cc4bf097905360a68ab884270864109435d856a0eea0bfc17f06b90d4e0cb83ea85870d341614043857a010a0c2c18506a5039614980e48a2f024428b453985de0dba299c2470f99145e05281468a2b091c3e443778a9e05bc14b850302320ddc298846b023608f4441451381220062281c297023214ca133c2a304cd13f612386b2879f146c2b28a9f0c6e0fd423f83cf088e274a133c1e904cd13e6151844383d2296218dc29709d614c20d0c31b0341051e14181e4819f2d340a34027851a08041dd88c1168e033c22185be8047009c01281b1004512ae25589b289ef0ea44848695036d1166020842908b113d60cd888e829b0aec0a644ef8a0e0a6210ec51d043913861f68b3e891b0eac4844441878a1102064c0fd091902d606480b4891b1234209818e891b063c246818689bb160416b44b7952612f455784b7156912f625984bd156113560718b088993279c0e144c58252221c56e44c394ce2c12255c1711355128e0e283f9037d128618289b4893f053c2d284fd036d027e245809e891f0a4c42a427f8a7a09fa164c235059109fe13f823c80bb0eac02e448d87e610e2245c0e311f111660cd81c4870f11641c387c6887b10f43624459870e1162244c0cf01920062241c12915951166125879c889f091c3ed444b8f461fd427187e88887142428085e28427000c10940c186ee0d5c06041c78336071a135c35509b9081e103826a887b138c357422583622944112443182522b740e18529110d10ae56f88c4809302cc024442988ea119c020442781a20b32211c7b309c6207a20cc24b0f65105628f8b1286b70d6c56d44078dc2299c58342ab85562e42202c2c10aaa22d21b9c08306e510061498129040208ea1fdc2a703e22b2442543e98c4e0f8a143c201050d03b62bb85f101da0b5a1adc01106b50f8e2c18b0a829b12740a643dd86aa220a0b7c48d02dd0176283805c85d30ba45c6409d892202721edc3ad0249028e14e839b0146079401986d905da0fdc19843d7875e026456c43d58aa213c21e9c0d107c10f460f882cc879b15dc07543c788a60b5a1ddc28b1685078615e815303c209a4143438d959e17f407d4389970e2c321c3c245048e1e8a1c2c0450bd10e0e1ca8536834f22ac0d343818f6e2084271883a862b05b45a24303857a2c6a092c2bb05220e5c09242fd858a2ba2106c4530419077e0bf83028027004c0ef42d180260bf2092c01302490536009814c83fb004c0fe4165802605920dbc013036d08f6009823c828f004c0a340e580260392039c01300e50ae600989d6851f004c41b42838026228a132c01314fd074600981d084a3004c5be422b802612820f6c013093d06b6009895e834b004c0f6418b8026123a0bbc01313d9047e009818a813f004c04f411d80260c5208dc013070d0466009825081ff004c53a408d80260232020c01307a900660098018802b063409e4013879a0f1c08d8013023210640b4804108761324009811d0232093c126864d0c8a2b2c00a40418026046c08c804102e205dc52d408182e205dc4ce4041835a004e13282d1051e010430f8013023a047c08980e10102069413580ff147d069616881a50505020614782d102260204115856681030384147861f0026047408f8081057209aa115c61f0026046c08c8189030e132411542658c3e046c08c826507010b4630f8013023a0464173428f8c3e004c147808105a10a3e088828f0c99069630f811d00262b7408d811904c9010630f8013034a01021c0c11d02322de400a428f821e0a3a1bcc07712290dce24b88da86bb00f401383fd06a108be119822f04e902d610380b486a70fcc209830d08790b0e02582c2869f137c2c84331853a24a206bc00d0012035a181c0270b71))))) (q (q (q (ReplayFast.packedGroup 6 0x24e0058069004e01ac43f810d053604a4218822500e2024c10180bc812710c4094884714a613a4275819b008201ee054895314e501a601380690dfd01d64ad812905362bcc29885a10bbe0dd41be84e91182152c2a48417008101a6005806b00d2044c094807503ca01ec54f8637016e0b9c2338119168e0134049406980d2044a049c15b14e501a6005806b00ea10c2013c09d07b21b34035800b0536024c08683e7014201a427585290ab6048c28d8697018204cc4e580270e421e440f78834804f0ad441a883d012a20ac46480b5004d030600581c3018202a42bb817b0c5a1c92060c00b03860194074406984020be458f8b2b017a0b6c228801100d1028610083f914a615d442340938a36004c2d3809305a1027604e8112812f11c404b8482813b01ac00581571209025e0cd826308e224040948071091e221c595811902b2253a035c3bf02121edc5af800b077e01ac0f682b7032e004c04982d10536081c41e8415026e057c49086cc80d7030400583bf05360ad4035855b05a501ae1df81090f6e025c1df810d0f221b3441a883d0d2e01ac56a409780160efc2a980f301b501ae5bd8600809301e42da400b8016027429a8afb0016012414b809d072e11bc28d806b012e0492035c00b013a14d403581250092002c06c8696812f21642fa80a5012e28ba04ec7650092002c05081090ab60f9c086809d02021b3204ec049001603ec04e883c81f70124050800b0ab604341f381090d9a1a5c2128b61027502863f88afb01f6028402482970016146c42c81250bea025c43481d908c21332092c82106d220aa07dcafb014203ec005810501c2012414b851b04020afc42c81250f22025c253819d02aa2412092c2a703d2059440940fb8016153c41e40a181421fc206cc0d9066211ac092850107b9036627584e90249028e300858301f5028657d811301420124005879104ea126c20540a18016012406c8277088616b42bc80a101462412092c18b05f6145c0d240a38146002c48e8055086e0c3a047c08f165902162458072809304940248737048a1cfa024c049021205340a283d902de19c435680850f7505be122814d824a1f4a0a2c10d009304940a2824b024a01220a2ca550f410496005819f077d026604c89ce8017002c41a4123840221d421d856f08220a6200bc7950fae0514392400b802e042400540178eca005c3664085810a2462080c7d31232160c2bc80a081831f4c12287b6802f002c08680170c5a15dc050c4250d2d005e00b883c812b107c56681a280bf235c212400b80161fc200bc765002e025402f80a10aa60eac092810d052e05dc278814d0a62073c06085891025030633a82490cc9028604a83db012a017c00b82bb0aa60a5c1d68ab902ee152424e85310a2211fa04acafb00bf0f6402f406780220024408405f80ce002c35c80170326025402f87790fd619ec15785d9010b160c2bc842480cf002c3f084570016017c33d8067050a1cbc12a857b0ef216740f381b30e09017e00580170fce0a5c100845f091a06b42c582650661005e00b832300d5005e191800b002e0e5c28d867b01be0a7403b831f075a0c441c48332802f002c00b83230e89005e0058017010a017c191804880bf002c02f808586461e8202fc32301ce1f8422b80670e5e09542bd87790b3a079c0918704809309143e240178d2e002c08687f0801720d43b2800b002e0124150816f171609c42d6404980be0e5c00b81af0a36012404c810080930b1c024405f8182005e0d7808510260e5c00b80970bea0ebc05083110692032c063807315b60c6458282e303f9005e0d7808510260e5c00b82bf01320ebc4e783110692032c0638073019e2e3200bc1af07620214005881301c2149c14b866d0a360e5c070831304020a5c15f8099139e005c1a480c71712017c5828b41044506be005837a80930ebc02441a3907a0e743c8404981c20c4404c89cf00920e4204ac29707560e5c28d83110202122c048809500e600645c683330c0a00cc23280350b1608f40e0854d0a521ff2080c3ab072e146c1888b750916040417d8073066e18140db823d06aa0e2c10e4193875a026c563413b8fa62cdc415400b8eca002c0c981050d9a0e6c14e831f0276041413b8b8b0b562b3c2ec8b0b1059064e0428193020a1afa0c9c00b010a205c153827905960e841f0824707f616ac3e58787159e17641e7880c8017002c44a413b80ee0ba2060c085048e1f2a005c13b035e06f414e8193035e141c1d580770736037c28d800b0cda0c4c1c883550181002e0d78507091a0eac14e819300ee0b041cd80df0a36002c20a80c18c0a0942005c0df062611241c881a3001603020d7c2a507c2083c2d54193810a204a0b7c2470ce905961408696810b20d43b2808504a61a5c09dc1050d9902161658afb106a1d9404281650596159412582a5063a094c5c585ab159e176409d83cf0d2d04ee15e87b10d1a0a5c100813a82cb0a943b28279171616ac56785d902ca0bbc48e416582ca1e3209dc0df094e04ea042c835010a1d9414e80df04960a9422b81f7171616ac2d68acf0b3617643db866d032606bc090882b091a06b44434165905a1244414409d8a9e02741bb40d982de153c0b280d90a0a0c6a162c095003106ce2c781f50a36048c2c381b28477066c47e41c58582) (ReplayFast.packedGroup 6 0x15dc1c3817b013e074c31687c282f71f04225827d063605ec085812500fe074c3e182a9079905ee3e0844b06361dc40bf87bd03e20a8c0ba820d02f505fe225831b021604943b887c104fa10143e1838d0c3105ee16f87aa813f0c6c04f80d3821e19ca04fc77108961cec0f4877105462e4c3e0407f88962b142bf85fb0af216b42bb8acf0f820c6c3de824f02ea0f1c2d78173048e034c3b887ab0e7611343ce835300fe097c04f8423164a042c357409f86360e4c04f415f82e62012069c0d30e51022e088808a82bb078422a819a8117022c0ae80bd817a09340d6415d8212085c0f38b0302c904f654b84b11531048e1ca800a81a71c6427186fa817b07641268202814309ac5b680d2811f0e4c188812281170a2c08683e70222002c04580bd05321144021808f03ae028426f89cb081e06bc0bd80251655023e05e829902be023c22840bd822200b405e823703ea0782050c15d0402088416c80a0817b022c088800b02120f9c100828b005a0af44a780bd02fe14f40e0842d0dba08a4110855f0a7a131c285818f078a04f20e0c2bd167905fe10081090116023c05ec4170a1214945a7408b8516022c088800b09c9022e145808701160a64228815d02be118c1ae81d7011f044400582010a4a0a2c016808f0116021c11184e508c60a64181835d02fe27440ea80aa811f044400582010a4a0424086828b057a023c5a7848909ce2c7c0188025003a137c1b28299060606bc0bd8875015601040ea80bc835f070445781ae83eb0444100810d05160ccc0fa81b302e622bc22684df04422c7c24a41f584021824088802d057a002c145819b035a07d422a88e51476129c23e433382220b9600582be84ef2c64452414d88820534172806880770b9434c803a8183030434f4001881a0002102c205048a09da142c24b048e0a12198c079015616ec1858160843f081c087867c81bb087c35a879f01ba1f92189c313049e1c9a189c3130e0d0c8e127866709fe1caa107c20f0fc50c4e12787f28593150416442e988ee0b842fb420f88a605ca03ec27d041d01d603e8074858f089438442af858215b214ac3950a05089e2ee822707ee0dfa136c93916ed099e12782490f8d089612782470e01087e3bb82af0d69083e1db8142838f0a6c23381c683770e540dd41e581fe13820cfc19f03ca07c4163419f83d607dc0cf41538216054c0f1c2cb00b9055e084805c82a70424107411f8266132206fc10f0cd5032e00581fc818f047c3af40b987ea0882046c39315f9022e1368003043d01761748313040e092c10180cb040e092c10182e9018e0c4c0f0805d095e06740f0800b040e13e42d6857904490176103800b057e080406f80b9052a041410b815700ba099c0ce405d840212640a986090086017404581e3011a27f2133c4f904ce16ac14e837314ad055e1038165050e067427c862d0b55031e0cd82070496080c174831300160afc06581e1018e0bfc10b40cb80160afc100884702ae137c45781b2818f092c10183d700160afc0cd80cb018e0c8c0f0845502e604140d9432380160afc07f815702a206ca190c437031d0c560058566844b0afc30c81b28433086425b84b909822afa10ac199044a08541e3821c8347068c22981a684b30bc421d422d84b224f20b0c079066a241c0354001845a134c0b084fb000217ac2cc8314863f0e7c5c8401786d6005a005c36b00150c6e1b5838081b70dac06d431986d61d5a189c36b15f50bf61b5897485d30dac48242e786d62602163c36b0e610b161b58792857f0dac41d42a186d6205214ec36b10250a161b5879a84ef0dac3e2427586d61f4a132c36b0d8d095e1b5868c847b0dac416422586d6198210ec36b0d7d086e1b586b0842f0dac366421586d61b2a107c36b0fb9081e1b587f0840b0dac3d0420386d61eda0fec36b0ecd07b61b586a683cb0dac3a241e186d61d920ecc36b0ded073e1b586ec839b0dac35141c186d61c8a0d9c36b0d2d06c61b58724835f0dac33241ad86d61c820d3c36b0f0d068e1b5878e833f0dac3bc419d86d61e420cdc36b106906661b586ce83170dac368417786d6205a0b7c36b107d05961b5883c82b70dac3ca415586d61da20a7c36b100105362208ae68203141c0804033963a00cc20340418a3e1484020414584ae0ee209dc36b0d8e1b441ce86aa826f2b7c1f0412780f21b82092c43d0da9048e1d28390823f1d7422a84530ea904062448366800b029c00240fb80da0b12079c28b02450386134821481b30dbc48e409980e20262036c06d0331035e0d38062819f2b4c24381e0819b033c04440c18d0a049c33440bd8436085a05bcad107c1028e039801c813f0ea4188809e814308042a28003044102761458b348133065c1498572812f14741d68b84812b0a5418f4093892e133a03dc5ad01462c3a03ac39906f201dc261406b80f2070a00fc01f05b501a603484a1137101a61808307136d009e029804f0031002e0138109120a01ac034800b004e01d457d812901c20a6c28d8201057e216446088470232056406680f114e2062203ac95b0252041414d8075058e07340a78099023e127c29681b701ae081419040698016009c0358afb020a038415f81b1012e1592013c00b00d601a4049807b004e21fa03dc29b02520b4c130897904c613a456e807b0851)) (q (ReplayFast.packedGroup 6 0x4e182801281670db400940b1860e004a000c16d0001026e1d581008133015419040918376002a044c12313bd01c603882570216197a038c105021e0992030c6c9105e1fb43b0883307a60182034c3a117210186347876104a6203a028c40d00b50136180801280970dc40094049855609d201bc393066d00d601a83ff05da000c01a834d00920ffc12080ab00960b0c039832f006e01341a18b6a809b02c40598988806f00ec01b40498136012201dc219096e00ec09e404980060ffc01a82c3069a1774024804d0482012c1a28091003202c44c4404d84820e4c19583470996066c10c8994809303f42ee8003006a0d341ff824105860124026805101660d1c08c808f0656132c0cd82191315014601a804b0a25013e1b08363064d013601a83ff000602b415c8061045e084c06181408093076c11980fc807712dc25a84bb153900de265871d03350046077898e801f014402680188013048c0088071001e002400583a50256070c29483b4801f002c008807100120a6c091800f009204ac0e1803b05de08b41138111029e092c011c0df0fd9003e005801100e2002414d812b037e01440878037110e02fa004c00f00160444242801100120a6c0278899001601c408889f7026606fc11680cf04da03c2007c01100e2008c024800b0222048c242813300d208b40e382f1001d008e008800b0222008c2424069853600ec034404f80e20264570819716920f92013c34b0025004605a82f105de002c1d282d502460ed400880fb015602d402a806d004e013c085825d022227dc14d851b019a14dc23a8089085209641c88b6d0416143c19e84bd02c604245b6820b021e0634164831301ba03840be80fe81c328dc25a8a3c81bb293452384b91471033612e829b0a3614a40e1814501c20ff419d84e90f7102d6005810f002203ec0668b2b00da02ac0a9804d003203741d28123076a04442188387016a04b2066c06d002203ec0558153009a006400583a502460ed416a8111021e27dc14d8431017e041c1c38537097a03345154153802203ec5aa80aa81bb004407d80ab007e002c1d28011024603ec05580dd076a10c402b4089811200fc1ac801881bb002c00880fb021e02fc055810b022201b42428387009a12f400c80b5029e092c06e83690fd9053e3d783690f65041e29481c3028a0ff40ef84f304120e1a044c0cd0456022207dc0a7020e03ec0a1c30f00d301a400940fb8826004427080fb04ba048c14d851b08b20d641a2412d8d160da4347411981660d12084c1890442121207fc6a50dde0c8c38440af84b61462008c0ff00160a6c0088383020e27dc05480af05e20c3c58a8109023204a418b84f510a1042617982d10246140c005829b07060e9408889f709e6135c19e814d1322262c25c84b3142d03fe00581230022041c1d2806d021e146c05480af05e20bcc168801901620e4418b828f017d02be00589f70246004c084850300d1004605480ff0016004423a810700da27dc08482f3003202bc0964109802603d40344011802203fe00583a502460ed2008c00b13ee041c23a801101fe0bcc00980f5015201a207ac41308710046005804908ea154429481b913ee0a6c008814301ea10a41788013015204220a1c2ef028505363de824b0fe503d65b68b6901ea08d42874143816a004c05480a500d205342958b6d034904b60058475021e27dc294830f04b2211c05f41098bd201a2083c049020e11d417641078536002c02489bf0705039e1f380da81bf0da43f440d184ea091410140cf84ce0b1a03ec1090216017203dc4890369004e03d87fb029e004c3a881530d7a01f440380cf0fbe043c12386830f92092c158824f0f4e1e04143870e80f7004c3a881530d7a01f440380cf01a21f7a009c07d100e054c35e83a1019e1f7c0a7810f0d0609ec009878107f6200c4fb880501be01ea009c0cf0fbe039c04d880500261452073c07d100e054c35e814f021e0fa434140df829e043c34180cf04e21f7a067c111029d01f60a7810f0d0601f416a880480fb053c067807d06bd033e3a880cf1006037c0e587fa81bf06ac0a740cf829e054c35e80cf028501f60a781110fbe039c401807d025a1ffc06f8161166e113426e40e7829e04440e985550f02189c2c181ff02be1ffa03ec7df054a1fec0e587510a46039c229807d041a041c38781f100ca1e040a882dd048504b60a7812d028704443ef412d8596053c0a986bd025a1d440688807028620142a8815f839210720a1c0d1100e0a940a78b6f0356200a096c14f021e0584341844d08f2057a068c2a5029e09e4068870f03e6109a068c14f063a0b2c3fd824b083a1e9c143878101a213e2092c10b0015037e3e4815301bd033e152827d024a033c166412585fe16b42bc85f30dd20f2416b8065025a1d22067c2ff03f21b6c0f8872d024a180412387c901be033c0de875281bf1af4003814302f605d41f0824b01be1d4408780e50cdd05ee2d58acf164a043c3404143854a2dbc12581250b0616b459281430e9a1e94200870c824b09f43104107900a0e3c341401f84020ad400f40d383460b12043c28b010d027e2ac827280ff0c6c088809f063601fc0bd81070ce5027e03f831b024a027c069407f80fe044418d407f8636043c03f867282f70c6c04f810b0249027e225831b158a) (ReplayFast.packedGroup 6 0x712040c075005a03c40bc82da80ef07bc518407580da011c001801f0016213c05484c5018a2402036c049005a011c1498003001601e40368add025224041318075109e0b4c00784c5121a2d8c228850d02cd01b60368075808e01e40248119012a01d4148828280db03c4023807904ba00b41498003003e066c00583e704020ad42af88c1075a071429e811d08ee00ea024c06d008d00b6023802d00b9011e024801f0016157c023815701fe044c04e80da8093011c001801f001612a40c983c3004d011e042810d003e066c005819f062a046408d80770732000c00f8a9b0336002c1bc8b05152a2bac25a8aa28007000c02380808007000c082804780ba0124086808b03660b940a8804700ca0d3a045c10d010b06cc00f800b057e042c0b94003800601240c0800b010a080402e810d051606cc11084df115e0afa042c05d0103043400580030092060c05f831b0902264a024c0f1003e017407980bc800310fc00084388007000c00f80490002015407a4049803e000c186843e8007000c02e403182ae0b9c07b8b0b01060cc40bb402b803e066c0ab81cd039e0a7c0d84005803e066c0ab800b033205bc14f82c48007043400f8003056e0aec16782e50062061c090800514e6036a002c1b3003e066c0ab80dd0339000e002810d0366055c0d68001030e000c040808b010a1a540158129051604bc2778299129e04ac5b2811d0a7e021c0d0887b062e09bc1a4857d057202bc4c584df115e0122043c44d088e006c336402b810200140d680850d2a0004043828d005609440e8823b0462113400d88c08057021c1468081021a00140d68187000608e4134802b1311021e0408005035a061c042800115f203644c4815709ee08a2042c01f0016157c073408181a2002c15f810d000a06b40c381290366007c0ae8172800b007c005816909560014167855f07e6251c5bb83ab05fa007c0ab80f3047e08a409f4049803e066c00580cb03d60b12002c0810092001202fc01f0016034a024c16d1349007e042816502ae007c10b40478ac61134083401f80ba02cc1d0801f00920b9200fc1570016007c042805d021a06cc023819902de017c065404780ba04340d981570c4e011c1f18216808f02140b2401f810a02ec00580f900ba04340d9801f08020afa00fc10d0016011c5ae82d1056a0804149801f010e03bc58f83bb09da14340b18208808f0ad41008293008d03e60f1808b040d011e17c82ad07be07742868209008e1142043cb2b056a080414982f9010e0ab40ee89fd0a1a0d4410440bb80ba05940868157042e06cc5528202806312ac0d6402b89aa02ec018802b045903660c3818f00622be206bc3950ab20ed2060c55501b20a945b78b250a461d8406084a90ae2064c17783c3019200ea060c2a50a461ccc0f8817501ae030206cc583159e16ac1f086270cd1035e15285ad02622dbc33440c9887e000457340c790c202c443240b7854a02dc07c40b3821a06ca04dc09b009a004c547409b951202c4545408985660c7a042c55700b901ae1968084804f132c01d819a800310cc1f783ed07e6009c000806b01b20fc404680890a5e018c55d8abd035202cc2b1814d0f82114c3d540898a5e09844bc8abb157a0522035c001004e2a52000c08901b20fbc1f6806b004e0fcc1f88433086a018c046809b000226ec08081a901671d6c3b584530ed90006046806300d6060c0598001156d02ce06380a901ad000654180b3000229241de8138813704cc0968089086610d417d806d14f60794064800d013504b6096813381521382096c027086a0f04535899881b310d406c4089827a0444044802707e60fc41f683ef08661584291816900c62aa42528ab6811310d41f88133027a0fb4046808900962094229880a81130fb41f8813d011a0fbc219843501120a542ae804b025a092c3d7413d8866002c2af41338866066c1f683ef02661ef404481110ac104ce21983ef07da0fc41f980270336018c046821110322aac19289bd01522782063c04b018d042e0ae82be816b012c29980b480d715442974027886a10cc4f583f307e20fb42198133004e0cd4540806b00ca042c0d9815d071d042e1f6802707e20232013c133086a009c14e813d08aa12fc3ad810f09c21a14032810b05121b040a087e3112223120a0c435004e044414e413d886a009c14e813307e20fb409e875b021e13840a58684827b009c14e8111004e1f8c0fb804d151904ce1998435004e0fcc1f883ed0266002c0ab87f50542066419a8a8100d60a9403281b303fa10ac5c54133886a009c1f883ed07de023403e813d0fc60234087881b001214bc2a888390ad60b3409985aa827b0fb41f8808d086a009c3f181f70eb6002440d413580aa2cc2099c81d0c5a1b02060c839059a16b42f980c102660a042b441338ed61d6c1e4876c825b1fcc3a384570fc501a641388250d160a9c034412b87ce044a08dc11b0335048e149813482370c641e1819f1541046603e8112821300d40a1410782960542082c2850409024608d8090820326bc02689ac800b267c08082ef00090406031804d016229740fd8a6081ff043402e40fb8682135a078c2fd0359035606a8229169e0eca070c21b0492073204dc357013503760ca8155053e07b2066c23d031607fc0ad40c38012158205ac04b0fd1))) (q (q (ReplayFast.packedGroup 6 0x1400a800b0cf200bc344807d0cba010404a86688053005410f400b8016008e177800080170084005836900e1002e0108005012a19a40058021005e0014011802916162b3c2d585470d3500a6002869d00821a4a011c2a5000a01dc34d8b6f00821a42005c02100020234170801f002a001403e865b008e0c445c680a50692121c17988d3005201cc005867e8043007c5c6808d00420ca4037800105c20b8c00f8015005a008a010c02f002a01f401b80210d8a0da456285790b5a011400c86c9171600f406186a8804300dc01780210087092c3de827b002a210c1898039050e2b141c687968043093c000808d012a010c02a83090041010e3718137158900de123824b049e00bc002807d005601dc036804b006e0da420c882f0d921c7c41880490f9d00de017824f049601dc56285790b5a001403e803709fa1b4c05c86d50d4a1abc283845502ea100429c4037805e01dc56285790b5a09ec00a87d5006e0c4c0a68039108210042838043022d00de1258077158a15e42d6827b0faa0a9428e8b8b03e200dc227876d009b1e6407287c0806f000404682e100ee00ac0368005016622bc03c827f00fe054401b82248097001403e86c510461c643e687af104a012620080b2806f000404682e3003e01e401b8b8f00f5011603e86d2805f0234000804909961344018830b05de01f401a8045090e000400e8015000a0d1c055806500f200bc025824f00421c7a025c0050002007403e85d911a62b3c001884501da1dba024c30900010116000801d002a0acc15287f68017007c005809680830e7c05b403f808e03ec050400d80020c3401f800d000a00040298b2b143900360008053000a00fc59580a914160c2c5098a21001a272201cc0390fb100fe5258041007e2914185899a8083010401f8a4503f6266a020c0b1149d00fe4cd8a3f000202a44e6830d001a293a01dc015000200ec267812500ba033c2428201000a004414b84170836019c06a823e807b0124036403b886e10bc0088484806b005435d8001049e1a9402a84370132042409a40338f6a1fdc46b86ba805f19f407485770fda2b3c003402d80920bd417b804108d900a607180a2804b206c342881d0d8202244074021806a050a00ec557005a125c0458a77019d0066152853a802709ec13e869e80230244057400d89820ce2003c7f7083e1aea001c66311a61a82000c003000200a401080a90109000e00080030156001c01789c105d6268403a83c5018e023c1ad8329008e0bec0354003814a011400e83470002011c19f80330006007c02f8085001a001c1c883cb009e2622001c001163209dc34c803b13d5000600080030286004402680b1014e27d2008c0b50285000e041800301560044026898d01de265a001c04b002600645038003030a018a001c019007a000c0b5804b002600f450d840d09b602a44e340038006032200cc0130096024a009c04b007a0094000809b007e015c0b48069077a02b400c805900b6004c0288ab280b7009401f80ad0032016402b8169007a2a9c204805a80d3012c520804b0002004c523404b8002012c01280b1009a02f2025c03d009a27ec50280a9077a05c44e28a11081a136a01ec083007a012c034804d000a28040128b2b146501a60258005140600945958a34809726a402689a6807b000c01e804b028500f603480b1009a000c01e804b141d00f6012803d017b290c0028b2a80d3004403480b5800a024c01280b500262cac52340b5804a2cac5204093941a004c50a40698006012a008c0ab00222662000c41300060002025c421000100f601e8b828007000c054804a8007000c002841300d217a45358b5d1311012e001804b015601a4385404b800601a41c24003808e000c049802d0095024e02380030126012a034c069005a027c0254069813e01a40e4804a80d3005405a404b809601a203fc24b00fd02ee3fa87470cfa072c3f14069800a01f400a86c500d21fa205cc66302e61b5201ac18f006a0642001c0d7000502ce0608002811b023400140af95ea000a030c061000500de01b8002813f027c001408f811e000a04ec2e90005025609380028117101400140338066000a043c3d500050216203800281030454001407785aa000a03ac71d000501b62f3800280bf1b84001405d93ee000a024c3a30005011e1d2800280631564001402d8aaa000a015c3a70005009e2a88002803f0e4c00140178006116c2228102802b0444001400f80061c7418480a5160d002e1ac81b6800b043c001c05d021a0014001801f0336002c05f84810636287c50484c11431001602e8015003e002c002855f07cd00160868015005a001400781b300da00b400f819b02ae002c2c185850be6180c1e38215034e2b540bb400f802a00b4002810d0366011c00f819b0062041c015800f01fa009c585815b002e01da018c06d005a011c00f819b02ae113402f845300620872007c015005a003c08680050366189c3008583010201d40368049008e0a4c00f800b0402122409184e7023d020600f819b02ae04ec58580cc80eb00b400286270b06009c5858164801f01240238293000604a4427890d001d009e0ab80e0802b01d4078808100ea0aec0ab802d00060f9c042848d0452009c100806d008e0a4c00f800b089a021c00d847b002a02e2042c5430a7a) (ReplayFast.packedGroup 4 0x5400787f5005e002a007c00105de00240058003002a01dc0078743084a15dc00180150fde01f404086b6801f000c00a80de801b005433e400b800a005433e80038016000c237800f089a0014011800d008e13642f8845d0d1d000e0078003002f001434d400f8006003c00b800b08de01f402186d2802f002c2378473002a00ac01380170071003e005844d00fa008c007803502e600664188013964a09c42c1400f8046000c010400d800a1a7a001c01b007a002c226807d0032010403c80030806004a001c00b089a00f403e8001003600640208015095a1584006824f000a051c3338003109e121c007401b8002091c127803d0016113400d801f000a01f428e802b008e0a94020807908d2027400981470cce19dc262820107d60b04157811d09da15f401f85be8027011c1528041000a004c123824b158a05cc2bc80370b5a0f42023c00500fa02e2020c005002601043348b6f0d3d010645b817303ee1db201ec077048e092c1278009000a20e403e8019007a0b342d585ad0af203ac331862d0d4100f603e81f703e21aa4371876f0e761d041438732806f01343ed402f801611340b9402d906209ec075857f0bf6091c2d7871f0f9e10043b0402184f601f436980eb0aee2b3c592882e80170014010800b005a008c343402d8042)) (q (ReplayFast.packedGroup 3 0x3c003800b0006001400980230d0a1a3c1e485811649004e0038005001e002c00983e10cd2002434f40138046002c2d58acf164a001c002868e801f005c003c007001e00543f94007801e000c00a800500fa00043f1801301761d1c3da82550aee1dec5678087000e0bbc0304013800600540078009041e1fd2007c023001e006c00f800b0026002400a800500fa018200fc00f00ee006e00582a5049e006418f802d0831003e00082ef0041002e005807d0069002e022807d002a1aec03e800f00062b142bf85fb04f6006c007800300fa1b5436080090015006e24986c0801f001403e86628017094c35440038006) (q (ReplayFast.packedGroup 2 0x2400580190396091c127876108321c7c20087ce801b003c0048001000e002c04f8031001a15dc5678b25048e106401d87cf01320564008400f800a1a2c1b480230d1d00365628009804600a40008007003a002c0018015000a01f43fb87ed083e00cc2c180090af218643fa4007800a003c003800c801f) (ReplayFast.packedGroup 1 0x460024006800f00160a9400c831f001e003403e800500060004003801d004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17699 : (runProg 6 (evenMask 217) (s17699,get4 s17699 0) p17699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u11 := (R u44 (R u28 (R u12 Z575 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z581 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z584 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z585 12) 28) 44)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s17699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5780 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),(R Z7217 u10 10),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2574,Z3882⟩,⟨⟨Z298,Z6048,Z298,Z298⟩,⟨(R u29 Z1506 29),(R (R Z7577 u64 64) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2784,Z5151⟩,⟨⟨(R u80 Z757 80),Z6362,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u44 Z1829 44),Z3041,(R (R Z5360 u60 60) u124 124)⟩,⟨⟨Z1019,Z6684,Z1019,Z1019⟩,(R u109 Z2319 109),Z3460,(R (R Z5548 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1355 u92 92),(R (R Z7282 u10 10) u64 64),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 (R u99 Z2617 99) 113),Z4314⟩,⟨⟨(R u103 Z346 103),(R Z6108 u11 11),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1554 29),(R (R Z7681 u64 64) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u103 Z2829 103),(R (R Z5191 u60 60) u124 124)⟩,⟨⟨Z883,Z6426,Z883,Z883⟩,Z1937,(R u109 (R u93 Z3151 93) 109),(R (R Z5409 u60 60) u124 124)⟩,⟨⟨(R u93 Z1088 93),(R (R Z6798 u4 4) u104 104),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 Z2398 45),Z3546,Z5603⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5869 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1411 u92 92),(R (R Z7354 u11 11) u104 104),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R Z2680 u124 124),Z4430⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z6178 u10 10),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1592 93),Z7835,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2859,(R (R Z5282 u60 60) u124 124)⟩,⟨⟨Z934,(R Z6480 u88 88),Z934,Z934⟩,(R u103 Z2019 103),Z3244,(R (R Z5451 u60 60) u124 124)⟩,⟨⟨(R Z1143 u88 88),Z6887,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u113 Z2506 113),Z3756,(R (R Z5650 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5998 u4 4) u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1489 93),(R Z7506 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2762,Z5068⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6240 u11 11),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1750,Z2953,Z5323⟩,⟨⟨Z983,(R Z6612 u104 104),Z983,Z983⟩,(R u99 Z2230 99),(R Z3312 u124 124),(R (R Z5496 u60 60) u124 124)⟩,⟨⟨(R Z1196 u88 88),(R Z7013 u104 104),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u49 Z2527 49),Z3830,Z5720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5798 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1293 93),(R (R Z7235 u10 10) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2579 49),Z4134⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z6056 u88 88),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1510 29),(R (R Z7644 u88 88) u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2796,(R Z5174 u106 106)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6378,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u99 Z1847 99),Z3045,(R (R Z5370 u60 60) u124 124)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z6748 u4 4) u10 10) u11 11),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u109 Z2323 109),Z3489,Z5555⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5853,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1359 u92 92),(R Z7310 u11 11),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R Z2652 u60 60),Z4334⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z6124 u88 88),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1564 29),(R Z7743 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u103 Z2833 103),(R (R Z5219 u60 60) u124 124)⟩,⟨⟨Z920,Z6434,Z920,Z920⟩,Z1957,Z3195,(R (R Z5415 u60 60) u124 124)⟩,⟨⟨Z1108,(R (R Z6810 u4 4) u104 104),Z1108,Z1108⟩,(R u109 (R u103 Z2419 103) 109),Z3613,Z5621⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z5956 u4 4),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z7372 u11 11) u104 104),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R u113 Z2720 113),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z554,(R (R Z6186 u10 10) u88 88),Z554,Z554⟩,Z1604,Z2877,(R (R Z5300 u60 60) u124 124)⟩,⟨⟨Z957,(R (R Z6492 u64 64) u88 88),Z957,Z957⟩,(R (R u103 Z2027 103) u104 104),Z3260,Z5464⟩,⟨⟨(R Z1147 u88 88),(R (R Z6916 u10 10) u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u113 Z2511 113),Z3774,(R (R Z5669 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z6010 u4 4),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1493 93),Z7525,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2770,(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R (R (R Z693 u10 10) u16 16) u46 46),(R Z6256 u11 11),(R (R (R Z693 u10 10) u16 16) u46 46),(R (R (R Z693 u10 10) u16 16) u46 46)⟩,(R Z1761 u97 97),Z2979,Z5331⟩,⟨⟨Z989,(R Z6624 u104 104),Z989,Z989⟩,(R u44 (R u12 Z2246 12) 44),Z3318,Z5502⟩,⟨⟨Z1203,(R Z7083 u88 88),Z1203,Z1203⟩,(R u49 Z2531 49),Z3855,(R (R (R Z5735 u60 60) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5807,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1322 28),(R Z7255 u10 10),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u113 Z2603 113),Z4254⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z6078,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1530 93),(R (R Z7662 u88 88) u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2818,Z5181⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6392,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u109 (R u103 Z1899 103) 109),(R Z3049 u124 124),Z5381⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z6760 u4 4) u10 10),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u109 Z2328 109),Z3498,(R (R Z5578 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5860 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1402,(R (R Z7320 u11 11) u88 88),Z1402,Z1402⟩,Z2661,Z4362⟩,⟨⟨(R u65 Z441 65),Z6146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1568 29),(R Z7804 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2843,Z5253⟩,⟨⟨Z924,(R Z6454 u88 88),Z924,Z924⟩,(R Z1971 u104 104),Z3206,Z5426⟩,⟨⟨Z1118,(R (R Z6823 u4 4) u88 88),Z1118,Z1118⟩,(R u109 Z2424 109),Z3632,Z5638⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5974 u4 4),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1470 29),(R Z7489 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2743,(R (R Z4578 u60 60) u124 124)⟩,⟨⟨(R Z559 u76 76),(R (R Z6204 u10 10) u104 104),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u80 Z1648 80),(R (R Z2892 u88 88) u104 104),Z5306⟩,⟨⟨Z962,Z6548,Z962,Z962⟩,(R (R Z2053 u8 8) u39 39),Z3293,(R (R Z5470 u60 60) u124 124)⟩,⟨⟨Z1158,(R Z6947 u88 88),Z1158,Z1158⟩,(R u113 Z2517 113),Z3799,Z5698⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z6020 u4 4),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1497 93),(R Z7543 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2775,Z5122⟩,⟨⟨(R u80 Z710 80),(R Z6280 u11 11),(R u80 Z710 80),(R u80 Z710 80)⟩,(R u103 (R u99 Z1797 99) 103),(R (R Z2995 u106 106) u124 124),Z5339⟩,⟨⟨(R u28 Z994 28),Z6664,(R u28 Z994 28),(R u28 Z994 28)⟩,(R u44 (R u12 Z2257 12) 44),Z3382,(R (R Z5518 u60 60) u124 124)⟩,⟨⟨Z1210,(R Z7106 u64 64),Z1210,Z1210⟩,(R u113 Z2551 113),Z3873,(R (R Z5744 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z5811 u60 60) u124 124),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1350,(R (R Z7269 u10 10) u104 104),Z1350,Z1350⟩,(R u113 (R u99 Z2613 99) 113),Z4274⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z6086,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1534 93),(R Z7674 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2822,Z5186⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6410,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 (R u103 Z1912 103) 109),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5400 u60 60) u106 106) u124 124)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z6771 u4 4) u11 11) u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2364 109),Z3506,(R (R Z5584 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5865,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1407 u92 92),(R (R Z7337 u11 11) u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R Z2675 u124 124),Z4406⟩,⟨⟨Z502,Z6160,Z502,Z502⟩,⟨(R u93 Z1582 93),(R Z7810 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2850,Z5263⟩,⟨⟨Z930,(R Z6470 u88 88),Z930,Z930⟩,Z1975,(R Z3234 u64 64),Z5439⟩,⟨⟨Z1131,(R (R Z6857 u4 4) u104 104),Z1131,Z1131⟩,(R u49 Z2491 49),Z3689,Z5645⟩⟩,⟨⟨⟨Z194,(R (R Z5982 u4 4) u88 88),Z194,Z194⟩,⟨(R u93 Z1485 93),Z7497,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2754,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R Z563 u76 76),(R Z6216 u10 10),(R Z563 u76 76),(R Z563 u76 76)⟩,Z1723,(R u113 Z2933 113),Z5313⟩,⟨⟨Z971,Z6560,Z971,Z971⟩,(R u109 Z2128 109),Z3304,Z5477⟩,⟨⟨Z1190,(R Z6958 u64 64),Z1190,Z1190⟩,(R u49 Z2523 49),Z3818,(R (R Z5702 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z289 72),Z6030,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1502 29),Z7553,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2780,(R Z5141 u106 106)⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z6350,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,(R u103 (R u99 Z1808 99) 103),Z3018,Z5348⟩,⟨⟨Z1002,Z6674,Z1002,Z1002⟩,(R u109 Z2315 109),Z3452,Z5537⟩,⟨⟨Z1219,(R Z7169 u64 64),Z1219,Z1219⟩,(R u113 Z2555 113),Z3878,Z5757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5783 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1286 93),(R (R Z7219 u10 10) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2575,Z3885⟩,⟨⟨Z300,Z6050,Z300,Z300⟩,⟨(R u29 Z1507 29),(R Z7607 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2785,(R (R Z5154 u60 60) u124 124)⟩,⟨⟨Z776,Z6364,Z776,Z776⟩,Z1830,Z3042,Z5363⟩,⟨⟨Z1025,Z6692,Z1025,Z1025⟩,(R u109 Z2320 109),Z3462,(R Z5552 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1356 u92 92),(R (R Z7291 u10 10) u64 64),(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2628,Z4318⟩,⟨⟨(R u72 Z380 72),Z6114,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1555 29),(R (R Z7684 u64 64) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u103 Z2830 103),Z5203⟩,⟨⟨Z894,Z6428,Z894,Z894⟩,Z1940,Z3158,Z5410⟩,⟨⟨Z1091,(R Z6800 u4 4),Z1091,Z1091⟩,(R u109 Z2409 109),Z3547,(R (R Z5605 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5870 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1414 28),(R Z7356 u11 11),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u49 Z2682 49),Z4450⟩,⟨⟨(R Z510 u106 106),(R Z6180 u10 10),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1593 93),Z7846,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2867,Z5284⟩,⟨⟨Z936,(R Z6484 u88 88),Z936,Z936⟩,(R u103 (R u99 Z2020 99) 103),Z3245,Z5458⟩,⟨⟨(R Z1144 u88 88),(R Z6903 u10 10),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u113 Z2507 113),Z3763,(R (R Z5651 u60 60) u124 124)⟩⟩,⟨⟨⟨Z244,(R (R Z6000 u4 4) u104 104),Z244,Z244⟩,⟨(R u93 Z1490 93),(R Z7508 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2764,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6244 u11 11),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1751,Z2965,(R (R Z5324 u60 60) u124 124)⟩,⟨⟨Z985,(R Z6614 u104 104),Z985,Z985⟩,(R u99 Z2233 99),Z3314,Z5499⟩,⟨⟨(R Z1197 u88 88),Z7029,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u49 Z2528 49),Z3847,(R (R Z5722 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z7237 u10 10) u64 64) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2588 49),Z4146⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z6062,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1527 93),(R Z7646 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2810 u39 39),(R (R (R Z5175 u60 60) u106 106) u124 124)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z6380,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R u99 Z1848 99),(R Z3046 u124 124),Z5373⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z6752 u4 4) u10 10) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2324 109),Z3491,(R Z5568 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5854 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,(R (R Z7312 u11 11) u104 104),Z1360,Z1360⟩,(R Z2653 u60 60),(R Z4342 u106 106)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z6130,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1565 29),(R Z7745 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2835,Z5230⟩,⟨⟨Z921,Z6436,Z921,Z921⟩,Z1967,Z3199,(R (R Z5416 u60 60) u124 124)⟩,⟨⟨Z1111,(R (R Z6817 u4 4) u64 64),Z1111,Z1111⟩,(R u109 Z2420 109),Z3614,(R (R Z5622 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z5958 u4 4),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R (R Z7376 u11 11) u64 64) u104 104),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,Z2731,Z4538⟩,⟨⟨Z555,(R (R Z6188 u10 10) u88 88),Z555,Z555⟩,Z1606,(R (R Z2889 u88 88) u104 104),Z5303⟩,⟨⟨Z958,(R Z6538 u104 104),Z958,Z958⟩,Z2042,Z3261,(R Z5466 u106 106)⟩,⟨⟨Z1148,(R Z6918 u11 11),Z1148,Z1148⟩,(R u113 Z2512 113),Z3793,Z5675⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z6012 u4 4),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1494 93),(R Z7540 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2771,Z5105⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u46 46),(R (R Z6264 u11 11) u104 104),(R (R (R Z694 u10 10) u16 16) u46 46),(R (R (R Z694 u10 10) u16 16) u46 46)⟩,(R (R Z1762 u97 97) u106 106),Z2990,Z5334⟩,⟨⟨Z990,(R (R Z6628 u64 64) u104 104),Z990,Z990⟩,(R u44 (R u12 Z2249 12) 44),Z3337,(R (R Z5503 u60 60) u124 124)⟩,⟨⟨Z1205,Z7085,Z1205,Z1205⟩,(R u49 Z2532 49),Z3857,Z5738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5808 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1341,(R (R Z7256 u10 10) u64 64),Z1341,Z1341⟩,(R u113 (R u99 Z2604 99) 113),Z4258⟩,⟨⟨(R u72 Z332 72),Z6080,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1531 93),(R (R Z7663 u88 88) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u103 Z2819 103),Z5182⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z6400 u64 64),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,(R u109 Z1905 109),(R Z3050 u124 124),(R Z5383 u106 106)⟩,⟨⟨Z1042,(R (R Z6761 u4 4) u10 10),Z1042,Z1042⟩,(R u109 Z2357 109),Z3500,Z5579⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5861 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1403,(R Z7322 u11 11),Z1403,Z1403⟩,Z2667,Z4378⟩,⟨⟨(R u65 Z447 65),Z6148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1569 29),(R Z7806 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2844,(R (R Z5255 u60 60) u124 124)⟩,⟨⟨Z926,(R Z6456 u88 88),Z926,Z926⟩,(R Z1972 u104 104),Z3207,(R (R Z5428 u60 60) u124 124)⟩,⟨⟨Z1119,(R (R (R Z6828 u4 4) u64 64) u88 88),Z1119,Z1119⟩,Z2435,Z3633,(R (R Z5640 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5976 u4 4),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1474 29),Z7491,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2748,(R (R (R Z4662 u60 60) u106 106) u124 124)⟩,⟨⟨(R Z560 u76 76),(R Z6210 u10 10),(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1654 u88 88) u92 92),(R u49 Z2895 49),(R (R Z5307 u60 60) u124 124)⟩,⟨⟨Z967,Z6550,Z967,Z967⟩,(R (R Z2055 u8 8) u39 39),Z3294,Z5472⟩,⟨⟨Z1167,Z6949,Z1167,Z1167⟩,(R u113 Z2519 113),Z3811,(R (R Z5699 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z286 72),(R Z6024 u4 4),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1498 93),(R Z7544 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2777,(R (R Z5124 u60 60) u124 124)⟩,⟨⟨Z722,(R Z6284 u11 11),Z722,Z722⟩,(R u103 (R u99 Z1798 99) 103),(R (R Z2996 u106 106) u124 124),Z5342⟩,⟨⟨Z996,Z6668,Z996,Z996⟩,(R u44 (R u12 Z2260 12) 44),Z3384,Z5522⟩,⟨⟨Z1212,(R (R Z7117 u64 64) u88 88),Z1212,Z1212⟩,(R u113 Z2552 113),Z3874,(R (R Z5747 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5814 u60 60) u124 124),Z35,Z35⟩,⟨Z1352,(R (R Z7270 u10 10) u104 104),Z1352,Z1352⟩,(R u113 Z2614 113),Z4297⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z6088,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1535 93),(R (R Z7677 u64 64) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u103 Z2823 103),(R (R Z5187 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6412,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z1917 109),(R u109 (R u93 Z3141 93) 109),(R Z5401 u106 106)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z6778 u4 4) u11 11) u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2365 109),Z3528,Z5593⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5866 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1408 u92 92),(R (R Z7338 u11 11) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R Z2676 u124 124),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R Z506 u76 76),Z6164,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z7811 u64 64) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2852,(R (R Z5265 u60 60) u124 124)⟩,⟨⟨Z931,(R Z6472 u88 88),Z931,Z931⟩,(R Z1976 u104 104),(R Z3235 u64 64),(R (R Z5440 u60 60) u124 124)⟩,⟨⟨Z1139,(R (R Z6858 u4 4) u104 104),Z1139,Z1139⟩,(R u49 Z2492 49),Z3690,Z5646⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5984 u4 4) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1486 93),(R Z7500 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2755,Z5062⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6218 u10 10),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1733,(R u113 Z2934 113),Z5317⟩,⟨⟨Z972,(R Z6606 u104 104),Z972,Z972⟩,(R (R Z2133 u97 97) u106 106),Z3305,(R (R Z5478 u60 60) u124 124)⟩,⟨⟨Z1191,(R (R Z6974 u88 88) u104 104),Z1191,Z1191⟩,(R u49 Z2524 49),Z3821,(R (R Z5705 u60 60) u124 124)⟩⟩,⟨⟨⟨Z290,(R Z6034 u10 10),Z290,Z290⟩,⟨(R u29 Z1503 29),(R Z7556 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2781,Z5143⟩,⟨⟨(R Z748 u16 16),Z6352,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u103 (R u99 Z1809 99) 103),(R Z3023 u60 60),(R (R Z5349 u60 60) u124 124)⟩,⟨⟨(R u28 Z1004 28),Z6676,(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u109 Z2316 109),Z3455,(R (R Z5539 u60 60) u124 124)⟩,⟨⟨(R Z1224 u8 8),(R (R Z7178 u10 10) u11 11),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u113 Z2556 113),Z3879,(R (R Z5758 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5786 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1287 93),(R (R Z7228 u10 10) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2576 49),Z4126⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z6052,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1508 29),Z7625,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2786,(R (R Z5162 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z6370 u104 104),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u44 Z1832 44),Z3043,Z5368⟩,⟨⟨Z1031,(R Z6700 u64 64),Z1031,Z1031⟩,(R u109 Z2321 109),Z3465,Z5553⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1357 u92 92),(R Z7307 u11 11),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R Z2649 u60 60),Z4326⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6118,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1556 29),(R (R Z7686 u64 64) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2831,(R (R Z5205 u60 60) u124 124)⟩,⟨⟨Z906,Z6430,Z906,Z906⟩,Z1943,(R (R Z3181 u46 46) u64 64),Z5411⟩,⟨⟨Z1095,(R (R Z6806 u4 4) u88 88),Z1095,Z1095⟩,(R u109 (R u103 Z2410 103) 109),Z3591,Z5611⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z5872 u60 60) u124 124),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z7361 u11 11) u64 64),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R u113 Z2708 113),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6182 u10 10),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u93 Z1594 93),Z2868,(R (R (R Z5295 u60 60) u106 106) u124 124)⟩,⟨⟨Z941,(R Z6488 u88 88),Z941,Z941⟩,(R u103 (R u99 Z2021 99) 103),Z3258,Z5459⟩,⟨⟨(R Z1145 u88 88),(R Z6907 u10 10),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u113 Z2508 113),Z3765,Z5658⟩⟩,⟨⟨⟨Z247,(R Z6006 u4 4),Z247,Z247⟩,⟨(R u93 Z1491 93),(R (R Z7511 u64 64) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2768,Z5083⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6246 u11 11) u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1759 u97 97) u106 106),(R Z2969 u60 60),Z5328⟩,⟨⟨Z986,(R Z6616 u104 104),Z986,Z986⟩,(R u99 Z2235 99),(R Z3315 u124 124),(R (R Z5500 u60 60) u124 124)⟩,⟨⟨(R Z1198 u88 88),(R Z7054 u11 11),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u49 Z2529 49),Z3850,(R Z5732 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5802,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,(R (R Z7249 u10 10) u104 104),Z1307,Z1307⟩,(R u49 Z2590 49),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u72 Z328 72),Z6064,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1528 93),(R Z7647 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2815,Z5178⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6382,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u99 Z1854 99),(R Z3047 u124 124),Z5376⟩,⟨⟨(R Z1039 u92 92),(R (R Z6754 u4 4) u10 10),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2325 109),Z3493,Z5572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5856,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1369 28),(R Z7314 u11 11),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R Z2654 u60 60),Z4354⟩,⟨⟨(R u65 Z434 65),Z6132,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1566 29),Z7761,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2840,Z5242⟩,⟨⟨Z922,Z6440,Z922,Z922⟩,Z1968,Z3201,Z5421⟩,⟨⟨Z1114,(R (R Z6819 u4 4) u88 88),Z1114,Z1114⟩,(R u109 (R u103 Z2422 103) 109),Z3615,Z5623⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5962 u4 4) u10 10),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z7384 u11 11),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,Z2734,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z557,(R Z6194 u10 10),Z557,Z557⟩,(R (R Z1630 u16 16) u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z5304 u60 60) u124 124)⟩,⟨⟨Z959,(R Z6540 u104 104),Z959,Z959⟩,Z2047,Z3263,Z5467⟩,⟨⟨Z1154,(R (R Z6931 u11 11) u64 64),Z1154,Z1154⟩,(R u113 Z2514 113),Z3794,(R (R (R Z5690 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z6014 u4 4),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1495 93),(R Z7541 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2773,Z5110⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z6272 u11 11),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R (R Z1763 u97 97) u106 106),(R (R Z2993 u106 106) u124 124),Z5335⟩,⟨⟨(R u28 Z991 28),Z6656,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u44 (R u12 Z2251 12) 44),Z3373,(R (R Z5506 u60 60) u124 124)⟩,⟨⟨Z1206,(R Z7087 u104 104),Z1206,Z1206⟩,(R u113 Z2549 113),Z3866,(R (R Z5740 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1342,(R (R Z7266 u10 10) u104 104),Z1342,Z1342⟩,(R u113 Z2605 113),Z4262⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z6082,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1532 93),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2820,Z5183⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6402 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z1906 109),Z3051,Z5386⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z6767 u4 4) u11 11) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2358 109),Z3501,Z5580⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5863 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1405,(R (R Z7324 u11 11) u104 104),Z1405,Z1405⟩,Z2670,Z4382⟩,⟨⟨Z455,Z6154,Z455,Z455⟩,⟨(R u93 Z1580 93),(R Z7808 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2846,(R Z5261 u106 106)⟩,⟨⟨Z927,(R (R Z6462 u88 88) u104 104),Z927,Z927⟩,(R Z1973 u104 104),Z3208,Z5434⟩,⟨⟨Z1121,(R (R Z6840 u4 4) u104 104),Z1121,Z1121⟩,(R (R Z2482 u104 104) u108 108),Z3635,Z5643⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5978 u4 4),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1483 29),(R Z7493 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2749,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨(R Z561 u76 76),(R Z6212 u10 10),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2921 113),(R (R Z5310 u60 60) u124 124)⟩,⟨⟨Z969,Z6552,Z969,Z969⟩,(R u109 Z2121 109),Z3298,(R Z5474 u106 106)⟩,⟨⟨Z1186,(R Z6951 u104 104),Z1186,Z1186⟩,(R u113 (R Z2521 u97 97) 113),Z3813,Z5700⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z6026 u4 4) u64 64),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1499 93),(R (R Z7545 u64 64) u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2778,Z5133⟩,⟨⟨Z724,(R Z6288 u11 11),Z724,Z724⟩,(R u99 Z1799 99),(R (R Z2998 u106 106) u124 124),(R Z5345 u106 106)⟩,⟨⟨(R u28 Z998 28),(R Z6670 u64 64),(R u28 Z998 28),(R u28 Z998 28)⟩,(R u109 Z2313 109),Z3385,Z5527⟩,⟨⟨Z1214,Z7131,Z1214,Z1214⟩,(R u113 Z2553 113),Z3875,(R (R Z5750 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5815 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1353,(R (R (R Z7271 u10 10) u64 64) u104 104),Z1353,Z1353⟩,(R u113 (R u99 Z2615 99) 113),Z4298⟩,⟨⟨(R u103 Z342 103),Z6092,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1536 93),(R Z7678 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u103 Z2827 103),Z5189⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6418 u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1924,(R u109 (R u93 Z3147 93) 109),Z5404⟩,⟨⟨(R u93 Z1082 93),(R Z6793 u4 4),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2394 45),Z3531,(R (R Z5595 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5867 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1409 u92 92),(R (R Z7339 u11 11) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R Z2678 u124 124),Z4422⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6166 u64 64),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1590 93),(R (R Z7816 u64 64) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2853,(R (R Z5274 u60 60) u124 124)⟩,⟨⟨Z932,(R Z6474 u88 88),Z932,Z932⟩,(R u103 (R u99 Z2015 99) 103),Z3242,Z5441⟩,⟨⟨Z1140,(R (R Z6860 u4 4) u104 104),Z1140,Z1140⟩,(R u49 Z2499 49),Z3691,(R (R Z5647 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5990 u4 4),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1487 93),(R Z7502 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2756,(R Z5066 u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6224 u10 10),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1735,Z2942,Z5318⟩,⟨⟨Z979,(R Z6608 u104 104),Z979,Z979⟩,(R u44 Z2150 44),Z3306,(R Z5490 u106 106)⟩,⟨⟨Z1193,(R (R Z6981 u64 64) u88 88),Z1193,Z1193⟩,(R u49 Z2525 49),Z3823,Z5712⟩⟩,⟨⟨⟨Z291,(R Z6036 u10 10),Z291,Z291⟩,⟨(R u29 Z1504 29),Z7559,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2782,(R (R Z5145 u60 60) u124 124)⟩,⟨⟨(R u80 Z755 80),(R Z6354 u88 88),(R u80 Z755 80),(R u80 Z755 80)⟩,(R u99 (R Z1815 u97 97) 99),Z3037,Z5353⟩,⟨⟨(R u28 Z1007 28),Z6680,(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u109 Z2317 109),Z3456,Z5542⟩,⟨⟨(R Z1226 u8 8),(R Z7205 u10 10),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u113 Z2557 113),Z3880,(R (R (R Z5771 u60 60) u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5787 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z7230 u10 10) u88 88) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2577 49),Z4130⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z6054 u88 88),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1509 29),(R Z7629 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2787,(R Z5172 u106 106)⟩,⟨⟨(R u80 Z807 80),(R Z6372 u104 104),(R u80 Z807 80),(R u80 Z807 80)⟩,(R u44 Z1835 44),Z3044,Z5369⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z6712 u64 64),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u109 Z2322 109),Z3488,Z5554⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,(R (R Z7308 u11 11) u88 88),Z1358,Z1358⟩,Z2651,Z4330⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6120,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1557 29),(R Z7742 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u103 Z2832 103),Z5217⟩,⟨⟨Z907,Z6432,Z907,Z907⟩,Z1956,(R (R Z3182 u46 46) u64 64),(R (R Z5412 u60 60) u124 124)⟩,⟨⟨Z1107,(R Z6808 u4 4),Z1107,Z1107⟩,(R u109 Z2411 109),Z3595,(R (R Z5614 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5954 u4 4),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z7371 u11 11) u104 104),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R u113 Z2714 113),Z4470⟩,⟨⟨Z550,(R Z6184 u10 10),Z550,Z550⟩,(R u93 Z1595 93),Z2871,Z5298⟩,⟨⟨Z953,(R (R Z6490 u64 64) u88 88),Z953,Z953⟩,(R u103 (R u99 Z2022 99) 103),Z3259,(R (R Z5461 u60 60) u124 124)⟩,⟨⟨Z1146,(R (R Z6909 u10 10) u104 104),Z1146,Z1146⟩,(R u113 Z2510 113),Z3767,(R (R Z5660 u60 60) u124 124)⟩⟩,⟨⟨⟨Z267,(R Z6008 u4 4),Z267,Z267⟩,⟨(R u93 Z1492 93),(R Z7523 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2769,(R (R Z5085 u60 60) u124 124)⟩,⟨⟨Z671,(R (R Z6248 u11 11) u88 88),Z671,Z671⟩,(R (R Z1760 u97 97) u106 106),(R Z2972 u60 60),Z5330⟩,⟨⟨Z988,(R Z6620 u104 104),Z988,Z988⟩,(R Z2238 u108 108),(R Z3316 u124 124),Z5501⟩,⟨⟨(R Z1199 u88 88),Z7082,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u49 Z2530 49),Z3854,(R Z5733 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5804 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1309 28),(R Z7251 u10 10),(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u113 Z2602 113),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u72 Z329 72),(R Z6070 u104 104),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1529 93),(R (R Z7661 u88 88) u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u103 Z2816 103),(R (R Z5180 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z6384,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,(R (R Z1870 u104 104) u108 108),(R Z3048 u124 124),(R (R Z5379 u60 60) u124 124)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z6756 u4 4) u10 10) u104 104),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u109 Z2326 109),Z3495,Z5577⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5857 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1400,(R Z7316 u11 11),Z1400,Z1400⟩,Z2660,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z6138 u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1567 29),(R Z7803 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2841,(R (R Z5244 u60 60) u124 124)⟩,⟨⟨Z923,(R Z6448 u64 64),Z923,Z923⟩,Z1969,Z3205,Z5422⟩,⟨⟨Z1117,(R (R (R Z6821 u4 4) u88 88) u104 104),Z1117,Z1117⟩,(R u109 (R u103 Z2423 103) 109),Z3620,(R (R (R Z5635 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5966 u4 4) u11 11),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z7387 u11 11) u64 64),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,Z2742,Z4546⟩,⟨⟨Z558,(R (R Z6202 u10 10) u104 104),Z558,Z558⟩,(R u80 Z1642 80),(R (R Z2891 u88 88) u104 104),Z5305⟩,⟨⟨Z960,Z6546,Z960,Z960⟩,(R (R Z2052 u8 8) u39 39),Z3292,Z5469⟩,⟨⟨Z1155,Z6946,Z1155,Z1155⟩,(R u113 Z2515 113),Z3795,(R (R Z5695 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z6016 u4 4),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1496 93),(R Z7542 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2774,Z5117⟩,⟨⟨(R u80 Z708 80),(R Z6276 u11 11),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u103 (R u99 Z1796 99) 103),(R Z2994 u124 124),(R (R Z5337 u60 60) u124 124)⟩,⟨⟨Z993,Z6660,Z993,Z993⟩,(R u44 (R u12 Z2255 12) 44),Z3375,(R (R Z5507 u60 60) u124 124)⟩,⟨⟨Z1208,Z7089,Z1208,Z1208⟩,(R u113 Z2550 113),Z3868,Z5742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1343,(R (R Z7267 u10 10) u104 104),Z1343,Z1343⟩,(R u113 Z2612 113),Z4270⟩,⟨⟨(R u72 Z334 72),Z6084,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1533 93),(R Z7673 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u103 Z2821 103),(R (R Z5184 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6404 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 (R u103 Z1911 103) 109),(R u45 (R u29 Z3115 29) 45),(R (R Z5387 u60 60) u124 124)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6769 u4 4) u11 11),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2363 109),Z3503,(R (R Z5581 u60 60) u124 124)⟩⟩,⟨⟨⟨Z87,Z5864,Z87,Z87⟩,⟨Z1406,(R (R (R Z7335 u11 11) u88 88) u104 104),Z1406,Z1406⟩,Z2673,Z4386⟩,⟨⟨Z491,Z6156,Z491,Z491⟩,⟨(R u93 Z1581 93),(R Z7809 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2847,Z5262⟩,⟨⟨Z928,(R (R Z6464 u88 88) u104 104),Z928,Z928⟩,(R Z1974 u104 104),Z3209,Z5438⟩,⟨⟨Z1128,(R Z6842 u4 4),Z1128,Z1128⟩,(R u49 Z2490 49),Z3639,(R (R Z5644 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5980 u4 4),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1484 93),Z7495,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2750,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R Z562 u76 76),(R Z6214 u10 10),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1712,(R u113 Z2927 113),(R (R Z5311 u60 60) u124 124)⟩,⟨⟨Z970,Z6556,Z970,Z970⟩,(R u109 Z2122 109),Z3299,Z5476⟩,⟨⟨Z1187,Z6953,Z1187,Z1187⟩,Z2522,Z3816,Z5701⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z6028 u4 4) u64 64),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1500,Z7552,Z1500,Z1500⟩,Z2779,(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R (R Z745 u11 11) u16 16),(R (R Z6292 u11 11) u64 64),(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,(R u99 Z1800 99),Z2999,Z5347⟩,⟨⟨(R u28 Z1000 28),(R Z6672 u64 64),(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R u109 Z2314 109),Z3451,(R Z5535 u106 106)⟩,⟨⟨Z1216,Z7165,Z1216,Z1216⟩,(R u113 Z2554 113),Z3877,(R (R Z5751 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1354 u92 92),(R Z7280 u10 10),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2616 113),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R u103 Z345 103),(R Z6100 u64 64),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1553,(R Z7680 u88 88),Z1553,Z1553⟩,Z2828,(R (R Z5190 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6420 u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1936,(R u109 (R u93 Z3150 93) 109),(R (R Z5405 u60 60) u124 124)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6794 u4 4) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2395 45),Z3545,(R Z5601 u106 106)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5868,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1410 u92 92),(R (R (R Z7342 u11 11) u64 64) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2679 u124 124),Z4426⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z6168 u64 64),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1591 93),Z7833,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2856,Z5280⟩,⟨⟨Z933,(R Z6476 u88 88),Z933,Z933⟩,(R u103 (R u99 Z2016 99) 103),Z3243,Z5449⟩,⟨⟨(R Z1142 u88 88),(R Z6876 u4 4),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u49 Z2505 49),Z3694,Z5648⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5992 u4 4),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1488 93),(R (R Z7504 u88 88) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2757,Z5067⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6232 u10 10) u64 64),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1736,Z2946,(R Z5320 u106 106)⟩,⟨⟨Z980,(R Z6610 u104 104),Z980,Z980⟩,Z2189,(R Z3311 u124 124),(R Z5492 u106 106)⟩,⟨⟨(R Z1195 u88 88),(R Z7011 u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u49 Z2526 49),Z3825,(R (R Z5714 u60 60) u124 124)⟩⟩,⟨⟨⟨Z292,Z6046,Z292,Z292⟩,⟨(R u29 Z1505 29),(R Z7572 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2783,Z5147⟩,⟨⟨(R u80 Z756 80),(R Z6356 u88 88),(R u80 Z756 80),(R u80 Z756 80)⟩,Z1818,Z3038,Z5358⟩,⟨⟨Z1018,Z6682,Z1018,Z1018⟩,(R u109 Z2318 109),Z3458,(R Z5544 u106 106)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7207 u10 10) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2558 113),Z3881,(R (R Z5776 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17699 ok17699)
